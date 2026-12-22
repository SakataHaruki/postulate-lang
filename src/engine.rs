use std::collections::{BTreeSet, HashMap, HashSet, VecDeque};

use serde::{Deserialize, Serialize};

use crate::backend::smtlib2::{NamedAssertion, ScriptOptions, compile_script, run_query};
use crate::backend::{BackendError, CheckSatOutcome, SolverConfig, SolverKind, SolverModel};
use crate::ir::{Claim, Document, Expr, Postulate, Stance};

/// Consistency outcome for a set of postulates.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(tag = "status", rename_all = "snake_case")]
pub enum ConsistencyStatus {
    Consistent,
    Inconsistent {
        /// Initial unsat core reported by the solver.
        unsat_core: Vec<String>,
        /// Deletion-minimized minimal unsat subset (MUS).
        minimal_unsat_core: Vec<String>,
        /// All enumerated MUSes when `all_cores` is enabled.
        #[serde(default, skip_serializing_if = "Option::is_none")]
        all_minimal_unsat_cores: Option<Vec<Vec<String>>>,
        /// True when core enumeration stopped due to `max_cores` or an `unknown` solver branch.
        #[serde(default, skip_serializing_if = "Option::is_none")]
        cores_truncated: Option<bool>,
    },
    Unknown {
        reason: String,
    },
}

/// Deductive validity outcome for a single claim under a stance.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(tag = "status", rename_all = "snake_case")]
pub enum ClaimStatus {
    Valid {
        minimal_sufficient_postulates: Vec<String>,
        redundant_postulates: Vec<String>,
        /// All enumerated minimal sufficient postulate sets when `all_cores` is enabled.
        #[serde(default, skip_serializing_if = "Option::is_none")]
        all_minimal_sufficient_postulates: Option<Vec<Vec<String>>>,
        /// True when enumeration stopped due to `max_cores` or an `unknown` solver branch.
        #[serde(default, skip_serializing_if = "Option::is_none")]
        cores_truncated: Option<bool>,
    },
    Invalid {
        counterexample: Option<SolverModel>,
    },
    VacuouslyValidDueToInconsistentPostulates {
        inconsistent_core: Vec<String>,
    },
    Unknown {
        reason: String,
    },
}

/// Deductive validity outcome for a single intermediate derivation step.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(tag = "status", rename_all = "snake_case")]
pub enum StepStatus {
    Valid {
        minimal_sufficient_premises: Vec<String>,
    },
    Invalid {
        counterexample: Option<SolverModel>,
    },
    VacuouslyValidDueToInconsistentPremises {
        inconsistent_core: Vec<String>,
    },
    Unknown {
        reason: String,
    },
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct ClaimCheckReport {
    pub claim_id: String,
    pub natural_text: String,
    pub status: ClaimStatus,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct DerivationStepReport {
    pub step_id: String,
    pub premises: Vec<String>,
    pub natural_text: String,
    pub status: StepStatus,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct StanceCheckReport {
    pub stance_id: String,
    pub stance_name: String,
    pub adopted_postulates: Vec<String>,
    pub consistency: ConsistencyStatus,
    pub claims: Vec<ClaimCheckReport>,
    pub derivation_steps: Vec<DerivationStepReport>,
    pub first_invalid_step: Option<String>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct CheckReport {
    pub schema_version: String,
    pub title: String,
    pub solver: SolverKind,
    #[serde(default)]
    pub cross_check: bool,
    pub timeout_ms: u64,
    pub stances: Vec<StanceCheckReport>,
}

/// Result of bounded All-MUS enumeration.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct EnumeratedCores {
    pub cores: Vec<Vec<String>>,
    pub truncated: bool,
}

/// Low-level entailment outcome reused by both `engine` and `diff`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum EntailmentOutcome {
    Entailed {
        minimal_sufficient: Vec<String>,
        all_minimal_sufficient: Option<Vec<Vec<String>>>,
        cores_truncated: Option<bool>,
    },
    NotEntailed {
        counterexample: Option<SolverModel>,
    },
    Unknown {
        reason: String,
    },
}

/// Check consistency of a list of named formula assertions (postulates or step premises),
/// with deletion-based MUS minimization on `unsat`.
pub fn check_assertions_consistency(
    doc: &Document,
    named_formulas: &[(String, Expr)],
    config: &SolverConfig,
) -> Result<ConsistencyStatus, BackendError> {
    let assertions: Vec<NamedAssertion> = named_formulas
        .iter()
        .map(|(id, expr)| NamedAssertion {
            label: Some(id.clone()),
            expr: expr.clone(),
        })
        .collect();

    match run_query(doc, &assertions, config, false, true)? {
        CheckSatOutcome::Sat(_) => Ok(ConsistencyStatus::Consistent),
        CheckSatOutcome::Unsat(raw_core) => {
            let ordered_core = preserve_order(named_formulas, &raw_core);
            let minimal = minimize_unsat_subset(doc, named_formulas, &ordered_core, &[], config)?;
            let (all_minimal_unsat_cores, cores_truncated) = if config.all_cores {
                let enumerated = enumerate_minimal_unsat_subsets(
                    doc,
                    named_formulas,
                    minimal.clone(),
                    &[],
                    config,
                )?;
                (Some(enumerated.cores), Some(enumerated.truncated))
            } else {
                (None, None)
            };
            Ok(ConsistencyStatus::Inconsistent {
                unsat_core: ordered_core,
                minimal_unsat_core: minimal,
                all_minimal_unsat_cores,
                cores_truncated,
            })
        }
        CheckSatOutcome::Unknown(reason) => Ok(ConsistencyStatus::Unknown { reason }),
    }
}

/// Check consistency of a subset of postulates from `doc`.
pub fn check_postulates_consistency(
    doc: &Document,
    postulate_ids: &[String],
    config: &SolverConfig,
) -> Result<ConsistencyStatus, BackendError> {
    let post_map = postulate_map(doc);
    let named_formulas = collect_postulate_formulas(postulate_ids, &post_map)?;
    check_assertions_consistency(doc, &named_formulas, config)
}

/// Check whether `named_formulas |= goal` (assuming `named_formulas` has already been checked for consistency).
/// Returns deletion-minimized sufficient subset on `Entailed`, or a counterexample on `NotEntailed`.
pub fn check_entailment(
    doc: &Document,
    named_formulas: &[(String, Expr)],
    goal: &Expr,
    config: &SolverConfig,
    want_counterexample: bool,
) -> Result<EntailmentOutcome, BackendError> {
    let neg_goal = Expr::Not {
        arg: Box::new(goal.clone()),
    };
    let mut assertions: Vec<NamedAssertion> = named_formulas
        .iter()
        .map(|(id, expr)| NamedAssertion {
            label: Some(id.clone()),
            expr: expr.clone(),
        })
        .collect();
    assertions.push(NamedAssertion {
        label: None,
        expr: neg_goal.clone(),
    });

    match run_query(doc, &assertions, config, want_counterexample, true)? {
        CheckSatOutcome::Unsat(raw_core) => {
            let ordered_core = preserve_order(named_formulas, &raw_core);
            let minimal = minimize_unsat_subset(
                doc,
                named_formulas,
                &ordered_core,
                std::slice::from_ref(&neg_goal),
                config,
            )?;
            let (all_minimal_sufficient, cores_truncated) = if config.all_cores {
                let enumerated = enumerate_minimal_unsat_subsets(
                    doc,
                    named_formulas,
                    minimal.clone(),
                    std::slice::from_ref(&neg_goal),
                    config,
                )?;
                (Some(enumerated.cores), Some(enumerated.truncated))
            } else {
                (None, None)
            };
            Ok(EntailmentOutcome::Entailed {
                minimal_sufficient: minimal,
                all_minimal_sufficient,
                cores_truncated,
            })
        }
        CheckSatOutcome::Sat(model) => Ok(EntailmentOutcome::NotEntailed {
            counterexample: model,
        }),
        CheckSatOutcome::Unknown(reason) => Ok(EntailmentOutcome::Unknown { reason }),
    }
}

/// Deletion-based minimization (MUS) over `candidate_ids`:
/// drops any ID whose removal still leaves `(remaining U fixed_extra)` `unsat`.
pub fn minimize_unsat_subset(
    doc: &Document,
    all_formulas: &[(String, Expr)],
    candidate_ids: &[String],
    fixed_extra: &[Expr],
    config: &SolverConfig,
) -> Result<Vec<String>, BackendError> {
    if candidate_ids.is_empty() {
        return Ok(Vec::new());
    }

    let formula_map: HashMap<&str, &Expr> = all_formulas
        .iter()
        .map(|(id, expr)| (id.as_str(), expr))
        .collect();

    let mut active: Vec<String> = candidate_ids.to_vec();
    let mut i = 0;
    while i < active.len() {
        let mut trial_assertions: Vec<NamedAssertion> = Vec::with_capacity(active.len() + fixed_extra.len());
        for (idx, id) in active.iter().enumerate() {
            if idx == i {
                continue;
            }
            if let Some(expr) = formula_map.get(id.as_str()) {
                trial_assertions.push(NamedAssertion {
                    label: None,
                    expr: (*expr).clone(),
                });
            }
        }
        for extra in fixed_extra {
            trial_assertions.push(NamedAssertion {
                label: None,
                expr: extra.clone(),
            });
        }

        match run_query(doc, &trial_assertions, config, false, false)? {
            CheckSatOutcome::Unsat(_) => {
                // Element `i` is redundant for unsatisfiability; remove it permanently.
                active.remove(i);
            }
            CheckSatOutcome::Sat(_) | CheckSatOutcome::Unknown(_) => {
                // Element `i` is necessary (or removal became unknown); keep it conservatively.
                i += 1;
            }
        }
    }

    Ok(active)
}

/// Enumerate all minimal unsatisfiable subsets (All-MUS) over `all_formulas` (relative to `fixed_extra`)
/// using Reiter's Hitting-Set Tree (BFS) with monotonicity pruning and known-MUS reuse.
/// Searches up to `config.max_cores.max(1)` cores and sets `truncated = true` if more cores exist
/// or if any branch returns `unknown`.
pub fn enumerate_minimal_unsat_subsets(
    doc: &Document,
    all_formulas: &[(String, Expr)],
    first_mus: Vec<String>,
    fixed_extra: &[Expr],
    config: &SolverConfig,
) -> Result<EnumeratedCores, BackendError> {
    let max_cores = config.max_cores.max(1);
    if first_mus.is_empty() {
        return Ok(EnumeratedCores {
            cores: vec![first_mus],
            truncated: false,
        });
    }

    let id_to_idx: HashMap<&str, usize> = all_formulas
        .iter()
        .enumerate()
        .map(|(idx, (id, _))| (id.as_str(), idx))
        .collect();

    let first_idx_set: BTreeSet<usize> = first_mus
        .iter()
        .filter_map(|id| id_to_idx.get(id.as_str()).copied())
        .collect();

    let mut found_cores: Vec<Vec<String>> = vec![first_mus];
    let mut found_idx_sets: Vec<BTreeSet<usize>> = vec![first_idx_set.clone()];
    let mut sat_exclusions: Vec<BTreeSet<usize>> = Vec::new();
    let mut visited_exclusions: HashSet<BTreeSet<usize>> = HashSet::new();
    let mut queue: VecDeque<BTreeSet<usize>> = VecDeque::new();
    let mut truncated = false;

    for &idx in &first_idx_set {
        let mut excl = BTreeSet::new();
        excl.insert(idx);
        if visited_exclusions.insert(excl.clone()) {
            queue.push_back(excl);
        }
    }

    while let Some(excluded) = queue.pop_front() {
        if sat_exclusions.iter().any(|s| s.is_subset(&excluded)) {
            continue;
        }

        if let Some(existing_mus) = found_idx_sets.iter().find(|m| m.is_disjoint(&excluded)) {
            let branch_indices: Vec<usize> = existing_mus.iter().copied().collect();
            for idx in branch_indices {
                let mut next = excluded.clone();
                next.insert(idx);
                if !sat_exclusions.iter().any(|s| s.is_subset(&next))
                    && visited_exclusions.insert(next.clone())
                {
                    queue.push_back(next);
                }
            }
            continue;
        }

        let remaining_formulas: Vec<(String, Expr)> = all_formulas
            .iter()
            .enumerate()
            .filter(|(idx, _)| !excluded.contains(idx))
            .map(|(_, pair)| pair.clone())
            .collect();

        let mut assertions: Vec<NamedAssertion> =
            Vec::with_capacity(remaining_formulas.len() + fixed_extra.len());
        for (id, expr) in &remaining_formulas {
            assertions.push(NamedAssertion {
                label: Some(id.clone()),
                expr: expr.clone(),
            });
        }
        for extra in fixed_extra {
            assertions.push(NamedAssertion {
                label: None,
                expr: extra.clone(),
            });
        }

        match run_query(doc, &assertions, config, false, true)? {
            CheckSatOutcome::Sat(_) => {
                sat_exclusions.push(excluded);
            }
            CheckSatOutcome::Unknown(_) => {
                truncated = true;
            }
            CheckSatOutcome::Unsat(raw_core) => {
                let mut candidates = preserve_order(&remaining_formulas, &raw_core);
                if candidates.is_empty() {
                    candidates = remaining_formulas
                        .iter()
                        .map(|(id, _)| id.clone())
                        .collect();
                }
                let new_mus = minimize_unsat_subset(
                    doc,
                    &remaining_formulas,
                    &candidates,
                    fixed_extra,
                    config,
                )?;
                let new_idx_set: BTreeSet<usize> = new_mus
                    .iter()
                    .filter_map(|id| id_to_idx.get(id.as_str()).copied())
                    .collect();

                if !found_idx_sets.contains(&new_idx_set) {
                    if found_cores.len() >= max_cores {
                        truncated = true;
                        break;
                    }
                    found_cores.push(new_mus);
                    found_idx_sets.push(new_idx_set.clone());
                }

                for &idx in &new_idx_set {
                    let mut next = excluded.clone();
                    next.insert(idx);
                    if !sat_exclusions.iter().any(|s| s.is_subset(&next))
                        && visited_exclusions.insert(next.clone())
                    {
                        queue.push_back(next);
                    }
                }
            }
        }
    }

    Ok(EnumeratedCores {
        cores: found_cores,
        truncated,
    })
}

/// Verify a single stance: consistency, vacuous-truth-guarded claims, minimal sufficient postulates,
/// and step-by-step derivation localization.
pub fn check_stance(
    doc: &Document,
    stance: &Stance,
    config: &SolverConfig,
) -> Result<StanceCheckReport, BackendError> {
    let post_map = postulate_map(doc);
    let claim_map = claim_map(doc);
    let def_names: HashSet<&str> = doc.definitions.iter().map(|d| d.name.as_str()).collect();

    let unique_adopted = dedup_preserve_order(&stance.adopted_postulates);
    let adopted_formulas = collect_postulate_formulas(&unique_adopted, &post_map)?;

    let consistency = check_assertions_consistency(doc, &adopted_formulas, config)?;

    let mut claim_reports = Vec::with_capacity(stance.claims.len());
    for cid in &stance.claims {
        let claim = claim_map.get(cid.as_str()).ok_or_else(|| {
            BackendError::invalid_reference(format!(
                "unknown claim id '{cid}' in stance '{}'",
                stance.id
            ))
        })?;

        let status = match &consistency {
            ConsistencyStatus::Inconsistent {
                minimal_unsat_core, ..
            } => ClaimStatus::VacuouslyValidDueToInconsistentPostulates {
                inconsistent_core: minimal_unsat_core.clone(),
            },
            ConsistencyStatus::Unknown { reason } => {
                // Even when consistency is unknown, if Γ ∪ {¬φ} is SAT, that proves Γ is SAT and φ is NOT entailed.
                match check_entailment(doc, &adopted_formulas, &claim.formula, config, true)? {
                    EntailmentOutcome::NotEntailed { counterexample } => {
                        ClaimStatus::Invalid { counterexample }
                    }
                    EntailmentOutcome::Entailed { .. } => ClaimStatus::Unknown {
                        reason: format!(
                            "postulate consistency is unknown ({reason}); vacuous validity cannot be ruled out"
                        ),
                    },
                    EntailmentOutcome::Unknown { reason: claim_reason } => ClaimStatus::Unknown {
                        reason: claim_reason,
                    },
                }
            }
            ConsistencyStatus::Consistent => {
                match check_entailment(doc, &adopted_formulas, &claim.formula, config, true)? {
                    EntailmentOutcome::Entailed {
                        minimal_sufficient,
                        all_minimal_sufficient,
                        cores_truncated,
                    } => {
                        let suf_set: HashSet<&str> =
                            minimal_sufficient.iter().map(|s| s.as_str()).collect();
                        let redundant: Vec<String> = unique_adopted
                            .iter()
                            .filter(|pid| !suf_set.contains(pid.as_str()))
                            .cloned()
                            .collect();
                        ClaimStatus::Valid {
                            minimal_sufficient_postulates: minimal_sufficient,
                            redundant_postulates: redundant,
                            all_minimal_sufficient_postulates: all_minimal_sufficient,
                            cores_truncated,
                        }
                    }
                    EntailmentOutcome::NotEntailed { counterexample } => {
                        ClaimStatus::Invalid { counterexample }
                    }
                    EntailmentOutcome::Unknown { reason } => ClaimStatus::Unknown { reason },
                }
            }
        };

        claim_reports.push(ClaimCheckReport {
            claim_id: claim.id.clone(),
            natural_text: claim.natural_text.clone(),
            status,
        });
    }

    // Step-by-step derivation localization
    let mut prior_step_conclusions: HashMap<&str, &Expr> = HashMap::new();
    let mut step_reports = Vec::with_capacity(stance.derivation.len());
    let mut first_invalid_step: Option<String> = None;

    for step in &stance.derivation {
        let mut step_premises: Vec<(String, Expr)> = Vec::new();
        let mut seen_prem: HashSet<&str> = HashSet::new();

        for prem_id in &step.premises {
            if !seen_prem.insert(prem_id.as_str()) {
                continue;
            }
            if def_names.contains(prem_id.as_str()) {
                // Conservative definitions are already emitted globally in Δ.
                continue;
            }
            if let Some(post) = post_map.get(prem_id.as_str()) {
                step_premises.push((prem_id.clone(), post.formula.clone()));
            } else if let Some(prev_expr) = prior_step_conclusions.get(prem_id.as_str()) {
                step_premises.push((prem_id.clone(), (*prev_expr).clone()));
            } else {
                return Err(BackendError::invalid_reference(format!(
                    "unknown derivation premise '{}' in step '{}' of stance '{}'",
                    prem_id, step.id, stance.id
                )));
            }
        }

        let step_consistency = check_assertions_consistency(doc, &step_premises, config)?;
        let status = match step_consistency {
            ConsistencyStatus::Inconsistent {
                minimal_unsat_core, ..
            } => StepStatus::VacuouslyValidDueToInconsistentPremises {
                inconsistent_core: minimal_unsat_core,
            },
            ConsistencyStatus::Unknown { reason } => {
                match check_entailment(doc, &step_premises, &step.conclusion, config, true)? {
                    EntailmentOutcome::NotEntailed { counterexample } => {
                        if first_invalid_step.is_none() {
                            first_invalid_step = Some(step.id.clone());
                        }
                        StepStatus::Invalid { counterexample }
                    }
                    EntailmentOutcome::Entailed { .. } => StepStatus::Unknown {
                        reason: format!(
                            "step premise consistency is unknown ({reason}); vacuous validity cannot be ruled out"
                        ),
                    },
                    EntailmentOutcome::Unknown { reason: r } => StepStatus::Unknown { reason: r },
                }
            }
            ConsistencyStatus::Consistent => {
                match check_entailment(doc, &step_premises, &step.conclusion, config, true)? {
                    EntailmentOutcome::Entailed {
                        minimal_sufficient, ..
                    } => StepStatus::Valid {
                        minimal_sufficient_premises: minimal_sufficient,
                    },
                    EntailmentOutcome::NotEntailed { counterexample } => {
                        if first_invalid_step.is_none() {
                            first_invalid_step = Some(step.id.clone());
                        }
                        StepStatus::Invalid { counterexample }
                    }
                    EntailmentOutcome::Unknown { reason } => StepStatus::Unknown { reason },
                }
            }
        };

        prior_step_conclusions.insert(step.id.as_str(), &step.conclusion);
        step_reports.push(DerivationStepReport {
            step_id: step.id.clone(),
            premises: step.premises.clone(),
            natural_text: step.natural_text.clone(),
            status,
        });
    }

    Ok(StanceCheckReport {
        stance_id: stance.id.clone(),
        stance_name: stance.name.clone(),
        adopted_postulates: unique_adopted,
        consistency,
        claims: claim_reports,
        derivation_steps: step_reports,
        first_invalid_step,
    })
}

/// Check either a specific stance (if `stance_id` is `Some`) or all stances in the document.
pub fn check_document(
    doc: &Document,
    stance_id: Option<&str>,
    config: &SolverConfig,
) -> Result<CheckReport, BackendError> {
    let target_stances: Vec<&Stance> = match stance_id {
        Some(id) => {
            let found = doc
                .stances
                .iter()
                .find(|s| s.id == id)
                .ok_or_else(|| BackendError::invalid_reference(format!("unknown stance id '{id}'")))?;
            vec![found]
        }
        None => doc.stances.iter().collect(),
    };

    let mut reports = Vec::with_capacity(target_stances.len());
    for stance in target_stances {
        reports.push(check_stance(doc, stance, config)?);
    }

    Ok(CheckReport {
        schema_version: doc.schema_version.clone(),
        title: doc.title.clone(),
        solver: config.solver,
        cross_check: config.cross_check,
        timeout_ms: config.timeout_ms,
        stances: reports,
    })
}

/// Generate a self-contained SMT-LIB2 script for auditing/debugging a stance (and optionally a negated claim).
pub fn dump_stance_smt2(
    doc: &Document,
    stance_id: &str,
    claim_id: Option<&str>,
) -> Result<String, BackendError> {
    let stance = doc
        .stances
        .iter()
        .find(|s| s.id == stance_id)
        .ok_or_else(|| {
            BackendError::invalid_reference(format!("unknown stance id '{stance_id}'"))
        })?;

    let post_map = postulate_map(doc);
    let unique_adopted = dedup_preserve_order(&stance.adopted_postulates);
    let adopted_formulas = collect_postulate_formulas(&unique_adopted, &post_map)?;

    let mut assertions: Vec<NamedAssertion> = adopted_formulas
        .into_iter()
        .map(|(id, expr)| NamedAssertion {
            label: Some(id),
            expr,
        })
        .collect();

    if let Some(cid) = claim_id {
        let claim = doc
            .claims
            .iter()
            .find(|c| c.id == cid)
            .ok_or_else(|| BackendError::invalid_reference(format!("unknown claim id '{cid}'")))?;
        assertions.push(NamedAssertion {
            label: Some(format!("negated_claim:{cid}")),
            expr: Expr::Not {
                arg: Box::new(claim.formula.clone()),
            },
        });
    }

    let compiled = compile_script(doc, &assertions, ScriptOptions::default());
    Ok(compiled.script)
}

pub(crate) fn postulate_map(doc: &Document) -> HashMap<&str, &Postulate> {
    doc.postulates
        .iter()
        .map(|p| (p.id.as_str(), p))
        .collect()
}

pub(crate) fn claim_map(doc: &Document) -> HashMap<&str, &Claim> {
    doc.claims.iter().map(|c| (c.id.as_str(), c)).collect()
}

pub(crate) fn dedup_preserve_order(ids: &[String]) -> Vec<String> {
    let mut seen = HashSet::new();
    let mut out = Vec::with_capacity(ids.len());
    for id in ids {
        if seen.insert(id.as_str()) {
            out.push(id.clone());
        }
    }
    out
}

pub(crate) fn collect_postulate_formulas(
    ids: &[String],
    post_map: &HashMap<&str, &Postulate>,
) -> Result<Vec<(String, Expr)>, BackendError> {
    let mut out = Vec::with_capacity(ids.len());
    for id in ids {
        let post = post_map.get(id.as_str()).ok_or_else(|| {
            BackendError::invalid_reference(format!("unknown postulate id '{id}'"))
        })?;
        out.push((id.clone(), post.formula.clone()));
    }
    Ok(out)
}

fn preserve_order(all: &[(String, Expr)], subset: &[String]) -> Vec<String> {
    let set: HashSet<&str> = subset.iter().map(|s| s.as_str()).collect();
    all.iter()
        .filter(|(id, _)| set.contains(id.as_str()))
        .map(|(id, _)| id.clone())
        .collect()
}
