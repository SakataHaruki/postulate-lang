use std::collections::HashSet;

use serde::{Deserialize, Serialize};

use crate::backend::{BackendError, SolverConfig, SolverKind};
use crate::engine::{
    ConsistencyStatus, EntailmentOutcome, check_assertions_consistency, check_entailment, claim_map,
    collect_postulate_formulas, dedup_preserve_order, postulate_map,
};
use crate::ir::{Document, Expr};

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct StanceRef {
    pub id: String,
    pub name: String,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct PostulateSetDiff {
    pub shared: Vec<String>,
    pub only_in_a: Vec<String>,
    pub only_in_b: Vec<String>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(tag = "status", rename_all = "snake_case")]
pub enum JointCompatibility {
    Compatible,
    Incompatible {
        minimal_conflict_core: Vec<String>,
        from_shared: Vec<String>,
        from_a_only: Vec<String>,
        from_b_only: Vec<String>,
        #[serde(default, skip_serializing_if = "Option::is_none")]
        all_minimal_conflict_cores: Option<Vec<Vec<String>>>,
        #[serde(default, skip_serializing_if = "Option::is_none")]
        cores_truncated: Option<bool>,
    },
    Unknown {
        reason: String,
    },
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(tag = "status", rename_all = "snake_case")]
pub enum ClaimVerdict {
    Valid {
        minimal_sufficient_postulates: Vec<String>,
        #[serde(default, skip_serializing_if = "Option::is_none")]
        all_minimal_sufficient_postulates: Option<Vec<Vec<String>>>,
        #[serde(default, skip_serializing_if = "Option::is_none")]
        cores_truncated: Option<bool>,
    },
    Refuted {
        minimal_sufficient_postulates: Vec<String>,
        #[serde(default, skip_serializing_if = "Option::is_none")]
        all_minimal_sufficient_postulates: Option<Vec<Vec<String>>>,
        #[serde(default, skip_serializing_if = "Option::is_none")]
        cores_truncated: Option<bool>,
    },
    Independent,
    VacuouslyValidDueToInconsistentPostulates {
        inconsistent_core: Vec<String>,
    },
    Unknown {
        reason: String,
    },
}

impl ClaimVerdict {
    fn tag(&self) -> &'static str {
        match self {
            ClaimVerdict::Valid { .. } => "valid",
            ClaimVerdict::Refuted { .. } => "refuted",
            ClaimVerdict::Independent => "independent",
            ClaimVerdict::VacuouslyValidDueToInconsistentPostulates { .. } => "vacuous",
            ClaimVerdict::Unknown { .. } => "unknown",
        }
    }

    fn minimal_support(&self) -> &[String] {
        match self {
            ClaimVerdict::Valid {
                minimal_sufficient_postulates,
                ..
            }
            | ClaimVerdict::Refuted {
                minimal_sufficient_postulates,
                ..
            } => minimal_sufficient_postulates,
            _ => &[],
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct ClaimComparison {
    pub claim_id: String,
    pub natural_text: String,
    pub claimed_by_a: bool,
    pub claimed_by_b: bool,
    pub stance_a_verdict: ClaimVerdict,
    pub stance_b_verdict: ClaimVerdict,
    pub diverges: bool,
    /// Postulates in stance A's minimal support for this verdict that stance B does not adopt.
    pub pivot_postulates_a: Vec<String>,
    /// Postulates in stance B's minimal support for this verdict that stance A does not adopt.
    pub pivot_postulates_b: Vec<String>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct StanceDiffReport {
    pub schema_version: String,
    pub title: String,
    pub solver: SolverKind,
    #[serde(default)]
    pub cross_check: bool,
    pub timeout_ms: u64,
    pub stance_a: StanceRef,
    pub stance_b: StanceRef,
    pub postulate_set_diff: PostulateSetDiff,
    pub stance_a_consistency: ConsistencyStatus,
    pub stance_b_consistency: ConsistencyStatus,
    pub joint_compatibility: JointCompatibility,
    pub claim_comparisons: Vec<ClaimComparison>,
}

/// Compare two stances sharing the same definitions and symbol foundation.
pub fn diff_stances(
    doc: &Document,
    stance_a_id: &str,
    stance_b_id: &str,
    config: &SolverConfig,
) -> Result<StanceDiffReport, BackendError> {
    let stance_a = doc
        .stances
        .iter()
        .find(|s| s.id == stance_a_id)
        .ok_or_else(|| {
            BackendError::invalid_reference(format!("unknown stance id '{stance_a_id}'"))
        })?;
    let stance_b = doc
        .stances
        .iter()
        .find(|s| s.id == stance_b_id)
        .ok_or_else(|| {
            BackendError::invalid_reference(format!("unknown stance id '{stance_b_id}'"))
        })?;

    let post_map = postulate_map(doc);
    let claims_by_id = claim_map(doc);

    let posts_a = dedup_preserve_order(&stance_a.adopted_postulates);
    let posts_b = dedup_preserve_order(&stance_b.adopted_postulates);
    let set_a: HashSet<&str> = posts_a.iter().map(|s| s.as_str()).collect();
    let set_b: HashSet<&str> = posts_b.iter().map(|s| s.as_str()).collect();

    let shared: Vec<String> = posts_a
        .iter()
        .filter(|id| set_b.contains(id.as_str()))
        .cloned()
        .collect();
    let only_in_a: Vec<String> = posts_a
        .iter()
        .filter(|id| !set_b.contains(id.as_str()))
        .cloned()
        .collect();
    let only_in_b: Vec<String> = posts_b
        .iter()
        .filter(|id| !set_a.contains(id.as_str()))
        .cloned()
        .collect();

    let formulas_a = collect_postulate_formulas(&posts_a, &post_map)?;
    let formulas_b = collect_postulate_formulas(&posts_b, &post_map)?;

    let stance_a_consistency = check_assertions_consistency(doc, &formulas_a, config)?;
    let stance_b_consistency = check_assertions_consistency(doc, &formulas_b, config)?;

    // Union of postulates in deterministic order: shared, only_in_a, only_in_b.
    let mut union_ids = Vec::with_capacity(shared.len() + only_in_a.len() + only_in_b.len());
    union_ids.extend(shared.iter().cloned());
    union_ids.extend(only_in_a.iter().cloned());
    union_ids.extend(only_in_b.iter().cloned());
    let union_formulas = collect_postulate_formulas(&union_ids, &post_map)?;

    let shared_set: HashSet<&str> = shared.iter().map(|s| s.as_str()).collect();
    let a_only_set: HashSet<&str> = only_in_a.iter().map(|s| s.as_str()).collect();
    let b_only_set: HashSet<&str> = only_in_b.iter().map(|s| s.as_str()).collect();

    let joint_compatibility = match check_assertions_consistency(doc, &union_formulas, config)? {
        ConsistencyStatus::Consistent => JointCompatibility::Compatible,
        ConsistencyStatus::Inconsistent {
            minimal_unsat_core,
            all_minimal_unsat_cores,
            cores_truncated,
            ..
        } => {
            let from_shared = minimal_unsat_core
                .iter()
                .filter(|id| shared_set.contains(id.as_str()))
                .cloned()
                .collect();
            let from_a_only = minimal_unsat_core
                .iter()
                .filter(|id| a_only_set.contains(id.as_str()))
                .cloned()
                .collect();
            let from_b_only = minimal_unsat_core
                .iter()
                .filter(|id| b_only_set.contains(id.as_str()))
                .cloned()
                .collect();
            JointCompatibility::Incompatible {
                minimal_conflict_core: minimal_unsat_core,
                from_shared,
                from_a_only,
                from_b_only,
                all_minimal_conflict_cores: all_minimal_unsat_cores,
                cores_truncated,
            }
        }
        ConsistencyStatus::Unknown { reason } => JointCompatibility::Unknown { reason },
    };

    // Collect union of claims asserted by A or B, preserving deterministic order.
    let claims_a_set: HashSet<&str> = stance_a.claims.iter().map(|s| s.as_str()).collect();
    let claims_b_set: HashSet<&str> = stance_b.claims.iter().map(|s| s.as_str()).collect();
    let mut all_claim_ids: Vec<String> = Vec::new();
    let mut seen_claims: HashSet<&str> = HashSet::new();
    for cid in stance_a.claims.iter().chain(stance_b.claims.iter()) {
        if seen_claims.insert(cid.as_str()) {
            all_claim_ids.push(cid.clone());
        }
    }

    let mut claim_comparisons = Vec::with_capacity(all_claim_ids.len());
    for cid in &all_claim_ids {
        let claim = claims_by_id
            .get(cid.as_str())
            .ok_or_else(|| BackendError::invalid_reference(format!("unknown claim id '{cid}'")))?;

        let verdict_a = evaluate_claim_verdict(
            doc,
            &formulas_a,
            &stance_a_consistency,
            &claim.formula,
            config,
        )?;
        let verdict_b = evaluate_claim_verdict(
            doc,
            &formulas_b,
            &stance_b_consistency,
            &claim.formula,
            config,
        )?;

        let diverges = verdict_a.tag() != verdict_b.tag();
        let pivot_postulates_a: Vec<String> = verdict_a
            .minimal_support()
            .iter()
            .filter(|pid| !set_b.contains(pid.as_str()))
            .cloned()
            .collect();
        let pivot_postulates_b: Vec<String> = verdict_b
            .minimal_support()
            .iter()
            .filter(|pid| !set_a.contains(pid.as_str()))
            .cloned()
            .collect();

        claim_comparisons.push(ClaimComparison {
            claim_id: claim.id.clone(),
            natural_text: claim.natural_text.clone(),
            claimed_by_a: claims_a_set.contains(cid.as_str()),
            claimed_by_b: claims_b_set.contains(cid.as_str()),
            stance_a_verdict: verdict_a,
            stance_b_verdict: verdict_b,
            diverges,
            pivot_postulates_a,
            pivot_postulates_b,
        });
    }

    Ok(StanceDiffReport {
        schema_version: doc.schema_version.clone(),
        title: doc.title.clone(),
        solver: config.solver,
        cross_check: config.cross_check,
        timeout_ms: config.timeout_ms,
        stance_a: StanceRef {
            id: stance_a.id.clone(),
            name: stance_a.name.clone(),
        },
        stance_b: StanceRef {
            id: stance_b.id.clone(),
            name: stance_b.name.clone(),
        },
        postulate_set_diff: PostulateSetDiff {
            shared,
            only_in_a,
            only_in_b,
        },
        stance_a_consistency,
        stance_b_consistency,
        joint_compatibility,
        claim_comparisons,
    })
}

fn evaluate_claim_verdict(
    doc: &Document,
    formulas: &[(String, Expr)],
    consistency: &ConsistencyStatus,
    claim_formula: &Expr,
    config: &SolverConfig,
) -> Result<ClaimVerdict, BackendError> {
    match consistency {
        ConsistencyStatus::Inconsistent {
            minimal_unsat_core, ..
        } => Ok(ClaimVerdict::VacuouslyValidDueToInconsistentPostulates {
            inconsistent_core: minimal_unsat_core.clone(),
        }),
        ConsistencyStatus::Unknown { reason } => Ok(ClaimVerdict::Unknown {
            reason: format!("stance consistency is unknown ({reason})"),
        }),
        ConsistencyStatus::Consistent => {
            match check_entailment(doc, formulas, claim_formula, config, false)? {
                EntailmentOutcome::Entailed {
                    minimal_sufficient,
                    all_minimal_sufficient,
                    cores_truncated,
                } => Ok(ClaimVerdict::Valid {
                    minimal_sufficient_postulates: minimal_sufficient,
                    all_minimal_sufficient_postulates: all_minimal_sufficient,
                    cores_truncated,
                }),
                EntailmentOutcome::Unknown { reason } => Ok(ClaimVerdict::Unknown { reason }),
                EntailmentOutcome::NotEntailed { .. } => {
                    // Check whether ¬φ is entailed (i.e., stance refutes φ).
                    let neg_claim = Expr::Not {
                        arg: Box::new(claim_formula.clone()),
                    };
                    match check_entailment(doc, formulas, &neg_claim, config, false)? {
                        EntailmentOutcome::Entailed {
                            minimal_sufficient,
                            all_minimal_sufficient,
                            cores_truncated,
                        } => Ok(ClaimVerdict::Refuted {
                            minimal_sufficient_postulates: minimal_sufficient,
                            all_minimal_sufficient_postulates: all_minimal_sufficient,
                            cores_truncated,
                        }),
                        EntailmentOutcome::NotEntailed { .. } => Ok(ClaimVerdict::Independent),
                        EntailmentOutcome::Unknown { reason } => {
                            Ok(ClaimVerdict::Unknown { reason })
                        }
                    }
                }
            }
        }
    }
}
