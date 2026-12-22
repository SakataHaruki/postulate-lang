use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};

use schemars::JsonSchema;
use serde::{Deserialize, Serialize};

use crate::ir::{Document, Expr, SUPPORTED_SCHEMA_VERSIONS, Sort, TypedParam};

/// Machine-readable diagnostic error codes emitted by static semantic validation.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize, JsonSchema)]
#[serde(rename_all = "SCREAMING_SNAKE_CASE")]
pub enum DiagnosticCode {
    E001UnsupportedSchemaVersion,
    E002DuplicateId,
    E003UnknownSort,
    E004UnknownSymbol,
    E005DefinitionShadowsSymbol,
    E006CyclicDefinition,
    E007UnboundVariable,
    E008ArityMismatch,
    E009SortMismatch,
    E010NonBoolFormula,
    E011UnknownReference,
    E012InvalidLiteral,
    E013InvalidVariadicArity,
    E014DuplicateParam,
    E015DerivationForwardRef,
    E016ReservedSortName,
    E017InvalidEnumDecl,
    E018UnknownEnumVariant,
    E019DivisionByZero,
}

/// A single static validation diagnostic.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize, JsonSchema)]
pub struct Diagnostic {
    pub code: DiagnosticCode,
    pub location: String,
    pub message: String,
}

/// Summary statistics returned on validation.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize, JsonSchema)]
pub struct DocumentSummary {
    pub sorts: usize,
    #[serde(default)]
    pub enums: usize,
    pub symbols: usize,
    pub definitions: usize,
    pub postulates: usize,
    pub claims: usize,
    pub stances: usize,
}

/// Structured output of `validate_document`.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize, JsonSchema)]
pub struct ValidationReport {
    pub valid: bool,
    pub schema_version: String,
    pub summary: DocumentSummary,
    pub diagnostics: Vec<Diagnostic>,
}

#[derive(Debug, Clone)]
struct Signature {
    params: Vec<Sort>,
    return_sort: Sort,
}

#[derive(Debug, Default)]
struct SortRegistry {
    domains: HashSet<String>,
    enums: HashMap<String, HashSet<String>>,
}

const RESERVED_SORT_NAMES: &[&str] = &["Bool", "Int", "Real"];

/// Perform full static semantic & conservative-definition validation on an IR document.
pub fn validate_document(doc: &Document) -> ValidationReport {
    let mut diagnostics = Vec::new();

    if !SUPPORTED_SCHEMA_VERSIONS.contains(&doc.schema_version.as_str()) {
        diagnostics.push(Diagnostic {
            code: DiagnosticCode::E001UnsupportedSchemaVersion,
            location: "document.schema_version".to_string(),
            message: format!(
                "unsupported schema_version '{}'; supported versions: {}",
                doc.schema_version,
                SUPPORTED_SCHEMA_VERSIONS.join(", ")
            ),
        });
    }

    // 1. Validate domain sorts and finite enum sorts
    let mut sort_reg = SortRegistry::default();
    for sort_decl in &doc.sorts {
        if RESERVED_SORT_NAMES.contains(&sort_decl.name.as_str()) {
            diagnostics.push(Diagnostic {
                code: DiagnosticCode::E016ReservedSortName,
                location: format!("sort:{}", sort_decl.name),
                message: format!(
                    "sort name '{}' is reserved for a built-in sort",
                    sort_decl.name
                ),
            });
            continue;
        }
        if !sort_reg.domains.insert(sort_decl.name.clone()) {
            diagnostics.push(Diagnostic {
                code: DiagnosticCode::E002DuplicateId,
                location: format!("sort:{}", sort_decl.name),
                message: format!("duplicate sort declaration '{}'", sort_decl.name),
            });
        }
    }

    for enum_decl in &doc.enums {
        let loc = format!("enum:{}", enum_decl.name);
        if RESERVED_SORT_NAMES.contains(&enum_decl.name.as_str()) {
            diagnostics.push(Diagnostic {
                code: DiagnosticCode::E016ReservedSortName,
                location: loc,
                message: format!(
                    "enum name '{}' is reserved for a built-in sort",
                    enum_decl.name
                ),
            });
            continue;
        }
        if sort_reg.domains.contains(&enum_decl.name) || sort_reg.enums.contains_key(&enum_decl.name)
        {
            diagnostics.push(Diagnostic {
                code: DiagnosticCode::E002DuplicateId,
                location: loc,
                message: format!(
                    "duplicate sort/enum declaration '{}'",
                    enum_decl.name
                ),
            });
            continue;
        }
        if enum_decl.variants.is_empty() {
            diagnostics.push(Diagnostic {
                code: DiagnosticCode::E017InvalidEnumDecl,
                location: loc.clone(),
                message: format!("enum '{}' must declare at least 1 variant", enum_decl.name),
            });
        }
        let mut variants = HashSet::new();
        for variant in &enum_decl.variants {
            if !variants.insert(variant.clone()) {
                diagnostics.push(Diagnostic {
                    code: DiagnosticCode::E002DuplicateId,
                    location: loc.clone(),
                    message: format!(
                        "duplicate variant '{}' in enum '{}'",
                        variant, enum_decl.name
                    ),
                });
            }
        }
        sort_reg.enums.insert(enum_decl.name.clone(), variants);
    }

    // 2. Collect primitive symbol signatures
    let mut signatures: HashMap<String, Signature> = HashMap::new();
    let mut primitive_symbols: HashSet<String> = HashSet::new();
    for sym in &doc.symbols {
        let loc = format!("symbol:{}", sym.name);
        for param_sort in &sym.params {
            check_sort_exists(param_sort, &sort_reg, &loc, &mut diagnostics);
        }
        check_sort_exists(&sym.return_sort, &sort_reg, &loc, &mut diagnostics);

        if !primitive_symbols.insert(sym.name.clone()) {
            diagnostics.push(Diagnostic {
                code: DiagnosticCode::E002DuplicateId,
                location: loc,
                message: format!("duplicate symbol declaration '{}'", sym.name),
            });
        } else {
            signatures.insert(
                sym.name.clone(),
                Signature {
                    params: sym.params.clone(),
                    return_sort: sym.return_sort.clone(),
                },
            );
        }
    }

    // 3. Collect definitions and enforce conservative extension rule 1 (fresh symbol name)
    let mut def_names: BTreeSet<String> = BTreeSet::new();
    let mut def_map: BTreeMap<String, &crate::ir::Definition> = BTreeMap::new();
    for def in &doc.definitions {
        let loc = format!("definition:{}", def.name);
        check_sort_exists(&def.return_sort, &sort_reg, &loc, &mut diagnostics);
        check_params(&def.params, &sort_reg, &loc, &mut diagnostics);

        if primitive_symbols.contains(&def.name) {
            diagnostics.push(Diagnostic {
                code: DiagnosticCode::E005DefinitionShadowsSymbol,
                location: loc,
                message: format!(
                    "definition '{}' shadows existing primitive symbol; definitions must introduce a fresh symbol to preserve conservative extension",
                    def.name
                ),
            });
            continue;
        }
        if !def_names.insert(def.name.clone()) {
            diagnostics.push(Diagnostic {
                code: DiagnosticCode::E002DuplicateId,
                location: loc,
                message: format!("duplicate definition '{}'", def.name),
            });
            continue;
        }
        def_map.insert(def.name.clone(), def);
        signatures.insert(
            def.name.clone(),
            Signature {
                params: def.params.iter().map(|p| p.sort.clone()).collect(),
                return_sort: def.return_sort.clone(),
            },
        );
    }

    // 4. Conservative extension rule 2: definition dependency graph must be acyclic (DAG)
    check_definition_acyclic(&def_map, &mut diagnostics);

    // 5. Type-check & bound-variable-check definition bodies (conservative extension rule 3)
    for def in &doc.definitions {
        let loc = format!("definition:{}", def.name);
        let mut env: HashMap<String, Sort> = HashMap::new();
        for p in &def.params {
            env.insert(p.name.clone(), p.sort.clone());
        }
        if let Some(inferred) = type_check_expr(
            &def.body,
            &env,
            &signatures,
            &sort_reg,
            &loc,
            &mut diagnostics,
        ) && inferred != def.return_sort
        {
            diagnostics.push(Diagnostic {
                code: DiagnosticCode::E009SortMismatch,
                location: loc,
                message: format!(
                    "definition '{}' body has sort {}, expected {}",
                    def.name, inferred, def.return_sort
                ),
            });
        }
    }

    // 6. Validate postulates (unique ID, closed Bool formula)
    let mut postulate_ids: HashSet<String> = HashSet::new();
    let empty_env: HashMap<String, Sort> = HashMap::new();
    for post in &doc.postulates {
        let loc = format!("postulate:{}", post.id);
        if !postulate_ids.insert(post.id.clone()) {
            diagnostics.push(Diagnostic {
                code: DiagnosticCode::E002DuplicateId,
                location: loc.clone(),
                message: format!("duplicate postulate id '{}'", post.id),
            });
        }
        check_bool_formula(
            &post.formula,
            &empty_env,
            &signatures,
            &sort_reg,
            &loc,
            &mut diagnostics,
        );
    }

    // 7. Validate claims (unique ID, closed Bool formula)
    let mut claim_ids: HashSet<String> = HashSet::new();
    for claim in &doc.claims {
        let loc = format!("claim:{}", claim.id);
        if !claim_ids.insert(claim.id.clone()) {
            diagnostics.push(Diagnostic {
                code: DiagnosticCode::E002DuplicateId,
                location: loc.clone(),
                message: format!("duplicate claim id '{}'", claim.id),
            });
        }
        check_bool_formula(
            &claim.formula,
            &empty_env,
            &signatures,
            &sort_reg,
            &loc,
            &mut diagnostics,
        );
    }

    // 8. Validate stances & derivation step references
    let mut stance_ids: HashSet<String> = HashSet::new();
    for stance in &doc.stances {
        let stance_loc = format!("stance:{}", stance.id);
        if !stance_ids.insert(stance.id.clone()) {
            diagnostics.push(Diagnostic {
                code: DiagnosticCode::E002DuplicateId,
                location: stance_loc.clone(),
                message: format!("duplicate stance id '{}'", stance.id),
            });
        }

        let mut adopted_set: HashSet<&str> = HashSet::new();
        for pid in &stance.adopted_postulates {
            if !postulate_ids.contains(pid) {
                diagnostics.push(Diagnostic {
                    code: DiagnosticCode::E011UnknownReference,
                    location: format!("{stance_loc}/adopted_postulates"),
                    message: format!("unknown postulate id '{pid}'"),
                });
            } else {
                adopted_set.insert(pid.as_str());
            }
        }

        for cid in &stance.claims {
            if !claim_ids.contains(cid) {
                diagnostics.push(Diagnostic {
                    code: DiagnosticCode::E011UnknownReference,
                    location: format!("{stance_loc}/claims"),
                    message: format!("unknown claim id '{cid}'"),
                });
            }
        }

        let all_step_ids: HashSet<&str> = stance.derivation.iter().map(|s| s.id.as_str()).collect();
        let mut seen_step_ids: HashSet<&str> = HashSet::new();
        for step in &stance.derivation {
            let step_loc = format!("{stance_loc}/derivation:{}", step.id);
            if !seen_step_ids.contains(step.id.as_str()) {
                // Check duplicate IDs across steps
            }
            for prem in &step.premises {
                let is_adopted_postulate = adopted_set.contains(prem.as_str());
                let is_definition = def_names.contains(prem.as_str());
                let is_prior_step = seen_step_ids.contains(prem.as_str());

                if is_adopted_postulate || is_definition || is_prior_step {
                    continue;
                }
                if all_step_ids.contains(prem.as_str()) {
                    diagnostics.push(Diagnostic {
                        code: DiagnosticCode::E015DerivationForwardRef,
                        location: step_loc.clone(),
                        message: format!(
                            "derivation step '{}' references non-preceding step '{}'",
                            step.id, prem
                        ),
                    });
                } else {
                    diagnostics.push(Diagnostic {
                        code: DiagnosticCode::E011UnknownReference,
                        location: step_loc.clone(),
                        message: format!(
                            "premise '{}' is neither an adopted postulate, a definition, nor a preceding derivation step",
                            prem
                        ),
                    });
                }
            }

            check_bool_formula(
                &step.conclusion,
                &empty_env,
                &signatures,
                &sort_reg,
                &step_loc,
                &mut diagnostics,
            );

            if !seen_step_ids.insert(step.id.as_str()) {
                diagnostics.push(Diagnostic {
                    code: DiagnosticCode::E002DuplicateId,
                    location: step_loc,
                    message: format!("duplicate derivation step id '{}'", step.id),
                });
            }
        }
    }

    ValidationReport {
        valid: diagnostics.is_empty(),
        schema_version: doc.schema_version.clone(),
        summary: DocumentSummary {
            sorts: doc.sorts.len(),
            enums: doc.enums.len(),
            symbols: doc.symbols.len(),
            definitions: doc.definitions.len(),
            postulates: doc.postulates.len(),
            claims: doc.claims.len(),
            stances: doc.stances.len(),
        },
        diagnostics,
    }
}

fn check_sort_exists(
    sort: &Sort,
    sort_reg: &SortRegistry,
    location: &str,
    diagnostics: &mut Vec<Diagnostic>,
) {
    match sort {
        Sort::Domain { name } if !sort_reg.domains.contains(name) => {
            diagnostics.push(Diagnostic {
                code: DiagnosticCode::E003UnknownSort,
                location: location.to_string(),
                message: format!("unknown domain sort '{name}'"),
            });
        }
        Sort::Enum { name } if !sort_reg.enums.contains_key(name) => {
            diagnostics.push(Diagnostic {
                code: DiagnosticCode::E003UnknownSort,
                location: location.to_string(),
                message: format!("unknown enum sort '{name}'"),
            });
        }
        _ => {}
    }
}

fn check_params(
    params: &[TypedParam],
    sort_reg: &SortRegistry,
    location: &str,
    diagnostics: &mut Vec<Diagnostic>,
) {
    let mut seen = HashSet::new();
    for p in params {
        check_sort_exists(&p.sort, sort_reg, location, diagnostics);
        if !seen.insert(p.name.as_str()) {
            diagnostics.push(Diagnostic {
                code: DiagnosticCode::E014DuplicateParam,
                location: location.to_string(),
                message: format!("duplicate parameter name '{}'", p.name),
            });
        }
    }
}

fn collect_called_symbols<'a>(expr: &'a Expr, out: &mut BTreeSet<&'a str>) {
    match expr {
        Expr::BoolLit { .. }
        | Expr::IntLit { .. }
        | Expr::RealLit { .. }
        | Expr::EnumLit { .. }
        | Expr::Var { .. } => {}
        Expr::App { symbol, args } => {
            out.insert(symbol.as_str());
            for a in args {
                collect_called_symbols(a, out);
            }
        }
        Expr::Not { arg } => collect_called_symbols(arg, out),
        Expr::And { args } | Expr::Or { args } | Expr::Add { args } | Expr::Mul { args } => {
            for a in args {
                collect_called_symbols(a, out);
            }
        }
        Expr::Implies {
            premise,
            conclusion,
        } => {
            collect_called_symbols(premise, out);
            collect_called_symbols(conclusion, out);
        }
        Expr::Iff { left, right }
        | Expr::Eq { left, right }
        | Expr::Lt { left, right }
        | Expr::Le { left, right }
        | Expr::Gt { left, right }
        | Expr::Ge { left, right }
        | Expr::Sub { left, right }
        | Expr::Div { left, right } => {
            collect_called_symbols(left, out);
            collect_called_symbols(right, out);
        }
        Expr::Ite {
            cond,
            then_branch,
            else_branch,
        } => {
            collect_called_symbols(cond, out);
            collect_called_symbols(then_branch, out);
            collect_called_symbols(else_branch, out);
        }
        Expr::Forall { body, .. } | Expr::Exists { body, .. } => {
            collect_called_symbols(body, out);
        }
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum VisitState {
    Visiting,
    Visited,
}

fn check_definition_acyclic(
    def_map: &BTreeMap<String, &crate::ir::Definition>,
    diagnostics: &mut Vec<Diagnostic>,
) {
    let mut adj: BTreeMap<&str, Vec<&str>> = BTreeMap::new();
    for (name, def) in def_map {
        let mut called = BTreeSet::new();
        collect_called_symbols(&def.body, &mut called);
        let deps: Vec<&str> = called
            .into_iter()
            .filter(|sym| def_map.contains_key(*sym))
            .collect();
        adj.insert(name.as_str(), deps);
    }

    let mut state: HashMap<&str, VisitState> = HashMap::new();
    let mut stack: Vec<&str> = Vec::new();
    let mut reported_cycles: HashSet<String> = HashSet::new();

    for name in def_map.keys() {
        if !state.contains_key(name.as_str()) {
            dfs_cycle(
                name.as_str(),
                &adj,
                &mut state,
                &mut stack,
                &mut reported_cycles,
                diagnostics,
            );
        }
    }
}

fn dfs_cycle<'a>(
    node: &'a str,
    adj: &BTreeMap<&'a str, Vec<&'a str>>,
    state: &mut HashMap<&'a str, VisitState>,
    stack: &mut Vec<&'a str>,
    reported_cycles: &mut HashSet<String>,
    diagnostics: &mut Vec<Diagnostic>,
) {
    state.insert(node, VisitState::Visiting);
    stack.push(node);

    if let Some(neighbors) = adj.get(node) {
        for &next in neighbors {
            match state.get(next).copied() {
                Some(VisitState::Visiting) => {
                    if let Some(pos) = stack.iter().position(|&s| s == next) {
                        let mut cycle_path: Vec<&str> = stack[pos..].to_vec();
                        cycle_path.push(next);
                        let key = cycle_path.join(" -> ");
                        if reported_cycles.insert(key.clone()) {
                            diagnostics.push(Diagnostic {
                                code: DiagnosticCode::E006CyclicDefinition,
                                location: format!("definition:{next}"),
                                message: format!(
                                    "cyclic definition detected ({key}); definitions must form an acyclic DAG"
                                ),
                            });
                        }
                    }
                }
                Some(VisitState::Visited) => {}
                None => {
                    dfs_cycle(next, adj, state, stack, reported_cycles, diagnostics);
                }
            }
        }
    }

    stack.pop();
    state.insert(node, VisitState::Visited);
}

fn check_bool_formula(
    expr: &Expr,
    env: &HashMap<String, Sort>,
    signatures: &HashMap<String, Signature>,
    sort_reg: &SortRegistry,
    location: &str,
    diagnostics: &mut Vec<Diagnostic>,
) {
    if let Some(sort) = type_check_expr(expr, env, signatures, sort_reg, location, diagnostics)
        && sort != Sort::Bool
    {
        diagnostics.push(Diagnostic {
            code: DiagnosticCode::E010NonBoolFormula,
            location: location.to_string(),
            message: format!("formula has sort {sort}, expected Bool"),
        });
    }
}

fn is_numeric(sort: &Sort) -> bool {
    matches!(sort, Sort::Int | Sort::Real)
}

fn is_literal_zero(expr: &Expr) -> bool {
    match expr {
        Expr::IntLit { value } => *value == 0,
        Expr::RealLit { value } => *value == 0.0,
        _ => false,
    }
}

fn type_check_expr(
    expr: &Expr,
    env: &HashMap<String, Sort>,
    signatures: &HashMap<String, Signature>,
    sort_reg: &SortRegistry,
    location: &str,
    diagnostics: &mut Vec<Diagnostic>,
) -> Option<Sort> {
    match expr {
        Expr::BoolLit { .. } => Some(Sort::Bool),
        Expr::IntLit { .. } => Some(Sort::Int),
        Expr::RealLit { value } => {
            if !value.is_finite() {
                diagnostics.push(Diagnostic {
                    code: DiagnosticCode::E012InvalidLiteral,
                    location: location.to_string(),
                    message: format!("real literal must be finite, got {value}"),
                });
                None
            } else {
                Some(Sort::Real)
            }
        }
        Expr::EnumLit { sort, variant } => match sort_reg.enums.get(sort) {
            None => {
                diagnostics.push(Diagnostic {
                    code: DiagnosticCode::E003UnknownSort,
                    location: location.to_string(),
                    message: format!("unknown enum sort '{sort}'"),
                });
                None
            }
            Some(variants) => {
                if !variants.contains(variant) {
                    diagnostics.push(Diagnostic {
                        code: DiagnosticCode::E018UnknownEnumVariant,
                        location: location.to_string(),
                        message: format!("unknown variant '{variant}' in enum '{sort}'"),
                    });
                    None
                } else {
                    Some(Sort::Enum { name: sort.clone() })
                }
            }
        },
        Expr::Var { name } => match env.get(name) {
            Some(sort) => Some(sort.clone()),
            None => {
                diagnostics.push(Diagnostic {
                    code: DiagnosticCode::E007UnboundVariable,
                    location: location.to_string(),
                    message: format!("unbound variable '{name}'"),
                });
                None
            }
        },
        Expr::App { symbol, args } => {
            let Some(sig) = signatures.get(symbol) else {
                diagnostics.push(Diagnostic {
                    code: DiagnosticCode::E004UnknownSymbol,
                    location: location.to_string(),
                    message: format!("unknown symbol or definition '{symbol}'"),
                });
                for a in args {
                    type_check_expr(a, env, signatures, sort_reg, location, diagnostics);
                }
                return None;
            };

            if args.len() != sig.params.len() {
                diagnostics.push(Diagnostic {
                    code: DiagnosticCode::E008ArityMismatch,
                    location: location.to_string(),
                    message: format!(
                        "symbol '{}' expects {} argument(s), got {}",
                        symbol,
                        sig.params.len(),
                        args.len()
                    ),
                });
            }

            for (idx, (arg_expr, expected_sort)) in args.iter().zip(sig.params.iter()).enumerate() {
                if let Some(actual_sort) =
                    type_check_expr(arg_expr, env, signatures, sort_reg, location, diagnostics)
                    && actual_sort != *expected_sort
                {
                    diagnostics.push(Diagnostic {
                        code: DiagnosticCode::E009SortMismatch,
                        location: location.to_string(),
                        message: format!(
                            "argument {} of '{}' has sort {}, expected {}",
                            idx, symbol, actual_sort, expected_sort
                        ),
                    });
                }
            }

            Some(sig.return_sort.clone())
        }
        Expr::Not { arg } => {
            check_bool_formula(arg, env, signatures, sort_reg, location, diagnostics);
            Some(Sort::Bool)
        }
        Expr::And { args } | Expr::Or { args } => {
            if args.is_empty() {
                diagnostics.push(Diagnostic {
                    code: DiagnosticCode::E013InvalidVariadicArity,
                    location: location.to_string(),
                    message: "boolean variadic operator requires at least 1 argument".to_string(),
                });
            }
            for a in args {
                check_bool_formula(a, env, signatures, sort_reg, location, diagnostics);
            }
            Some(Sort::Bool)
        }
        Expr::Implies {
            premise,
            conclusion,
        } => {
            check_bool_formula(premise, env, signatures, sort_reg, location, diagnostics);
            check_bool_formula(
                conclusion,
                env,
                signatures,
                sort_reg,
                location,
                diagnostics,
            );
            Some(Sort::Bool)
        }
        Expr::Iff { left, right } => {
            check_bool_formula(left, env, signatures, sort_reg, location, diagnostics);
            check_bool_formula(right, env, signatures, sort_reg, location, diagnostics);
            Some(Sort::Bool)
        }
        Expr::Eq { left, right } => {
            let ls = type_check_expr(left, env, signatures, sort_reg, location, diagnostics);
            let rs = type_check_expr(right, env, signatures, sort_reg, location, diagnostics);
            if let (Some(l), Some(r)) = (ls, rs)
                && l != r
            {
                diagnostics.push(Diagnostic {
                    code: DiagnosticCode::E009SortMismatch,
                    location: location.to_string(),
                    message: format!("equality operands have mismatched sorts: {l} vs {r}"),
                });
            }
            Some(Sort::Bool)
        }
        Expr::Lt { left, right }
        | Expr::Le { left, right }
        | Expr::Gt { left, right }
        | Expr::Ge { left, right } => {
            let ls = type_check_expr(left, env, signatures, sort_reg, location, diagnostics);
            let rs = type_check_expr(right, env, signatures, sort_reg, location, diagnostics);
            if let (Some(l), Some(r)) = (ls, rs) {
                if !is_numeric(&l) || !is_numeric(&r) {
                    diagnostics.push(Diagnostic {
                        code: DiagnosticCode::E009SortMismatch,
                        location: location.to_string(),
                        message: format!(
                            "comparison requires numeric sorts (Int/Real), got {l} and {r}"
                        ),
                    });
                } else if l != r {
                    diagnostics.push(Diagnostic {
                        code: DiagnosticCode::E009SortMismatch,
                        location: location.to_string(),
                        message: format!(
                            "comparison operands have mismatched numeric sorts: {l} vs {r}"
                        ),
                    });
                }
            }
            Some(Sort::Bool)
        }
        Expr::Add { args } | Expr::Mul { args } => {
            let op_name = if matches!(expr, Expr::Add { .. }) {
                "add"
            } else {
                "mul"
            };
            if args.len() < 2 {
                diagnostics.push(Diagnostic {
                    code: DiagnosticCode::E013InvalidVariadicArity,
                    location: location.to_string(),
                    message: format!("{op_name} requires at least 2 arguments"),
                });
                return None;
            }
            let mut expected: Option<Sort> = None;
            for a in args {
                if let Some(s) =
                    type_check_expr(a, env, signatures, sort_reg, location, diagnostics)
                {
                    if !is_numeric(&s) {
                        diagnostics.push(Diagnostic {
                            code: DiagnosticCode::E009SortMismatch,
                            location: location.to_string(),
                            message: format!(
                                "{op_name} operand must be numeric (Int/Real), got {s}"
                            ),
                        });
                    } else if let Some(ref exp) = expected {
                        if *exp != s {
                            diagnostics.push(Diagnostic {
                                code: DiagnosticCode::E009SortMismatch,
                                location: location.to_string(),
                                message: format!(
                                    "{op_name} operands have mismatched sorts: {exp} vs {s}"
                                ),
                            });
                        }
                    } else {
                        expected = Some(s);
                    }
                }
            }
            expected
        }
        Expr::Sub { left, right } | Expr::Div { left, right } => {
            let is_div = matches!(expr, Expr::Div { .. });
            let op_name = if is_div { "div" } else { "sub" };
            let ls = type_check_expr(left, env, signatures, sort_reg, location, diagnostics);
            let rs = type_check_expr(right, env, signatures, sort_reg, location, diagnostics);
            if is_div && is_literal_zero(right) {
                diagnostics.push(Diagnostic {
                    code: DiagnosticCode::E019DivisionByZero,
                    location: location.to_string(),
                    message: "division by literal zero is forbidden".to_string(),
                });
            }
            match (ls, rs) {
                (Some(l), Some(r)) => {
                    if !is_numeric(&l) || !is_numeric(&r) {
                        diagnostics.push(Diagnostic {
                            code: DiagnosticCode::E009SortMismatch,
                            location: location.to_string(),
                            message: format!(
                                "{op_name} requires numeric sorts (Int/Real), got {l} and {r}"
                            ),
                        });
                        None
                    } else if l != r {
                        diagnostics.push(Diagnostic {
                            code: DiagnosticCode::E009SortMismatch,
                            location: location.to_string(),
                            message: format!(
                                "{op_name} operands have mismatched numeric sorts: {l} vs {r}"
                            ),
                        });
                        None
                    } else {
                        Some(l)
                    }
                }
                _ => None,
            }
        }
        Expr::Ite {
            cond,
            then_branch,
            else_branch,
        } => {
            check_bool_formula(cond, env, signatures, sort_reg, location, diagnostics);
            let ts =
                type_check_expr(then_branch, env, signatures, sort_reg, location, diagnostics);
            let es =
                type_check_expr(else_branch, env, signatures, sort_reg, location, diagnostics);
            match (ts, es) {
                (Some(t), Some(e)) => {
                    if t != e {
                        diagnostics.push(Diagnostic {
                            code: DiagnosticCode::E009SortMismatch,
                            location: location.to_string(),
                            message: format!(
                                "ite branches have mismatched sorts: then={t} vs else={e}"
                            ),
                        });
                        None
                    } else {
                        Some(t)
                    }
                }
                _ => None,
            }
        }
        Expr::Forall { vars, body } | Expr::Exists { vars, body } => {
            if vars.is_empty() {
                diagnostics.push(Diagnostic {
                    code: DiagnosticCode::E013InvalidVariadicArity,
                    location: location.to_string(),
                    message: "quantifier requires at least 1 bound variable".to_string(),
                });
            }
            check_params(vars, sort_reg, location, diagnostics);
            let mut inner_env = env.clone();
            for v in vars {
                inner_env.insert(v.name.clone(), v.sort.clone());
            }
            check_bool_formula(
                body,
                &inner_env,
                signatures,
                sort_reg,
                location,
                diagnostics,
            );
            Some(Sort::Bool)
        }
    }
}
