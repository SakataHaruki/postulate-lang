use std::collections::BTreeSet;
use std::path::PathBuf;
use std::process::Command;

use postulate_lang::backend::{
    BackendErrorKind, CheckSatOutcome, SolverConfig, SolverKind, reconcile_cross_check,
};
use postulate_lang::diff::{JointCompatibility, diff_stances};
use postulate_lang::engine::{ClaimStatus, ConsistencyStatus, check_document};
use postulate_lang::ir::{
    CURRENT_SCHEMA_VERSION, Claim, Document, Expr, Postulate, PostulateKind, Sort, Stance,
    SymbolDecl,
};
use postulate_lang::sema::validate_document;

fn prop_sym(name: &str) -> SymbolDecl {
    SymbolDecl {
        name: name.to_string(),
        params: vec![],
        return_sort: Sort::Bool,
        description: format!("Proposition {name}"),
    }
}

fn int_sym(name: &str) -> SymbolDecl {
    SymbolDecl {
        name: name.to_string(),
        params: vec![],
        return_sort: Sort::Int,
        description: format!("Integer {name}"),
    }
}

fn app(name: &str) -> Expr {
    Expr::App {
        symbol: name.to_string(),
        args: vec![],
    }
}

fn not(e: Expr) -> Expr {
    Expr::Not { arg: Box::new(e) }
}

fn implies(premise: Expr, conclusion: Expr) -> Expr {
    Expr::Implies {
        premise: Box::new(premise),
        conclusion: Box::new(conclusion),
    }
}

fn postulate(id: &str, formula: Expr) -> Postulate {
    Postulate {
        id: id.to_string(),
        kind: PostulateKind::Fundamental,
        formula,
        natural_text: format!("Postulate {id}"),
    }
}

#[test]
fn reconcile_cross_check_enforces_soundness_matrix() {
    // Agreement cases
    assert!(matches!(
        reconcile_cross_check(
            SolverKind::Z3,
            CheckSatOutcome::Sat(None),
            SolverKind::Cvc5,
            CheckSatOutcome::Sat(None),
        ),
        Ok(CheckSatOutcome::Sat(None))
    ));
    assert!(matches!(
        reconcile_cross_check(
            SolverKind::Z3,
            CheckSatOutcome::Unsat(vec!["p1".to_string()]),
            SolverKind::Cvc5,
            CheckSatOutcome::Unsat(vec!["p1".to_string()]),
        ),
        Ok(CheckSatOutcome::Unsat(_))
    ));

    // Divergence cases MUST fail with SolverDivergence
    let div_sat_unsat = reconcile_cross_check(
        SolverKind::Z3,
        CheckSatOutcome::Sat(None),
        SolverKind::Cvc5,
        CheckSatOutcome::Unsat(vec![]),
    )
    .expect_err("sat vs unsat must return SolverDivergence");
    assert_eq!(div_sat_unsat.kind, BackendErrorKind::SolverDivergence);

    let div_unsat_sat = reconcile_cross_check(
        SolverKind::Z3,
        CheckSatOutcome::Unsat(vec![]),
        SolverKind::Cvc5,
        CheckSatOutcome::Sat(None),
    )
    .expect_err("unsat vs sat must return SolverDivergence");
    assert_eq!(div_unsat_sat.kind, BackendErrorKind::SolverDivergence);

    // Definite + Unknown resolves to the definite outcome; Unknown + Unknown stays Unknown
    assert!(matches!(
        reconcile_cross_check(
            SolverKind::Z3,
            CheckSatOutcome::Unsat(vec!["p1".to_string()]),
            SolverKind::Cvc5,
            CheckSatOutcome::Unknown("timeout".to_string()),
        ),
        Ok(CheckSatOutcome::Unsat(_))
    ));
    assert!(matches!(
        reconcile_cross_check(
            SolverKind::Z3,
            CheckSatOutcome::Unknown("timeout".to_string()),
            SolverKind::Cvc5,
            CheckSatOutcome::Sat(None),
        ),
        Ok(CheckSatOutcome::Sat(None))
    ));
    assert!(matches!(
        reconcile_cross_check(
            SolverKind::Z3,
            CheckSatOutcome::Unknown("timeout".to_string()),
            SolverKind::Cvc5,
            CheckSatOutcome::Unknown("incomplete".to_string()),
        ),
        Ok(CheckSatOutcome::Unknown(_))
    ));
}

#[test]
fn cross_check_never_silently_falls_back_when_secondary_solver_missing() {
    let doc = Document {
        schema_version: CURRENT_SCHEMA_VERSION.to_string(),
        title: "Cross-check Non-Fallback Test".to_string(),
        description: None,
        sorts: vec![],
        enums: vec![],
        symbols: vec![prop_sym("a")],
        definitions: vec![],
        postulates: vec![postulate("p1", app("a"))],
        claims: vec![Claim {
            id: "c1".to_string(),
            formula: app("a"),
            natural_text: "A holds".to_string(),
        }],
        stances: vec![Stance {
            id: "s1".to_string(),
            name: "S1".to_string(),
            adopted_postulates: vec!["p1".to_string()],
            claims: vec!["c1".to_string()],
            derivation: vec![],
        }],
    };
    assert!(validate_document(&doc).valid);

    let config = SolverConfig {
        solver: SolverKind::Z3,
        cross_check: true,
        secondary_binary_path: Some("nonexistent_solver_binary_postulate_test".to_string()),
        ..SolverConfig::default()
    };

    let err = check_document(&doc, Some("s1"), &config)
        .expect_err("missing secondary solver in cross-check mode must fail");
    assert_eq!(err.kind, BackendErrorKind::SolverUnavailable);
}

#[test]
fn all_mus_enumerates_multiple_independent_contradictions_and_respects_max_cores() {
    let doc = Document {
        schema_version: CURRENT_SCHEMA_VERSION.to_string(),
        title: "Two Independent Contradictions".to_string(),
        description: None,
        sorts: vec![],
        enums: vec![],
        symbols: vec![prop_sym("a"), prop_sym("b"), prop_sym("unrelated")],
        definitions: vec![],
        postulates: vec![
            postulate("p_a", app("a")),
            postulate("p_not_a", not(app("a"))),
            postulate("p_b", app("b")),
            postulate("p_not_b", not(app("b"))),
            postulate("p_u", app("unrelated")),
        ],
        claims: vec![],
        stances: vec![Stance {
            id: "s_multi".to_string(),
            name: "Multi-contradiction".to_string(),
            adopted_postulates: vec![
                "p_a".to_string(),
                "p_not_a".to_string(),
                "p_b".to_string(),
                "p_not_b".to_string(),
                "p_u".to_string(),
            ],
            claims: vec![],
            derivation: vec![],
        }],
    };
    assert!(validate_document(&doc).valid);

    // Full enumeration: must find both {p_a, p_not_a} and {p_b, p_not_b} without truncation.
    let full_cfg = SolverConfig {
        all_cores: true,
        max_cores: 16,
        ..SolverConfig::default()
    };
    let report = check_document(&doc, Some("s_multi"), &full_cfg).expect("z3 check failed");
    match &report.stances[0].consistency {
        ConsistencyStatus::Inconsistent {
            all_minimal_unsat_cores,
            cores_truncated,
            ..
        } => {
            let cores = all_minimal_unsat_cores
                .as_ref()
                .expect("all_minimal_unsat_cores should be populated");
            let normalized: BTreeSet<BTreeSet<String>> = cores
                .iter()
                .map(|c| c.iter().cloned().collect())
                .collect();
            let expected: BTreeSet<BTreeSet<String>> = [
                ["p_a", "p_not_a"].into_iter().map(String::from).collect(),
                ["p_b", "p_not_b"].into_iter().map(String::from).collect(),
            ]
            .into_iter()
            .collect();
            assert_eq!(normalized, expected);
            assert_eq!(*cores_truncated, Some(false));
        }
        other => panic!("expected Inconsistent, got {other:?}"),
    }

    // Bounded enumeration (max_cores = 1): must report truncated = true.
    let capped_cfg = SolverConfig {
        all_cores: true,
        max_cores: 1,
        ..SolverConfig::default()
    };
    let capped = check_document(&doc, Some("s_multi"), &capped_cfg).expect("z3 check failed");
    match &capped.stances[0].consistency {
        ConsistencyStatus::Inconsistent {
            all_minimal_unsat_cores,
            cores_truncated,
            ..
        } => {
            assert_eq!(all_minimal_unsat_cores.as_ref().map(|v| v.len()), Some(1));
            assert_eq!(*cores_truncated, Some(true));
        }
        other => panic!("expected Inconsistent, got {other:?}"),
    }
}

#[test]
fn all_cores_enumerates_multiple_minimal_sufficient_proof_routes_and_diff_conflicts() {
    let doc = Document {
        schema_version: CURRENT_SCHEMA_VERSION.to_string(),
        title: "Two Proof Routes and Two Conflict Cores".to_string(),
        description: None,
        sorts: vec![],
        enums: vec![],
        symbols: vec![
            prop_sym("a"),
            prop_sym("b"),
            prop_sym("c"),
            prop_sym("d"),
            prop_sym("x"),
            prop_sym("y"),
        ],
        definitions: vec![],
        postulates: vec![
            postulate("p_a", app("a")),
            postulate("p_a_to_c", implies(app("a"), app("c"))),
            postulate("p_b", app("b")),
            postulate("p_b_to_c", implies(app("b"), app("c"))),
            postulate("p_d", app("d")),
            postulate("p_x", app("x")),
            postulate("p_not_x", not(app("x"))),
            postulate("p_y", app("y")),
            postulate("p_not_y", not(app("y"))),
        ],
        claims: vec![Claim {
            id: "c_target".to_string(),
            formula: app("c"),
            natural_text: "C holds".to_string(),
        }],
        stances: vec![
            Stance {
                id: "s_two_routes".to_string(),
                name: "Two Routes".to_string(),
                adopted_postulates: vec![
                    "p_a".to_string(),
                    "p_a_to_c".to_string(),
                    "p_b".to_string(),
                    "p_b_to_c".to_string(),
                    "p_d".to_string(),
                ],
                claims: vec!["c_target".to_string()],
                derivation: vec![],
            },
            Stance {
                id: "s_side_a".to_string(),
                name: "Side A".to_string(),
                adopted_postulates: vec!["p_x".to_string(), "p_y".to_string()],
                claims: vec![],
                derivation: vec![],
            },
            Stance {
                id: "s_side_b".to_string(),
                name: "Side B".to_string(),
                adopted_postulates: vec!["p_not_x".to_string(), "p_not_y".to_string()],
                claims: vec![],
                derivation: vec![],
            },
        ],
    };
    assert!(validate_document(&doc).valid);

    let cfg = SolverConfig {
        all_cores: true,
        max_cores: 16,
        ..SolverConfig::default()
    };

    // Check two independent minimal sufficient postulate sets for c_target
    let check = check_document(&doc, Some("s_two_routes"), &cfg).expect("z3 check failed");
    match &check.stances[0].claims[0].status {
        ClaimStatus::Valid {
            all_minimal_sufficient_postulates,
            cores_truncated,
            ..
        } => {
            let sets = all_minimal_sufficient_postulates
                .as_ref()
                .expect("all_minimal_sufficient_postulates should be populated");
            let normalized: BTreeSet<BTreeSet<String>> = sets
                .iter()
                .map(|s| s.iter().cloned().collect())
                .collect();
            let expected: BTreeSet<BTreeSet<String>> = [
                ["p_a", "p_a_to_c"].into_iter().map(String::from).collect(),
                ["p_b", "p_b_to_c"].into_iter().map(String::from).collect(),
            ]
            .into_iter()
            .collect();
            assert_eq!(normalized, expected);
            assert_eq!(*cores_truncated, Some(false));
        }
        other => panic!("expected Valid, got {other:?}"),
    }

    // Diff two stances with two independent conflict cores
    let diff = diff_stances(&doc, "s_side_a", "s_side_b", &cfg).expect("z3 diff failed");
    match &diff.joint_compatibility {
        JointCompatibility::Incompatible {
            all_minimal_conflict_cores,
            cores_truncated,
            ..
        } => {
            let cores = all_minimal_conflict_cores
                .as_ref()
                .expect("all_minimal_conflict_cores should be populated");
            let normalized: BTreeSet<BTreeSet<String>> = cores
                .iter()
                .map(|c| c.iter().cloned().collect())
                .collect();
            let expected: BTreeSet<BTreeSet<String>> = [
                ["p_x", "p_not_x"].into_iter().map(String::from).collect(),
                ["p_y", "p_not_y"].into_iter().map(String::from).collect(),
            ]
            .into_iter()
            .collect();
            assert_eq!(normalized, expected);
            assert_eq!(*cores_truncated, Some(false));
        }
        other => panic!("expected Incompatible, got {other:?}"),
    }
}

/// Deterministic Xorshift64 PRNG for zero-dependency property-based testing.
struct Rng(u64);

impl Rng {
    fn next_u64(&mut self) -> u64 {
        let mut x = self.0;
        x ^= x << 13;
        x ^= x >> 7;
        x ^= x << 17;
        self.0 = x;
        x
    }

    fn gen_range(&mut self, bound: usize) -> usize {
        (self.next_u64() as usize) % bound
    }
}

fn gen_bool_expr(rng: &mut Rng, depth: usize) -> Expr {
    if depth == 0 {
        match rng.gen_range(5) {
            0 => app("p"),
            1 => app("q"),
            2 => app("r"),
            3 => Expr::Le {
                left: Box::new(app("x")),
                right: Box::new(Expr::IntLit {
                    value: (rng.gen_range(10) as i64) - 5,
                }),
            },
            _ => Expr::Gt {
                left: Box::new(Expr::Add {
                    args: vec![app("x"), app("y")],
                }),
                right: Box::new(Expr::IntLit {
                    value: (rng.gen_range(10) as i64) - 5,
                }),
            },
        }
    } else {
        match rng.gen_range(4) {
            0 => not(gen_bool_expr(rng, depth - 1)),
            1 => Expr::And {
                args: vec![
                    gen_bool_expr(rng, depth - 1),
                    gen_bool_expr(rng, depth - 1),
                ],
            },
            2 => Expr::Or {
                args: vec![
                    gen_bool_expr(rng, depth - 1),
                    gen_bool_expr(rng, depth - 1),
                ],
            },
            _ => implies(
                gen_bool_expr(rng, depth - 1),
                gen_bool_expr(rng, depth - 1),
            ),
        }
    }
}

#[test]
fn property_tautologies_are_valid_with_empty_support_and_unrelated_postulates_are_redundant() {
    let mut rng = Rng(0x5EED_2026_1220_0005);
    let cfg = SolverConfig::default();

    for case in 0..20 {
        let phi = gen_bool_expr(&mut rng, 2);
        let tautology = Expr::Or {
            args: vec![phi.clone(), not(phi)],
        };

        let doc = Document {
            schema_version: CURRENT_SCHEMA_VERSION.to_string(),
            title: format!("Property Case {case}"),
            description: None,
            sorts: vec![],
            enums: vec![],
            symbols: vec![
                prop_sym("p"),
                prop_sym("q"),
                prop_sym("r"),
                prop_sym("unrelated"),
                int_sym("x"),
                int_sym("y"),
            ],
            definitions: vec![],
            postulates: vec![postulate("p_unrelated", app("unrelated"))],
            claims: vec![Claim {
                id: "c_taut".to_string(),
                formula: tautology,
                natural_text: "Law of excluded middle instance".to_string(),
            }],
            stances: vec![Stance {
                id: "s".to_string(),
                name: "S".to_string(),
                adopted_postulates: vec!["p_unrelated".to_string()],
                claims: vec!["c_taut".to_string()],
                derivation: vec![],
            }],
        };

        assert!(validate_document(&doc).valid, "generated doc {case} must be valid IR");
        let report = check_document(&doc, Some("s"), &cfg).expect("z3 check failed");
        match &report.stances[0].claims[0].status {
            ClaimStatus::Valid {
                minimal_sufficient_postulates,
                redundant_postulates,
                ..
            } => {
                assert!(
                    minimal_sufficient_postulates.is_empty(),
                    "tautology case {case} should need 0 postulates, got {minimal_sufficient_postulates:?}"
                );
                assert_eq!(redundant_postulates, &vec!["p_unrelated".to_string()]);
            }
            other => panic!("tautology case {case} must be Valid, got {other:?}"),
        }
    }
}

#[test]
fn cli_exit_code_and_error_code_contract() {
    let bin = env!("CARGO_BIN_EXE_postulate");
    let invalid_fixture = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("tests/fixtures/invalid_conservative_def.json");
    let valid_example = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("examples/implicit_assumption_leap.json");

    // 1. Static semantic validation failure -> exit code 2 + E_SEMA_VALIDATION
    let out_sema = Command::new(bin)
        .args(["check", invalid_fixture.to_str().unwrap(), "--format", "json"])
        .output()
        .expect("failed to run postulate check");
    assert_eq!(out_sema.status.code(), Some(2));
    let sema_json: serde_json::Value =
        serde_json::from_slice(&out_sema.stdout).expect("error output must be valid JSON");
    assert_eq!(sema_json["error_code"], "E_SEMA_VALIDATION");

    // 2. Unknown stance reference -> exit code 2 + E_INVALID_REFERENCE
    let out_ref = Command::new(bin)
        .args([
            "check",
            valid_example.to_str().unwrap(),
            "--stance",
            "does_not_exist",
            "--format",
            "json",
        ])
        .output()
        .expect("failed to run postulate check");
    assert_eq!(out_ref.status.code(), Some(2));
    let ref_json: serde_json::Value =
        serde_json::from_slice(&out_ref.stdout).expect("error output must be valid JSON");
    assert_eq!(ref_json["error_code"], "E_INVALID_REFERENCE");

    // 3. Valid --all-cores run -> exit code 0
    let out_ok = Command::new(bin)
        .args([
            "check",
            valid_example.to_str().unwrap(),
            "--stance",
            "stance_completed",
            "--all-cores",
            "--format",
            "json",
        ])
        .output()
        .expect("failed to run postulate check --all-cores");
    assert_eq!(out_ok.status.code(), Some(0));
    let ok_json: serde_json::Value =
        serde_json::from_slice(&out_ok.stdout).expect("check output must be valid JSON");
    assert!(
        ok_json["stances"][0]["claims"][0]["status"]["all_minimal_sufficient_postulates"]
            .is_array()
    );
}
