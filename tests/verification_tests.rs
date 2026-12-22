use std::fs;
use std::path::PathBuf;
use std::process::Command;

use postulate_lang::backend::SolverConfig;
use postulate_lang::diff::{ClaimVerdict, JointCompatibility, diff_stances};
use postulate_lang::engine::{
    ClaimStatus, ConsistencyStatus, StepStatus, check_document, dump_stance_smt2,
};
use postulate_lang::ir::{
    CURRENT_SCHEMA_VERSION, Claim, Document, Expr, Postulate, PostulateKind, Sort, Stance,
    SymbolDecl,
};
use postulate_lang::sema::validate_document;

fn load_example(rel_path: &str) -> Document {
    let path = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join(rel_path);
    let raw = fs::read_to_string(&path)
        .unwrap_or_else(|e| panic!("failed to read {}: {e}", path.display()));
    let doc: Document = serde_json::from_str(&raw)
        .unwrap_or_else(|e| panic!("failed to parse {}: {e}", path.display()));
    let sema = validate_document(&doc);
    assert!(
        sema.valid,
        "example {} must pass static validation, got {:?}",
        rel_path, sema.diagnostics
    );
    doc
}

#[test]
fn vacuous_truth_guard_flags_inconsistent_postulates_and_minimizes_mus() {
    let doc = Document {
        schema_version: CURRENT_SCHEMA_VERSION.to_string(),
        title: "Contradictory Postulates Test".to_string(),
        description: None,
        sorts: vec![],
        enums: vec![],
        symbols: vec![
            SymbolDecl {
                name: "a".to_string(),
                params: vec![],
                return_sort: Sort::Bool,
                description: "Prop A".to_string(),
            },
            SymbolDecl {
                name: "b".to_string(),
                params: vec![],
                return_sort: Sort::Bool,
                description: "Prop B".to_string(),
            },
            SymbolDecl {
                name: "c".to_string(),
                params: vec![],
                return_sort: Sort::Bool,
                description: "Unrelated claim C".to_string(),
            },
        ],
        definitions: vec![],
        postulates: vec![
            Postulate {
                id: "p_a".to_string(),
                kind: PostulateKind::Fundamental,
                formula: Expr::App {
                    symbol: "a".to_string(),
                    args: vec![],
                },
                natural_text: "A holds.".to_string(),
            },
            Postulate {
                id: "p_b_unrelated".to_string(),
                kind: PostulateKind::Fundamental,
                formula: Expr::App {
                    symbol: "b".to_string(),
                    args: vec![],
                },
                natural_text: "B holds (unrelated to contradiction).".to_string(),
            },
            Postulate {
                id: "p_not_a".to_string(),
                kind: PostulateKind::Fundamental,
                formula: Expr::Not {
                    arg: Box::new(Expr::App {
                        symbol: "a".to_string(),
                        args: vec![],
                    }),
                },
                natural_text: "Not A holds.".to_string(),
            },
        ],
        claims: vec![Claim {
            id: "c_anything".to_string(),
            formula: Expr::App {
                symbol: "c".to_string(),
                args: vec![],
            },
            natural_text: "Arbitrary claim C.".to_string(),
        }],
        stances: vec![Stance {
            id: "contradictory".to_string(),
            name: "Contradictory Stance".to_string(),
            adopted_postulates: vec![
                "p_a".to_string(),
                "p_b_unrelated".to_string(),
                "p_not_a".to_string(),
            ],
            claims: vec!["c_anything".to_string()],
            derivation: vec![],
        }],
    };

    assert!(validate_document(&doc).valid);
    let report = check_document(&doc, Some("contradictory"), &SolverConfig::default())
        .expect("solver check should succeed");
    let st = &report.stances[0];

    match &st.consistency {
        ConsistencyStatus::Inconsistent {
            minimal_unsat_core, ..
        } => {
            assert_eq!(minimal_unsat_core, &vec!["p_a".to_string(), "p_not_a".to_string()]);
        }
        other => panic!("expected Inconsistent, got {other:?}"),
    }

    match &st.claims[0].status {
        ClaimStatus::VacuouslyValidDueToInconsistentPostulates { inconsistent_core } => {
            assert_eq!(inconsistent_core, &vec!["p_a".to_string(), "p_not_a".to_string()]);
        }
        other => panic!("expected VacuouslyValidDueToInconsistentPostulates, got {other:?}"),
    }
}

#[test]
fn implicit_assumption_leap_detects_counterexample_and_localizes_step() {
    let doc = load_example("examples/implicit_assumption_leap.json");
    let report = check_document(&doc, Some("stance_incomplete"), &SolverConfig::default())
        .expect("check should succeed");
    let st = &report.stances[0];

    assert_eq!(st.consistency, ConsistencyStatus::Consistent);
    assert_eq!(st.first_invalid_step.as_deref(), Some("step_1"));

    match &st.claims[0].status {
        ClaimStatus::Invalid { counterexample } => {
            let model = counterexample
                .as_ref()
                .expect("counterexample model must be extracted");
            assert!(
                !model.assignments.is_empty(),
                "model should have parsed assignments"
            );
            assert!(
                model
                    .assignments
                    .iter()
                    .all(|a| !a.symbol.starts_with("__pl_assert_")),
                "internal assertion labels must not leak into counterexample assignments"
            );
        }
        other => panic!("expected Invalid claim, got {other:?}"),
    }

    assert!(matches!(st.derivation_steps[0].status, StepStatus::Invalid { .. }));
    assert!(matches!(st.derivation_steps[1].status, StepStatus::Valid { .. }));
}

#[test]
fn completed_argument_validates_and_separates_redundant_postulates() {
    let doc = load_example("examples/implicit_assumption_leap.json");
    let report = check_document(&doc, Some("stance_completed"), &SolverConfig::default())
        .expect("check should succeed");
    let st = &report.stances[0];

    assert_eq!(st.consistency, ConsistencyStatus::Consistent);
    assert_eq!(st.first_invalid_step, None);

    match &st.claims[0].status {
        ClaimStatus::Valid {
            minimal_sufficient_postulates,
            redundant_postulates,
            ..
        } => {
            assert_eq!(
                minimal_sufficient_postulates,
                &vec![
                    "p_alpha_remote".to_string(),
                    "p_alpha_low_coord".to_string(),
                    "p_balanced_implies_focus".to_string(),
                    "p_focus_implies_productive".to_string(),
                ]
            );
            assert_eq!(redundant_postulates, &vec!["p_alpha_laptops".to_string()]);
        }
        other => panic!("expected Valid claim, got {other:?}"),
    }

    assert!(matches!(st.derivation_steps[0].status, StepStatus::Valid { .. }));
    assert!(matches!(st.derivation_steps[1].status, StepStatus::Valid { .. }));
}

#[test]
fn stance_diff_extracts_conflict_core_and_claim_pivots() {
    let doc = load_example("examples/stance_conflict_carbon_policy.json");
    let report = diff_stances(
        &doc,
        "pro_carbon_tax",
        "subsidy_first",
        &SolverConfig::default(),
    )
    .expect("diff should succeed");

    assert_eq!(
        report.postulate_set_diff.shared,
        vec![
            "p_shared_cut_target".to_string(),
            "p_shared_cost_cap".to_string(),
            "p_shared_tax_cut".to_string(),
        ]
    );
    assert_eq!(
        report.postulate_set_diff.only_in_a,
        vec!["p_tax_low_cost".to_string()]
    );
    assert_eq!(
        report.postulate_set_diff.only_in_b,
        vec![
            "p_tax_high_cost".to_string(),
            "p_subsidy_effective".to_string(),
        ]
    );

    match &report.joint_compatibility {
        JointCompatibility::Incompatible {
            minimal_conflict_core,
            from_shared,
            from_a_only,
            from_b_only,
            ..
        } => {
            assert_eq!(
                minimal_conflict_core,
                &vec!["p_tax_low_cost".to_string(), "p_tax_high_cost".to_string()]
            );
            assert!(from_shared.is_empty());
            assert_eq!(from_a_only, &vec!["p_tax_low_cost".to_string()]);
            assert_eq!(from_b_only, &vec!["p_tax_high_cost".to_string()]);
        }
        other => panic!("expected Incompatible, got {other:?}"),
    }

    // Claim 1: c_carbon_tax_beneficial -> Valid in A, Refuted in B
    let tax_cmp = report
        .claim_comparisons
        .iter()
        .find(|c| c.claim_id == "c_carbon_tax_beneficial")
        .expect("c_carbon_tax_beneficial must be present");
    assert!(tax_cmp.diverges);
    assert!(matches!(tax_cmp.stance_a_verdict, ClaimVerdict::Valid { .. }));
    assert!(matches!(tax_cmp.stance_b_verdict, ClaimVerdict::Refuted { .. }));
    assert_eq!(tax_cmp.pivot_postulates_a, vec!["p_tax_low_cost".to_string()]);
    assert_eq!(tax_cmp.pivot_postulates_b, vec!["p_tax_high_cost".to_string()]);

    // Claim 2: c_green_subsidy_beneficial -> Independent in A, Valid in B
    let sub_cmp = report
        .claim_comparisons
        .iter()
        .find(|c| c.claim_id == "c_green_subsidy_beneficial")
        .expect("c_green_subsidy_beneficial must be present");
    assert!(sub_cmp.diverges);
    assert_eq!(sub_cmp.stance_a_verdict, ClaimVerdict::Independent);
    assert!(matches!(sub_cmp.stance_b_verdict, ClaimVerdict::Valid { .. }));
    assert!(sub_cmp.pivot_postulates_a.is_empty());
    assert_eq!(
        sub_cmp.pivot_postulates_b,
        vec!["p_subsidy_effective".to_string()]
    );
}

#[test]
fn compatible_stances_diff_reports_compatible_and_pivot() {
    let doc = load_example("examples/implicit_assumption_leap.json");
    let report = diff_stances(
        &doc,
        "stance_incomplete",
        "stance_completed",
        &SolverConfig::default(),
    )
    .expect("diff should succeed");

    assert_eq!(report.joint_compatibility, JointCompatibility::Compatible);
    let cmp = &report.claim_comparisons[0];
    assert_eq!(cmp.claim_id, "c_alpha_productive");
    assert_eq!(cmp.stance_a_verdict, ClaimVerdict::Independent);
    assert!(matches!(cmp.stance_b_verdict, ClaimVerdict::Valid { .. }));
    assert_eq!(
        cmp.pivot_postulates_b,
        vec!["p_alpha_low_coord".to_string()]
    );
}

#[test]
fn dump_smt2_emits_topologically_ordered_definitions_and_negated_claim() {
    let doc = load_example("examples/stance_conflict_carbon_policy.json");
    let smt = dump_stance_smt2(&doc, "pro_carbon_tax", Some("c_carbon_tax_beneficial"))
        .expect("dump_smt2 should succeed");

    let pos_meets = smt.find("(define-fun meets_climate_target").unwrap();
    let pos_tolerable = smt.find("(define-fun economically_tolerable").unwrap();
    let pos_net = smt.find("(define-fun net_beneficial").unwrap();
    assert!(pos_meets < pos_net);
    assert!(pos_tolerable < pos_net);
    assert!(smt.contains("negated_claim:c_carbon_tax_beneficial"));
    assert!(smt.contains("(check-sat)"));
}

#[test]
fn cli_e2e_check_diff_and_dump_smt2() {
    let bin = env!("CARGO_BIN_EXE_postulate");
    let root = PathBuf::from(env!("CARGO_MANIFEST_DIR"));
    let leap_path = root.join("examples/implicit_assumption_leap.json");
    let carbon_path = root.join("examples/stance_conflict_carbon_policy.json");

    // 1. postulate check --format json
    let check_out = Command::new(bin)
        .args(["check", leap_path.to_str().unwrap(), "--format", "json"])
        .output()
        .expect("failed to run postulate check");
    assert!(
        check_out.status.success(),
        "check failed: stderr={}",
        String::from_utf8_lossy(&check_out.stderr)
    );
    let check_json: serde_json::Value =
        serde_json::from_slice(&check_out.stdout).expect("valid check JSON");
    assert_eq!(check_json["stances"].as_array().unwrap().len(), 2);

    // 2. postulate diff --format json
    let diff_out = Command::new(bin)
        .args([
            "diff",
            carbon_path.to_str().unwrap(),
            "--stance-a",
            "pro_carbon_tax",
            "--stance-b",
            "subsidy_first",
            "--format",
            "json",
        ])
        .output()
        .expect("failed to run postulate diff");
    assert!(
        diff_out.status.success(),
        "diff failed: stderr={}",
        String::from_utf8_lossy(&diff_out.stderr)
    );
    let diff_json: serde_json::Value =
        serde_json::from_slice(&diff_out.stdout).expect("valid diff JSON");
    assert_eq!(diff_json["joint_compatibility"]["status"], "incompatible");

    // 3. postulate dump-smt2
    let dump_out = Command::new(bin)
        .args([
            "dump-smt2",
            carbon_path.to_str().unwrap(),
            "--stance",
            "pro_carbon_tax",
            "--claim",
            "c_carbon_tax_beneficial",
        ])
        .output()
        .expect("failed to run postulate dump-smt2");
    assert!(dump_out.status.success());
    let smt = String::from_utf8_lossy(&dump_out.stdout);
    assert!(smt.contains("(set-logic ALL)"));
    assert!(smt.contains("(check-sat)"));
}
