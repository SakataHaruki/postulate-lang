use std::fs;
use std::path::PathBuf;

use postulate_lang::backend::BackendErrorKind;
use postulate_lang::backend::lean4::{
    KernelProofStatus, LeanConfig, dump_stance_lean4, prove_document_lean4,
};
use postulate_lang::ir::{
    CURRENT_SCHEMA_VERSION, Claim, Document, EnumDecl, Expr, Postulate, PostulateKind, Sort,
    Stance, SymbolDecl,
};
use postulate_lang::sema::validate_document;

fn load_example(rel_path: &str) -> Document {
    let path = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join(rel_path);
    let raw = fs::read_to_string(&path).expect("failed to read example");
    serde_json::from_str(&raw).expect("failed to parse example JSON")
}

#[test]
fn dump_lean4_emits_sound_standalone_code_without_sorry() {
    let doc = load_example("examples/implicit_assumption_leap.json");
    let lean = dump_stance_lean4(&doc, "stance_completed", None).expect("dump_lean should succeed");

    assert!(lean.contains("open Classical"));
    assert!(lean.contains("axiom «Team» : Type"));
    assert!(lean.contains("axiom «__pl_nonempty_Team» : Nonempty «Team»"));
    assert!(lean.contains("noncomputable def «balanced_remote»"));
    assert!(lean.contains("theorem «claim_c_alpha_productive»"));
    assert!(!lean.contains("sorry"));
}

#[test]
fn dump_lean4_handles_enum_ite_mul_and_int_div() {
    let doc = Document {
        schema_version: CURRENT_SCHEMA_VERSION.to_string(),
        title: "Lean4 v0.2 Codegen".to_string(),
        description: None,
        sorts: vec![],
        enums: vec![EnumDecl {
            name: "Mode".to_string(),
            variants: vec!["Fast".to_string(), "Safe".to_string()],
            description: "Execution mode".to_string(),
        }],
        symbols: vec![
            SymbolDecl {
                name: "m".to_string(),
                params: vec![],
                return_sort: Sort::Enum {
                    name: "Mode".to_string(),
                },
                description: "Current mode".to_string(),
            },
            SymbolDecl {
                name: "k".to_string(),
                params: vec![],
                return_sort: Sort::Int,
                description: "Scale factor".to_string(),
            },
        ],
        definitions: vec![],
        postulates: vec![Postulate {
            id: "p1".to_string(),
            kind: PostulateKind::Fundamental,
            formula: Expr::Eq {
                left: Box::new(Expr::App {
                    symbol: "m".to_string(),
                    args: vec![],
                }),
                right: Box::new(Expr::EnumLit {
                    sort: "Mode".to_string(),
                    variant: "Fast".to_string(),
                }),
            },
            natural_text: "Mode is Fast.".to_string(),
        }],
        claims: vec![Claim {
            id: "c1".to_string(),
            formula: Expr::Eq {
                left: Box::new(Expr::Ite {
                    cond: Box::new(Expr::Eq {
                        left: Box::new(Expr::App {
                            symbol: "m".to_string(),
                            args: vec![],
                        }),
                        right: Box::new(Expr::EnumLit {
                            sort: "Mode".to_string(),
                            variant: "Fast".to_string(),
                        }),
                    }),
                    then_branch: Box::new(Expr::Mul {
                        args: vec![
                            Expr::App {
                                symbol: "k".to_string(),
                                args: vec![],
                            },
                            Expr::IntLit { value: 2 },
                        ],
                    }),
                    else_branch: Box::new(Expr::Div {
                        left: Box::new(Expr::App {
                            symbol: "k".to_string(),
                            args: vec![],
                        }),
                        right: Box::new(Expr::IntLit { value: 2 }),
                    }),
                }),
                right: Box::new(Expr::Mul {
                    args: vec![
                        Expr::App {
                            symbol: "k".to_string(),
                            args: vec![],
                        },
                        Expr::IntLit { value: 2 },
                    ],
                }),
            },
            natural_text: "Ite selects 2*k.".to_string(),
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

    let lean = dump_stance_lean4(&doc, "s1", None).expect("dump_lean should succeed");
    assert!(lean.contains("inductive «Mode» where"));
    assert!(lean.contains("«Mode».«Fast»"));
    assert!(lean.contains("(if "));
    assert!(lean.contains("(Int.ediv "));
}

#[test]
fn prove_lean4_reports_unsupported_fragment_for_real_without_unsound_approximation() {
    let doc = Document {
        schema_version: CURRENT_SCHEMA_VERSION.to_string(),
        title: "Real Arithmetic Guard".to_string(),
        description: None,
        sorts: vec![],
        enums: vec![],
        symbols: vec![SymbolDecl {
            name: "r".to_string(),
            params: vec![],
            return_sort: Sort::Real,
            description: "Real variable".to_string(),
        }],
        definitions: vec![],
        postulates: vec![Postulate {
            id: "p1".to_string(),
            kind: PostulateKind::Fundamental,
            formula: Expr::Eq {
                left: Box::new(Expr::App {
                    symbol: "r".to_string(),
                    args: vec![],
                }),
                right: Box::new(Expr::RealLit { value: 1.5 }),
            },
            natural_text: "r = 1.5".to_string(),
        }],
        claims: vec![Claim {
            id: "c1".to_string(),
            formula: Expr::Gt {
                left: Box::new(Expr::App {
                    symbol: "r".to_string(),
                    args: vec![],
                }),
                right: Box::new(Expr::RealLit { value: 1.0 }),
            },
            natural_text: "r > 1.0".to_string(),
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

    let report = prove_document_lean4(&doc, Some("s1"), &LeanConfig::default())
        .expect("unsupported fragment should be reported in ProofReport");
    assert!(matches!(
        report.stances[0].claims[0].status,
        KernelProofStatus::UnsupportedFragment { .. }
    ));
}

#[test]
fn prove_lean4_returns_solver_unavailable_for_missing_binary() {
    let doc = load_example("examples/implicit_assumption_leap.json");
    let cfg = LeanConfig {
        binary_path: Some("nonexistent_lean_binary_postulate_test".to_string()),
    };
    let err = prove_document_lean4(&doc, Some("stance_completed"), &cfg)
        .expect_err("missing lean binary must return SolverUnavailable");
    assert_eq!(err.kind, BackendErrorKind::SolverUnavailable);
}
