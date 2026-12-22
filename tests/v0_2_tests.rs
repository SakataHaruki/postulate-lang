use postulate_lang::backend::SolverConfig;
use postulate_lang::engine::{ClaimStatus, ConsistencyStatus, check_document};
use postulate_lang::ir::{
    CURRENT_SCHEMA_VERSION, Claim, Definition, Document, EnumDecl, Expr, Postulate, PostulateKind,
    Sort, Stance, SymbolDecl,
};
use postulate_lang::sema::{DiagnosticCode, validate_document};

fn app(symbol: &str) -> Expr {
    Expr::App {
        symbol: symbol.to_string(),
        args: vec![],
    }
}

#[test]
fn enum_exhaustiveness_and_mutual_exclusivity_verified_by_z3() {
    // Policy enum with 3 variants: CarbonTax, Subsidy, StatusQuo.
    // Postulates: chosen != CarbonTax, chosen != Subsidy.
    // Claim: chosen == StatusQuo (follows strictly from closed finite enum exhaustiveness).
    let doc = Document {
        schema_version: CURRENT_SCHEMA_VERSION.to_string(),
        title: "Enum Exhaustiveness & Exclusivity".to_string(),
        description: None,
        sorts: vec![],
        enums: vec![EnumDecl {
            name: "Policy".to_string(),
            variants: vec![
                "CarbonTax".to_string(),
                "Subsidy".to_string(),
                "StatusQuo".to_string(),
            ],
            description: "Mutually exclusive policy choices".to_string(),
        }],
        symbols: vec![SymbolDecl {
            name: "chosen".to_string(),
            params: vec![],
            return_sort: Sort::Enum {
                name: "Policy".to_string(),
            },
            description: "Selected policy".to_string(),
        }],
        definitions: vec![],
        postulates: vec![
            Postulate {
                id: "p_not_tax".to_string(),
                kind: PostulateKind::Fundamental,
                formula: Expr::Not {
                    arg: Box::new(Expr::Eq {
                        left: Box::new(app("chosen")),
                        right: Box::new(Expr::EnumLit {
                            sort: "Policy".to_string(),
                            variant: "CarbonTax".to_string(),
                        }),
                    }),
                },
                natural_text: "Carbon tax is not chosen.".to_string(),
            },
            Postulate {
                id: "p_not_subsidy".to_string(),
                kind: PostulateKind::Fundamental,
                formula: Expr::Not {
                    arg: Box::new(Expr::Eq {
                        left: Box::new(app("chosen")),
                        right: Box::new(Expr::EnumLit {
                            sort: "Policy".to_string(),
                            variant: "Subsidy".to_string(),
                        }),
                    }),
                },
                natural_text: "Subsidy is not chosen.".to_string(),
            },
            Postulate {
                id: "p_is_tax".to_string(),
                kind: PostulateKind::Fundamental,
                formula: Expr::Eq {
                    left: Box::new(app("chosen")),
                    right: Box::new(Expr::EnumLit {
                        sort: "Policy".to_string(),
                        variant: "CarbonTax".to_string(),
                    }),
                },
                natural_text: "Carbon tax is chosen.".to_string(),
            },
            Postulate {
                id: "p_is_subsidy".to_string(),
                kind: PostulateKind::Fundamental,
                formula: Expr::Eq {
                    left: Box::new(app("chosen")),
                    right: Box::new(Expr::EnumLit {
                        sort: "Policy".to_string(),
                        variant: "Subsidy".to_string(),
                    }),
                },
                natural_text: "Subsidy is chosen.".to_string(),
            },
        ],
        claims: vec![Claim {
            id: "c_status_quo".to_string(),
            formula: Expr::Eq {
                left: Box::new(app("chosen")),
                right: Box::new(Expr::EnumLit {
                    sort: "Policy".to_string(),
                    variant: "StatusQuo".to_string(),
                }),
            },
            natural_text: "Therefore StatusQuo must be chosen.".to_string(),
        }],
        stances: vec![
            Stance {
                id: "s_exhaustive".to_string(),
                name: "Exhaustive Elimination".to_string(),
                adopted_postulates: vec!["p_not_tax".to_string(), "p_not_subsidy".to_string()],
                claims: vec!["c_status_quo".to_string()],
                derivation: vec![],
            },
            Stance {
                id: "s_exclusive_conflict".to_string(),
                name: "Conflicting Enum Choice".to_string(),
                adopted_postulates: vec!["p_is_tax".to_string(), "p_is_subsidy".to_string()],
                claims: vec![],
                derivation: vec![],
            },
        ],
    };

    let sema = validate_document(&doc);
    assert!(sema.valid, "diagnostics: {:?}", sema.diagnostics);
    assert_eq!(sema.summary.enums, 1);

    let report = check_document(&doc, None, &SolverConfig::default()).expect("z3 check failed");

    // Exhaustiveness: StatusQuo is Valid
    assert_eq!(report.stances[0].consistency, ConsistencyStatus::Consistent);
    assert!(matches!(
        report.stances[0].claims[0].status,
        ClaimStatus::Valid { .. }
    ));

    // Mutual exclusivity: choosing both CarbonTax and Subsidy is Inconsistent
    assert!(matches!(
        report.stances[1].consistency,
        ConsistencyStatus::Inconsistent { .. }
    ));
}

#[test]
fn ite_mul_and_typed_int_real_div_verified_by_z3() {
    let doc = Document {
        schema_version: CURRENT_SCHEMA_VERSION.to_string(),
        title: "Ite, Mul, and Int/Real Div".to_string(),
        description: None,
        sorts: vec![],
        enums: vec![],
        symbols: vec![
            SymbolDecl {
                name: "flag".to_string(),
                params: vec![],
                return_sort: Sort::Bool,
                description: "Condition flag".to_string(),
            },
            SymbolDecl {
                name: "n".to_string(),
                params: vec![],
                return_sort: Sort::Int,
                description: "Integer value".to_string(),
            },
            SymbolDecl {
                name: "r".to_string(),
                params: vec![],
                return_sort: Sort::Real,
                description: "Real value".to_string(),
            },
        ],
        definitions: vec![Definition {
            name: "scaled".to_string(),
            params: vec![],
            return_sort: Sort::Int,
            body: Expr::Ite {
                cond: Box::new(app("flag")),
                then_branch: Box::new(Expr::Mul {
                    args: vec![app("n"), Expr::IntLit { value: 3 }],
                }),
                else_branch: Box::new(Expr::Div {
                    left: Box::new(app("n")),
                    right: Box::new(Expr::IntLit { value: 2 }),
                }),
            },
            natural_text: "If flag then 3*n else n div 2.".to_string(),
        }],
        postulates: vec![
            Postulate {
                id: "p_flag".to_string(),
                kind: PostulateKind::Fundamental,
                formula: app("flag"),
                natural_text: "flag is true.".to_string(),
            },
            Postulate {
                id: "p_n".to_string(),
                kind: PostulateKind::Fundamental,
                formula: Expr::Eq {
                    left: Box::new(app("n")),
                    right: Box::new(Expr::IntLit { value: 4 }),
                },
                natural_text: "n = 4.".to_string(),
            },
            Postulate {
                id: "p_r".to_string(),
                kind: PostulateKind::Fundamental,
                formula: Expr::Eq {
                    left: Box::new(app("r")),
                    right: Box::new(Expr::RealLit { value: 5.0 }),
                },
                natural_text: "r = 5.0.".to_string(),
            },
        ],
        claims: vec![
            Claim {
                id: "c_int_scaled".to_string(),
                formula: Expr::Eq {
                    left: Box::new(app("scaled")),
                    right: Box::new(Expr::IntLit { value: 12 }),
                },
                natural_text: "scaled = 12.".to_string(),
            },
            Claim {
                id: "c_real_div".to_string(),
                formula: Expr::Eq {
                    left: Box::new(Expr::Div {
                        left: Box::new(app("r")),
                        right: Box::new(Expr::RealLit { value: 2.0 }),
                    }),
                    right: Box::new(Expr::RealLit { value: 2.5 }),
                },
                natural_text: "r / 2.0 = 2.5.".to_string(),
            },
        ],
        stances: vec![Stance {
            id: "s1".to_string(),
            name: "Arithmetic Stance".to_string(),
            adopted_postulates: vec!["p_flag".to_string(), "p_n".to_string(), "p_r".to_string()],
            claims: vec!["c_int_scaled".to_string(), "c_real_div".to_string()],
            derivation: vec![],
        }],
    };

    let sema = validate_document(&doc);
    assert!(sema.valid, "diagnostics: {:?}", sema.diagnostics);

    let report = check_document(&doc, Some("s1"), &SolverConfig::default()).expect("z3 check failed");
    assert!(matches!(
        report.stances[0].claims[0].status,
        ClaimStatus::Valid { .. }
    ));
    assert!(matches!(
        report.stances[0].claims[1].status,
        ClaimStatus::Valid { .. }
    ));
}

#[test]
fn sema_rejects_invalid_v0_2_constructs() {
    let doc = Document {
        schema_version: CURRENT_SCHEMA_VERSION.to_string(),
        title: "Invalid v0.2 Constructs".to_string(),
        description: None,
        sorts: vec![],
        enums: vec![
            EnumDecl {
                name: "EmptyEnum".to_string(),
                variants: vec![],
                description: "Illegal empty enum".to_string(),
            },
            EnumDecl {
                name: "Color".to_string(),
                variants: vec!["Red".to_string(), "Blue".to_string()],
                description: "Valid enum".to_string(),
            },
        ],
        symbols: vec![
            SymbolDecl {
                name: "b".to_string(),
                params: vec![],
                return_sort: Sort::Bool,
                description: "Flag".to_string(),
            },
            SymbolDecl {
                name: "x".to_string(),
                params: vec![],
                return_sort: Sort::Int,
                description: "Int x".to_string(),
            },
        ],
        definitions: vec![],
        postulates: vec![
            // Unknown enum variant
            Postulate {
                id: "p_bad_variant".to_string(),
                kind: PostulateKind::Fundamental,
                formula: Expr::Eq {
                    left: Box::new(Expr::EnumLit {
                        sort: "Color".to_string(),
                        variant: "Green".to_string(),
                    }),
                    right: Box::new(Expr::EnumLit {
                        sort: "Color".to_string(),
                        variant: "Red".to_string(),
                    }),
                },
                natural_text: "Uses undeclared Green variant".to_string(),
            },
            // Division by literal zero
            Postulate {
                id: "p_div_zero".to_string(),
                kind: PostulateKind::Fundamental,
                formula: Expr::Eq {
                    left: Box::new(Expr::Div {
                        left: Box::new(app("x")),
                        right: Box::new(Expr::IntLit { value: 0 }),
                    }),
                    right: Box::new(Expr::IntLit { value: 1 }),
                },
                natural_text: "Divides by 0".to_string(),
            },
            // Ite branch sort mismatch (Int vs Real)
            Postulate {
                id: "p_bad_ite".to_string(),
                kind: PostulateKind::Fundamental,
                formula: Expr::Eq {
                    left: Box::new(Expr::Ite {
                        cond: Box::new(app("b")),
                        then_branch: Box::new(Expr::IntLit { value: 1 }),
                        else_branch: Box::new(Expr::RealLit { value: 1.0 }),
                    }),
                    right: Box::new(Expr::IntLit { value: 1 }),
                },
                natural_text: "Mismatched ite branches".to_string(),
            },
        ],
        claims: vec![],
        stances: vec![],
    };

    let report = validate_document(&doc);
    assert!(!report.valid);
    let codes: Vec<DiagnosticCode> = report.diagnostics.iter().map(|d| d.code).collect();
    assert!(codes.contains(&DiagnosticCode::E017InvalidEnumDecl));
    assert!(codes.contains(&DiagnosticCode::E018UnknownEnumVariant));
    assert!(codes.contains(&DiagnosticCode::E019DivisionByZero));
    assert!(codes.contains(&DiagnosticCode::E009SortMismatch));
}
