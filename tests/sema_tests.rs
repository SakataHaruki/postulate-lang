use postulate_lang::ir::*;
use postulate_lang::sema::{DiagnosticCode, validate_document};

fn base_doc() -> Document {
    Document {
        schema_version: CURRENT_SCHEMA_VERSION.to_string(),
        title: "Base".to_string(),
        description: None,
        sorts: vec![SortDecl {
            name: "Agent".to_string(),
            description: "An agent".to_string(),
        }],
        enums: vec![],
        symbols: vec![
            SymbolDecl {
                name: "P".to_string(),
                params: vec![],
                return_sort: Sort::Bool,
                description: "Proposition P".to_string(),
            },
            SymbolDecl {
                name: "Q".to_string(),
                params: vec![Sort::Domain {
                    name: "Agent".to_string(),
                }],
                return_sort: Sort::Bool,
                description: "Predicate Q(a)".to_string(),
            },
            SymbolDecl {
                name: "score".to_string(),
                params: vec![Sort::Domain {
                    name: "Agent".to_string(),
                }],
                return_sort: Sort::Int,
                description: "Integer score".to_string(),
            },
        ],
        definitions: vec![],
        postulates: vec![],
        claims: vec![],
        stances: vec![],
    }
}

#[test]
fn valid_fixture_passes_validation() {
    let raw = include_str!("fixtures/valid_argument.json");
    let doc: Document = serde_json::from_str(raw).expect("fixture JSON should parse");
    let report = validate_document(&doc);
    assert!(
        report.valid,
        "expected valid fixture, got diagnostics: {:?}",
        report.diagnostics
    );
    assert_eq!(report.summary.sorts, 1);
    assert_eq!(report.summary.symbols, 5);
    assert_eq!(report.summary.definitions, 1);
    assert_eq!(report.summary.postulates, 3);
    assert_eq!(report.summary.claims, 1);
    assert_eq!(report.summary.stances, 1);
}

#[test]
fn rejects_definition_shadowing_primitive_symbol() {
    let mut doc = base_doc();
    doc.definitions.push(Definition {
        name: "P".to_string(),
        params: vec![],
        return_sort: Sort::Bool,
        body: Expr::BoolLit { value: true },
        natural_text: "Attempts to smuggle a postulate by redefining primitive P".to_string(),
    });
    let report = validate_document(&doc);
    assert!(!report.valid);
    assert!(
        report
            .diagnostics
            .iter()
            .any(|d| d.code == DiagnosticCode::E005DefinitionShadowsSymbol)
    );
}

#[test]
fn rejects_cyclic_definitions_direct_and_mutual() {
    let mut doc = base_doc();
    doc.definitions.push(Definition {
        name: "A".to_string(),
        params: vec![],
        return_sort: Sort::Bool,
        body: Expr::App {
            symbol: "B".to_string(),
            args: vec![],
        },
        natural_text: "A := B".to_string(),
    });
    doc.definitions.push(Definition {
        name: "B".to_string(),
        params: vec![],
        return_sort: Sort::Bool,
        body: Expr::Not {
            arg: Box::new(Expr::App {
                symbol: "A".to_string(),
                args: vec![],
            }),
        },
        natural_text: "B := not A (paradoxical cycle)".to_string(),
    });

    let report = validate_document(&doc);
    assert!(!report.valid);
    assert!(
        report
            .diagnostics
            .iter()
            .any(|d| d.code == DiagnosticCode::E006CyclicDefinition)
    );
}

#[test]
fn rejects_unbound_variable_in_definition_and_postulate() {
    let mut doc = base_doc();
    doc.definitions.push(Definition {
        name: "bad_def".to_string(),
        params: vec![],
        return_sort: Sort::Bool,
        body: Expr::App {
            symbol: "Q".to_string(),
            args: vec![Expr::Var {
                name: "x".to_string(),
            }],
        },
        natural_text: "Uses unbound x".to_string(),
    });
    doc.postulates.push(Postulate {
        id: "p_open".to_string(),
        kind: PostulateKind::Fundamental,
        formula: Expr::Var {
            name: "y".to_string(),
        },
        natural_text: "Open formula".to_string(),
    });

    let report = validate_document(&doc);
    assert!(!report.valid);
    let unbound_count = report
        .diagnostics
        .iter()
        .filter(|d| d.code == DiagnosticCode::E007UnboundVariable)
        .count();
    assert_eq!(unbound_count, 2);
}

#[test]
fn rejects_sort_and_arity_mismatch_and_non_bool_postulate() {
    let mut doc = base_doc();
    doc.postulates.push(Postulate {
        id: "p_bad_arity".to_string(),
        kind: PostulateKind::Fundamental,
        formula: Expr::App {
            symbol: "Q".to_string(),
            args: vec![],
        },
        natural_text: "Missing argument".to_string(),
    });
    doc.postulates.push(Postulate {
        id: "p_non_bool".to_string(),
        kind: PostulateKind::Fundamental,
        formula: Expr::IntLit { value: 42 },
        natural_text: "Integer where Bool expected".to_string(),
    });
    doc.postulates.push(Postulate {
        id: "p_sort_mismatch".to_string(),
        kind: PostulateKind::Fundamental,
        formula: Expr::Lt {
            left: Box::new(Expr::IntLit { value: 1 }),
            right: Box::new(Expr::RealLit { value: 2.5 }),
        },
        natural_text: "Int < Real without coercion".to_string(),
    });

    let report = validate_document(&doc);
    assert!(!report.valid);
    assert!(
        report
            .diagnostics
            .iter()
            .any(|d| d.code == DiagnosticCode::E008ArityMismatch)
    );
    assert!(
        report
            .diagnostics
            .iter()
            .any(|d| d.code == DiagnosticCode::E010NonBoolFormula)
    );
    assert!(
        report
            .diagnostics
            .iter()
            .any(|d| d.code == DiagnosticCode::E009SortMismatch)
    );
}

#[test]
fn rejects_derivation_forward_reference_and_unadopted_postulate() {
    let mut doc = base_doc();
    doc.postulates.push(Postulate {
        id: "p1".to_string(),
        kind: PostulateKind::Fundamental,
        formula: Expr::App {
            symbol: "P".to_string(),
            args: vec![],
        },
        natural_text: "P".to_string(),
    });
    doc.postulates.push(Postulate {
        id: "p2_unadopted".to_string(),
        kind: PostulateKind::Fundamental,
        formula: Expr::BoolLit { value: true },
        natural_text: "Not adopted by stance".to_string(),
    });
    doc.stances.push(Stance {
        id: "s1".to_string(),
        name: "S1".to_string(),
        adopted_postulates: vec!["p1".to_string()],
        claims: vec![],
        derivation: vec![
            DerivationStep {
                id: "d1".to_string(),
                premises: vec!["d2".to_string(), "p2_unadopted".to_string()],
                conclusion: Expr::App {
                    symbol: "P".to_string(),
                    args: vec![],
                },
                natural_text: "Forward ref and unadopted postulate".to_string(),
            },
            DerivationStep {
                id: "d2".to_string(),
                premises: vec!["p1".to_string()],
                conclusion: Expr::App {
                    symbol: "P".to_string(),
                    args: vec![],
                },
                natural_text: "Valid step".to_string(),
            },
        ],
    });

    let report = validate_document(&doc);
    assert!(!report.valid);
    assert!(
        report
            .diagnostics
            .iter()
            .any(|d| d.code == DiagnosticCode::E015DerivationForwardRef)
    );
    assert!(
        report
            .diagnostics
            .iter()
            .any(|d| d.code == DiagnosticCode::E011UnknownReference)
    );
}

#[test]
fn rejects_unknown_schema_version_and_reserved_sort_name() {
    let mut doc = base_doc();
    doc.schema_version = "9.9".to_string();
    doc.sorts.push(SortDecl {
        name: "Bool".to_string(),
        description: "Illegal redeclaration".to_string(),
    });

    let report = validate_document(&doc);
    assert!(!report.valid);
    assert!(
        report
            .diagnostics
            .iter()
            .any(|d| d.code == DiagnosticCode::E001UnsupportedSchemaVersion)
    );
    assert!(
        report
            .diagnostics
            .iter()
            .any(|d| d.code == DiagnosticCode::E016ReservedSortName)
    );
}

#[test]
fn json_schema_generation_succeeds() {
    let schema = generate_json_schema();
    let json = serde_json::to_string_pretty(&schema).expect("schema serializes");
    assert!(json.contains("\"Document\""));
    assert!(json.contains("\"Postulate\""));
    assert!(json.contains("\"Definition\""));
}
