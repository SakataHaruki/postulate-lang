use std::fs;
use std::path::PathBuf;
use std::process::Command;

use postulate_lang::ir::{
    CURRENT_SCHEMA_VERSION, Claim, Definition, Document, EnumDecl, Expr, Postulate, PostulateKind,
    Sort, SortDecl, Stance, SymbolDecl, TypedParam,
};
use postulate_lang::sema::validate_document;
use postulate_lang::syntax::{parse_post, print_post};

fn load_json(rel_path: &str) -> Document {
    let path = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join(rel_path);
    let raw = fs::read_to_string(&path).expect("failed to read JSON fixture");
    serde_json::from_str(&raw).expect("failed to parse JSON fixture")
}

#[test]
fn round_trip_examples_and_valid_fixture_lossless() {
    for rel in [
        "examples/implicit_assumption_leap.json",
        "examples/stance_conflict_carbon_policy.json",
        "tests/fixtures/valid_argument.json",
    ] {
        let orig = load_json(rel);
        let printed = print_post(&orig);
        let parsed = parse_post(&printed)
            .unwrap_or_else(|e| panic!("failed to re-parse printed .post for {rel}: {e}\n{printed}"));
        assert_eq!(
            parsed, orig,
            "round-trip mismatch for {rel}\n--- printed ---\n{printed}"
        );
        assert!(validate_document(&parsed).valid);
    }
}

#[test]
fn round_trip_v0_2_enum_ite_mul_div_quantifiers_and_negative_literals() {
    let doc = Document {
        schema_version: CURRENT_SCHEMA_VERSION.to_string(),
        title: "Full v0.2 Surface Syntax Round-Trip".to_string(),
        description: Some("Includes quotes \"here\" and\nnewlines.".to_string()),
        sorts: vec![SortDecl {
            name: "Agent".to_string(),
            description: "Domain agent".to_string(),
        }],
        enums: vec![EnumDecl {
            name: "Policy".to_string(),
            variants: vec!["Tax".to_string(), "Subsidy".to_string()],
            description: "Policy options".to_string(),
        }],
        symbols: vec![
            SymbolDecl {
                name: "choice".to_string(),
                params: vec![Sort::Domain {
                    name: "Agent".to_string(),
                }],
                return_sort: Sort::Enum {
                    name: "Policy".to_string(),
                },
                description: "Agent's policy choice".to_string(),
            },
            SymbolDecl {
                name: "score".to_string(),
                params: vec![Sort::Domain {
                    name: "Agent".to_string(),
                }],
                return_sort: Sort::Int,
                description: "Integer score".to_string(),
            },
            SymbolDecl {
                name: "ratio".to_string(),
                params: vec![],
                return_sort: Sort::Real,
                description: "Real ratio".to_string(),
            },
        ],
        definitions: vec![Definition {
            name: "adjusted".to_string(),
            params: vec![TypedParam {
                name: "a".to_string(),
                sort: Sort::Domain {
                    name: "Agent".to_string(),
                },
            }],
            return_sort: Sort::Int,
            body: Expr::Ite {
                cond: Box::new(Expr::Eq {
                    left: Box::new(Expr::App {
                        symbol: "choice".to_string(),
                        args: vec![Expr::Var {
                            name: "a".to_string(),
                        }],
                    }),
                    right: Box::new(Expr::EnumLit {
                        sort: "Policy".to_string(),
                        variant: "Tax".to_string(),
                    }),
                }),
                then_branch: Box::new(Expr::Mul {
                    args: vec![
                        Expr::App {
                            symbol: "score".to_string(),
                            args: vec![Expr::Var {
                                name: "a".to_string(),
                            }],
                        },
                        Expr::IntLit { value: -2 },
                    ],
                }),
                else_branch: Box::new(Expr::Div {
                    left: Box::new(Expr::Sub {
                        left: Box::new(Expr::App {
                            symbol: "score".to_string(),
                            args: vec![Expr::Var {
                                name: "a".to_string(),
                            }],
                        }),
                        right: Box::new(Expr::IntLit { value: 1 }),
                    }),
                    right: Box::new(Expr::IntLit { value: 2 }),
                }),
            },
            natural_text: "Adjusted score depending on Policy::Tax.".to_string(),
        }],
        postulates: vec![
            Postulate {
                id: "p_all".to_string(),
                kind: PostulateKind::Fundamental,
                formula: Expr::Forall {
                    vars: vec![TypedParam {
                        name: "x".to_string(),
                        sort: Sort::Domain {
                            name: "Agent".to_string(),
                        },
                    }],
                    body: Box::new(Expr::Ge {
                        left: Box::new(Expr::App {
                            symbol: "adjusted".to_string(),
                            args: vec![Expr::Var {
                                name: "x".to_string(),
                            }],
                        }),
                        right: Box::new(Expr::IntLit { value: -100 }),
                    }),
                },
                natural_text: "All agents have adjusted score >= -100.".to_string(),
            },
            Postulate {
                id: "p_ratio".to_string(),
                kind: PostulateKind::Auxiliary {
                    condition_note: "Valid under steady state".to_string(),
                },
                formula: Expr::Lt {
                    left: Box::new(Expr::App {
                        symbol: "ratio".to_string(),
                        args: vec![],
                    }),
                    right: Box::new(Expr::RealLit { value: -0.25 }),
                },
                natural_text: "ratio < -0.25".to_string(),
            },
        ],
        claims: vec![Claim {
            id: "c_exists".to_string(),
            formula: Expr::Exists {
                vars: vec![TypedParam {
                    name: "x".to_string(),
                    sort: Sort::Domain {
                        name: "Agent".to_string(),
                    },
                }],
                body: Box::new(Expr::Iff {
                    left: Box::new(Expr::Eq {
                        left: Box::new(Expr::App {
                            symbol: "choice".to_string(),
                            args: vec![Expr::Var {
                                name: "x".to_string(),
                            }],
                        }),
                        right: Box::new(Expr::EnumLit {
                            sort: "Policy".to_string(),
                            variant: "Tax".to_string(),
                        }),
                    }),
                    right: Box::new(Expr::BoolLit { value: true }),
                }),
            },
            natural_text: "Some agent chooses Tax.".to_string(),
        }],
        stances: vec![Stance {
            id: "s1".to_string(),
            name: "Main Stance".to_string(),
            adopted_postulates: vec!["p_all".to_string(), "p_ratio".to_string()],
            claims: vec!["c_exists".to_string()],
            derivation: vec![],
        }],
    };

    assert!(validate_document(&doc).valid);
    let printed = print_post(&doc);
    let parsed = parse_post(&printed)
        .unwrap_or_else(|e| panic!("failed to re-parse v0.2 .post: {e}\n{printed}"));
    assert_eq!(parsed, doc);
}

#[test]
fn cli_fmt_parse_and_check_directly_on_post_file() {
    let bin = env!("CARGO_BIN_EXE_postulate");
    let json_example = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("examples/implicit_assumption_leap.json");
    let tmp_post = std::env::temp_dir().join(format!(
        "postulate_roundtrip_{}.post",
        std::process::id()
    ));

    // 1. Format JSON -> .post file
    let fmt_out = Command::new(bin)
        .args([
            "fmt",
            json_example.to_str().unwrap(),
            "--out",
            tmp_post.to_str().unwrap(),
        ])
        .output()
        .expect("failed to run postulate fmt");
    assert_eq!(fmt_out.status.code(), Some(0));

    // 2. Run `check` directly on the `.post` file
    let check_out = Command::new(bin)
        .args([
            "check",
            tmp_post.to_str().unwrap(),
            "--stance",
            "stance_completed",
            "--format",
            "json",
        ])
        .output()
        .expect("failed to run postulate check on .post");
    assert_eq!(check_out.status.code(), Some(0));
    let report: serde_json::Value =
        serde_json::from_slice(&check_out.stdout).expect("check JSON must parse");
    assert_eq!(report["stances"][0]["claims"][0]["status"]["status"], "valid");

    // 3. Parse `.post` back to JSON and confirm equality with original Document
    let parse_out = Command::new(bin)
        .args(["parse", tmp_post.to_str().unwrap()])
        .output()
        .expect("failed to run postulate parse");
    assert_eq!(parse_out.status.code(), Some(0));
    let parsed_doc: Document =
        serde_json::from_slice(&parse_out.stdout).expect("parsed JSON must deserialize");
    let orig_doc = load_json("examples/implicit_assumption_leap.json");
    assert_eq!(parsed_doc, orig_doc);

    let _ = fs::remove_file(&tmp_post);
}

#[test]
fn bare_enum_sort_names_resolve_in_symbols_defs_and_quantifiers() {
    let post = r#"
schema "0.2"
title "Bare Enum Sort Name Resolution"

enum Policy {
  NoToll,
  FlatToll
} "Policy choices"

symbol chosen : Policy "Bare enum return sort"
symbol cost(Policy) : Int "Bare enum parameter sort"

def is_toll(p : Policy) : Bool :=
  p == Policy::FlatToll
  "Bare enum in def param"

postulate fundamental p_all :=
  forall (p : Policy) . p == Policy::NoToll || is_toll(p)
  "Bare enum in quantifier"

claim c_ok :=
  chosen == Policy::NoToll || is_toll(chosen)
  "Exhaustiveness"

stance s1 "S1" {
  adopt p_all
  claim c_ok
}
"#;

    let doc = parse_post(post).expect("bare enum sort names must parse");
    assert!(
        validate_document(&doc).valid,
        "parsed doc with bare enum sorts must pass sema validation"
    );
    assert_eq!(
        doc.symbols[0].return_sort,
        Sort::Enum {
            name: "Policy".to_string()
        }
    );
    assert_eq!(
        doc.symbols[1].params[0],
        Sort::Enum {
            name: "Policy".to_string()
        }
    );
    assert_eq!(
        doc.definitions[0].params[0].sort,
        Sort::Enum {
            name: "Policy".to_string()
        }
    );
    // Round-trip through canonical printer must still preserve AST equality
    let printed = print_post(&doc);
    let reparsed = parse_post(&printed).expect("re-parse must succeed");
    assert_eq!(reparsed, doc);
}
