use schemars::JsonSchema;
use serde::{Deserialize, Serialize};

pub const CURRENT_SCHEMA_VERSION: &str = "0.2";
pub const SUPPORTED_SCHEMA_VERSIONS: &[&str] = &["0.1", "0.2"];

/// Top-level postulate-lang Typed IR document (v0.2, backwards-compatible with v0.1).
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize, JsonSchema)]
#[serde(deny_unknown_fields)]
pub struct Document {
    /// IR schema version ("0.1" or "0.2").
    pub schema_version: String,
    /// Human-readable title of the argument / topic.
    pub title: String,
    /// Optional context or background note.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub description: Option<String>,
    /// Uninterpreted domain sorts used by symbols and quantifiers.
    #[serde(default)]
    pub sorts: Vec<SortDecl>,
    /// Finite enumeration sorts (closed algebraic datatypes with nullary variants).
    #[serde(default)]
    pub enums: Vec<EnumDecl>,
    /// Primitive propositions, constants, predicates, and uninterpreted functions.
    #[serde(default)]
    pub symbols: Vec<SymbolDecl>,
    /// Conservative definitions: `name(params) : return_sort := body` (strictly acyclic).
    #[serde(default)]
    pub definitions: Vec<Definition>,
    /// Falsifiable assumptions / postulates (fundamental or auxiliary).
    #[serde(default)]
    pub postulates: Vec<Postulate>,
    /// Target conclusions / claims to be checked against stances.
    #[serde(default)]
    pub claims: Vec<Claim>,
    /// Named stances combining a subset of postulates with claimed conclusions and optional derivation steps.
    #[serde(default)]
    pub stances: Vec<Stance>,
}

/// Declaration of an uninterpreted domain sort (e.g., `Person`, `Policy`).
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize, JsonSchema)]
#[serde(deny_unknown_fields)]
pub struct SortDecl {
    pub name: String,
    pub description: String,
}

/// Declaration of a closed finite enumeration sort (mutually exclusive & exhaustive variants).
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize, JsonSchema)]
#[serde(deny_unknown_fields)]
pub struct EnumDecl {
    pub name: String,
    pub variants: Vec<String>,
    pub description: String,
}

/// Built-in or user-declared sort.
#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize, Deserialize, JsonSchema)]
#[serde(tag = "type", rename_all = "snake_case")]
pub enum Sort {
    Bool,
    Int,
    Real,
    Domain { name: String },
    Enum { name: String },
}

impl std::fmt::Display for Sort {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Sort::Bool => write!(f, "Bool"),
            Sort::Int => write!(f, "Int"),
            Sort::Real => write!(f, "Real"),
            Sort::Domain { name } => write!(f, "Domain({name})"),
            Sort::Enum { name } => write!(f, "Enum({name})"),
        }
    }
}

/// Typed parameter used in definitions and quantifiers.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize, JsonSchema)]
#[serde(deny_unknown_fields)]
pub struct TypedParam {
    pub name: String,
    pub sort: Sort,
}

/// Declaration of a primitive symbol (0-ary proposition/constant or n-ary predicate/function).
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize, JsonSchema)]
#[serde(deny_unknown_fields)]
pub struct SymbolDecl {
    pub name: String,
    #[serde(default)]
    pub params: Vec<Sort>,
    pub return_sort: Sort,
    pub description: String,
}

/// Pure, conservative definition (`name(params) : return_sort := body`).
/// By syntactic construction, definitions can only introduce a fresh abbreviation and
/// cannot assert arbitrary constraints on existing symbols.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize, JsonSchema)]
#[serde(deny_unknown_fields)]
pub struct Definition {
    pub name: String,
    #[serde(default)]
    pub params: Vec<TypedParam>,
    pub return_sort: Sort,
    pub body: Expr,
    pub natural_text: String,
}

/// Classification of a postulate into fundamental vs. scope-narrowing auxiliary/approximation.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize, JsonSchema)]
#[serde(tag = "type", rename_all = "snake_case")]
pub enum PostulateKind {
    Fundamental,
    Auxiliary { condition_note: String },
}

/// Falsifiable assumption (axiom / postulate) of an argument.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize, JsonSchema)]
#[serde(deny_unknown_fields)]
pub struct Postulate {
    pub id: String,
    pub kind: PostulateKind,
    pub formula: Expr,
    pub natural_text: String,
}

/// Target conclusion / claim.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize, JsonSchema)]
#[serde(deny_unknown_fields)]
pub struct Claim {
    pub id: String,
    pub formula: Expr,
    pub natural_text: String,
}

/// Optional intermediate derivation step for localizing deductive leaps within a stance.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize, JsonSchema)]
#[serde(deny_unknown_fields)]
pub struct DerivationStep {
    pub id: String,
    /// IDs of adopted postulates, definitions, or preceding derivation steps used in this step.
    pub premises: Vec<String>,
    pub conclusion: Expr,
    pub natural_text: String,
}

/// A named position adopting a set of postulates and asserting a set of claims.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize, JsonSchema)]
#[serde(deny_unknown_fields)]
pub struct Stance {
    pub id: String,
    pub name: String,
    #[serde(default)]
    pub adopted_postulates: Vec<String>,
    #[serde(default)]
    pub claims: Vec<String>,
    #[serde(default)]
    pub derivation: Vec<DerivationStep>,
}

/// Typed logical/arithmetic expression AST (propositional core + Typed FOL + LIA/LRA).
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize, JsonSchema)]
#[serde(tag = "op", rename_all = "snake_case")]
pub enum Expr {
    BoolLit {
        value: bool,
    },
    IntLit {
        value: i64,
    },
    RealLit {
        value: f64,
    },
    EnumLit {
        sort: String,
        variant: String,
    },
    Var {
        name: String,
    },
    App {
        symbol: String,
        #[serde(default)]
        args: Vec<Expr>,
    },
    Not {
        arg: Box<Expr>,
    },
    And {
        args: Vec<Expr>,
    },
    Or {
        args: Vec<Expr>,
    },
    Implies {
        premise: Box<Expr>,
        conclusion: Box<Expr>,
    },
    Iff {
        left: Box<Expr>,
        right: Box<Expr>,
    },
    Eq {
        left: Box<Expr>,
        right: Box<Expr>,
    },
    Lt {
        left: Box<Expr>,
        right: Box<Expr>,
    },
    Le {
        left: Box<Expr>,
        right: Box<Expr>,
    },
    Gt {
        left: Box<Expr>,
        right: Box<Expr>,
    },
    Ge {
        left: Box<Expr>,
        right: Box<Expr>,
    },
    Add {
        args: Vec<Expr>,
    },
    Sub {
        left: Box<Expr>,
        right: Box<Expr>,
    },
    Mul {
        args: Vec<Expr>,
    },
    Div {
        left: Box<Expr>,
        right: Box<Expr>,
    },
    Ite {
        cond: Box<Expr>,
        then_branch: Box<Expr>,
        else_branch: Box<Expr>,
    },
    Forall {
        vars: Vec<TypedParam>,
        body: Box<Expr>,
    },
    Exists {
        vars: Vec<TypedParam>,
        body: Box<Expr>,
    },
}

/// Generate the JSON Schema (Draft-07 compatible via schemars) for `Document`.
pub fn generate_json_schema() -> schemars::schema::RootSchema {
    schemars::schema_for!(Document)
}
