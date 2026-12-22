use std::collections::HashSet;

use crate::ir::{Document, Expr, PostulateKind, Sort, TypedParam};
use crate::syntax::lexer::POST_KEYWORDS;

/// Format an identifier for `.post`, backtick-quoting if it is a keyword or has non-ident characters.
pub fn format_ident(name: &str) -> String {
    let simple = !name.is_empty()
        && (name.starts_with(|c: char| c.is_ascii_alphabetic() || c == '_'))
        && name.chars().all(|c| c.is_ascii_alphanumeric() || c == '_')
        && !POST_KEYWORDS.contains(&name);
    if simple {
        name.to_string()
    } else {
        format!("`{}`", name.replace('`', "_"))
    }
}

/// Escape a Rust string into a `.post` double-quoted string literal.
pub fn format_string(s: &str) -> String {
    let mut out = String::with_capacity(s.len() + 2);
    out.push('"');
    for c in s.chars() {
        match c {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            other => out.push(other),
        }
    }
    out.push('"');
    out
}

/// Render a `Sort` into unambiguous `.post` syntax.
pub fn format_sort(sort: &Sort) -> String {
    match sort {
        Sort::Bool => "Bool".to_string(),
        Sort::Int => "Int".to_string(),
        Sort::Real => "Real".to_string(),
        Sort::Domain { name } => format_ident(name),
        Sort::Enum { name } => format!("enum {}", format_ident(name)),
    }
}

fn format_params(params: &[TypedParam]) -> String {
    params
        .iter()
        .map(|p| format!("{} : {}", format_ident(&p.name), format_sort(&p.sort)))
        .collect::<Vec<_>>()
        .join(", ")
}

fn format_real(val: f64) -> String {
    let s = format!("{val}");
    if s.contains('.') {
        s
    } else if s.contains('e') || s.contains('E') {
        format!("{val:.16}")
            .trim_end_matches('0')
            .to_string()
            + if format!("{val:.16}").trim_end_matches('0').ends_with('.') {
                "0"
            } else {
                ""
            }
    } else {
        format!("{s}.0")
    }
}

/// Precedence levels (higher binds tighter).
const PREC_LOWEST: u8 = 0;
const PREC_IFF: u8 = 10;
const PREC_IMPLIES: u8 = 20;
const PREC_OR: u8 = 30;
const PREC_AND: u8 = 40;
const PREC_CMP: u8 = 50;
const PREC_ADD: u8 = 60;
const PREC_MUL: u8 = 70;
const PREC_UNARY: u8 = 80;
const PREC_ATOM: u8 = 90;

fn expr_prec(expr: &Expr) -> u8 {
    match expr {
        Expr::Forall { .. } | Expr::Exists { .. } | Expr::Ite { .. } => PREC_LOWEST,
        Expr::Iff { .. } => PREC_IFF,
        Expr::Implies { .. } => PREC_IMPLIES,
        Expr::Or { .. } => PREC_OR,
        Expr::And { .. } => PREC_AND,
        Expr::Eq { .. }
        | Expr::Lt { .. }
        | Expr::Le { .. }
        | Expr::Gt { .. }
        | Expr::Ge { .. } => PREC_CMP,
        Expr::Add { .. } | Expr::Sub { .. } => PREC_ADD,
        Expr::Mul { .. } | Expr::Div { .. } => PREC_MUL,
        Expr::Not { .. } => PREC_UNARY,
        Expr::BoolLit { .. }
        | Expr::IntLit { .. }
        | Expr::RealLit { .. }
        | Expr::EnumLit { .. }
        | Expr::Var { .. }
        | Expr::App { .. } => PREC_ATOM,
    }
}

fn format_expr(expr: &Expr, bound: &HashSet<String>, min_prec: u8) -> String {
    let my_prec = expr_prec(expr);
    let inner = match expr {
        Expr::BoolLit { value } => if *value { "true" } else { "false" }.to_string(),
        Expr::IntLit { value } => value.to_string(),
        Expr::RealLit { value } => format_real(*value),
        Expr::EnumLit { sort, variant } => {
            format!("{}::{}", format_ident(sort), format_ident(variant))
        }
        Expr::Var { name } => format_ident(name),
        Expr::App { symbol, args } => {
            let sym = format_ident(symbol);
            if args.is_empty() {
                // Disambiguate 0-ary symbol shadowed by a bound variable with explicit `()`.
                if bound.contains(symbol) {
                    format!("{sym}()")
                } else {
                    sym
                }
            } else {
                let rendered: Vec<String> = args
                    .iter()
                    .map(|a| format_expr(a, bound, PREC_LOWEST))
                    .collect();
                format!("{sym}({})", rendered.join(", "))
            }
        }
        Expr::Not { arg } => {
            let sub = format_expr(arg, bound, PREC_UNARY);
            format!("!{sub}")
        }
        Expr::And { args } => {
            if args.len() == 1 {
                format!("and({})", format_expr(&args[0], bound, PREC_LOWEST))
            } else {
                // Require strictly higher precedence for children so nested And stays parenthesized.
                args.iter()
                    .map(|a| format_expr(a, bound, PREC_AND + 1))
                    .collect::<Vec<_>>()
                    .join(" && ")
            }
        }
        Expr::Or { args } => {
            if args.len() == 1 {
                format!("or({})", format_expr(&args[0], bound, PREC_LOWEST))
            } else {
                args.iter()
                    .map(|a| format_expr(a, bound, PREC_OR + 1))
                    .collect::<Vec<_>>()
                    .join(" || ")
            }
        }
        Expr::Implies {
            premise,
            conclusion,
        } => format!(
            "{} => {}",
            format_expr(premise, bound, PREC_IMPLIES + 1),
            format_expr(conclusion, bound, PREC_IMPLIES)
        ),
        Expr::Iff { left, right } => format!(
            "{} <=> {}",
            format_expr(left, bound, PREC_IFF + 1),
            format_expr(right, bound, PREC_IFF + 1)
        ),
        Expr::Eq { left, right } => format!(
            "{} == {}",
            format_expr(left, bound, PREC_CMP + 1),
            format_expr(right, bound, PREC_CMP + 1)
        ),
        Expr::Lt { left, right } => format!(
            "{} < {}",
            format_expr(left, bound, PREC_CMP + 1),
            format_expr(right, bound, PREC_CMP + 1)
        ),
        Expr::Le { left, right } => format!(
            "{} <= {}",
            format_expr(left, bound, PREC_CMP + 1),
            format_expr(right, bound, PREC_CMP + 1)
        ),
        Expr::Gt { left, right } => format!(
            "{} > {}",
            format_expr(left, bound, PREC_CMP + 1),
            format_expr(right, bound, PREC_CMP + 1)
        ),
        Expr::Ge { left, right } => format!(
            "{} >= {}",
            format_expr(left, bound, PREC_CMP + 1),
            format_expr(right, bound, PREC_CMP + 1)
        ),
        Expr::Add { args } => args
            .iter()
            .map(|a| format_expr(a, bound, PREC_ADD + 1))
            .collect::<Vec<_>>()
            .join(" + "),
        Expr::Sub { left, right } => format!(
            "{} - {}",
            format_expr(left, bound, PREC_ADD + 1),
            format_expr(right, bound, PREC_ADD + 1)
        ),
        Expr::Mul { args } => args
            .iter()
            .map(|a| format_expr(a, bound, PREC_MUL + 1))
            .collect::<Vec<_>>()
            .join(" * "),
        Expr::Div { left, right } => format!(
            "{} / {}",
            format_expr(left, bound, PREC_MUL + 1),
            format_expr(right, bound, PREC_MUL + 1)
        ),
        Expr::Ite {
            cond,
            then_branch,
            else_branch,
        } => format!(
            "if {} then {} else {}",
            format_expr(cond, bound, PREC_LOWEST),
            format_expr(then_branch, bound, PREC_LOWEST),
            format_expr(else_branch, bound, PREC_LOWEST)
        ),
        Expr::Forall { vars, body } => {
            let mut inner_bound = bound.clone();
            for v in vars {
                inner_bound.insert(v.name.clone());
            }
            format!(
                "forall ({}) . {}",
                format_params(vars),
                format_expr(body, &inner_bound, PREC_LOWEST)
            )
        }
        Expr::Exists { vars, body } => {
            let mut inner_bound = bound.clone();
            for v in vars {
                inner_bound.insert(v.name.clone());
            }
            format!(
                "exists ({}) . {}",
                format_params(vars),
                format_expr(body, &inner_bound, PREC_LOWEST)
            )
        }
    };

    if my_prec < min_prec {
        format!("({inner})")
    } else {
        inner
    }
}

/// Print a `Document` into canonical, lossless `.post` surface syntax.
pub fn print_post(doc: &Document) -> String {
    let mut out = String::new();
    let empty_bound = HashSet::new();

    out.push_str(&format!("schema {}\n", format_string(&doc.schema_version)));
    out.push_str(&format!("title {}\n", format_string(&doc.title)));
    if let Some(ref desc) = doc.description {
        out.push_str(&format!("description {}\n", format_string(desc)));
    }

    if !doc.sorts.is_empty() {
        out.push('\n');
        for s in &doc.sorts {
            out.push_str(&format!(
                "sort {} {}\n",
                format_ident(&s.name),
                format_string(&s.description)
            ));
        }
    }

    if !doc.enums.is_empty() {
        out.push('\n');
        for e in &doc.enums {
            let variants: Vec<String> = e.variants.iter().map(|v| format_ident(v)).collect();
            out.push_str(&format!(
                "enum {} {{ {} }} {}\n",
                format_ident(&e.name),
                variants.join(", "),
                format_string(&e.description)
            ));
        }
    }

    if !doc.symbols.is_empty() {
        out.push('\n');
        for sym in &doc.symbols {
            let params_str = if sym.params.is_empty() {
                String::new()
            } else {
                let ps: Vec<String> = sym.params.iter().map(format_sort).collect();
                format!("({})", ps.join(", "))
            };
            out.push_str(&format!(
                "symbol {}{} : {} {}\n",
                format_ident(&sym.name),
                params_str,
                format_sort(&sym.return_sort),
                format_string(&sym.description)
            ));
        }
    }

    if !doc.definitions.is_empty() {
        out.push('\n');
        for def in &doc.definitions {
            let mut bound = HashSet::new();
            for p in &def.params {
                bound.insert(p.name.clone());
            }
            let params_str = if def.params.is_empty() {
                String::new()
            } else {
                format!("({})", format_params(&def.params))
            };
            out.push_str(&format!(
                "def {}{} : {} :=\n  {}\n  {}\n",
                format_ident(&def.name),
                params_str,
                format_sort(&def.return_sort),
                format_expr(&def.body, &bound, PREC_LOWEST),
                format_string(&def.natural_text)
            ));
        }
    }

    if !doc.postulates.is_empty() {
        out.push('\n');
        for post in &doc.postulates {
            let kind_str = match &post.kind {
                PostulateKind::Fundamental => "fundamental".to_string(),
                PostulateKind::Auxiliary { condition_note } => {
                    format!("auxiliary({})", format_string(condition_note))
                }
            };
            out.push_str(&format!(
                "postulate {} {} :=\n  {}\n  {}\n",
                kind_str,
                format_ident(&post.id),
                format_expr(&post.formula, &empty_bound, PREC_LOWEST),
                format_string(&post.natural_text)
            ));
        }
    }

    if !doc.claims.is_empty() {
        out.push('\n');
        for claim in &doc.claims {
            out.push_str(&format!(
                "claim {} :=\n  {}\n  {}\n",
                format_ident(&claim.id),
                format_expr(&claim.formula, &empty_bound, PREC_LOWEST),
                format_string(&claim.natural_text)
            ));
        }
    }

    if !doc.stances.is_empty() {
        out.push('\n');
        for stance in &doc.stances {
            out.push_str(&format!(
                "stance {} {} {{\n",
                format_ident(&stance.id),
                format_string(&stance.name)
            ));
            if !stance.adopted_postulates.is_empty() {
                let ids: Vec<String> = stance
                    .adopted_postulates
                    .iter()
                    .map(|id| format_ident(id))
                    .collect();
                out.push_str(&format!("  adopt {}\n", ids.join(", ")));
            }
            if !stance.claims.is_empty() {
                let ids: Vec<String> = stance.claims.iter().map(|id| format_ident(id)).collect();
                out.push_str(&format!("  claim {}\n", ids.join(", ")));
            }
            for step in &stance.derivation {
                let prems: Vec<String> =
                    step.premises.iter().map(|p| format_ident(p)).collect();
                out.push_str(&format!(
                    "  step {} from [{}] :=\n    {}\n    {}\n",
                    format_ident(&step.id),
                    prems.join(", "),
                    format_expr(&step.conclusion, &empty_bound, PREC_LOWEST),
                    format_string(&step.natural_text)
                ));
            }
            out.push_str("}\n");
        }
    }

    out
}
