use std::fs;
use std::path::Path;
use std::process::{Command, Stdio};
use std::sync::atomic::{AtomicU64, Ordering};

use serde::{Deserialize, Serialize};

use crate::backend::smtlib2::topological_sort_definitions;
use crate::backend::{BackendError, BackendErrorKind};
use crate::engine::{claim_map, collect_postulate_formulas, dedup_preserve_order, postulate_map};
use crate::ir::{Document, Expr, Sort, Stance};

static TEMP_COUNTER: AtomicU64 = AtomicU64::new(0);

/// Configuration for invoking the Lean 4 kernel checker.
#[derive(Debug, Clone, Default)]
pub struct LeanConfig {
    /// Optional explicit path to the `lean` binary (defaults to `lean` on PATH or `~/.elan/bin/lean`).
    pub binary_path: Option<String>,
}

/// Kernel verification outcome for a single claim under Lean 4.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(tag = "status", rename_all = "snake_case")]
pub enum KernelProofStatus {
    /// Independently verified by the Lean 4 kernel with zero `sorry`.
    KernelVerified,
    /// Lean 4 failed to close the proof automatically (does NOT imply invalidity).
    UnverifiedByKernel { reason: String },
    /// Fragment is outside the sound Lean 4 core translation (e.g., `Sort::Real` without Mathlib).
    UnsupportedFragment { reason: String },
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct ClaimProofReport {
    pub claim_id: String,
    pub natural_text: String,
    pub status: KernelProofStatus,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct StanceProofReport {
    pub stance_id: String,
    pub stance_name: String,
    pub adopted_postulates: Vec<String>,
    pub claims: Vec<ClaimProofReport>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct ProofReport {
    pub schema_version: String,
    pub title: String,
    pub backend: String,
    pub stances: Vec<StanceProofReport>,
}

/// Escape any IR identifier safely as a Lean 4 guillemet identifier.
pub fn escape_lean_ident(name: &str) -> String {
    let sanitized = name.replace(['«', '»', '\n', '\r'], "_");
    format!("«{sanitized}»")
}

/// Render an IR `Sort` into core Lean 4 syntax.
/// Returns `Err` for `Sort::Real` to prevent unsound approximation without Mathlib.
pub fn emit_lean_sort(sort: &Sort) -> Result<String, String> {
    match sort {
        Sort::Bool => Ok("Prop".to_string()),
        Sort::Int => Ok("Int".to_string()),
        Sort::Real => Err(
            "Sort::Real is unsupported by the standalone Lean 4 core kernel backend (no Mathlib); refusing unsound Float/Rat approximation".to_string(),
        ),
        Sort::Domain { name } | Sort::Enum { name } => Ok(escape_lean_ident(name)),
    }
}

/// Render an IR `Expr` into core Lean 4 syntax.
pub fn emit_lean_expr(expr: &Expr) -> Result<String, String> {
    match expr {
        Expr::BoolLit { value } => Ok(if *value {
            "True".to_string()
        } else {
            "False".to_string()
        }),
        Expr::IntLit { value } => {
            if *value < 0 {
                let abs = (*value as i128).unsigned_abs();
                Ok(format!("(-{abs} : Int)"))
            } else {
                Ok(format!("({value} : Int)"))
            }
        }
        Expr::RealLit { .. } => Err(
            "RealLit is unsupported by the standalone Lean 4 core kernel backend (no Mathlib)"
                .to_string(),
        ),
        Expr::EnumLit { sort, variant } => {
            Ok(format!("{}.{}", escape_lean_ident(sort), escape_lean_ident(variant)))
        }
        Expr::Var { name } => Ok(escape_lean_ident(name)),
        Expr::App { symbol, args } => {
            let sym = escape_lean_ident(symbol);
            if args.is_empty() {
                Ok(sym)
            } else {
                let rendered: Result<Vec<String>, String> =
                    args.iter().map(emit_lean_expr).collect();
                Ok(format!("({sym} {})", rendered?.join(" ")))
            }
        }
        Expr::Not { arg } => Ok(format!("(¬ {})", emit_lean_expr(arg)?)),
        Expr::And { args } => {
            if args.len() == 1 {
                emit_lean_expr(&args[0])
            } else {
                let rendered: Result<Vec<String>, String> =
                    args.iter().map(emit_lean_expr).collect();
                Ok(format!("({})", rendered?.join(" ∧ ")))
            }
        }
        Expr::Or { args } => {
            if args.len() == 1 {
                emit_lean_expr(&args[0])
            } else {
                let rendered: Result<Vec<String>, String> =
                    args.iter().map(emit_lean_expr).collect();
                Ok(format!("({})", rendered?.join(" ∨ ")))
            }
        }
        Expr::Implies {
            premise,
            conclusion,
        } => Ok(format!(
            "({} → {})",
            emit_lean_expr(premise)?,
            emit_lean_expr(conclusion)?
        )),
        Expr::Iff { left, right } => Ok(format!(
            "({} ↔ {})",
            emit_lean_expr(left)?,
            emit_lean_expr(right)?
        )),
        Expr::Eq { left, right } => Ok(format!(
            "({} = {})",
            emit_lean_expr(left)?,
            emit_lean_expr(right)?
        )),
        Expr::Lt { left, right } => Ok(format!(
            "({} < {})",
            emit_lean_expr(left)?,
            emit_lean_expr(right)?
        )),
        Expr::Le { left, right } => Ok(format!(
            "({} ≤ {})",
            emit_lean_expr(left)?,
            emit_lean_expr(right)?
        )),
        Expr::Gt { left, right } => Ok(format!(
            "({} > {})",
            emit_lean_expr(left)?,
            emit_lean_expr(right)?
        )),
        Expr::Ge { left, right } => Ok(format!(
            "({} ≥ {})",
            emit_lean_expr(left)?,
            emit_lean_expr(right)?
        )),
        Expr::Add { args } => {
            let rendered: Result<Vec<String>, String> = args.iter().map(emit_lean_expr).collect();
            Ok(format!("({})", rendered?.join(" + ")))
        }
        Expr::Sub { left, right } => Ok(format!(
            "({} - {})",
            emit_lean_expr(left)?,
            emit_lean_expr(right)?
        )),
        Expr::Mul { args } => {
            let rendered: Result<Vec<String>, String> = args.iter().map(emit_lean_expr).collect();
            Ok(format!("({})", rendered?.join(" * ")))
        }
        Expr::Div { left, right } => Ok(format!(
            "(Int.ediv {} {})",
            emit_lean_expr(left)?,
            emit_lean_expr(right)?
        )),
        Expr::Ite {
            cond,
            then_branch,
            else_branch,
        } => Ok(format!(
            "(if {} then {} else {})",
            emit_lean_expr(cond)?,
            emit_lean_expr(then_branch)?,
            emit_lean_expr(else_branch)?
        )),
        Expr::Forall { vars, body } => {
            let mut bindings = Vec::with_capacity(vars.len());
            for v in vars {
                bindings.push(format!(
                    "({} : {})",
                    escape_lean_ident(&v.name),
                    emit_lean_sort(&v.sort)?
                ));
            }
            Ok(format!("(∀ {}, {})", bindings.join(" "), emit_lean_expr(body)?))
        }
        Expr::Exists { vars, body } => {
            let mut out = emit_lean_expr(body)?;
            for v in vars.iter().rev() {
                out = format!(
                    "(∃ ({} : {}), {})",
                    escape_lean_ident(&v.name),
                    emit_lean_sort(&v.sort)?,
                    out
                );
            }
            Ok(out)
        }
    }
}

/// Check whether a document uses `Sort::Real` or `RealLit`, which is unsupported in Lean 4 core.
pub fn find_unsupported_reason(doc: &Document, exprs: &[&Expr]) -> Option<String> {
    for sym in &doc.symbols {
        if sym.return_sort == Sort::Real || sym.params.contains(&Sort::Real) {
            return Some(format!(
                "symbol '{}' uses Sort::Real, which requires Mathlib; standalone Lean 4 core backend supports Prop, Typed FOL, Enum, and Int",
                sym.name
            ));
        }
    }
    for def in &doc.definitions {
        if def.return_sort == Sort::Real || def.params.iter().any(|p| p.sort == Sort::Real) {
            return Some(format!(
                "definition '{}' uses Sort::Real, which requires Mathlib",
                def.name
            ));
        }
        if expr_uses_real(&def.body) {
            return Some(format!(
                "definition '{}' body contains Real arithmetic, which requires Mathlib",
                def.name
            ));
        }
    }
    for e in exprs {
        if expr_uses_real(e) {
            return Some(
                "formula contains Real arithmetic, which requires Mathlib; standalone Lean 4 core backend refuses unsound Float/Rat approximation".to_string(),
            );
        }
    }
    None
}

fn expr_uses_real(expr: &Expr) -> bool {
    match expr {
        Expr::RealLit { .. } => true,
        Expr::BoolLit { .. } | Expr::IntLit { .. } | Expr::EnumLit { .. } | Expr::Var { .. } => {
            false
        }
        Expr::App { args, .. } | Expr::And { args } | Expr::Or { args } | Expr::Add { args } | Expr::Mul { args } => {
            args.iter().any(expr_uses_real)
        }
        Expr::Not { arg } => expr_uses_real(arg),
        Expr::Implies {
            premise,
            conclusion,
        } => expr_uses_real(premise) || expr_uses_real(conclusion),
        Expr::Iff { left, right }
        | Expr::Eq { left, right }
        | Expr::Lt { left, right }
        | Expr::Le { left, right }
        | Expr::Gt { left, right }
        | Expr::Ge { left, right }
        | Expr::Sub { left, right }
        | Expr::Div { left, right } => expr_uses_real(left) || expr_uses_real(right),
        Expr::Ite {
            cond,
            then_branch,
            else_branch,
        } => expr_uses_real(cond) || expr_uses_real(then_branch) || expr_uses_real(else_branch),
        Expr::Forall { vars, body } | Expr::Exists { vars, body } => {
            vars.iter().any(|v| v.sort == Sort::Real) || expr_uses_real(body)
        }
    }
}

/// Compile a standalone Lean 4 module for a stance and target claims.
/// Never emits `sorry`; all theorems attempt automatic kernel proof via core tactics.
pub fn compile_lean4_script(
    doc: &Document,
    stance: &Stance,
    claim_ids: &[String],
) -> Result<String, BackendError> {
    let post_map = postulate_map(doc);
    let claims_by_id = claim_map(doc);

    let unique_adopted = dedup_preserve_order(&stance.adopted_postulates);
    let adopted_formulas = collect_postulate_formulas(&unique_adopted, &post_map)?;

    let mut target_claims = Vec::with_capacity(claim_ids.len());
    for cid in claim_ids {
        let claim = claims_by_id
            .get(cid.as_str())
            .ok_or_else(|| BackendError::invalid_reference(format!("unknown claim id '{cid}'")))?;
        target_claims.push(claim);
    }

    let mut all_exprs: Vec<&Expr> = adopted_formulas.iter().map(|(_, e)| e).collect();
    for c in &target_claims {
        all_exprs.push(&c.formula);
    }
    if let Some(reason) = find_unsupported_reason(doc, &all_exprs) {
        return Err(BackendError::new(BackendErrorKind::SolverProtocol, reason));
    }

    let mut out = String::new();
    out.push_str(&format!(
        "-- Generated by postulate-lang (IR v{})\n",
        doc.schema_version
    ));
    out.push_str(&format!("-- Document: {}\n", doc.title.replace('\n', " ")));
    out.push_str(&format!(
        "-- Stance: {} ({})\n",
        stance.id,
        stance.name.replace('\n', " ")
    ));
    out.push_str("-- Standalone Lean 4 core kernel verification (complete proofs, no axioms omitted)\n\n");
    out.push_str("open Classical\n\n");
    out.push_str("namespace PostulateLang\n");

    if !doc.sorts.is_empty() {
        out.push_str("\n-- Domain sorts (nonempty, matching SMT-LIB2 semantics)\n");
        for sort_decl in &doc.sorts {
            let sname = escape_lean_ident(&sort_decl.name);
            let ne_name = escape_lean_ident(&format!("__pl_nonempty_{}", sort_decl.name));
            out.push_str(&format!("axiom {sname} : Type\n"));
            out.push_str(&format!("axiom {ne_name} : Nonempty {sname}\n"));
        }
    }

    if !doc.enums.is_empty() {
        out.push_str("\n-- Finite enum sorts\n");
        for enum_decl in &doc.enums {
            out.push_str(&format!(
                "inductive {} where\n",
                escape_lean_ident(&enum_decl.name)
            ));
            for v in &enum_decl.variants {
                out.push_str(&format!("  | {}\n", escape_lean_ident(v)));
            }
            out.push_str("deriving DecidableEq\n");
        }
    }

    if !doc.symbols.is_empty() {
        out.push_str("\n-- Primitive symbols\n");
        for sym in &doc.symbols {
            let mut ty_parts = Vec::with_capacity(sym.params.len() + 1);
            for p in &sym.params {
                ty_parts.push(
                    emit_lean_sort(p).map_err(BackendError::solver_protocol)?,
                );
            }
            ty_parts.push(
                emit_lean_sort(&sym.return_sort).map_err(BackendError::solver_protocol)?,
            );
            out.push_str(&format!(
                "axiom {} : {}\n",
                escape_lean_ident(&sym.name),
                ty_parts.join(" → ")
            ));
        }
    }

    let ordered_defs = topological_sort_definitions(&doc.definitions);
    if !ordered_defs.is_empty() {
        out.push_str("\n-- Conservative definitions (topologically ordered)\n");
        for def in &ordered_defs {
            let mut params_str = String::new();
            for p in &def.params {
                let psort = emit_lean_sort(&p.sort).map_err(BackendError::solver_protocol)?;
                params_str.push_str(&format!(" ({} : {psort})", escape_lean_ident(&p.name)));
            }
            let rsort = emit_lean_sort(&def.return_sort).map_err(BackendError::solver_protocol)?;
            let body = emit_lean_expr(&def.body).map_err(BackendError::solver_protocol)?;
            out.push_str(&format!(
                "noncomputable def {}{params_str} : {rsort} := {body}\n",
                escape_lean_ident(&def.name)
            ));
        }
    }

    let def_names: Vec<String> = ordered_defs
        .iter()
        .map(|d| escape_lean_ident(&d.name))
        .collect();

    if !target_claims.is_empty() {
        out.push_str("\n-- Claim theorems\n");
        for claim in &target_claims {
            let thm_name = escape_lean_ident(&format!("claim_{}", claim.id));
            out.push_str(&format!("theorem {thm_name}\n"));
            for (pid, pexpr) in &adopted_formulas {
                let hyp_name = escape_lean_ident(&format!("h_{pid}"));
                let pstr = emit_lean_expr(pexpr).map_err(BackendError::solver_protocol)?;
                out.push_str(&format!("  ({hyp_name} : {pstr})\n"));
            }
            let goal = emit_lean_expr(&claim.formula).map_err(BackendError::solver_protocol)?;
            out.push_str(&format!("  : {goal} := by\n"));
            if !def_names.is_empty() {
                out.push_str(&format!("  try dsimp only [{}] at *\n", def_names.join(", ")));
            }
            out.push_str("  first | grind | omega | (simp_all; try omega; try grind)\n\n");
        }
    }

    out.push_str("end PostulateLang\n");
    Ok(out)
}

/// Generate a standalone Lean 4 file for auditing/proving a stance (and optional single claim).
pub fn dump_stance_lean4(
    doc: &Document,
    stance_id: &str,
    claim_id: Option<&str>,
) -> Result<String, BackendError> {
    let stance = doc
        .stances
        .iter()
        .find(|s| s.id == stance_id)
        .ok_or_else(|| {
            BackendError::invalid_reference(format!("unknown stance id '{stance_id}'"))
        })?;

    let claim_ids: Vec<String> = match claim_id {
        Some(cid) => vec![cid.to_string()],
        None => stance.claims.clone(),
    };

    compile_lean4_script(doc, stance, &claim_ids)
}

/// Verify all claims of a stance (or all stances) using the Lean 4 kernel.
pub fn prove_document_lean4(
    doc: &Document,
    stance_id: Option<&str>,
    config: &LeanConfig,
) -> Result<ProofReport, BackendError> {
    let target_stances: Vec<&Stance> = match stance_id {
        Some(id) => {
            let found = doc
                .stances
                .iter()
                .find(|s| s.id == id)
                .ok_or_else(|| BackendError::invalid_reference(format!("unknown stance id '{id}'")))?;
            vec![found]
        }
        None => doc.stances.iter().collect(),
    };

    let post_map = postulate_map(doc);
    let claims_by_id = claim_map(doc);
    let mut stance_reports = Vec::with_capacity(target_stances.len());

    for stance in target_stances {
        let unique_adopted = dedup_preserve_order(&stance.adopted_postulates);
        let adopted_formulas = collect_postulate_formulas(&unique_adopted, &post_map)?;

        let mut claim_reports = Vec::with_capacity(stance.claims.len());
        for cid in &stance.claims {
            let claim = claims_by_id.get(cid.as_str()).ok_or_else(|| {
                BackendError::invalid_reference(format!(
                    "unknown claim id '{cid}' in stance '{}'",
                    stance.id
                ))
            })?;

            let mut exprs: Vec<&Expr> = adopted_formulas.iter().map(|(_, e)| e).collect();
            exprs.push(&claim.formula);

            let status = if let Some(reason) = find_unsupported_reason(doc, &exprs) {
                KernelProofStatus::UnsupportedFragment { reason }
            } else {
                let script = compile_lean4_script(doc, stance, std::slice::from_ref(cid))?;
                run_lean_checker(&script, config)?
            };

            claim_reports.push(ClaimProofReport {
                claim_id: claim.id.clone(),
                natural_text: claim.natural_text.clone(),
                status,
            });
        }

        stance_reports.push(StanceProofReport {
            stance_id: stance.id.clone(),
            stance_name: stance.name.clone(),
            adopted_postulates: unique_adopted,
            claims: claim_reports,
        });
    }

    Ok(ProofReport {
        schema_version: doc.schema_version.clone(),
        title: doc.title.clone(),
        backend: "lean4".to_string(),
        stances: stance_reports,
    })
}

fn find_lean_candidates(config: &LeanConfig) -> Vec<String> {
    if let Some(ref explicit) = config.binary_path {
        return vec![explicit.clone()];
    }
    let mut candidates = vec!["lean".to_string()];
    if let Ok(home) = std::env::var("USERPROFILE").or_else(|_| std::env::var("HOME")) {
        let elan_lean = if cfg!(windows) {
            format!(r"{home}\.elan\bin\lean.exe")
        } else {
            format!("{home}/.elan/bin/lean")
        };
        if Path::new(&elan_lean).exists() {
            candidates.push(elan_lean);
        }
    }
    candidates
}

fn run_lean_checker(script: &str, config: &LeanConfig) -> Result<KernelProofStatus, BackendError> {
    let seq = TEMP_COUNTER.fetch_add(1, Ordering::Relaxed);
    let temp_path = std::env::temp_dir().join(format!(
        "postulate_lean4_{}_{seq}.lean",
        std::process::id()
    ));

    fs::write(&temp_path, script).map_err(|e| {
        BackendError::solver_protocol(format!(
            "failed to write temporary Lean 4 file {}: {e}",
            temp_path.display()
        ))
    })?;

    let candidates = find_lean_candidates(config);
    let mut last_spawn_err: Option<String> = None;
    let mut output_opt = None;

    for bin in &candidates {
        match Command::new(bin)
            .arg(&temp_path)
            .stdin(Stdio::null())
            .stdout(Stdio::piped())
            .stderr(Stdio::piped())
            .output()
        {
            Ok(out) => {
                output_opt = Some(out);
                break;
            }
            Err(e) => {
                last_spawn_err = Some(format!("failed to spawn Lean 4 binary '{bin}': {e}"));
            }
        }
    }

    let _ = fs::remove_file(&temp_path);

    let output = match output_opt {
        Some(out) => out,
        None => {
            return Err(BackendError::solver_unavailable(
                last_spawn_err.unwrap_or_else(|| "no lean binary candidate available".to_string()),
            ));
        }
    };

    if output.status.success() {
        let stdout = String::from_utf8_lossy(&output.stdout);
        let stderr = String::from_utf8_lossy(&output.stderr);
        if stdout.contains("declaration uses 'sorry'") || stderr.contains("declaration uses 'sorry'")
        {
            return Err(BackendError::solver_protocol(
                "Lean 4 reported 'sorry' usage; refusing unverified proof",
            ));
        }
        Ok(KernelProofStatus::KernelVerified)
    } else {
        let stdout = String::from_utf8_lossy(&output.stdout).trim().to_string();
        let stderr = String::from_utf8_lossy(&output.stderr).trim().to_string();
        let combined = match (stdout.is_empty(), stderr.is_empty()) {
            (false, false) => format!("{stdout}\n{stderr}"),
            (false, true) => stdout,
            (true, false) => stderr,
            (true, true) => format!("lean exited with status {}", output.status),
        };
        Ok(KernelProofStatus::UnverifiedByKernel { reason: combined })
    }
}
