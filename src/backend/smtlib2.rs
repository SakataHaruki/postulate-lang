use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};
use std::io::{BufRead, BufReader, Write};
use std::path::Path;
use std::process::{Command, Stdio};

use crate::backend::{
    BackendError, CheckSatOutcome, ModelAssignment, SolverConfig, SolverKind, SolverModel,
    reconcile_cross_check,
};
use crate::ir::{Definition, Document, Expr, Sort};

/// A single assertion tracked by an application-level label (e.g., postulate ID).
#[derive(Debug, Clone)]
pub struct NamedAssertion {
    /// Original identifier (e.g., postulate ID or step ID). None for unnamed goal negations.
    pub label: Option<String>,
    /// Formula to assert.
    pub expr: Expr,
}

/// Options controlling generated SMT-LIB2 header/footer.
#[derive(Debug, Clone, Copy)]
pub struct ScriptOptions {
    pub produce_models: bool,
    pub produce_unsat_cores: bool,
    pub include_check_sat: bool,
}

impl Default for ScriptOptions {
    fn default() -> Self {
        Self {
            produce_models: true,
            produce_unsat_cores: true,
            include_check_sat: true,
        }
    }
}

/// SMT-LIB2 reserved words and built-in symbols that must be pipe-quoted if used as identifiers.
const SMT_RESERVED: &[&str] = &[
    "BINARY",
    "DECIMAL",
    "HEXADECIMAL",
    "NUMERAL",
    "STRING",
    "_",
    "!",
    "as",
    "let",
    "exists",
    "forall",
    "match",
    "par",
    "assert",
    "check-sat",
    "check-sat-assuming",
    "declare-const",
    "declare-datatype",
    "declare-datatypes",
    "declare-fun",
    "declare-sort",
    "define-fun",
    "define-fun-rec",
    "define-sort",
    "echo",
    "exit",
    "get-assertions",
    "get-assignment",
    "get-info",
    "get-model",
    "get-option",
    "get-proof",
    "get-unsat-assumptions",
    "get-unsat-core",
    "get-value",
    "pop",
    "push",
    "reset",
    "reset-assertions",
    "set-info",
    "set-logic",
    "set-option",
    "true",
    "false",
    "and",
    "or",
    "not",
    "xor",
    "ite",
    "distinct",
    "Bool",
    "Int",
    "Real",
];

fn is_simple_symbol_char(c: char) -> bool {
    c.is_ascii_alphanumeric()
        || matches!(
            c,
            '~' | '!' | '@' | '$' | '%' | '^' | '&' | '*' | '_' | '-' | '+' | '=' | '<' | '>' | '.' | '?' | '/'
        )
}

/// Format an identifier safely as an SMT-LIB2 symbol.
pub fn escape_symbol(name: &str) -> String {
    let valid_simple = !name.is_empty()
        && !name.starts_with(|c: char| c.is_ascii_digit())
        && name.chars().all(is_simple_symbol_char)
        && !SMT_RESERVED.contains(&name);

    if valid_simple {
        name.to_string()
    } else {
        let sanitized = name.replace(['|', '\\'], "_");
        format!("|{sanitized}|")
    }
}

/// Format an enum variant constructor as a collision-free SMT-LIB2 symbol.
pub fn escape_enum_variant(sort: &str, variant: &str) -> String {
    escape_symbol(&format!("{sort}::{variant}"))
}

/// Render an IR `Sort` into SMT-LIB2 syntax.
pub fn emit_sort(sort: &Sort) -> String {
    match sort {
        Sort::Bool => "Bool".to_string(),
        Sort::Int => "Int".to_string(),
        Sort::Real => "Real".to_string(),
        Sort::Domain { name } | Sort::Enum { name } => escape_symbol(name),
    }
}

#[derive(Debug, Default, Clone)]
struct EmitContext<'a> {
    symbol_sorts: HashMap<&'a str, Sort>,
    var_sorts: HashMap<&'a str, Sort>,
}

impl<'a> EmitContext<'a> {
    fn from_document(doc: &'a Document) -> Self {
        let mut symbol_sorts = HashMap::new();
        for sym in &doc.symbols {
            symbol_sorts.insert(sym.name.as_str(), sym.return_sort.clone());
        }
        for def in &doc.definitions {
            symbol_sorts.insert(def.name.as_str(), def.return_sort.clone());
        }
        Self {
            symbol_sorts,
            var_sorts: HashMap::new(),
        }
    }

    fn with_vars(&self, params: &'a [crate::ir::TypedParam]) -> Self {
        let mut next = self.clone();
        for p in params {
            next.var_sorts.insert(p.name.as_str(), p.sort.clone());
        }
        next
    }
}

fn infer_sort(expr: &Expr, ctx: &EmitContext<'_>) -> Option<Sort> {
    match expr {
        Expr::BoolLit { .. }
        | Expr::Not { .. }
        | Expr::And { .. }
        | Expr::Or { .. }
        | Expr::Implies { .. }
        | Expr::Iff { .. }
        | Expr::Eq { .. }
        | Expr::Lt { .. }
        | Expr::Le { .. }
        | Expr::Gt { .. }
        | Expr::Ge { .. }
        | Expr::Forall { .. }
        | Expr::Exists { .. } => Some(Sort::Bool),
        Expr::IntLit { .. } => Some(Sort::Int),
        Expr::RealLit { .. } => Some(Sort::Real),
        Expr::EnumLit { sort, .. } => Some(Sort::Enum { name: sort.clone() }),
        Expr::Var { name } => ctx.var_sorts.get(name.as_str()).cloned(),
        Expr::App { symbol, .. } => ctx.symbol_sorts.get(symbol.as_str()).cloned(),
        Expr::Add { args } | Expr::Mul { args } => {
            args.iter().find_map(|a| infer_sort(a, ctx))
        }
        Expr::Sub { left, right } | Expr::Div { left, right } => {
            infer_sort(left, ctx).or_else(|| infer_sort(right, ctx))
        }
        Expr::Ite {
            then_branch,
            else_branch,
            ..
        } => infer_sort(then_branch, ctx).or_else(|| infer_sort(else_branch, ctx)),
    }
}

/// Render an IR `Expr` into SMT-LIB2 syntax (without document symbol context).
pub fn emit_expr(expr: &Expr) -> String {
    emit_expr_with_ctx(expr, &EmitContext::default())
}

fn emit_expr_with_ctx(expr: &Expr, ctx: &EmitContext<'_>) -> String {
    match expr {
        Expr::BoolLit { value } => {
            if *value {
                "true".to_string()
            } else {
                "false".to_string()
            }
        }
        Expr::IntLit { value } => {
            if *value < 0 {
                // Avoid overflow on i64::MIN by formatting via i128.
                let abs = (*value as i128).unsigned_abs();
                format!("(- {abs})")
            } else {
                value.to_string()
            }
        }
        Expr::RealLit { value } => {
            let neg = *value < 0.0;
            let abs = value.abs();
            let s = format_real_positive(abs);
            if neg {
                format!("(- {s})")
            } else {
                s
            }
        }
        Expr::EnumLit { sort, variant } => escape_enum_variant(sort, variant),
        Expr::Var { name } => escape_symbol(name),
        Expr::App { symbol, args } => {
            let sym = escape_symbol(symbol);
            if args.is_empty() {
                sym
            } else {
                let rendered: Vec<String> =
                    args.iter().map(|a| emit_expr_with_ctx(a, ctx)).collect();
                format!("({sym} {})", rendered.join(" "))
            }
        }
        Expr::Not { arg } => format!("(not {})", emit_expr_with_ctx(arg, ctx)),
        Expr::And { args } => {
            if args.len() == 1 {
                emit_expr_with_ctx(&args[0], ctx)
            } else {
                let rendered: Vec<String> =
                    args.iter().map(|a| emit_expr_with_ctx(a, ctx)).collect();
                format!("(and {})", rendered.join(" "))
            }
        }
        Expr::Or { args } => {
            if args.len() == 1 {
                emit_expr_with_ctx(&args[0], ctx)
            } else {
                let rendered: Vec<String> =
                    args.iter().map(|a| emit_expr_with_ctx(a, ctx)).collect();
                format!("(or {})", rendered.join(" "))
            }
        }
        Expr::Implies {
            premise,
            conclusion,
        } => format!(
            "(=> {} {})",
            emit_expr_with_ctx(premise, ctx),
            emit_expr_with_ctx(conclusion, ctx)
        ),
        Expr::Iff { left, right } | Expr::Eq { left, right } => {
            format!(
                "(= {} {})",
                emit_expr_with_ctx(left, ctx),
                emit_expr_with_ctx(right, ctx)
            )
        }
        Expr::Lt { left, right } => format!(
            "(< {} {})",
            emit_expr_with_ctx(left, ctx),
            emit_expr_with_ctx(right, ctx)
        ),
        Expr::Le { left, right } => format!(
            "(<= {} {})",
            emit_expr_with_ctx(left, ctx),
            emit_expr_with_ctx(right, ctx)
        ),
        Expr::Gt { left, right } => format!(
            "(> {} {})",
            emit_expr_with_ctx(left, ctx),
            emit_expr_with_ctx(right, ctx)
        ),
        Expr::Ge { left, right } => format!(
            "(>= {} {})",
            emit_expr_with_ctx(left, ctx),
            emit_expr_with_ctx(right, ctx)
        ),
        Expr::Add { args } => {
            let rendered: Vec<String> = args.iter().map(|a| emit_expr_with_ctx(a, ctx)).collect();
            format!("(+ {})", rendered.join(" "))
        }
        Expr::Sub { left, right } => format!(
            "(- {} {})",
            emit_expr_with_ctx(left, ctx),
            emit_expr_with_ctx(right, ctx)
        ),
        Expr::Mul { args } => {
            let rendered: Vec<String> = args.iter().map(|a| emit_expr_with_ctx(a, ctx)).collect();
            format!("(* {})", rendered.join(" "))
        }
        Expr::Div { left, right } => {
            let op = match infer_sort(left, ctx).or_else(|| infer_sort(right, ctx)) {
                Some(Sort::Int) => "div",
                _ => "/",
            };
            format!(
                "({op} {} {})",
                emit_expr_with_ctx(left, ctx),
                emit_expr_with_ctx(right, ctx)
            )
        }
        Expr::Ite {
            cond,
            then_branch,
            else_branch,
        } => format!(
            "(ite {} {} {})",
            emit_expr_with_ctx(cond, ctx),
            emit_expr_with_ctx(then_branch, ctx),
            emit_expr_with_ctx(else_branch, ctx)
        ),
        Expr::Forall { vars, body } => {
            let inner_ctx = ctx.with_vars(vars);
            let bindings: Vec<String> = vars
                .iter()
                .map(|v| format!("({} {})", escape_symbol(&v.name), emit_sort(&v.sort)))
                .collect();
            format!(
                "(forall ({}) {})",
                bindings.join(" "),
                emit_expr_with_ctx(body, &inner_ctx)
            )
        }
        Expr::Exists { vars, body } => {
            let inner_ctx = ctx.with_vars(vars);
            let bindings: Vec<String> = vars
                .iter()
                .map(|v| format!("({} {})", escape_symbol(&v.name), emit_sort(&v.sort)))
                .collect();
            format!(
                "(exists ({}) {})",
                bindings.join(" "),
                emit_expr_with_ctx(body, &inner_ctx)
            )
        }
    }
}

fn format_real_positive(abs: f64) -> String {
    let s = format!("{abs}");
    if s.contains('.') {
        s
    } else if let Some((mantissa, exp)) = s.split_once('e') {
        let exp_val: i32 = exp.parse().unwrap_or(0);
        if exp_val >= 0 {
            format!("{abs:.1}")
        } else {
            // Convert scientific notation into decimal string for SMT-LIB2 compatibility.
            let digits = mantissa.replace('.', "");
            let shift = (-exp_val) as usize;
            format!("0.{}{}", "0".repeat(shift.saturating_sub(1)), digits)
        }
    } else {
        format!("{s}.0")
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

/// Topologically sort definitions so that every definition appears after any definitions it references.
pub fn topological_sort_definitions(defs: &[Definition]) -> Vec<&Definition> {
    let def_map: BTreeMap<&str, &Definition> = defs.iter().map(|d| (d.name.as_str(), d)).collect();
    let mut visited: HashSet<&str> = HashSet::new();
    let mut ordered: Vec<&Definition> = Vec::with_capacity(defs.len());

    fn visit<'a>(
        name: &'a str,
        def_map: &BTreeMap<&'a str, &'a Definition>,
        visited: &mut HashSet<&'a str>,
        ordered: &mut Vec<&'a Definition>,
    ) {
        if !visited.insert(name) {
            return;
        }
        if let Some(def) = def_map.get(name) {
            let mut called = BTreeSet::new();
            collect_called_symbols(&def.body, &mut called);
            for dep in called {
                if def_map.contains_key(dep) {
                    visit(dep, def_map, visited, ordered);
                }
            }
            ordered.push(*def);
        }
    }

    for def in defs {
        visit(def.name.as_str(), &def_map, &mut visited, &mut ordered);
    }

    ordered
}

/// Result of compiling an IR document + assertions into an SMT-LIB2 script.
pub struct CompiledScript {
    pub script: String,
    /// Mapping from internal SMT-LIB2 `:named` label back to application label (e.g., postulate ID).
    pub name_to_label: HashMap<String, String>,
}

/// Compile a validated IR document and a list of assertions into an SMT-LIB2 script.
pub fn compile_script(
    doc: &Document,
    assertions: &[NamedAssertion],
    options: ScriptOptions,
) -> CompiledScript {
    let mut out = String::new();
    out.push_str(&format!(
        "; Generated by postulate-lang (IR v{})\n",
        doc.schema_version
    ));
    out.push_str(&format!("; Document: {}\n", doc.title.replace('\n', " ")));
    out.push_str("(set-logic ALL)\n");
    if options.produce_models {
        out.push_str("(set-option :produce-models true)\n");
    }
    if options.produce_unsat_cores {
        out.push_str("(set-option :produce-unsat-cores true)\n");
    }

    if !doc.sorts.is_empty() {
        out.push_str("\n; Domain sorts\n");
        for sort_decl in &doc.sorts {
            out.push_str(&format!(
                "(declare-sort {} 0)\n",
                escape_symbol(&sort_decl.name)
            ));
        }
    }

    if !doc.enums.is_empty() {
        out.push_str("\n; Finite enum sorts\n");
        for enum_decl in &doc.enums {
            let ctors: Vec<String> = enum_decl
                .variants
                .iter()
                .map(|v| format!("({})", escape_enum_variant(&enum_decl.name, v)))
                .collect();
            out.push_str(&format!(
                "(declare-datatype {} ({}))\n",
                escape_symbol(&enum_decl.name),
                ctors.join(" ")
            ));
        }
    }

    let base_ctx = EmitContext::from_document(doc);

    if !doc.symbols.is_empty() {
        out.push_str("\n; Primitive symbols\n");
        for sym in &doc.symbols {
            let params: Vec<String> = sym.params.iter().map(emit_sort).collect();
            out.push_str(&format!(
                "(declare-fun {} ({}) {})\n",
                escape_symbol(&sym.name),
                params.join(" "),
                emit_sort(&sym.return_sort)
            ));
        }
    }

    if !doc.definitions.is_empty() {
        out.push_str("\n; Conservative definitions (topologically ordered)\n");
        for def in topological_sort_definitions(&doc.definitions) {
            let def_ctx = base_ctx.with_vars(&def.params);
            let params: Vec<String> = def
                .params
                .iter()
                .map(|p| format!("({} {})", escape_symbol(&p.name), emit_sort(&p.sort)))
                .collect();
            out.push_str(&format!(
                "(define-fun {} ({}) {} {})\n",
                escape_symbol(&def.name),
                params.join(" "),
                emit_sort(&def.return_sort),
                emit_expr_with_ctx(&def.body, &def_ctx)
            ));
        }
    }

    let mut name_to_label: HashMap<String, String> = HashMap::new();
    if !assertions.is_empty() {
        out.push_str("\n; Assertions\n");
        for (idx, assertion) in assertions.iter().enumerate() {
            let rendered = emit_expr_with_ctx(&assertion.expr, &base_ctx);
            if options.produce_unsat_cores
                && let Some(ref label) = assertion.label
            {
                let smt_name = format!("__pl_assert_{idx}");
                name_to_label.insert(smt_name.clone(), label.clone());
                out.push_str(&format!(
                    "; label: {}\n(assert (! {} :named {}))\n",
                    label.replace('\n', " "),
                    rendered,
                    smt_name
                ));
            } else {
                if let Some(ref label) = assertion.label {
                    out.push_str(&format!("; label: {}\n", label.replace('\n', " ")));
                }
                out.push_str(&format!("(assert {rendered})\n"));
            }
        }
    }

    if options.include_check_sat {
        out.push_str("\n(check-sat)\n");
    }

    CompiledScript {
        script: out,
        name_to_label,
    }
}

fn spawn_solver(config: &SolverConfig) -> Result<std::process::Child, BackendError> {
    let mut candidates: Vec<String> = Vec::new();
    if let Some(ref explicit) = config.binary_path {
        candidates.push(explicit.clone());
    } else {
        match config.solver {
            SolverKind::Z3 => {
                candidates.push("z3".to_string());
                if cfg!(windows) && Path::new(r"C:\msys64\ucrt64\bin\z3.exe").exists() {
                    candidates.push(r"C:\msys64\ucrt64\bin\z3.exe".to_string());
                }
            }
            SolverKind::Cvc5 => {
                candidates.push("cvc5".to_string());
                if cfg!(windows) && Path::new(r"C:\msys64\ucrt64\bin\cvc5.exe").exists() {
                    candidates.push(r"C:\msys64\ucrt64\bin\cvc5.exe".to_string());
                }
            }
        }
    }

    let mut last_err = None;
    for bin in &candidates {
        let mut cmd = Command::new(bin);
        match config.solver {
            SolverKind::Z3 => {
                cmd.arg("-in").arg(format!("-t:{}", config.timeout_ms));
            }
            SolverKind::Cvc5 => {
                cmd.arg("--lang")
                    .arg("smt2")
                    .arg("--incremental")
                    .arg(format!("--tlimit={}", config.timeout_ms));
            }
        }
        cmd.stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::piped());

        match cmd.spawn() {
            Ok(child) => return Ok(child),
            Err(e) => {
                last_err = Some(format!("failed to spawn '{}': {e}", bin));
            }
        }
    }

    Err(BackendError::solver_unavailable(last_err.unwrap_or_else(
        || "no solver binary candidate available".to_string(),
    )))
}

/// Execute a single SMT-LIB2 `check-sat` query against the configured external solver
/// (and its counterpart solver when `config.cross_check` is enabled).
pub fn run_query(
    doc: &Document,
    assertions: &[NamedAssertion],
    config: &SolverConfig,
    want_model: bool,
    want_unsat_core: bool,
) -> Result<CheckSatOutcome, BackendError> {
    let compiled = compile_script(
        doc,
        assertions,
        ScriptOptions {
            produce_models: want_model,
            produce_unsat_cores: want_unsat_core,
            include_check_sat: true,
        },
    );

    let primary_outcome =
        run_single_solver_query(&compiled, config, want_model, want_unsat_core)?;

    if !config.cross_check {
        return Ok(primary_outcome);
    }

    let secondary_kind = config.solver.counterpart();
    let secondary_config = SolverConfig {
        solver: secondary_kind,
        timeout_ms: config.timeout_ms,
        binary_path: config.secondary_binary_path.clone(),
        cross_check: false,
        secondary_binary_path: None,
        all_cores: false,
        max_cores: config.max_cores,
    };

    let secondary_outcome =
        run_single_solver_query(&compiled, &secondary_config, want_model, want_unsat_core)?;

    reconcile_cross_check(
        config.solver,
        primary_outcome,
        secondary_kind,
        secondary_outcome,
    )
}

fn run_single_solver_query(
    compiled: &CompiledScript,
    config: &SolverConfig,
    want_model: bool,
    want_unsat_core: bool,
) -> Result<CheckSatOutcome, BackendError> {
    let mut child = spawn_solver(config)?;
    let mut stdin = child
        .stdin
        .take()
        .ok_or_else(|| BackendError::solver_protocol("failed to open solver stdin"))?;
    let stdout = child
        .stdout
        .take()
        .ok_or_else(|| BackendError::solver_protocol("failed to open solver stdout"))?;
    let mut reader = BufReader::new(stdout);

    stdin
        .write_all(compiled.script.as_bytes())
        .and_then(|_| stdin.flush())
        .map_err(|e| {
            BackendError::solver_protocol(format!("failed to write SMT-LIB2 script to solver: {e}"))
        })?;

    let status_sexp = read_sexp(&mut reader)?;
    let status = status_sexp.trim();

    let outcome = match status {
        "sat" => {
            let model = if want_model {
                stdin
                    .write_all(b"(get-model)\n")
                    .and_then(|_| stdin.flush())
                    .map_err(|e| {
                        BackendError::solver_protocol(format!(
                            "failed to request model from solver: {e}"
                        ))
                    })?;
                let raw_model = read_sexp(&mut reader)?;
                let assignments = parse_model_assignments(&raw_model);
                Some(SolverModel {
                    assignments,
                    raw_model: raw_model.trim().to_string(),
                })
            } else {
                None
            };
            CheckSatOutcome::Sat(model)
        }
        "unsat" => {
            let core = if want_unsat_core {
                stdin
                    .write_all(b"(get-unsat-core)\n")
                    .and_then(|_| stdin.flush())
                    .map_err(|e| {
                        BackendError::solver_protocol(format!(
                            "failed to request unsat core from solver: {e}"
                        ))
                    })?;
                let raw_core = read_sexp(&mut reader)?;
                parse_unsat_core(&raw_core, &compiled.name_to_label)
            } else {
                Vec::new()
            };
            CheckSatOutcome::Unsat(core)
        }
        "unknown" => {
            stdin
                .write_all(b"(get-info :reason-unknown)\n")
                .and_then(|_| stdin.flush())
                .map_err(|e| {
                    BackendError::solver_protocol(format!(
                        "failed to request reason-unknown from solver: {e}"
                    ))
                })?;
            let raw_reason = read_sexp(&mut reader)?;
            let reason = parse_reason_unknown(&raw_reason);
            CheckSatOutcome::Unknown(reason)
        }
        other => {
            let _ = stdin.write_all(b"(exit)\n");
            let _ = stdin.flush();
            drop(stdin);
            let _ = child.wait();
            return Err(BackendError::solver_protocol(format!(
                "unexpected solver response to check-sat: {other}"
            )));
        }
    };

    let _ = stdin.write_all(b"(exit)\n");
    let _ = stdin.flush();
    drop(stdin);
    let _ = child.wait();

    Ok(outcome)
}

/// Read one complete SMT-LIB2 S-expression (atom or balanced parenthesized list) from `reader`.
fn read_sexp<R: BufRead>(reader: &mut R) -> Result<String, BackendError> {
    let mut buf = String::new();
    let mut depth: i32 = 0;
    let mut started = false;
    let mut in_string = false;
    let mut in_quoted_sym = false;

    loop {
        let mut line = String::new();
        let n = reader.read_line(&mut line).map_err(|e| {
            BackendError::solver_protocol(format!("failed to read solver stdout: {e}"))
        })?;
        if n == 0 {
            if started {
                return Ok(buf);
            }
            return Err(BackendError::solver_protocol(
                "unexpected EOF while waiting for solver response",
            ));
        }

        let mut chars = line.chars().peekable();
        while let Some(c) = chars.next() {
            if in_string {
                buf.push(c);
                if c == '"' {
                    if chars.peek() == Some(&'"') {
                        buf.push(chars.next().unwrap());
                    } else {
                        in_string = false;
                    }
                }
                continue;
            }
            if in_quoted_sym {
                buf.push(c);
                if c == '|' {
                    in_quoted_sym = false;
                }
                continue;
            }
            if c == ';' {
                // Rest of line is a comment.
                break;
            }
            if !started {
                if c.is_whitespace() {
                    continue;
                }
                started = true;
            }
            buf.push(c);
            match c {
                '"' => in_string = true,
                '|' => in_quoted_sym = true,
                '(' => depth += 1,
                ')' => depth -= 1,
                _ => {}
            }
        }
        if started {
            buf.push('\n');
        }
        if started && depth <= 0 && !in_string && !in_quoted_sym {
            return Ok(buf);
        }
    }
}

/// Simple S-expression AST for parsing solver outputs (`get-model`, `get-unsat-core`, `get-info`).
#[derive(Debug, Clone, PartialEq, Eq)]
enum SExpr {
    Atom(String),
    List(Vec<SExpr>),
}

impl SExpr {
    fn render(&self) -> String {
        match self {
            SExpr::Atom(s) => s.clone(),
            SExpr::List(items) => {
                let parts: Vec<String> = items.iter().map(SExpr::render).collect();
                format!("({})", parts.join(" "))
            }
        }
    }
}

fn tokenize_sexp(input: &str) -> Vec<String> {
    let mut tokens = Vec::new();
    let mut chars = input.chars().peekable();
    while let Some(&c) = chars.peek() {
        if c.is_whitespace() {
            chars.next();
        } else if c == ';' {
            for ch in chars.by_ref() {
                if ch == '\n' {
                    break;
                }
            }
        } else if c == '(' || c == ')' {
            tokens.push(c.to_string());
            chars.next();
        } else if c == '"' {
            let mut s = String::new();
            s.push(chars.next().unwrap());
            while let Some(ch) = chars.next() {
                s.push(ch);
                if ch == '"' {
                    if chars.peek() == Some(&'"') {
                        s.push(chars.next().unwrap());
                    } else {
                        break;
                    }
                }
            }
            tokens.push(s);
        } else if c == '|' {
            let mut s = String::new();
            s.push(chars.next().unwrap());
            for ch in chars.by_ref() {
                s.push(ch);
                if ch == '|' {
                    break;
                }
            }
            tokens.push(s);
        } else {
            let mut s = String::new();
            while let Some(&ch) = chars.peek() {
                if ch.is_whitespace() || ch == '(' || ch == ')' || ch == ';' {
                    break;
                }
                s.push(ch);
                chars.next();
            }
            tokens.push(s);
        }
    }
    tokens
}

fn parse_sexp(input: &str) -> Option<SExpr> {
    let tokens = tokenize_sexp(input);
    let mut idx = 0;
    parse_sexp_at(&tokens, &mut idx)
}

fn parse_sexp_at(tokens: &[String], idx: &mut usize) -> Option<SExpr> {
    let tok = tokens.get(*idx)?;
    *idx += 1;
    if tok == "(" {
        let mut items = Vec::new();
        while let Some(next) = tokens.get(*idx) {
            if next == ")" {
                *idx += 1;
                return Some(SExpr::List(items));
            }
            items.push(parse_sexp_at(tokens, idx)?);
        }
        Some(SExpr::List(items))
    } else if tok == ")" {
        None
    } else {
        Some(SExpr::Atom(tok.clone()))
    }
}

fn unquote_symbol(sym: &str) -> String {
    if sym.len() >= 2 && sym.starts_with('|') && sym.ends_with('|') {
        sym[1..sym.len() - 1].to_string()
    } else {
        sym.to_string()
    }
}

fn parse_unsat_core(raw: &str, name_to_label: &HashMap<String, String>) -> Vec<String> {
    let mut result = Vec::new();
    let mut seen = HashSet::new();
    if let Some(SExpr::List(items)) = parse_sexp(raw) {
        for item in items {
            if let SExpr::Atom(sym) = item {
                let key = unquote_symbol(&sym);
                if let Some(label) = name_to_label.get(&key)
                    && seen.insert(label.clone())
                {
                    result.push(label.clone());
                }
            }
        }
    }
    result
}

fn parse_reason_unknown(raw: &str) -> String {
    if let Some(SExpr::List(items)) = parse_sexp(raw)
        && items.len() >= 2
        && let SExpr::Atom(ref key) = items[0]
        && key == ":reason-unknown"
    {
        return items[1].render().trim_matches('"').to_string();
    }
    raw.trim().to_string()
}

fn parse_model_assignments(raw: &str) -> Vec<ModelAssignment> {
    let mut assignments = Vec::new();
    let Some(SExpr::List(mut items)) = parse_sexp(raw) else {
        return assignments;
    };

    // Older SMT-LIB2 solvers wrap the model in `(model (define-fun ...) ...)`.
    if let Some(SExpr::Atom(first)) = items.first()
        && first == "model"
    {
        items.remove(0);
    }

    for item in items {
        let SExpr::List(parts) = item else {
            continue;
        };
        if parts.len() != 5 {
            continue;
        }
        let SExpr::Atom(ref head) = parts[0] else {
            continue;
        };
        if head != "define-fun" {
            continue;
        }
        let SExpr::Atom(ref sym) = parts[1] else {
            continue;
        };
        let SExpr::List(ref param_nodes) = parts[2] else {
            continue;
        };

        let sym_name = unquote_symbol(sym);
        // Filter out internal `:named` assertion tracking symbols emitted by Z3.
        if sym_name.starts_with("__pl_assert_") {
            continue;
        }

        let mut params = Vec::new();
        for p in param_nodes {
            if let SExpr::List(pair) = p
                && pair.len() == 2
            {
                params.push((unquote_symbol(&pair[0].render()), pair[1].render()));
            }
        }

        assignments.push(ModelAssignment {
            symbol: sym_name,
            params,
            return_sort: parts[3].render(),
            value: parts[4].render(),
        });
    }

    assignments.sort_by(|a, b| a.symbol.cmp(&b.symbol));
    assignments
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn negative_int_and_real_formatting() {
        assert_eq!(emit_expr(&Expr::IntLit { value: -42 }), "(- 42)");
        assert_eq!(emit_expr(&Expr::IntLit { value: 7 }), "7");
        assert_eq!(emit_expr(&Expr::RealLit { value: 2.0 }), "2.0");
        assert_eq!(emit_expr(&Expr::RealLit { value: -1.5 }), "(- 1.5)");
    }

    #[test]
    fn parse_z3_model_sexp() {
        let sample = r#"
(
  (define-fun alpha () Team Team!val!0)
  (define-fun remote_work ((x!0 Team)) Bool true)
  (define-fun high_coordination_cost ((x!0 Team)) Bool true)
)
"#;
        let parsed = parse_model_assignments(sample);
        assert_eq!(parsed.len(), 3);
        assert_eq!(parsed[0].symbol, "alpha");
        assert_eq!(parsed[0].value, "Team!val!0");
        assert_eq!(parsed[1].symbol, "high_coordination_cost");
        assert_eq!(parsed[1].value, "true");
        assert_eq!(parsed[2].symbol, "remote_work");
        assert_eq!(parsed[2].params, vec![("x!0".to_string(), "Team".to_string())]);
        assert_eq!(parsed[2].value, "true");
    }
}
