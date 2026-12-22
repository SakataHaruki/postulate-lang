use std::fs;
use std::path::{Path, PathBuf};
use std::process::ExitCode;

use clap::{Parser, Subcommand, ValueEnum};
use serde::Serialize;

use postulate_lang::backend::lean4::{
    KernelProofStatus, LeanConfig, ProofReport, dump_stance_lean4, prove_document_lean4,
};
use postulate_lang::backend::{
    BackendError, BackendErrorKind, DEFAULT_MAX_CORES, SolverConfig, SolverKind,
};
use postulate_lang::diff::{ClaimVerdict, JointCompatibility, StanceDiffReport, diff_stances};
use postulate_lang::engine::{
    CheckReport, ClaimStatus, ConsistencyStatus, StepStatus, check_document, dump_stance_smt2,
};
use postulate_lang::ir::{Document, generate_json_schema};
use postulate_lang::render::{
    render_check_mermaid, render_check_text, render_diff_mermaid, render_diff_text,
    render_ir_mermaid, render_ir_text,
};
use postulate_lang::sema::{ValidationReport, validate_document};
use postulate_lang::syntax::{parse_post, print_post};

#[derive(Debug, Parser)]
#[command(
    name = "postulate",
    version,
    about = "Deterministic typed-IR verifier for definitions, postulates, derivations, and stance diffs"
)]
struct Cli {
    #[command(subcommand)]
    command: Commands,
}

#[derive(Debug, Subcommand)]
enum Commands {
    /// Emit the JSON Schema for postulate-lang Typed IR v0.1
    Schema {
        /// Optional output file path (writes to stdout if omitted)
        #[arg(long, short)]
        out: Option<PathBuf>,
    },
    /// Parse and run static semantic & conservative-definition checks on an IR JSON document
    Validate {
        /// Path to the IR JSON file
        file: PathBuf,
        /// Output format
        #[arg(long, value_enum, default_value_t = OutputFormat::Json)]
        format: OutputFormat,
    },
    /// Verify consistency, deductive validity, counterexamples, step localization, and minimal sufficient postulates
    Check {
        /// Path to the IR JSON file
        file: PathBuf,
        /// Optional stance ID (checks all stances if omitted)
        #[arg(long)]
        stance: Option<String>,
        /// External SMT solver backend
        #[arg(long, value_enum, default_value_t = SolverArg::Z3)]
        solver: SolverArg,
        /// Per-query solver timeout in milliseconds
        #[arg(long, default_value_t = 5000)]
        timeout_ms: u64,
        /// Cross-check every SMT query against both Z3 and cvc5 and halt on sat/unsat divergence
        #[arg(long, default_value_t = false)]
        cross_check: bool,
        /// Enumerate all minimal unsat cores and minimal sufficient postulate sets (up to --max-cores)
        #[arg(long, default_value_t = false)]
        all_cores: bool,
        /// Maximum number of minimal cores to enumerate when --all-cores is enabled
        #[arg(long, default_value_t = DEFAULT_MAX_CORES)]
        max_cores: usize,
        /// Output format
        #[arg(long, value_enum, default_value_t = OutputFormat::Json)]
        format: OutputFormat,
    },
    /// Compare two stances: postulate diff, joint compatibility / conflict core, and claim pivot postulates
    Diff {
        /// Path to the IR JSON file
        file: PathBuf,
        /// First stance ID
        #[arg(long = "stance-a")]
        stance_a: String,
        /// Second stance ID
        #[arg(long = "stance-b")]
        stance_b: String,
        /// External SMT solver backend
        #[arg(long, value_enum, default_value_t = SolverArg::Z3)]
        solver: SolverArg,
        /// Per-query solver timeout in milliseconds
        #[arg(long, default_value_t = 5000)]
        timeout_ms: u64,
        /// Cross-check every SMT query against both Z3 and cvc5 and halt on sat/unsat divergence
        #[arg(long, default_value_t = false)]
        cross_check: bool,
        /// Enumerate all minimal conflict cores and minimal sufficient postulate sets (up to --max-cores)
        #[arg(long, default_value_t = false)]
        all_cores: bool,
        /// Maximum number of minimal cores to enumerate when --all-cores is enabled
        #[arg(long, default_value_t = DEFAULT_MAX_CORES)]
        max_cores: usize,
        /// Output format
        #[arg(long, value_enum, default_value_t = OutputFormat::Json)]
        format: OutputFormat,
    },
    /// Dump the generated SMT-LIB2 script for a stance (and optional negated claim) for auditing
    DumpSmt2 {
        /// Path to the IR JSON file
        file: PathBuf,
        /// Target stance ID
        #[arg(long)]
        stance: String,
        /// Optional claim ID to append as a negated refutation goal
        #[arg(long)]
        claim: Option<String>,
    },
    /// Dump a standalone Lean 4 kernel verification file for a stance (and optional single claim)
    DumpLean {
        /// Path to the IR JSON file
        file: PathBuf,
        /// Target stance ID
        #[arg(long)]
        stance: String,
        /// Optional single claim ID to emit
        #[arg(long)]
        claim: Option<String>,
    },
    /// Verify deductive proofs using the Lean 4 kernel (zero `sorry`, standalone core)
    Prove {
        /// Path to the IR JSON file
        file: PathBuf,
        /// Optional stance ID (proves all stances if omitted)
        #[arg(long)]
        stance: Option<String>,
        /// Optional explicit path to the `lean` binary
        #[arg(long)]
        lean_bin: Option<String>,
        /// Output format
        #[arg(long, value_enum, default_value_t = OutputFormat::Json)]
        format: OutputFormat,
    },
    /// Render argument structure and verification results as a tree (text) or DAG diagram (mermaid)
    Render {
        /// Path to the IR JSON file
        file: PathBuf,
        /// Output format
        #[arg(long, value_enum, default_value_t = RenderFormat::Text)]
        format: RenderFormat,
        /// Optional stance ID (renders all stances if omitted; ignored when --stance-a/--stance-b are set)
        #[arg(long)]
        stance: Option<String>,
        /// First stance ID for stance-diff visualization (requires --stance-b)
        #[arg(long = "stance-a", requires = "stance_b")]
        stance_a: Option<String>,
        /// Second stance ID for stance-diff visualization (requires --stance-a)
        #[arg(long = "stance-b", requires = "stance_a")]
        stance_b: Option<String>,
        /// Skip SMT verification and render only the static IR structure
        #[arg(long, default_value_t = false)]
        no_verify: bool,
        /// External SMT solver backend
        #[arg(long, value_enum, default_value_t = SolverArg::Z3)]
        solver: SolverArg,
        /// Per-query solver timeout in milliseconds
        #[arg(long, default_value_t = 5000)]
        timeout_ms: u64,
        /// Cross-check every SMT query against both Z3 and cvc5 and halt on sat/unsat divergence
        #[arg(long, default_value_t = false)]
        cross_check: bool,
        /// Optional output file path (writes to stdout if omitted)
        #[arg(long, short)]
        out: Option<PathBuf>,
    },
    /// Format an IR JSON or `.post` file into canonical reversible `.post` surface syntax
    Fmt {
        /// Path to the IR `.json` or `.post` file
        file: PathBuf,
        /// Optional output file path (writes to stdout if omitted)
        #[arg(long, short)]
        out: Option<PathBuf>,
    },
    /// Parse a `.post` (or JSON) file and emit canonical Typed IR JSON
    Parse {
        /// Path to the `.post` or `.json` file
        file: PathBuf,
        /// Optional output file path (writes to stdout if omitted)
        #[arg(long, short)]
        out: Option<PathBuf>,
    },
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, ValueEnum)]
enum RenderFormat {
    Text,
    Mermaid,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, ValueEnum)]
enum OutputFormat {
    Json,
    Human,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, ValueEnum)]
enum SolverArg {
    Z3,
    Cvc5,
}

impl From<SolverArg> for SolverKind {
    fn from(value: SolverArg) -> Self {
        match value {
            SolverArg::Z3 => SolverKind::Z3,
            SolverArg::Cvc5 => SolverKind::Cvc5,
        }
    }
}

/// Deterministic CLI exit-code contract for external agents and automation pipelines.
const EXIT_OK: u8 = 0;
const EXIT_INPUT_OR_SEMA_ERROR: u8 = 2;
const EXIT_BACKEND_ERROR: u8 = 3;
const EXIT_SOLVER_DIVERGENCE: u8 = 4;

fn exit_code_for_backend_error(err: &BackendError) -> ExitCode {
    match err.kind {
        BackendErrorKind::InvalidReference => ExitCode::from(EXIT_INPUT_OR_SEMA_ERROR),
        BackendErrorKind::SolverUnavailable | BackendErrorKind::SolverProtocol => {
            ExitCode::from(EXIT_BACKEND_ERROR)
        }
        BackendErrorKind::SolverDivergence => ExitCode::from(EXIT_SOLVER_DIVERGENCE),
    }
}

#[derive(Debug, Serialize)]
struct ErrorReport {
    ok: bool,
    stage: &'static str,
    error_code: &'static str,
    error: String,
    #[serde(skip_serializing_if = "Option::is_none")]
    validation: Option<ValidationReport>,
}

fn main() -> ExitCode {
    let cli = Cli::parse();
    match cli.command {
        Commands::Schema { out } => cmd_schema(out),
        Commands::Validate { file, format } => cmd_validate(&file, format),
        Commands::Check {
            file,
            stance,
            solver,
            timeout_ms,
            cross_check,
            all_cores,
            max_cores,
            format,
        } => cmd_check(
            &file,
            stance.as_deref(),
            solver,
            timeout_ms,
            cross_check,
            all_cores,
            max_cores,
            format,
        ),
        Commands::Diff {
            file,
            stance_a,
            stance_b,
            solver,
            timeout_ms,
            cross_check,
            all_cores,
            max_cores,
            format,
        } => cmd_diff(
            &file,
            &stance_a,
            &stance_b,
            solver,
            timeout_ms,
            cross_check,
            all_cores,
            max_cores,
            format,
        ),
        Commands::DumpSmt2 {
            file,
            stance,
            claim,
        } => cmd_dump_smt2(&file, &stance, claim.as_deref()),
        Commands::DumpLean {
            file,
            stance,
            claim,
        } => cmd_dump_lean(&file, &stance, claim.as_deref()),
        Commands::Prove {
            file,
            stance,
            lean_bin,
            format,
        } => cmd_prove(&file, stance.as_deref(), lean_bin, format),
        Commands::Render {
            file,
            format,
            stance,
            stance_a,
            stance_b,
            no_verify,
            solver,
            timeout_ms,
            cross_check,
            out,
        } => cmd_render(
            &file,
            format,
            stance.as_deref(),
            stance_a.as_deref(),
            stance_b.as_deref(),
            no_verify,
            solver,
            timeout_ms,
            cross_check,
            out,
        ),
        Commands::Fmt { file, out } => cmd_fmt(&file, out),
        Commands::Parse { file, out } => cmd_parse(&file, out),
    }
}

fn load_and_parse_doc(file: &Path, format: OutputFormat) -> Result<Document, ExitCode> {
    let content = match fs::read_to_string(file) {
        Ok(c) => c,
        Err(e) => {
            emit_error(
                format,
                "io",
                "E_IO",
                format!("failed to read {}: {e}", file.display()),
                None,
            );
            return Err(ExitCode::from(EXIT_INPUT_OR_SEMA_ERROR));
        }
    };

    let is_post_ext = file
        .extension()
        .and_then(|e| e.to_str())
        .is_some_and(|e| e.eq_ignore_ascii_case("post"));
    let starts_with_json_object = content.trim_start().starts_with('{');

    if is_post_ext || !starts_with_json_object {
        match parse_post(&content) {
            Ok(d) => Ok(d),
            Err(e) => {
                emit_error(
                    format,
                    "parse",
                    "E_PARSE",
                    format!(".post syntax error at {e}"),
                    None,
                );
                Err(ExitCode::from(EXIT_INPUT_OR_SEMA_ERROR))
            }
        }
    } else {
        match serde_json::from_str(&content) {
            Ok(d) => Ok(d),
            Err(e) => {
                emit_error(
                    format,
                    "parse",
                    "E_PARSE",
                    format!("JSON schema/syntax error: {e}"),
                    None,
                );
                Err(ExitCode::from(EXIT_INPUT_OR_SEMA_ERROR))
            }
        }
    }
}

fn load_and_validate_doc(file: &Path, format: OutputFormat) -> Result<Document, ExitCode> {
    let doc = load_and_parse_doc(file, format)?;
    let report = validate_document(&doc);
    if !report.valid {
        emit_error(
            format,
            "sema",
            "E_SEMA_VALIDATION",
            format!(
                "document failed static semantic validation with {} diagnostic(s)",
                report.diagnostics.len()
            ),
            Some(report),
        );
        return Err(ExitCode::from(EXIT_INPUT_OR_SEMA_ERROR));
    }
    Ok(doc)
}

fn cmd_schema(out: Option<PathBuf>) -> ExitCode {
    let schema = generate_json_schema();
    let json = match serde_json::to_string_pretty(&schema) {
        Ok(s) => s,
        Err(e) => {
            eprintln!("failed to serialize schema: {e}");
            return ExitCode::FAILURE;
        }
    };

    if let Some(path) = out {
        if let Some(parent) = path.parent()
            && !parent.as_os_str().is_empty()
            && let Err(e) = fs::create_dir_all(parent)
        {
            eprintln!("failed to create directory {}: {e}", parent.display());
            return ExitCode::FAILURE;
        }
        if let Err(e) = fs::write(&path, format!("{json}\n")) {
            eprintln!("failed to write schema to {}: {e}", path.display());
            return ExitCode::FAILURE;
        }
    } else {
        println!("{json}");
    }
    ExitCode::SUCCESS
}

fn write_or_stdout(content: &str, out: Option<PathBuf>) -> ExitCode {
    if let Some(path) = out {
        if let Some(parent) = path.parent()
            && !parent.as_os_str().is_empty()
            && let Err(e) = fs::create_dir_all(parent)
        {
            eprintln!("failed to create directory {}: {e}", parent.display());
            return ExitCode::from(EXIT_INPUT_OR_SEMA_ERROR);
        }
        if let Err(e) = fs::write(&path, content) {
            eprintln!("failed to write {}: {e}", path.display());
            return ExitCode::from(EXIT_INPUT_OR_SEMA_ERROR);
        }
    } else {
        print!("{content}");
    }
    ExitCode::from(EXIT_OK)
}

fn cmd_fmt(file: &Path, out: Option<PathBuf>) -> ExitCode {
    let doc = match load_and_parse_doc(file, OutputFormat::Human) {
        Ok(d) => d,
        Err(code) => return code,
    };
    let formatted = print_post(&doc);
    write_or_stdout(&formatted, out)
}

fn cmd_parse(file: &Path, out: Option<PathBuf>) -> ExitCode {
    let doc = match load_and_parse_doc(file, OutputFormat::Human) {
        Ok(d) => d,
        Err(code) => return code,
    };
    let json = match serde_json::to_string_pretty(&doc) {
        Ok(s) => format!("{s}\n"),
        Err(e) => {
            eprintln!("failed to serialize IR JSON: {e}");
            return ExitCode::from(EXIT_BACKEND_ERROR);
        }
    };
    write_or_stdout(&json, out)
}

fn cmd_validate(file: &Path, format: OutputFormat) -> ExitCode {
    let doc = match load_and_parse_doc(file, format) {
        Ok(d) => d,
        Err(code) => return code,
    };

    let report = validate_document(&doc);
    match format {
        OutputFormat::Json => match serde_json::to_string_pretty(&report) {
            Ok(s) => println!("{s}"),
            Err(e) => {
                eprintln!("failed to serialize report: {e}");
                return ExitCode::FAILURE;
            }
        },
        OutputFormat::Human => {
            if report.valid {
                println!(
                    "OK: valid postulate-lang IR v{} (sorts={}, enums={}, symbols={}, definitions={}, postulates={}, claims={}, stances={})",
                    report.schema_version,
                    report.summary.sorts,
                    report.summary.enums,
                    report.summary.symbols,
                    report.summary.definitions,
                    report.summary.postulates,
                    report.summary.claims,
                    report.summary.stances
                );
            } else {
                println!(
                    "INVALID: {} diagnostic(s) found:",
                    report.diagnostics.len()
                );
                for d in &report.diagnostics {
                    println!("  [{:?}] {} — {}", d.code, d.location, d.message);
                }
            }
        }
    }

    if report.valid {
        ExitCode::from(EXIT_OK)
    } else {
        ExitCode::from(EXIT_INPUT_OR_SEMA_ERROR)
    }
}

#[allow(clippy::too_many_arguments)]
fn cmd_check(
    file: &Path,
    stance: Option<&str>,
    solver: SolverArg,
    timeout_ms: u64,
    cross_check: bool,
    all_cores: bool,
    max_cores: usize,
    format: OutputFormat,
) -> ExitCode {
    let doc = match load_and_validate_doc(file, format) {
        Ok(d) => d,
        Err(code) => return code,
    };

    let config = SolverConfig {
        solver: solver.into(),
        timeout_ms,
        binary_path: None,
        cross_check,
        secondary_binary_path: None,
        all_cores,
        max_cores: max_cores.max(1),
    };

    let report = match check_document(&doc, stance, &config) {
        Ok(r) => r,
        Err(e) => {
            let code = exit_code_for_backend_error(&e);
            emit_error(format, "backend", e.kind.code(), e.message, None);
            return code;
        }
    };

    match format {
        OutputFormat::Json => match serde_json::to_string_pretty(&report) {
            Ok(s) => println!("{s}"),
            Err(e) => {
                eprintln!("failed to serialize check report: {e}");
                return ExitCode::from(EXIT_BACKEND_ERROR);
            }
        },
        OutputFormat::Human => print_check_human(&report),
    }

    ExitCode::from(EXIT_OK)
}

#[allow(clippy::too_many_arguments)]
fn cmd_diff(
    file: &Path,
    stance_a: &str,
    stance_b: &str,
    solver: SolverArg,
    timeout_ms: u64,
    cross_check: bool,
    all_cores: bool,
    max_cores: usize,
    format: OutputFormat,
) -> ExitCode {
    let doc = match load_and_validate_doc(file, format) {
        Ok(d) => d,
        Err(code) => return code,
    };

    let config = SolverConfig {
        solver: solver.into(),
        timeout_ms,
        binary_path: None,
        cross_check,
        secondary_binary_path: None,
        all_cores,
        max_cores: max_cores.max(1),
    };

    let report = match diff_stances(&doc, stance_a, stance_b, &config) {
        Ok(r) => r,
        Err(e) => {
            let code = exit_code_for_backend_error(&e);
            emit_error(format, "backend", e.kind.code(), e.message, None);
            return code;
        }
    };

    match format {
        OutputFormat::Json => match serde_json::to_string_pretty(&report) {
            Ok(s) => println!("{s}"),
            Err(e) => {
                eprintln!("failed to serialize diff report: {e}");
                return ExitCode::from(EXIT_BACKEND_ERROR);
            }
        },
        OutputFormat::Human => print_diff_human(&report),
    }

    ExitCode::from(EXIT_OK)
}

fn cmd_dump_smt2(file: &Path, stance: &str, claim: Option<&str>) -> ExitCode {
    let doc = match load_and_validate_doc(file, OutputFormat::Human) {
        Ok(d) => d,
        Err(code) => return code,
    };

    match dump_stance_smt2(&doc, stance, claim) {
        Ok(script) => {
            print!("{script}");
            ExitCode::from(EXIT_OK)
        }
        Err(e) => {
            eprintln!("ERROR (dump-smt2) [{}]: {}", e.kind.code(), e.message);
            exit_code_for_backend_error(&e)
        }
    }
}

fn cmd_dump_lean(file: &Path, stance: &str, claim: Option<&str>) -> ExitCode {
    let doc = match load_and_validate_doc(file, OutputFormat::Human) {
        Ok(d) => d,
        Err(code) => return code,
    };

    match dump_stance_lean4(&doc, stance, claim) {
        Ok(script) => {
            print!("{script}");
            ExitCode::from(EXIT_OK)
        }
        Err(e) => {
            eprintln!("ERROR (dump-lean) [{}]: {}", e.kind.code(), e.message);
            exit_code_for_backend_error(&e)
        }
    }
}

fn cmd_prove(
    file: &Path,
    stance: Option<&str>,
    lean_bin: Option<String>,
    format: OutputFormat,
) -> ExitCode {
    let doc = match load_and_validate_doc(file, format) {
        Ok(d) => d,
        Err(code) => return code,
    };

    let config = LeanConfig {
        binary_path: lean_bin,
    };

    let report = match prove_document_lean4(&doc, stance, &config) {
        Ok(r) => r,
        Err(e) => {
            let code = exit_code_for_backend_error(&e);
            emit_error(format, "backend", e.kind.code(), e.message, None);
            return code;
        }
    };

    match format {
        OutputFormat::Json => match serde_json::to_string_pretty(&report) {
            Ok(s) => println!("{s}"),
            Err(e) => {
                eprintln!("failed to serialize proof report: {e}");
                return ExitCode::from(EXIT_BACKEND_ERROR);
            }
        },
        OutputFormat::Human => print_prove_human(&report),
    }

    ExitCode::from(EXIT_OK)
}

fn print_prove_human(report: &ProofReport) {
    println!(
        "=== Kernel Proof Report: {} (backend={}) ===",
        report.title, report.backend
    );
    for st in &report.stances {
        println!("\n[Stance: {} ({})]", st.stance_id, st.stance_name);
        for c in &st.claims {
            match &c.status {
                KernelProofStatus::KernelVerified => {
                    println!("  - {}: KERNEL VERIFIED", c.claim_id);
                }
                KernelProofStatus::UnverifiedByKernel { reason } => {
                    println!("  - {}: UNVERIFIED BY KERNEL ({reason})", c.claim_id);
                }
                KernelProofStatus::UnsupportedFragment { reason } => {
                    println!("  - {}: UNSUPPORTED FRAGMENT ({reason})", c.claim_id);
                }
            }
        }
    }
}

#[allow(clippy::too_many_arguments)]
fn cmd_render(
    file: &Path,
    format: RenderFormat,
    stance: Option<&str>,
    stance_a: Option<&str>,
    stance_b: Option<&str>,
    no_verify: bool,
    solver: SolverArg,
    timeout_ms: u64,
    cross_check: bool,
    out: Option<PathBuf>,
) -> ExitCode {
    let doc = match load_and_validate_doc(file, OutputFormat::Human) {
        Ok(d) => d,
        Err(code) => return code,
    };

    let rendered = match (stance_a, stance_b, no_verify) {
        (Some(_), Some(_), true) => {
            eprintln!(
                "ERROR (render): --no-verify cannot be combined with --stance-a/--stance-b because conflict cores and pivots require SMT verification"
            );
            return ExitCode::from(EXIT_INPUT_OR_SEMA_ERROR);
        }
        (Some(sa), Some(sb), false) => {
            let config = SolverConfig {
                solver: solver.into(),
                timeout_ms,
                binary_path: None,
                cross_check,
                secondary_binary_path: None,
                all_cores: false,
                max_cores: DEFAULT_MAX_CORES,
            };
            let report = match diff_stances(&doc, sa, sb, &config) {
                Ok(r) => r,
                Err(e) => {
                    eprintln!("ERROR (render/diff) [{}]: {}", e.kind.code(), e.message);
                    return exit_code_for_backend_error(&e);
                }
            };
            match format {
                RenderFormat::Text => render_diff_text(&doc, &report),
                RenderFormat::Mermaid => render_diff_mermaid(&doc, &report),
            }
        }
        (None, None, true) => match format {
            RenderFormat::Text => render_ir_text(&doc, stance),
            RenderFormat::Mermaid => render_ir_mermaid(&doc, stance),
        },
        (None, None, false) => {
            let config = SolverConfig {
                solver: solver.into(),
                timeout_ms,
                binary_path: None,
                cross_check,
                secondary_binary_path: None,
                all_cores: false,
                max_cores: DEFAULT_MAX_CORES,
            };
            let report = match check_document(&doc, stance, &config) {
                Ok(r) => r,
                Err(e) => {
                    eprintln!("ERROR (render/check) [{}]: {}", e.kind.code(), e.message);
                    return exit_code_for_backend_error(&e);
                }
            };
            match format {
                RenderFormat::Text => render_check_text(&doc, &report),
                RenderFormat::Mermaid => render_check_mermaid(&doc, &report),
            }
        }
        _ => {
            eprintln!("ERROR (render): --stance-a and --stance-b must be specified together");
            return ExitCode::from(EXIT_INPUT_OR_SEMA_ERROR);
        }
    };

    if let Some(path) = out {
        if let Some(parent) = path.parent()
            && !parent.as_os_str().is_empty()
            && let Err(e) = fs::create_dir_all(parent)
        {
            eprintln!("ERROR (render): failed to create directory {}: {e}", parent.display());
            return ExitCode::FAILURE;
        }
        if let Err(e) = fs::write(&path, &rendered) {
            eprintln!("ERROR (render): failed to write {}: {e}", path.display());
            return ExitCode::FAILURE;
        }
    } else {
        print!("{rendered}");
    }

    ExitCode::SUCCESS
}

fn print_check_human(report: &CheckReport) {
    let xcheck = if report.cross_check {
        ", cross_check=true"
    } else {
        ""
    };
    println!(
        "=== Check Report: {} (solver={}{xcheck}, timeout={}ms) ===",
        report.title, report.solver, report.timeout_ms
    );
    for st in &report.stances {
        println!("\n[Stance: {} ({})]", st.stance_id, st.stance_name);
        match &st.consistency {
            ConsistencyStatus::Consistent => println!("  Consistency: CONSISTENT"),
            ConsistencyStatus::Inconsistent {
                minimal_unsat_core,
                all_minimal_unsat_cores,
                cores_truncated,
                ..
            } => {
                println!(
                    "  Consistency: INCONSISTENT (minimal unsat core: {})",
                    minimal_unsat_core.join(", ")
                );
                if let Some(all_cores) = all_minimal_unsat_cores {
                    let trunc = if cores_truncated == &Some(true) {
                        " [truncated]"
                    } else {
                        ""
                    };
                    println!("  All Minimal Unsat Cores ({}{trunc}):", all_cores.len());
                    for (idx, core) in all_cores.iter().enumerate() {
                        println!("    #{}: [{}]", idx + 1, core.join(", "));
                    }
                }
            }
            ConsistencyStatus::Unknown { reason } => {
                println!("  Consistency: UNKNOWN ({reason})")
            }
        }

        if !st.claims.is_empty() {
            println!("  Claims:");
            for c in &st.claims {
                match &c.status {
                    ClaimStatus::Valid {
                        minimal_sufficient_postulates,
                        redundant_postulates,
                        all_minimal_sufficient_postulates,
                        cores_truncated,
                    } => {
                        println!(
                            "    - {}: VALID (minimal: [{}], redundant: [{}])",
                            c.claim_id,
                            minimal_sufficient_postulates.join(", "),
                            redundant_postulates.join(", ")
                        );
                        if let Some(all_sets) = all_minimal_sufficient_postulates {
                            let trunc = if cores_truncated == &Some(true) {
                                " [truncated]"
                            } else {
                                ""
                            };
                            println!(
                                "        all minimal sufficient sets ({}{trunc}):",
                                all_sets.len()
                            );
                            for (idx, set) in all_sets.iter().enumerate() {
                                println!("          #{}: [{}]", idx + 1, set.join(", "));
                            }
                        }
                    }
                    ClaimStatus::Invalid { counterexample } => {
                        println!("    - {}: INVALID (counterexample found)", c.claim_id);
                        if let Some(model) = counterexample {
                            for a in &model.assignments {
                                println!("        {} : {} = {}", a.symbol, a.return_sort, a.value);
                            }
                        }
                    }
                    ClaimStatus::VacuouslyValidDueToInconsistentPostulates {
                        inconsistent_core,
                    } => {
                        println!(
                            "    - {}: VACUOUSLY VALID (inconsistent postulates: [{}])",
                            c.claim_id,
                            inconsistent_core.join(", ")
                        );
                    }
                    ClaimStatus::Unknown { reason } => {
                        println!("    - {}: UNKNOWN ({reason})", c.claim_id);
                    }
                }
            }
        }

        if !st.derivation_steps.is_empty() {
            println!("  Derivation Steps:");
            for step in &st.derivation_steps {
                match &step.status {
                    StepStatus::Valid {
                        minimal_sufficient_premises,
                    } => println!(
                        "    - {}: VALID (used: [{}])",
                        step.step_id,
                        minimal_sufficient_premises.join(", ")
                    ),
                    StepStatus::Invalid { .. } => {
                        println!("    - {}: INVALID (deductive leap)", step.step_id);
                    }
                    StepStatus::VacuouslyValidDueToInconsistentPremises { inconsistent_core } => {
                        println!(
                            "    - {}: VACUOUSLY VALID (inconsistent premises: [{}])",
                            step.step_id,
                            inconsistent_core.join(", ")
                        );
                    }
                    StepStatus::Unknown { reason } => {
                        println!("    - {}: UNKNOWN ({reason})", step.step_id);
                    }
                }
            }
            if let Some(ref first) = st.first_invalid_step {
                println!("  First Invalid Step: {first}");
            }
        }
    }
}

fn print_diff_human(report: &StanceDiffReport) {
    println!(
        "=== Stance Diff: {} vs {} ({}) ===",
        report.stance_a.id, report.stance_b.id, report.title
    );
    println!(
        "  Shared postulates: [{}]",
        report.postulate_set_diff.shared.join(", ")
    );
    println!(
        "  Only in {}: [{}]",
        report.stance_a.id,
        report.postulate_set_diff.only_in_a.join(", ")
    );
    println!(
        "  Only in {}: [{}]",
        report.stance_b.id,
        report.postulate_set_diff.only_in_b.join(", ")
    );

    match &report.joint_compatibility {
        JointCompatibility::Compatible => {
            println!("  Joint Compatibility: COMPATIBLE");
        }
        JointCompatibility::Incompatible {
            minimal_conflict_core,
            from_shared,
            from_a_only,
            from_b_only,
            all_minimal_conflict_cores,
            cores_truncated,
        } => {
            println!(
                "  Joint Compatibility: INCOMPATIBLE (minimal conflict core: [{}])",
                minimal_conflict_core.join(", ")
            );
            println!(
                "    shared=[{}], {}-only=[{}], {}-only=[{}]",
                from_shared.join(", "),
                report.stance_a.id,
                from_a_only.join(", "),
                report.stance_b.id,
                from_b_only.join(", ")
            );
            if let Some(all_cores) = all_minimal_conflict_cores {
                let trunc = if cores_truncated == &Some(true) {
                    " [truncated]"
                } else {
                    ""
                };
                println!("    all minimal conflict cores ({}{trunc}):", all_cores.len());
                for (idx, core) in all_cores.iter().enumerate() {
                    println!("      #{}: [{}]", idx + 1, core.join(", "));
                }
            }
        }
        JointCompatibility::Unknown { reason } => {
            println!("  Joint Compatibility: UNKNOWN ({reason})");
        }
    }

    if !report.claim_comparisons.is_empty() {
        println!("  Claim Comparisons:");
        for cc in &report.claim_comparisons {
            println!(
                "    - {} (diverges={}): {}={} | {}={}",
                cc.claim_id,
                cc.diverges,
                report.stance_a.id,
                format_verdict(&cc.stance_a_verdict),
                report.stance_b.id,
                format_verdict(&cc.stance_b_verdict)
            );
            if !cc.pivot_postulates_a.is_empty() || !cc.pivot_postulates_b.is_empty() {
                println!(
                    "        pivots: {}=[{}], {}=[{}]",
                    report.stance_a.id,
                    cc.pivot_postulates_a.join(", "),
                    report.stance_b.id,
                    cc.pivot_postulates_b.join(", ")
                );
            }
        }
    }
}

fn format_verdict(v: &ClaimVerdict) -> String {
    match v {
        ClaimVerdict::Valid {
            minimal_sufficient_postulates,
            ..
        } => format!("VALID([{}])", minimal_sufficient_postulates.join(", ")),
        ClaimVerdict::Refuted {
            minimal_sufficient_postulates,
            ..
        } => format!("REFUTED([{}])", minimal_sufficient_postulates.join(", ")),
        ClaimVerdict::Independent => "INDEPENDENT".to_string(),
        ClaimVerdict::VacuouslyValidDueToInconsistentPostulates { inconsistent_core } => {
            format!("VACUOUS([{}])", inconsistent_core.join(", "))
        }
        ClaimVerdict::Unknown { reason } => format!("UNKNOWN({reason})"),
    }
}

fn emit_error(
    format: OutputFormat,
    stage: &'static str,
    error_code: &'static str,
    error: String,
    validation: Option<ValidationReport>,
) {
    match format {
        OutputFormat::Json => {
            let payload = ErrorReport {
                ok: false,
                stage,
                error_code,
                error,
                validation,
            };
            if let Ok(s) = serde_json::to_string_pretty(&payload) {
                println!("{s}");
            }
        }
        OutputFormat::Human => {
            eprintln!("ERROR ({stage}) [{error_code}]: {error}");
            if let Some(v) = validation {
                for d in &v.diagnostics {
                    eprintln!("  [{:?}] {} — {}", d.code, d.location, d.message);
                }
            }
        }
    }
}
