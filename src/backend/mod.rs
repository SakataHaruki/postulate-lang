pub mod lean4;
pub mod smtlib2;

use serde::{Deserialize, Serialize};

/// Supported external SMT solvers speaking SMT-LIB2.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "lowercase")]
pub enum SolverKind {
    Z3,
    Cvc5,
}

impl SolverKind {
    /// Return the complementary solver used for cross-checking.
    pub fn counterpart(self) -> Self {
        match self {
            SolverKind::Z3 => SolverKind::Cvc5,
            SolverKind::Cvc5 => SolverKind::Z3,
        }
    }
}

impl std::fmt::Display for SolverKind {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            SolverKind::Z3 => write!(f, "z3"),
            SolverKind::Cvc5 => write!(f, "cvc5"),
        }
    }
}

/// Default upper bound for All-MUS / multiple minimal sufficient postulate enumeration.
pub const DEFAULT_MAX_CORES: usize = 16;

/// Configuration for invoking an external SMT solver process and core enumeration.
#[derive(Debug, Clone)]
pub struct SolverConfig {
    pub solver: SolverKind,
    pub timeout_ms: u64,
    /// Optional explicit binary path override (defaults to `z3` / `cvc5` on PATH).
    pub binary_path: Option<String>,
    /// When true, execute every query on both Z3 and cvc5 and halt on any sat/unsat divergence.
    pub cross_check: bool,
    /// Optional explicit binary path override for the secondary solver in cross-check mode.
    pub secondary_binary_path: Option<String>,
    /// When true, enumerate all minimal unsat cores / minimal sufficient subsets (up to `max_cores`).
    pub all_cores: bool,
    /// Upper bound on enumerated cores when `all_cores` is enabled.
    pub max_cores: usize,
}

impl Default for SolverConfig {
    fn default() -> Self {
        Self {
            solver: SolverKind::Z3,
            timeout_ms: 5000,
            binary_path: None,
            cross_check: false,
            secondary_binary_path: None,
            all_cores: false,
            max_cores: DEFAULT_MAX_CORES,
        }
    }
}

/// A single symbol interpretation extracted from an SMT-LIB2 model.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct ModelAssignment {
    pub symbol: String,
    pub params: Vec<(String, String)>,
    pub return_sort: String,
    pub value: String,
}

/// Structured counterexample or satisfying model returned by the solver.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct SolverModel {
    pub assignments: Vec<ModelAssignment>,
    pub raw_model: String,
}

/// Raw outcome of a single SMT-LIB2 `check-sat` query.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum CheckSatOutcome {
    Sat(Option<SolverModel>),
    Unsat(Vec<String>),
    Unknown(String),
}

/// Structured category for backend/solver failures (maps deterministically to CLI exit codes).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum BackendErrorKind {
    InvalidReference,
    SolverUnavailable,
    SolverProtocol,
    SolverDivergence,
}

impl BackendErrorKind {
    pub fn code(self) -> &'static str {
        match self {
            BackendErrorKind::InvalidReference => "E_INVALID_REFERENCE",
            BackendErrorKind::SolverUnavailable => "E_SOLVER_UNAVAILABLE",
            BackendErrorKind::SolverProtocol => "E_SOLVER_PROTOCOL",
            BackendErrorKind::SolverDivergence => "E_SOLVER_DIVERGENCE",
        }
    }
}

/// Error returned when solver execution, protocol parsing, or cross-check verification fails.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct BackendError {
    pub kind: BackendErrorKind,
    pub message: String,
}

impl BackendError {
    pub fn new(kind: BackendErrorKind, message: impl Into<String>) -> Self {
        Self {
            kind,
            message: message.into(),
        }
    }

    pub fn invalid_reference(message: impl Into<String>) -> Self {
        Self::new(BackendErrorKind::InvalidReference, message)
    }

    pub fn solver_unavailable(message: impl Into<String>) -> Self {
        Self::new(BackendErrorKind::SolverUnavailable, message)
    }

    pub fn solver_protocol(message: impl Into<String>) -> Self {
        Self::new(BackendErrorKind::SolverProtocol, message)
    }

    pub fn solver_divergence(message: impl Into<String>) -> Self {
        Self::new(BackendErrorKind::SolverDivergence, message)
    }
}

impl std::fmt::Display for BackendError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "{}", self.message)
    }
}

impl std::error::Error for BackendError {}

/// Reconcile two solver outcomes in cross-check mode.
/// Any `Sat` vs `Unsat` conflict is rejected as a hard `SolverDivergence` error.
pub fn reconcile_cross_check(
    primary_solver: SolverKind,
    primary: CheckSatOutcome,
    secondary_solver: SolverKind,
    secondary: CheckSatOutcome,
) -> Result<CheckSatOutcome, BackendError> {
    match (primary, secondary) {
        (CheckSatOutcome::Sat(model), CheckSatOutcome::Sat(_)) => Ok(CheckSatOutcome::Sat(model)),
        (CheckSatOutcome::Unsat(core), CheckSatOutcome::Unsat(_)) => {
            Ok(CheckSatOutcome::Unsat(core))
        }
        (CheckSatOutcome::Sat(_), CheckSatOutcome::Unsat(_)) => Err(
            BackendError::solver_divergence(format!(
                "solver divergence detected: {primary_solver} returned sat while {secondary_solver} returned unsat"
            )),
        ),
        (CheckSatOutcome::Unsat(_), CheckSatOutcome::Sat(_)) => Err(
            BackendError::solver_divergence(format!(
                "solver divergence detected: {primary_solver} returned unsat while {secondary_solver} returned sat"
            )),
        ),
        (CheckSatOutcome::Sat(model), CheckSatOutcome::Unknown(_)) => {
            Ok(CheckSatOutcome::Sat(model))
        }
        (CheckSatOutcome::Unknown(_), CheckSatOutcome::Sat(model)) => {
            Ok(CheckSatOutcome::Sat(model))
        }
        (CheckSatOutcome::Unsat(core), CheckSatOutcome::Unknown(_)) => {
            Ok(CheckSatOutcome::Unsat(core))
        }
        (CheckSatOutcome::Unknown(_), CheckSatOutcome::Unsat(core)) => {
            Ok(CheckSatOutcome::Unsat(core))
        }
        (CheckSatOutcome::Unknown(r1), CheckSatOutcome::Unknown(r2)) => Ok(
            CheckSatOutcome::Unknown(format!("{primary_solver}: {r1}; {secondary_solver}: {r2}")),
        ),
    }
}
