# postulate-lang External Interface Contract (v0.2)

This document specifies the deterministic contract between `postulate-lang` and any external caller (AI agents, orchestration frameworks, CI pipelines, or downstream analysis tools).

`postulate-lang` intentionally embeds **zero LLM or probabilistic logic**. External systems are responsible for translating natural language to/from the Typed IR or `.post` surface syntax; `postulate-lang` guarantees 100% deterministic verification over the formal representation.

---

## 1. Input Formats & Schema Versioning

- **Supported Schema Versions**: `"0.1"` and `"0.2"` (`CURRENT_SCHEMA_VERSION = "0.2"`).
  - Canonical JSON Schema: `postulate schema` (or `schemas/postulate_ir_v0_2.schema.json`).
  - v0.2 is a strictly additive superset of v0.1 (`enums`, `EnumLit`, `Ite`, `Mul`, `Div`).
- **Dual Input Auto-Detection**:
  - Files ending in `.post` (or not starting with `{`) are parsed via the lossless `.post` surface syntax (`parse_post`).
  - Files starting with `{` are parsed as Typed IR JSON.
  - Round-trip invariant: for every valid `Document` $D$, `parse_post(print_post(D)) == Ok(D)`.
- **Metadata Non-Interference Guarantee**:
  - `title`, `description`, `natural_text`, `condition_note`, and `stance.name` are pure metadata. They never participate in static type checking, SMT-LIB2 compilation, or Lean 4 proof generation.

---

## 2. Deterministic CLI Exit Code Contract

| Exit Code | Constant | Meaning |
| :---: | :--- | :--- |
| `0` | `EXIT_OK` | Command completed cleanly (`validate`: IR valid; `check`/`diff`/`prove`/`render`/`fmt`/`parse`: execution succeeded). |
| `2` | `EXIT_INPUT_OR_SEMA_ERROR` | File I/O failure, JSON/`.post` syntax error, static semantic validation failure (`E001`–`E019`), invalid CLI flag combination, or unknown ID reference (`E_INVALID_REFERENCE`). |
| `3` | `EXIT_BACKEND_ERROR` | External solver/prover binary unavailable (`E_SOLVER_UNAVAILABLE`) or protocol/serialization error (`E_SOLVER_PROTOCOL`). |
| `4` | `EXIT_SOLVER_DIVERGENCE` | **Critical soundness alert** (`E_SOLVER_DIVERGENCE`): under `--cross-check`, Z3 and cvc5 returned conflicting `sat` vs `unsat` verdicts on the same query. |

When `--format json` is active and an error occurs, `postulate` emits a structured JSON `ErrorReport` to stdout:

```json
{
  "ok": false,
  "stage": "io | parse | sema | backend",
  "error_code": "E_IO | E_PARSE | E_SEMA_VALIDATION | E_INVALID_REFERENCE | E_SOLVER_UNAVAILABLE | E_SOLVER_PROTOCOL | E_SOLVER_DIVERGENCE",
  "error": "<human-readable detail>",
  "validation": { "...optional ValidationReport when stage == sema..." }
}
```

---

## 3. Static Validation Diagnostic Codes (`validate`)

| Code | Condition |
| :--- | :--- |
| `E001_UNSUPPORTED_SCHEMA_VERSION` | `schema_version` is not in `["0.1", "0.2"]`. |
| `E002_DUPLICATE_ID` | Duplicate sort, enum, variant, symbol, definition, postulate, claim, stance, or derivation step ID. |
| `E003_UNKNOWN_SORT` | Reference to an undeclared `Domain` or `Enum` sort. |
| `E004_UNKNOWN_SYMBOL` | Application of an undeclared symbol or definition. |
| `E005_DEFINITION_SHADOWS_SYMBOL` | Definition reuses a primitive symbol name (violates conservative extension). |
| `E006_CYCLIC_DEFINITION` | Direct or mutual recursion among definitions (must form an acyclic DAG). |
| `E007_UNBOUND_VARIABLE` | Free variable outside definition parameters or quantifiers. |
| `E008_ARITY_MISMATCH` | Wrong number of arguments to a symbol/definition. |
| `E009_SORT_MISMATCH` | Operand, argument, definition body, or `ite` branch sort mismatch. |
| `E010_NON_BOOL_FORMULA` | Postulate, claim, derivation step, or boolean operand does not have sort `Bool`. |
| `E011_UNKNOWN_REFERENCE` | Unknown postulate, claim, or derivation premise ID in a stance. |
| `E012_INVALID_LITERAL` | Non-finite floating-point literal (`NaN` / `Inf`). |
| `E013_INVALID_VARIADIC_ARITY` | Empty `and`/`or`/`forall`/`exists` or fewer than 2 arguments to `add`/`mul`. |
| `E014_DUPLICATE_PARAM` | Duplicate parameter name in a definition or quantifier. |
| `E015_DERIVATION_FORWARD_REF` | Derivation step references itself or a later step. |
| `E016_RESERVED_SORT_NAME` | Redeclaring `Bool`, `Int`, or `Real`. |
| `E017_INVALID_ENUM_DECL` | `EnumDecl` declares zero variants. |
| `E018_UNKNOWN_ENUM_VARIANT` | `EnumLit` references an undeclared variant. |
| `E019_DIVISION_BY_ZERO` | `Div` has literal zero (`0` or `0.0`) as denominator. |

---

## 4. Verification Semantics & Honesty Guarantees

1. **Validity vs. Soundness**:
   - `postulate` verifies formal deductive **validity** ($\Delta \cup \Gamma \models \varphi$) and never judges the real-world truth of postulates.
2. **Vacuous Truth Guard**:
   - Postulate consistency ($\Delta \cup \Gamma$ satisfiable) is checked before claims. If inconsistent, claims are reported as `vacuously_valid_due_to_inconsistent_postulates` with the minimal unsat core rather than `valid`.
3. **Unknown Honesty**:
   - Solver `unknown` (timeout or undecidable quantified/nonlinear fragment) is never rounded to `valid` or `invalid`.
   - Under `--all-cores --max-cores N`, if enumeration hits `N` with additional cores remaining or encounters an `unknown` branch, `cores_truncated: true` is always set.
4. **Cross-Check Non-Fallback (`--cross-check`)**:
   - Runs every query on both Z3 and cvc5. If the secondary solver binary is unavailable, returns exit code `3` (`E_SOLVER_UNAVAILABLE`) without falling back to single-solver mode.
5. **Lean 4 Kernel Soundness (`prove` / `dump-lean`)**:
   - Generates standalone Lean 4 core code (no Mathlib, zero `sorry`).
   - `Sort::Real` is explicitly reported as `unsupported_fragment` rather than unsoundly approximated with `Float` or `Rat`.
   - A claim is reported as `kernel_verified` if and only if `lean` exits `0` with zero `sorry`. Failure of automatic tactics is reported as `unverified_by_kernel` (never conflated with `invalid`).

---

## 5. Recommended External Agent Loop

```text
1. Translate natural-language argument -> IR JSON (or `.post`)
2. postulate validate <file> --format json
     -> on exit 2: repair static/conservative-definition diagnostics
3. postulate check <file> --all-cores --format json
     -> inspect consistency, counterexamples, first_invalid_step, minimal_sufficient_postulates
4. postulate diff <file> --stance-a A --stance-b B --all-cores --format json
     -> isolate minimal conflict cores and pivot postulates
5. (Optional) postulate prove <file> --format json
     -> independently verify deductive claims in Lean 4's O(1) kernel
6. postulate render <file> --format mermaid
     -> emit human-auditable argument DAG
```
