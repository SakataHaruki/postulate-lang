# postulate-lang

**A deterministic, typed-IR argument verifier and stance-diff compiler in Rust — backed by SMT-LIB2 (Z3 / cvc5) and Lean 4 kernel proofs, with zero embedded LLM.**

> 日本語版ドキュメント: [README.ja.md](README.ja.md)
> For external agent / framework integration guarantees (exit codes, JSON schemas, error codes), see [docs/CONTRACT.md](docs/CONTRACT.md).

---

## Why `postulate-lang`?

Natural-language arguments frequently smuggle falsifiable assumptions into definitions, skip intermediate premises, or talk past each other without pinpointing *which* assumption causes two positions to diverge.

`postulate-lang` acts as a **compiler for deductive structure**:

1. **Strict 4-Element Separation**:
   - **Definitions** (conservative, acyclic abbreviations — smuggling assumptions into definitions is statically rejected)
   - **Postulates** (explicit falsifiable assumptions, classified as `fundamental` or scope-narrowing `auxiliary`)
   - **Derivations** (step-by-step intermediate deductions for localizing the first deductive leap)
   - **Claims** (target conclusions evaluated under named **Stances**)
2. **Validity vs. Soundness Separation**:
   - Checks formal deductive **validity** ($\Delta \cup \Gamma \models \varphi$), never real-world empirical truth.
3. **Zero Embedded LLM**:
   - Natural-language parsing belongs to humans or external AI agents. `postulate-lang` is a 100% deterministic, single-binary CLI with structured JSON output designed for agent self-correction loops and reproducible audits.
4. **Two-Layer Verification Architecture**:
   - **SMT-LIB2 Layer (Z3 / cvc5)**: consistency checking (vacuous-truth guard), counterexample model generation, step-level leap localization, single & All-MUS / All-MSS enumeration, stance diff (minimal conflict cores & pivot postulates), and optional Z3 ↔ cvc5 `--cross-check`.
   - **Lean 4 Kernel Layer (`dump-lean` / `prove`)**: standalone Lean 4 core proof verification (zero `sorry`, no Mathlib required) for an $O(1)$ Trusted Computing Base (TCB).

---

## Quick Example (`.post` Reversible Surface Syntax)

Typed IR v0.2 supports both JSON (SSOT schema) and a **1-to-1 lossless `.post` surface syntax** (`parse(print(doc)) == doc`):

```text
schema "0.1"
title "Implicit Assumption Leap & Completion (Remote Work Productivity)"

sort Team "An engineering or research team"

symbol remote_work(Team) : Bool "Team operates primarily remotely"
symbol high_coordination_cost(Team) : Bool "Team suffers high synchronous coordination overhead"
symbol deep_focus(Team) : Bool "Team achieves uninterrupted deep focus time"
symbol net_productive(Team) : Bool "Team is net productive overall"
symbol alpha : Team "Concrete team Alpha"

def balanced_remote(t : Team) : Bool :=
  remote_work(t) && !high_coordination_cost(t)
  "A team is balanced_remote iff it works remotely and does not incur high coordination cost."

postulate fundamental p_alpha_remote :=
  remote_work(alpha)
  "Team Alpha operates remotely."
postulate auxiliary("Implicit assumption made explicit") p_alpha_low_coord :=
  !high_coordination_cost(alpha)
  "Team Alpha does not suffer high coordination cost."
postulate auxiliary("Assumes quiet home workspace") p_balanced_implies_focus :=
  forall (t : Team) . balanced_remote(t) => deep_focus(t)
  "Every balanced remote team achieves deep focus."
postulate fundamental p_focus_implies_productive :=
  forall (t : Team) . deep_focus(t) => net_productive(t)
  "Every team with deep focus is net productive."

claim c_alpha_productive :=
  net_productive(alpha)
  "Team Alpha is net productive."

stance stance_incomplete "Incomplete Argument" {
  adopt p_alpha_remote, p_balanced_implies_focus, p_focus_implies_productive
  claim c_alpha_productive
  step step_1 from [p_alpha_remote, p_balanced_implies_focus, balanced_remote] :=
    deep_focus(alpha)
    "Leap: claims deep focus without establishing low coordination cost."
}
```

Running `postulate check` on `stance_incomplete` detects the exact leap at `step_1` and produces a concrete counterexample (`remote_work(alpha) = true`, `high_coordination_cost(alpha) = true`). Adding `p_alpha_low_coord` restores validity, isolates any redundant postulates, and verifies in Lean 4's kernel (`KERNEL VERIFIED`).

---

## Installation & Prerequisites

- **Rust** (Edition 2024): `cargo build --release --locked` produces `target/release/postulate` (or `target\release\postulate.exe` on Windows).
- **SMT Solver** (required for `check`, `diff`, `render` without `--no-verify`): `z3` (default) and/or `cvc5` on `PATH` (both required for `--cross-check`).
- **Lean 4** (optional, required only for `prove`): `lean` on `PATH` or `~/.elan/bin/lean` (no Mathlib needed).

### Verified Environment

- **OS**: Windows 11 (x86_64)
- **Rust / Cargo**: `1.100.1` (Edition 2024; dependencies pinned in `Cargo.lock`)
- **SMT Solver**: `Z3 4.16.0`
- **Lean 4** (optional): `4.37.1`

### Minimal Runnable Example & Expected Output

```bash
cargo build --release --locked
./target/release/postulate check examples/implicit_assumption_leap.json --stance stance_incomplete --format human
```

Expected output:

```text
=== Check Report: Implicit Assumption Leap & Completion (Remote Work Productivity) (solver=z3, timeout=5000ms) ===

[Stance: stance_incomplete (Incomplete Argument (Missing Low-Coordination Assumption))]
  Consistency: CONSISTENT
  Claims:
    - c_alpha_productive: INVALID (counterexample found)
        alpha : Team = Team!val!0
        deep_focus : Bool = false
        has_modern_laptops : Bool = false
        high_coordination_cost : Bool = true
        net_productive : Bool = false
        remote_work : Bool = true
  Derivation Steps:
    - step_1: INVALID (deductive leap)
    - step_2: VALID (used: [step_1, p_focus_implies_productive])
  First Invalid Step: step_1
```

---

## CLI Commands

| Command | Purpose |
| :--- | :--- |
| `postulate schema [--out FILE]` | Emit JSON Schema (Draft-07) for Typed IR v0.2 |
| `postulate validate <FILE>` | Run static type, acyclicity, and conservative-definition checks (no solver needed) |
| `postulate check <FILE> [--stance ID] [--all-cores] [--cross-check]` | Verify consistency, validity, counterexamples, first invalid step, and minimal sufficient postulates |
| `postulate diff <FILE> --stance-a A --stance-b B [--all-cores] [--cross-check]` | Compare two stances: shared/unique postulates, joint compatibility, minimal conflict cores, and pivot postulates |
| `postulate prove <FILE> [--stance ID]` | Independently verify claims via the Lean 4 kernel (zero `sorry`) |
| `postulate render <FILE> [--format text\|mermaid] [--no-verify]` | Render argument trees or Mermaid DAGs (single stance or stance diff) |
| `postulate fmt <FILE> [--out FILE]` | Format JSON IR or `.post` into canonical `.post` syntax |
| `postulate parse <FILE> [--out FILE]` | Parse `.post` (or JSON) into canonical Typed IR JSON |
| `postulate dump-smt2 <FILE> --stance ID [--claim ID]` | Audit the generated SMT-LIB2 script |
| `postulate dump-lean <FILE> --stance ID [--claim ID]` | Audit or manually extend the generated standalone Lean 4 file |

---

## Academic Positioning

`postulate-lang` sits between two established research lineages:

- **Formal / Computational Argumentation** (Dung 1995, ASPIC+, Carneades): models non-monotonic defeat, preferences, and proof standards. `postulate-lang` intentionally restricts itself to **monotonic classical logic** (Typed FOL + LIA/LRA/NIA/NRA + finite Enums) to guarantee crisp deductive validity, counterexamples, and kernel-checkable proofs.
- **Neuro-Symbolic LLM + Solver Pipelines** (Logic-LM, LINC): embed LLMs directly in a single-problem QA pipeline. `postulate-lang` decouples the deterministic compiler from any LLM and adds **conservative definition enforcement** and **multi-stance postulate diffing** (conflict cores & pivot postulates).

---

## Current Scope & Honest Limitations (v0.2)

- **Formalization Fidelity**: `postulate-lang` verifies the formal IR/text given to it; semantic translation errors from natural language remain the responsibility of the human or external agent.
- **Lean 4 Real Arithmetic**: The standalone Lean 4 core backend verifies `Prop`, Typed FOL, `Enum`, and `Int` fragments without Mathlib; `Sort::Real` is honestly reported as `unsupported_fragment` rather than approximated with `Float`/`Rat`.
- **Undecidable Fragments**: Heavily quantified or nonlinear arithmetic queries may return `unknown` on timeout; `postulate-lang` never rounds `unknown` to `valid` or `invalid`.
- **Monotonic Logic Only**: Defeasible rules, probabilities, and preference rankings are outside the core kernel by design.

---

## Support & Contributing

This repository is maintained as an individual research and verification tool and is provided **as-is, on a best-effort basis** with no SLA or guarantee of backward compatibility before `1.0.0`.

- **Issues**: Bug reports with minimal reproducible `.post` or JSON inputs (and solver versions) are welcome.
- **Pull Requests**: Small, focused PRs aligned with the deterministic, zero-LLM scope in [docs/CONTRACT.md](docs/CONTRACT.md) are appreciated; please open an issue before large architectural changes.

---

## License

Dual-licensed under either of:

- Apache License, Version 2.0 ([LICENSE-APACHE](LICENSE-APACHE))
- MIT License ([LICENSE-MIT](LICENSE-MIT))

at your option.
