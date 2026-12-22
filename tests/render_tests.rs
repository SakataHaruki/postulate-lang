use std::fs;
use std::path::Path;

use postulate_lang::backend::{SolverConfig, SolverKind};
use postulate_lang::diff::diff_stances;
use postulate_lang::engine::check_document;
use postulate_lang::ir::Document;
use postulate_lang::render::{
    render_check_mermaid, render_check_text, render_diff_mermaid, render_diff_text,
    render_ir_mermaid, render_ir_text,
};

fn load_example(name: &str) -> Document {
    let path = Path::new("examples").join(name);
    let raw = fs::read_to_string(&path).expect("failed to read example");
    serde_json::from_str(&raw).expect("failed to parse example JSON")
}

#[test]
fn render_ir_text_and_mermaid_implicit_leap() {
    let doc = load_example("implicit_assumption_leap.json");

    let text = render_ir_text(&doc, Some("stance_incomplete"));
    assert!(text.contains("=== Argument Tree (IR Only):"));
    assert!(text.contains("[DEF] balanced_remote:"));
    assert!(text.contains("[Stance: stance_incomplete"));
    assert!(!text.contains("[Stance: stance_completed"));
    assert!(text.contains("[CLAIM] c_alpha_productive:"));
    assert!(text.contains("[STEP] step_2:"));
    assert!(text.contains("[STEP] step_1:"));

    let mmd = render_ir_mermaid(&doc, Some("stance_incomplete"));
    assert!(mmd.starts_with("flowchart LR\n"));
    assert!(mmd.contains("classDef def "));
    assert!(mmd.contains("balanced_remote"));
    assert!(mmd.contains("step_1"));
    assert!(mmd.contains("step_2"));
    assert!(mmd.contains("-->"));
}

#[test]
fn render_ir_text_handles_shared_dag_step_without_duplication() {
    let mut doc = load_example("implicit_assumption_leap.json");
    let st = doc
        .stances
        .iter_mut()
        .find(|s| s.id == "stance_incomplete")
        .unwrap();
    let step_3 = st.derivation[1].clone();
    let mut step_3 = step_3;
    step_3.id = "step_3".to_string();
    step_3.premises = vec!["step_1".to_string()];
    step_3.natural_text = "Alternative branch reusing step_1.".to_string();
    st.derivation.push(step_3);

    let text = render_ir_text(&doc, Some("stance_incomplete"));
    assert!(text.contains("[STEP] step_2:"));
    assert!(text.contains("[STEP] step_3:"));
    assert!(text.contains("[STEP] step_1 (see above)"));
}

#[test]
fn render_check_text_and_mermaid_with_z3() {
    let doc = load_example("implicit_assumption_leap.json");
    let config = SolverConfig {
        solver: SolverKind::Z3,
        timeout_ms: 5000,
        ..SolverConfig::default()
    };
    let report = check_document(&doc, None, &config).expect("z3 check failed");

    let text = render_check_text(&doc, &report);
    assert!(text.contains("[CLAIM:INVALID] c_alpha_productive:"));
    assert!(text.contains("INVALID <<< FIRST LEAP"));
    assert!(text.contains("Counterexample:"));
    assert!(text.contains("[CLAIM:VALID] c_alpha_productive:"));
    assert!(text.contains("Minimal Sufficient Postulates:"));
    assert!(text.contains("Redundant Postulates (unused):"));
    assert!(text.contains("p_alpha_laptops"));

    let mmd = render_check_mermaid(&doc, &report);
    assert!(mmd.starts_with("flowchart LR\n"));
    assert!(mmd.contains("FIRST LEAP"));
    assert!(mmd.contains("Counterexample"));
    assert!(mmd.contains("redundant"));
    assert!(mmd.contains("-->|supports|"));
}

#[test]
fn render_diff_text_and_mermaid_with_z3() {
    let doc = load_example("stance_conflict_carbon_policy.json");
    let config = SolverConfig {
        solver: SolverKind::Z3,
        timeout_ms: 5000,
        ..SolverConfig::default()
    };
    let report = diff_stances(&doc, "pro_carbon_tax", "subsidy_first", &config)
        .expect("z3 diff failed");

    let text = render_diff_text(&doc, &report);
    assert!(text.contains("=== Stance Diff Tree: pro_carbon_tax vs subsidy_first"));
    assert!(text.contains("Joint Compatibility: INCOMPATIBLE"));
    assert!(text.contains("minimal conflict core:"));
    assert!(text.contains("[DIVERGES]"));
    assert!(text.contains("Pivot Postulates:"));

    let mmd = render_diff_mermaid(&doc, &report);
    assert!(mmd.starts_with("flowchart LR\n"));
    assert!(mmd.contains("MINIMAL CONFLICT CORE"));
    assert!(mmd.contains("-.->|conflicts|"));
    assert!(mmd.contains("-->|pivot|"));
}
