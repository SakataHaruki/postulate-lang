use std::collections::{HashMap, HashSet};
use std::fmt::Write as _;

use crate::diff::{ClaimVerdict, JointCompatibility, StanceDiffReport};
use crate::engine::{
    CheckReport, ClaimStatus, ConsistencyStatus, DerivationStepReport, StanceCheckReport,
    StepStatus,
};
use crate::ir::{Claim, Definition, DerivationStep, Document, Postulate, PostulateKind, Stance};

const MAX_LABEL_CHARS: usize = 72;

struct Maps<'a> {
    defs: HashMap<&'a str, &'a Definition>,
    posts: HashMap<&'a str, &'a Postulate>,
    claims: HashMap<&'a str, &'a Claim>,
}

impl<'a> Maps<'a> {
    fn from_doc(doc: &'a Document) -> Self {
        Self {
            defs: doc.definitions.iter().map(|d| (d.name.as_str(), d)).collect(),
            posts: doc.postulates.iter().map(|p| (p.id.as_str(), p)).collect(),
            claims: doc.claims.iter().map(|c| (c.id.as_str(), c)).collect(),
        }
    }
}

/// Render static IR structure as an indented Unicode tree (no solver required).
pub fn render_ir_text(doc: &Document, stance_filter: Option<&str>) -> String {
    let maps = Maps::from_doc(doc);
    let mut out = String::new();
    let _ = writeln!(out, "=== Argument Tree (IR Only): {} ===", doc.title);
    write_definitions_text(&mut out, &doc.definitions);

    let stances: Vec<&Stance> = doc
        .stances
        .iter()
        .filter(|s| stance_filter.is_none_or(|f| s.id == f))
        .collect();

    if stances.is_empty() {
        let _ = writeln!(out, "\n(no matching stances)");
        return out;
    }

    for st in stances {
        let _ = writeln!(out, "\n[Stance: {} ({})] (UNVERIFIED)", st.id, st.name);
        let step_map: HashMap<&str, &DerivationStep> =
            st.derivation.iter().map(|s| (s.id.as_str(), s)).collect();

        if !st.claims.is_empty() {
            let _ = writeln!(out, "  Claims:");
            for (ci, claim_id) in st.claims.iter().enumerate() {
                let is_last = ci + 1 == st.claims.len();
                let branch = if is_last { "└── " } else { "├── " };
                let cont = if is_last { "    " } else { "│   " };
                let text = maps
                    .claims
                    .get(claim_id.as_str())
                    .map(|c| truncate(&c.natural_text, MAX_LABEL_CHARS))
                    .unwrap_or_default();
                let _ = writeln!(out, "  {branch}[CLAIM] {claim_id}: {text}");
                if !st.adopted_postulates.is_empty() {
                    let _ = writeln!(out, "  {cont}└── Adopted postulates (not minimized):");
                    write_id_list_text(&mut out, &format!("  {cont}    "), &st.adopted_postulates, &maps, "POST");
                }
            }
        }

        if !st.derivation.is_empty() {
            let _ = writeln!(out, "  Derivation:");
            let roots = derivation_roots(&st.derivation);
            let mut expanded = HashSet::new();
            for (ri, root_id) in roots.iter().enumerate() {
                write_ir_step_tree(
                    &mut out,
                    root_id,
                    &step_map,
                    &maps,
                    "  ",
                    ri + 1 == roots.len(),
                    &mut expanded,
                );
            }
        }
    }

    out
}

/// Render verified `CheckReport` as an indented Unicode argument tree.
pub fn render_check_text(doc: &Document, report: &CheckReport) -> String {
    let maps = Maps::from_doc(doc);
    let mut out = String::new();
    let _ = writeln!(
        out,
        "=== Argument Tree: {} (solver={}, timeout={}ms) ===",
        report.title, report.solver, report.timeout_ms
    );
    write_definitions_text(&mut out, &doc.definitions);

    for st in &report.stances {
        let consistency = match &st.consistency {
            ConsistencyStatus::Consistent => "CONSISTENT".to_string(),
            ConsistencyStatus::Inconsistent {
                minimal_unsat_core, ..
            } => format!("INCONSISTENT (MUS: [{}])", minimal_unsat_core.join(", ")),
            ConsistencyStatus::Unknown { reason } => format!("UNKNOWN ({reason})"),
        };
        let _ = writeln!(
            out,
            "\n[Stance: {} ({})] {}",
            st.stance_id, st.stance_name, consistency
        );

        if let ConsistencyStatus::Inconsistent {
            minimal_unsat_core, ..
        } = &st.consistency
        {
            let _ = writeln!(out, "  Minimal Conflict Core:");
            write_id_list_text(&mut out, "    ", minimal_unsat_core, &maps, "CONFLICT");
        }

        if !st.claims.is_empty() {
            let _ = writeln!(out, "  Claims:");
            for (ci, c) in st.claims.iter().enumerate() {
                let is_last = ci + 1 == st.claims.len();
                let branch = if is_last { "└── " } else { "├── " };
                let cont = if is_last { "    " } else { "│   " };
                let badge = match &c.status {
                    ClaimStatus::Valid { .. } => "VALID",
                    ClaimStatus::Invalid { .. } => "INVALID",
                    ClaimStatus::VacuouslyValidDueToInconsistentPostulates { .. } => "VACUOUS",
                    ClaimStatus::Unknown { .. } => "UNKNOWN",
                };
                let _ = writeln!(
                    out,
                    "  {branch}[CLAIM:{badge}] {}: {}",
                    c.claim_id,
                    truncate(&c.natural_text, MAX_LABEL_CHARS)
                );
                let child_prefix = format!("  {cont}");
                match &c.status {
                    ClaimStatus::Valid {
                        minimal_sufficient_postulates,
                        redundant_postulates,
                        ..
                    } => {
                        let has_redundant = !redundant_postulates.is_empty();
                        if !minimal_sufficient_postulates.is_empty() {
                            let b = if has_redundant { "├── " } else { "└── " };
                            let p = if has_redundant {
                                format!("{child_prefix}│   ")
                            } else {
                                format!("{child_prefix}    ")
                            };
                            let _ = writeln!(out, "{child_prefix}{b}Minimal Sufficient Postulates:");
                            write_id_list_text(
                                &mut out,
                                &p,
                                minimal_sufficient_postulates,
                                &maps,
                                "POST",
                            );
                        }
                        if has_redundant {
                            let _ = writeln!(out, "{child_prefix}└── Redundant Postulates (unused):");
                            write_id_list_text(
                                &mut out,
                                &format!("{child_prefix}    "),
                                redundant_postulates,
                                &maps,
                                "REDUNDANT",
                            );
                        }
                    }
                    ClaimStatus::Invalid { counterexample } => {
                        if let Some(model) = counterexample
                            && !model.assignments.is_empty()
                        {
                            let _ = writeln!(out, "{child_prefix}└── Counterexample:");
                            for (ai, a) in model.assignments.iter().enumerate() {
                                let ab = if ai + 1 == model.assignments.len() {
                                    "└── "
                                } else {
                                    "├── "
                                };
                                let _ = writeln!(
                                    out,
                                    "{child_prefix}    {ab}{} : {} = {}",
                                    a.symbol, a.return_sort, a.value
                                );
                            }
                        }
                    }
                    ClaimStatus::VacuouslyValidDueToInconsistentPostulates {
                        inconsistent_core,
                    } => {
                        let _ = writeln!(out, "{child_prefix}└── Inconsistent Core:");
                        write_id_list_text(
                            &mut out,
                            &format!("{child_prefix}    "),
                            inconsistent_core,
                            &maps,
                            "CONFLICT",
                        );
                    }
                    ClaimStatus::Unknown { reason } => {
                        let _ = writeln!(out, "{child_prefix}└── Reason: {reason}");
                    }
                }
            }
        }

        if !st.derivation_steps.is_empty() {
            let _ = writeln!(out, "  Derivation:");
            let step_map: HashMap<&str, &DerivationStepReport> = st
                .derivation_steps
                .iter()
                .map(|s| (s.step_id.as_str(), s))
                .collect();
            let roots = derivation_report_roots(&st.derivation_steps);
            let mut expanded = HashSet::new();
            for (ri, root_id) in roots.iter().enumerate() {
                write_check_step_tree(
                    &mut out,
                    root_id,
                    &step_map,
                    st.first_invalid_step.as_deref(),
                    &maps,
                    "  ",
                    ri + 1 == roots.len(),
                    &mut expanded,
                );
            }
        }
    }

    out
}

/// Render `StanceDiffReport` as an indented Unicode tree.
pub fn render_diff_text(doc: &Document, report: &StanceDiffReport) -> String {
    let maps = Maps::from_doc(doc);
    let mut out = String::new();
    let _ = writeln!(
        out,
        "=== Stance Diff Tree: {} vs {} ({}) ===",
        report.stance_a.id, report.stance_b.id, report.title
    );

    let _ = writeln!(out, "\nPostulate Sets:");
    let _ = writeln!(out, "  ├── Shared ({}):", report.postulate_set_diff.shared.len());
    write_id_list_text(
        &mut out,
        "  │   ",
        &report.postulate_set_diff.shared,
        &maps,
        "SHARED",
    );
    let _ = writeln!(
        out,
        "  ├── Only in {} ({}):",
        report.stance_a.id,
        report.postulate_set_diff.only_in_a.len()
    );
    write_id_list_text(
        &mut out,
        "  │   ",
        &report.postulate_set_diff.only_in_a,
        &maps,
        "ONLY-A",
    );
    let _ = writeln!(
        out,
        "  └── Only in {} ({}):",
        report.stance_b.id,
        report.postulate_set_diff.only_in_b.len()
    );
    write_id_list_text(
        &mut out,
        "      ",
        &report.postulate_set_diff.only_in_b,
        &maps,
        "ONLY-B",
    );

    match &report.joint_compatibility {
        JointCompatibility::Compatible => {
            let _ = writeln!(out, "\nJoint Compatibility: COMPATIBLE");
        }
        JointCompatibility::Incompatible {
            minimal_conflict_core,
            from_shared,
            from_a_only,
            from_b_only,
            ..
        } => {
            let _ = writeln!(
                out,
                "\nJoint Compatibility: INCOMPATIBLE (minimal conflict core: [{}])",
                minimal_conflict_core.join(", ")
            );
            let _ = writeln!(
                out,
                "  ├── from shared: [{}]",
                from_shared.join(", ")
            );
            let _ = writeln!(
                out,
                "  ├── from {}: [{}]",
                report.stance_a.id,
                from_a_only.join(", ")
            );
            let _ = writeln!(
                out,
                "  └── from {}: [{}]",
                report.stance_b.id,
                from_b_only.join(", ")
            );
        }
        JointCompatibility::Unknown { reason } => {
            let _ = writeln!(out, "\nJoint Compatibility: UNKNOWN ({reason})");
        }
    }

    if !report.claim_comparisons.is_empty() {
        let _ = writeln!(out, "\nClaim Comparisons:");
        for (i, cc) in report.claim_comparisons.iter().enumerate() {
            let is_last = i + 1 == report.claim_comparisons.len();
            let branch = if is_last { "└── " } else { "├── " };
            let cont = if is_last { "    " } else { "│   " };
            let div = if cc.diverges { " [DIVERGES]" } else { "" };
            let _ = writeln!(
                out,
                "  {branch}[CLAIM]{div} {}: {}",
                cc.claim_id,
                truncate(&cc.natural_text, MAX_LABEL_CHARS)
            );
            let has_pivots = !cc.pivot_postulates_a.is_empty() || !cc.pivot_postulates_b.is_empty();
            let _ = writeln!(
                out,
                "  {cont}├── {}: {}",
                report.stance_a.id,
                format_verdict_short(&cc.stance_a_verdict)
            );
            let b_branch = if has_pivots { "├── " } else { "└── " };
            let _ = writeln!(
                out,
                "  {cont}{b_branch}{}: {}",
                report.stance_b.id,
                format_verdict_short(&cc.stance_b_verdict)
            );
            if has_pivots {
                let _ = writeln!(
                    out,
                    "  {cont}└── Pivot Postulates: {}=[{}], {}=[{}]",
                    report.stance_a.id,
                    cc.pivot_postulates_a.join(", "),
                    report.stance_b.id,
                    cc.pivot_postulates_b.join(", ")
                );
            }
        }
    }

    out
}

/// Render static IR structure as a Mermaid `flowchart LR` DAG diagram.
pub fn render_ir_mermaid(doc: &Document, stance_filter: Option<&str>) -> String {
    let mut ids = MermaidIds::default();
    let mut out = String::new();
    let _ = writeln!(out, "flowchart LR");
    write_mermaid_styles(&mut out);

    if !doc.definitions.is_empty() {
        let _ = writeln!(out, "  subgraph defs[\"Definitions (conservative)\"]");
        for d in &doc.definitions {
            let nid = ids.id("def", &d.name);
            let label = escape_mermaid(&format!(
                "DEF {}<br/>{}",
                d.name,
                truncate(&d.natural_text, MAX_LABEL_CHARS)
            ));
            let _ = writeln!(out, "    {nid}([\"{label}\"]):::def");
        }
        let _ = writeln!(out, "  end");
    }

    let stances: Vec<&Stance> = doc
        .stances
        .iter()
        .filter(|s| stance_filter.is_none_or(|f| s.id == f))
        .collect();

    for st in stances {
        let sg = ids.id("sg", &st.id);
        let _ = writeln!(
            out,
            "  subgraph {sg}[\"Stance: {} ({})\"]",
            escape_mermaid(&st.id),
            escape_mermaid(&st.name)
        );
        let mut node_map: HashMap<&str, String> = HashMap::new();

        for pid in &st.adopted_postulates {
            if let Some(p) = doc.postulates.iter().find(|x| &x.id == pid) {
                let nid = ids.id("post", &format!("{}_{}", st.id, p.id));
                let (tag, cls) = postulate_style(p);
                let label = escape_mermaid(&format!(
                    "{tag} {}<br/>{}",
                    p.id,
                    truncate(&p.natural_text, MAX_LABEL_CHARS)
                ));
                let _ = writeln!(out, "    {nid}[\"{label}\"]:::{cls}");
                node_map.insert(p.id.as_str(), nid);
            }
        }

        for step in &st.derivation {
            let nid = ids.id("step", &format!("{}_{}", st.id, step.id));
            let label = escape_mermaid(&format!(
                "STEP {}<br/>{}",
                step.id,
                truncate(&step.natural_text, MAX_LABEL_CHARS)
            ));
            let _ = writeln!(out, "    {nid}[\"{label}\"]:::stepUnknown");
            node_map.insert(step.id.as_str(), nid);
        }

        for step in &st.derivation {
            let dst = &node_map[step.id.as_str()];
            for prem in &step.premises {
                if let Some(src) = node_map.get(prem.as_str()) {
                    let _ = writeln!(out, "    {src} --> {dst}");
                }
            }
        }

        for cid in &st.claims {
            if let Some(c) = doc.claims.iter().find(|x| &x.id == cid) {
                let nid = ids.id("claim", &format!("{}_{}", st.id, c.id));
                let label = escape_mermaid(&format!(
                    "CLAIM {}<br/>{}",
                    c.id,
                    truncate(&c.natural_text, MAX_LABEL_CHARS)
                ));
                let _ = writeln!(out, "    {nid}([\"{label}\"]):::claimUnknown");
            }
        }

        let _ = writeln!(out, "  end");
    }

    out
}

/// Render verified `CheckReport` as a Mermaid `flowchart LR` DAG diagram.
pub fn render_check_mermaid(doc: &Document, report: &CheckReport) -> String {
    let maps = Maps::from_doc(doc);
    let mut ids = MermaidIds::default();
    let mut out = String::new();
    let _ = writeln!(out, "flowchart LR");
    write_mermaid_styles(&mut out);

    if !doc.definitions.is_empty() {
        let _ = writeln!(out, "  subgraph defs[\"Definitions (conservative)\"]");
        for d in &doc.definitions {
            let nid = ids.id("def", &d.name);
            let label = escape_mermaid(&format!(
                "DEF {}<br/>{}",
                d.name,
                truncate(&d.natural_text, MAX_LABEL_CHARS)
            ));
            let _ = writeln!(out, "    {nid}([\"{label}\"]):::def");
        }
        let _ = writeln!(out, "  end");
    }

    for st in &report.stances {
        write_stance_check_mermaid(&mut out, st, &maps, &mut ids);
    }

    out
}

fn write_stance_check_mermaid(
    out: &mut String,
    st: &StanceCheckReport,
    maps: &Maps<'_>,
    ids: &mut MermaidIds,
) {
    let sg = ids.id("sg", &st.stance_id);
    let status_tag = match &st.consistency {
        ConsistencyStatus::Consistent => "CONSISTENT",
        ConsistencyStatus::Inconsistent { .. } => "INCONSISTENT",
        ConsistencyStatus::Unknown { .. } => "UNKNOWN",
    };
    let _ = writeln!(
        out,
        "  subgraph {sg}[\"Stance: {} ({}) [{status_tag}]\"]",
        escape_mermaid(&st.stance_id),
        escape_mermaid(&st.stance_name)
    );

    let conflict_set: HashSet<&str> = match &st.consistency {
        ConsistencyStatus::Inconsistent {
            minimal_unsat_core, ..
        } => minimal_unsat_core.iter().map(|s| s.as_str()).collect(),
        _ => HashSet::new(),
    };

    let mut used_in_any_valid: HashSet<&str> = HashSet::new();
    let mut all_redundant: HashSet<&str> = HashSet::new();
    for c in &st.claims {
        if let ClaimStatus::Valid {
            minimal_sufficient_postulates,
            redundant_postulates,
            ..
        } = &c.status
        {
            for p in minimal_sufficient_postulates {
                used_in_any_valid.insert(p.as_str());
            }
            for p in redundant_postulates {
                all_redundant.insert(p.as_str());
            }
        }
    }

    let mut node_map: HashMap<&str, String> = HashMap::new();
    for pid in &st.adopted_postulates {
        let nid = ids.id("post", &format!("{}_{}", st.stance_id, pid));
        let (tag, base_cls, text) = match maps.posts.get(pid.as_str()) {
            Some(p) => {
                let (t, c) = postulate_style(p);
                (t, c, truncate(&p.natural_text, MAX_LABEL_CHARS))
            }
            None => ("POST", "postFund", String::new()),
        };
        let cls = if conflict_set.contains(pid.as_str()) {
            "conflict"
        } else if all_redundant.contains(pid.as_str()) && !used_in_any_valid.contains(pid.as_str()) {
            "redundant"
        } else {
            base_cls
        };
        let label = escape_mermaid(&format!("{tag} {pid}<br/>{text}"));
        let _ = writeln!(out, "    {nid}[\"{label}\"]:::{cls}");
        node_map.insert(pid.as_str(), nid);
    }

    for step in &st.derivation_steps {
        let nid = ids.id("step", &format!("{}_{}", st.stance_id, step.step_id));
        let is_first = st.first_invalid_step.as_deref() == Some(step.step_id.as_str());
        let (badge, cls) = match &step.status {
            StepStatus::Valid { .. } => ("VALID", "stepValid"),
            StepStatus::Invalid { .. } if is_first => ("FIRST LEAP", "stepInvalid"),
            StepStatus::Invalid { .. } => ("INVALID", "stepInvalid"),
            StepStatus::VacuouslyValidDueToInconsistentPremises { .. } => ("VACUOUS", "claimVacuous"),
            StepStatus::Unknown { .. } => ("UNKNOWN", "stepUnknown"),
        };
        let label = escape_mermaid(&format!(
            "STEP {} [{badge}]<br/>{}",
            step.step_id,
            truncate(&step.natural_text, MAX_LABEL_CHARS)
        ));
        let _ = writeln!(out, "    {nid}[\"{label}\"]:::{cls}");
        node_map.insert(step.step_id.as_str(), nid);
    }

    for step in &st.derivation_steps {
        let dst = &node_map[step.step_id.as_str()];
        let min_used: HashSet<&str> = match &step.status {
            StepStatus::Valid {
                minimal_sufficient_premises,
            } => minimal_sufficient_premises.iter().map(|s| s.as_str()).collect(),
            _ => HashSet::new(),
        };
        for prem in &step.premises {
            if let Some(src) = node_map.get(prem.as_str()) {
                match &step.status {
                    StepStatus::Valid { .. } if !min_used.contains(prem.as_str()) => {
                        let _ = writeln!(out, "    {src} -.->|unused| {dst}");
                    }
                    StepStatus::Invalid { .. } => {
                        let _ = writeln!(out, "    {src} -.->|leap| {dst}");
                    }
                    _ => {
                        let _ = writeln!(out, "    {src} --> {dst}");
                    }
                }
            }
        }
    }

    for c in &st.claims {
        let nid = ids.id("claim", &format!("{}_{}", st.stance_id, c.claim_id));
        let (badge, cls) = match &c.status {
            ClaimStatus::Valid { .. } => ("VALID", "claimValid"),
            ClaimStatus::Invalid { .. } => ("INVALID", "claimInvalid"),
            ClaimStatus::VacuouslyValidDueToInconsistentPostulates { .. } => {
                ("VACUOUS", "claimVacuous")
            }
            ClaimStatus::Unknown { .. } => ("UNKNOWN", "claimUnknown"),
        };
        let label = escape_mermaid(&format!(
            "CLAIM {} [{badge}]<br/>{}",
            c.claim_id,
            truncate(&c.natural_text, MAX_LABEL_CHARS)
        ));
        let _ = writeln!(out, "    {nid}([\"{label}\"]):::{cls}");

        match &c.status {
            ClaimStatus::Valid {
                minimal_sufficient_postulates,
                ..
            } => {
                for pid in minimal_sufficient_postulates {
                    if let Some(src) = node_map.get(pid.as_str()) {
                        let _ = writeln!(out, "    {src} -->|supports| {nid}");
                    }
                }
            }
            ClaimStatus::VacuouslyValidDueToInconsistentPostulates { inconsistent_core } => {
                for pid in inconsistent_core {
                    if let Some(src) = node_map.get(pid.as_str()) {
                        let _ = writeln!(out, "    {src} -.->|conflict| {nid}");
                    }
                }
            }
            ClaimStatus::Invalid { counterexample } => {
                if let Some(model) = counterexample
                    && !model.assignments.is_empty()
                {
                    let ce_id = ids.id("ce", &format!("{}_{}", st.stance_id, c.claim_id));
                    let summary: Vec<String> = model
                        .assignments
                        .iter()
                        .take(5)
                        .map(|a| format!("{}={}", a.symbol, a.value))
                        .collect();
                    let extra = if model.assignments.len() > 5 {
                        format!("<br/>(+{} more)", model.assignments.len() - 5)
                    } else {
                        String::new()
                    };
                    let ce_label = escape_mermaid(&format!(
                        "Counterexample<br/>{}{extra}",
                        summary.join("<br/>")
                    ));
                    let _ = writeln!(out, "    {ce_id}[\"{ce_label}\"]:::conflict");
                    let _ = writeln!(out, "    {nid} -.->|refuted by| {ce_id}");
                }
            }
            ClaimStatus::Unknown { .. } => {}
        }
    }

    let _ = writeln!(out, "  end");
}

/// Render `StanceDiffReport` as a Mermaid `flowchart LR` diagram.
pub fn render_diff_mermaid(doc: &Document, report: &StanceDiffReport) -> String {
    let maps = Maps::from_doc(doc);
    let mut ids = MermaidIds::default();
    let mut out = String::new();
    let _ = writeln!(out, "flowchart LR");
    write_mermaid_styles(&mut out);

    let mut post_nodes: HashMap<&str, String> = HashMap::new();

    let conflict_set: HashSet<&str> = match &report.joint_compatibility {
        JointCompatibility::Incompatible {
            minimal_conflict_core,
            ..
        } => minimal_conflict_core.iter().map(|s| s.as_str()).collect(),
        _ => HashSet::new(),
    };

    if !report.postulate_set_diff.shared.is_empty() {
        let _ = writeln!(out, "  subgraph shared[\"Shared Postulates\"]");
        let mut non_conflict_shared = Vec::new();
        for pid in &report.postulate_set_diff.shared {
            if conflict_set.contains(pid.as_str()) {
                let nid = ids.id("sh", pid);
                let text = maps
                    .posts
                    .get(pid.as_str())
                    .map(|p| truncate(&p.natural_text, 44))
                    .unwrap_or_default();
                let _ = writeln!(
                    out,
                    "    {nid}[\"{}\"]:::conflict",
                    escape_mermaid(&format!("{pid}<br/>{text}"))
                );
                post_nodes.insert(pid.as_str(), nid);
            } else {
                non_conflict_shared.push(pid.as_str());
            }
        }
        if !non_conflict_shared.is_empty() {
            let nid = ids.id("sh", "summary");
            let items: Vec<String> = non_conflict_shared
                .iter()
                .map(|pid| format!("• {pid}"))
                .collect();
            let _ = writeln!(
                out,
                "    {nid}[\"{}\"]:::shared",
                escape_mermaid(&format!(
                    "Shared background ({})<br/>{}",
                    non_conflict_shared.len(),
                    items.join("<br/>")
                ))
            );
        }
        let _ = writeln!(out, "  end");
    }

    if !report.postulate_set_diff.only_in_a.is_empty() {
        let _ = writeln!(
            out,
            "  subgraph onlyA[\"Only in {}\"]",
            escape_mermaid(&report.stance_a.id),
        );
        for pid in &report.postulate_set_diff.only_in_a {
            let nid = ids.id("oa", pid);
            let cls = if conflict_set.contains(pid.as_str()) {
                "conflict"
            } else {
                "onlyA"
            };
            let text = maps
                .posts
                .get(pid.as_str())
                .map(|p| truncate(&p.natural_text, 44))
                .unwrap_or_default();
            let _ = writeln!(
                out,
                "    {nid}[\"{}\"]:::{cls}",
                escape_mermaid(&format!("{pid}<br/>{text}"))
            );
            post_nodes.insert(pid.as_str(), nid);
        }
        let _ = writeln!(out, "  end");
    }

    if !report.postulate_set_diff.only_in_b.is_empty() {
        let _ = writeln!(
            out,
            "  subgraph onlyB[\"Only in {}\"]",
            escape_mermaid(&report.stance_b.id),
        );
        for pid in &report.postulate_set_diff.only_in_b {
            let nid = ids.id("ob", pid);
            let cls = if conflict_set.contains(pid.as_str()) {
                "conflict"
            } else {
                "onlyB"
            };
            let text = maps
                .posts
                .get(pid.as_str())
                .map(|p| truncate(&p.natural_text, 44))
                .unwrap_or_default();
            let _ = writeln!(
                out,
                "    {nid}[\"{}\"]:::{cls}",
                escape_mermaid(&format!("{pid}<br/>{text}"))
            );
            post_nodes.insert(pid.as_str(), nid);
        }
        let _ = writeln!(out, "  end");
    }

    if let JointCompatibility::Incompatible {
        minimal_conflict_core,
        ..
    } = &report.joint_compatibility
    {
        let cid = ids.id("conflict", "core");
        let _ = writeln!(
            out,
            "  {cid}[\"{}\"]:::conflict",
            escape_mermaid(&format!(
                "MINIMAL CONFLICT CORE<br/>[{}]",
                minimal_conflict_core.join(", ")
            ))
        );
        for pid in minimal_conflict_core {
            if let Some(src) = post_nodes.get(pid.as_str()) {
                let _ = writeln!(out, "  {src} -.->|conflicts| {cid}");
            }
        }
    }

    for cc in &report.claim_comparisons {
        let cid = ids.id("cmp", &cc.claim_id);
        let cls = if cc.diverges {
            "claimInvalid"
        } else {
            "claimValid"
        };
        let label = escape_mermaid(&format!(
            "CLAIM {}{}<br/>{}: {}<br/>{}: {}",
            cc.claim_id,
            if cc.diverges { " [DIVERGES]" } else { "" },
            report.stance_a.id,
            format_verdict_short(&cc.stance_a_verdict),
            report.stance_b.id,
            format_verdict_short(&cc.stance_b_verdict)
        ));
        let _ = writeln!(out, "  {cid}([\"{label}\"]):::{cls}");

        for pid in &cc.pivot_postulates_a {
            if let Some(src) = post_nodes.get(pid.as_str()) {
                let _ = writeln!(out, "  {src} -->|pivot| {cid}");
            }
        }
        for pid in &cc.pivot_postulates_b {
            if let Some(src) = post_nodes.get(pid.as_str()) {
                let _ = writeln!(out, "  {src} -->|pivot| {cid}");
            }
        }
    }

    out
}

fn write_definitions_text(out: &mut String, defs: &[Definition]) {
    if defs.is_empty() {
        return;
    }
    let _ = writeln!(out, "\nDefinitions (conservative):");
    for (i, d) in defs.iter().enumerate() {
        let branch = if i + 1 == defs.len() {
            "└── "
        } else {
            "├── "
        };
        let _ = writeln!(
            out,
            "  {branch}[DEF] {}: {}",
            d.name,
            truncate(&d.natural_text, MAX_LABEL_CHARS)
        );
    }
}

fn write_id_list_text(
    out: &mut String,
    prefix: &str,
    ids: &[String],
    maps: &Maps<'_>,
    fallback_tag: &str,
) {
    for (i, id) in ids.iter().enumerate() {
        let branch = if i + 1 == ids.len() {
            "└── "
        } else {
            "├── "
        };
        let (tag, text) = if let Some(p) = maps.posts.get(id.as_str()) {
            let kind = match p.kind {
                PostulateKind::Fundamental => "fund",
                PostulateKind::Auxiliary { .. } => "aux",
            };
            (format!("{fallback_tag}:{kind}"), truncate(&p.natural_text, MAX_LABEL_CHARS))
        } else if let Some(d) = maps.defs.get(id.as_str()) {
            ("DEF".to_string(), truncate(&d.natural_text, MAX_LABEL_CHARS))
        } else {
            (fallback_tag.to_string(), String::new())
        };
        if text.is_empty() {
            let _ = writeln!(out, "{prefix}{branch}[{tag}] {id}");
        } else {
            let _ = writeln!(out, "{prefix}{branch}[{tag}] {id}: {text}");
        }
    }
}

fn write_ir_step_tree<'a>(
    out: &mut String,
    step_id: &'a str,
    step_map: &HashMap<&'a str, &'a DerivationStep>,
    maps: &Maps<'_>,
    prefix: &str,
    is_last: bool,
    expanded: &mut HashSet<&'a str>,
) {
    let branch = if is_last { "└── " } else { "├── " };
    let cont = if is_last { "    " } else { "│   " };
    let Some(step) = step_map.get(step_id) else {
        let _ = writeln!(out, "{prefix}{branch}[STEP] {step_id}");
        return;
    };
    if !expanded.insert(step_id) {
        let _ = writeln!(out, "{prefix}{branch}[STEP] {step_id} (see above)");
        return;
    }
    let _ = writeln!(
        out,
        "{prefix}{branch}[STEP] {}: {}",
        step.id,
        truncate(&step.natural_text, MAX_LABEL_CHARS)
    );
    let child_prefix = format!("{prefix}{cont}");
    for (pi, prem) in step.premises.iter().enumerate() {
        let last_p = pi + 1 == step.premises.len();
        if step_map.contains_key(prem.as_str()) {
            write_ir_step_tree(out, prem.as_str(), step_map, maps, &child_prefix, last_p, expanded);
        } else {
            write_single_premise_leaf(out, &child_prefix, last_p, prem, maps, true);
        }
    }
}

#[allow(clippy::too_many_arguments)]
fn write_check_step_tree<'a>(
    out: &mut String,
    step_id: &'a str,
    step_map: &HashMap<&'a str, &'a DerivationStepReport>,
    first_invalid: Option<&str>,
    maps: &Maps<'_>,
    prefix: &str,
    is_last: bool,
    expanded: &mut HashSet<&'a str>,
) {
    let branch = if is_last { "└── " } else { "├── " };
    let cont = if is_last { "    " } else { "│   " };
    let Some(step) = step_map.get(step_id) else {
        let _ = writeln!(out, "{prefix}{branch}[STEP] {step_id}");
        return;
    };
    if !expanded.insert(step_id) {
        let _ = writeln!(out, "{prefix}{branch}[STEP] {step_id} (see above)");
        return;
    }
    let is_first = first_invalid == Some(step_id);
    let badge = match &step.status {
        StepStatus::Valid { .. } => "VALID",
        StepStatus::Invalid { .. } if is_first => "INVALID <<< FIRST LEAP",
        StepStatus::Invalid { .. } => "INVALID",
        StepStatus::VacuouslyValidDueToInconsistentPremises { .. } => "VACUOUS",
        StepStatus::Unknown { .. } => "UNKNOWN",
    };
    let _ = writeln!(
        out,
        "{prefix}{branch}[STEP:{badge}] {}: {}",
        step.step_id,
        truncate(&step.natural_text, MAX_LABEL_CHARS)
    );
    let child_prefix = format!("{prefix}{cont}");
    let used_set: Option<HashSet<&str>> = match &step.status {
        StepStatus::Valid {
            minimal_sufficient_premises,
        } => Some(minimal_sufficient_premises.iter().map(|s| s.as_str()).collect()),
        _ => None,
    };

    let has_ce = matches!(&step.status, StepStatus::Invalid { counterexample: Some(m) } if !m.assignments.is_empty());
    let total_children = step.premises.len() + usize::from(has_ce);
    let mut idx = 0usize;

    for prem in &step.premises {
        idx += 1;
        let last_c = idx == total_children;
        let used = used_set.as_ref().is_none_or(|s| s.contains(prem.as_str()));
        if step_map.contains_key(prem.as_str()) {
            write_check_step_tree(
                out,
                prem.as_str(),
                step_map,
                first_invalid,
                maps,
                &child_prefix,
                last_c,
                expanded,
            );
        } else {
            write_single_premise_leaf(out, &child_prefix, last_c, prem, maps, used);
        }
    }

    if let StepStatus::Invalid {
        counterexample: Some(model),
    } = &step.status
        && !model.assignments.is_empty()
    {
        let _ = writeln!(out, "{child_prefix}└── Counterexample:");
        for (ai, a) in model.assignments.iter().enumerate() {
            let ab = if ai + 1 == model.assignments.len() {
                "└── "
            } else {
                "├── "
            };
            let _ = writeln!(
                out,
                "{child_prefix}    {ab}{} : {} = {}",
                a.symbol, a.return_sort, a.value
            );
        }
    }
}

fn write_single_premise_leaf(
    out: &mut String,
    prefix: &str,
    is_last: bool,
    id: &str,
    maps: &Maps<'_>,
    used: bool,
) {
    let branch = if is_last { "└── " } else { "├── " };
    let unused_mark = if used { "" } else { " (unused)" };
    if let Some(p) = maps.posts.get(id) {
        let kind = match p.kind {
            PostulateKind::Fundamental => "fund",
            PostulateKind::Auxiliary { .. } => "aux",
        };
        let _ = writeln!(
            out,
            "{prefix}{branch}[POST:{kind}]{unused_mark} {id}: {}",
            truncate(&p.natural_text, MAX_LABEL_CHARS)
        );
    } else if let Some(d) = maps.defs.get(id) {
        let _ = writeln!(
            out,
            "{prefix}{branch}[DEF] {id}: {}",
            truncate(&d.natural_text, MAX_LABEL_CHARS)
        );
    } else {
        let _ = writeln!(out, "{prefix}{branch}[REF]{unused_mark} {id}");
    }
}

fn derivation_roots(steps: &[DerivationStep]) -> Vec<&str> {
    let referenced: HashSet<&str> = steps
        .iter()
        .flat_map(|s| s.premises.iter().map(|p| p.as_str()))
        .collect();
    let roots: Vec<&str> = steps
        .iter()
        .map(|s| s.id.as_str())
        .filter(|id| !referenced.contains(id))
        .collect();
    if roots.is_empty() {
        steps.iter().map(|s| s.id.as_str()).collect()
    } else {
        roots
    }
}

fn derivation_report_roots(steps: &[DerivationStepReport]) -> Vec<&str> {
    let referenced: HashSet<&str> = steps
        .iter()
        .flat_map(|s| s.premises.iter().map(|p| p.as_str()))
        .collect();
    let roots: Vec<&str> = steps
        .iter()
        .map(|s| s.step_id.as_str())
        .filter(|id| !referenced.contains(id))
        .collect();
    if roots.is_empty() {
        steps.iter().map(|s| s.step_id.as_str()).collect()
    } else {
        roots
    }
}

fn postulate_style(p: &Postulate) -> (&'static str, &'static str) {
    match p.kind {
        PostulateKind::Fundamental => ("POST:fund", "postFund"),
        PostulateKind::Auxiliary { .. } => ("POST:aux", "postAux"),
    }
}

fn format_verdict_short(v: &ClaimVerdict) -> String {
    match v {
        ClaimVerdict::Valid { .. } => "VALID".to_string(),
        ClaimVerdict::Refuted { .. } => "REFUTED".to_string(),
        ClaimVerdict::Independent => "INDEPENDENT".to_string(),
        ClaimVerdict::VacuouslyValidDueToInconsistentPostulates { .. } => "VACUOUS".to_string(),
        ClaimVerdict::Unknown { reason } => format!("UNKNOWN({reason})"),
    }
}

fn write_mermaid_styles(out: &mut String) {
    let _ = writeln!(out, "  classDef def fill:#f1f5f9,stroke:#64748b,stroke-dasharray: 4 2,color:#0f172a;");
    let _ = writeln!(out, "  classDef postFund fill:#dbeafe,stroke:#2563eb,color:#0f172a;");
    let _ = writeln!(out, "  classDef postAux fill:#e0f2fe,stroke:#0284c7,stroke-dasharray: 4 2,color:#0f172a;");
    let _ = writeln!(out, "  classDef stepValid fill:#dcfce7,stroke:#16a34a,color:#0f172a;");
    let _ = writeln!(out, "  classDef stepInvalid fill:#fee2e2,stroke:#dc2626,stroke-width:2px,color:#7f1d1d;");
    let _ = writeln!(out, "  classDef stepUnknown fill:#f3f4f6,stroke:#6b7280,color:#111827;");
    let _ = writeln!(out, "  classDef claimValid fill:#bbf7d0,stroke:#15803d,stroke-width:2px,color:#052e16;");
    let _ = writeln!(out, "  classDef claimInvalid fill:#fecaca,stroke:#b91c1c,stroke-width:2px,color:#450a0a;");
    let _ = writeln!(out, "  classDef claimVacuous fill:#fed7aa,stroke:#c2410c,stroke-width:2px,color:#431407;");
    let _ = writeln!(out, "  classDef claimUnknown fill:#e5e7eb,stroke:#4b5563,color:#111827;");
    let _ = writeln!(out, "  classDef conflict fill:#fca5a5,stroke:#991b1b,stroke-width:2px,color:#450a0a;");
    let _ = writeln!(out, "  classDef redundant fill:#f3f4f6,stroke:#9ca3af,stroke-dasharray: 3 3,color:#6b7280;");
    let _ = writeln!(out, "  classDef shared fill:#e2e8f0,stroke:#475569,color:#0f172a;");
    let _ = writeln!(out, "  classDef onlyA fill:#dbeafe,stroke:#1d4ed8,color:#1e3a8a;");
    let _ = writeln!(out, "  classDef onlyB fill:#fae8ff,stroke:#a21caf,color:#701a75;");
}

#[derive(Default)]
struct MermaidIds {
    used: HashSet<String>,
}

impl MermaidIds {
    fn id(&mut self, prefix: &str, raw: &str) -> String {
        let mut sanitized = String::with_capacity(prefix.len() + 1 + raw.len());
        sanitized.push_str(prefix);
        sanitized.push('_');
        for ch in raw.chars() {
            if ch.is_ascii_alphanumeric() || ch == '_' {
                sanitized.push(ch);
            } else {
                sanitized.push('_');
            }
        }
        if self.used.insert(sanitized.clone()) {
            return sanitized;
        }
        let mut n = 2usize;
        loop {
            let candidate = format!("{sanitized}_{n}");
            if self.used.insert(candidate.clone()) {
                return candidate;
            }
            n += 1;
        }
    }
}

fn escape_mermaid(s: &str) -> String {
    s.replace('"', "#quot;")
        .replace('\n', "<br/>")
        .replace('\r', "")
}

fn truncate(s: &str, max_chars: usize) -> String {
    let mut chars = s.chars();
    let collected: String = chars.by_ref().take(max_chars).collect();
    if chars.next().is_some() {
        format!("{collected}…")
    } else {
        collected
    }
}
