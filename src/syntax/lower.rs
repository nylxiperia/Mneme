//! CST-to-CoreIR Lowering: converts a lossless `rowan 0.17` `SOURCE_FILE` node into a typed
//! `crate::ir::Program` with exact `line:col` lowering diagnostics.

use crate::ir::{
    ArtifactId, CoreExpr, CoreStep, DedupGuarantee, DeliveryPolicy, EffectContract, EffectId,
    EffectKind, FrozenVow, FutureCommitment, LateEventHandler, MAX_IR_DEPTH, MAX_PURE_DEPTH,
    MatchArm, ObligationAction, Pat, PayloadMode, Program, PureExpr, PureFnDef, SafetyTemplate,
    SiteId, Val, WorkflowDef,
};
use crate::syntax::kinds::{SyntaxKind, SyntaxNode, SyntaxToken};
use crate::syntax::lexer::decode_string_literal;
use crate::syntax::parser::{LineIndex, MAX_DIAGNOSTICS, SyntaxDiagnostic};
use std::collections::{BTreeMap, BTreeSet};

pub fn lower_source_file(src: &str, root: &SyntaxNode) -> Result<Program, Vec<SyntaxDiagnostic>> {
    let mut ctx = LowerCtx {
        src,
        line_index: LineIndex::new(src),
        errors: Vec::new(),
    };
    let prog = ctx.lower_program(root);
    if ctx.errors.is_empty() {
        Ok(prog)
    } else {
        Err(ctx.errors)
    }
}

struct LowerCtx<'a> {
    src: &'a str,
    line_index: LineIndex,
    errors: Vec<SyntaxDiagnostic>,
}

impl<'a> LowerCtx<'a> {
    fn err_node(&mut self, node: &SyntaxNode, msg: impl Into<String>) {
        if self.errors.len() >= MAX_DIAGNOSTICS {
            return;
        }
        let range = node.text_range();
        let start: usize = range.start().into();
        let end: usize = range.end().into();
        let (line, col) = self.line_index.line_col(self.src, start);
        self.errors.push(SyntaxDiagnostic {
            phase: "lower".to_string(),
            message: msg.into(),
            start,
            end,
            line,
            col,
        });
    }

    fn err_tok(&mut self, tok: &SyntaxToken, msg: impl Into<String>) {
        if self.errors.len() >= MAX_DIAGNOSTICS {
            return;
        }
        let range = tok.text_range();
        let start: usize = range.start().into();
        let end: usize = range.end().into();
        let (line, col) = self.line_index.line_col(self.src, start);
        self.errors.push(SyntaxDiagnostic {
            phase: "lower".to_string(),
            message: msg.into(),
            start,
            end,
            line,
            col,
        });
    }

    fn unquote(&mut self, tok: &SyntaxToken) -> String {
        match decode_string_literal(tok.text()) {
            Ok(s) => s,
            Err(msg) => {
                self.err_tok(tok, msg);
                String::new()
            }
        }
    }

    fn parse_signed_i64(&mut self, neg: bool, tok: &SyntaxToken) -> i64 {
        let cleaned: String = tok.text().chars().filter(|&c| c != '_').collect();
        match cleaned.parse::<u64>() {
            Ok(mag) => {
                if !neg {
                    match i64::try_from(mag) {
                        Ok(v) => v,
                        Err(_) => {
                            self.err_tok(tok, format!("integer `{}` exceeds i64::MAX", tok.text()));
                            0
                        }
                    }
                } else {
                    const MIN_ABS: u64 = (i64::MAX as u64) + 1;
                    if mag == MIN_ABS {
                        i64::MIN
                    } else if mag <= i64::MAX as u64 {
                        -(mag as i64)
                    } else {
                        self.err_tok(
                            tok,
                            format!("negative integer `-{}` is below i64::MIN", tok.text()),
                        );
                        0
                    }
                }
            }
            Err(_) => {
                self.err_tok(tok, format!("invalid integer `{}`", tok.text()));
                0
            }
        }
    }

    fn parse_i64(&mut self, tok: &SyntaxToken) -> i64 {
        self.parse_signed_i64(false, tok)
    }

    fn parse_u64(&mut self, tok: &SyntaxToken) -> u64 {
        let cleaned: String = tok.text().chars().filter(|&c| c != '_').collect();
        match cleaned.parse::<u64>() {
            Ok(v) => v,
            Err(_) => {
                self.err_tok(tok, format!("invalid unsigned integer `{}`", tok.text()));
                0
            }
        }
    }

    fn parse_u32(&mut self, tok: &SyntaxToken) -> u32 {
        let cleaned: String = tok.text().chars().filter(|&c| c != '_').collect();
        match cleaned.parse::<u32>() {
            Ok(v) => v,
            Err(_) => {
                self.err_tok(
                    tok,
                    format!(
                        "unsigned integer `{}` exceeds u32::MAX ({})",
                        tok.text(),
                        u32::MAX
                    ),
                );
                0
            }
        }
    }

    fn lower_program(&mut self, root: &SyntaxNode) -> Program {
        let mut artifact_id: Option<ArtifactId> = None;
        let mut core_semantics_ver: Option<u32> = None;
        let mut fuel_limit: Option<u64> = None;
        let mut contracts: BTreeMap<EffectId, EffectContract> = BTreeMap::new();
        let mut retained_queries: BTreeSet<EffectId> = BTreeSet::new();
        let mut retained_evidence_keys: BTreeSet<String> = BTreeSet::new();
        let mut retains_aggregate_summary: Option<bool> = None;
        let mut pure_fns: BTreeMap<String, PureFnDef> = BTreeMap::new();
        let mut workflow: Option<WorkflowDef> = None;
        let mut on_late_event: Option<LateEventHandler> = None;
        let mut on_unknown_recovery: Option<LateEventHandler> = None;

        // O(N log N) vow accumulation (closes P2-04!)
        let mut vow_ids: Vec<String> = Vec::new();
        let mut seen_vow_ids: BTreeSet<String> = BTreeSet::new();
        let mut vow_safety: Vec<SafetyTemplate> = Vec::new();
        let mut seen_safety: BTreeSet<String> = BTreeSet::new();
        let mut vow_commitments: Vec<FutureCommitment> = Vec::new();
        let mut seen_commitments: BTreeSet<String> = BTreeSet::new();

        for child in root.children() {
            match child.kind() {
                SyntaxKind::HEADER_ITEM => {
                    let toks = non_trivia_tokens(&child);
                    match toks.first().map(SyntaxToken::kind) {
                        Some(SyntaxKind::KW_ARTIFACT) => {
                            if artifact_id.is_some() {
                                self.err_node(&child, "duplicate `artifact` header declaration");
                            } else if let Some(s) = toks.get(1) {
                                artifact_id = Some(ArtifactId(self.unquote(s)));
                            }
                        }
                        Some(SyntaxKind::KW_SEMANTICS) => {
                            if core_semantics_ver.is_some() {
                                self.err_node(&child, "duplicate `semantics` header declaration");
                            } else if let Some(n) = toks.get(1) {
                                core_semantics_ver = Some(self.parse_u32(n));
                            }
                        }
                        Some(SyntaxKind::KW_FUEL) => {
                            if fuel_limit.is_some() {
                                self.err_node(&child, "duplicate `fuel` header declaration");
                            } else if let Some(n) = toks.get(1) {
                                fuel_limit = Some(self.parse_u64(n));
                            }
                        }
                        _ => {}
                    }
                }
                SyntaxKind::EFFECT_DECL => {
                    if let Some(c) = self.lower_effect_decl(&child)
                        && contracts.insert(c.id.clone(), c.clone()).is_some()
                    {
                        self.err_node(&child, format!("duplicate effect declaration `{}`", c.id.0));
                    }
                }
                SyntaxKind::RETAIN_DECL => {
                    let toks = non_trivia_tokens(&child);
                    match toks.first().map(SyntaxToken::kind) {
                        Some(SyntaxKind::KW_RETAIN_QUERIES) => {
                            if let Some(list) = first_child(&child, SyntaxKind::LIST_EXPR) {
                                for s in self.lower_string_list(&list) {
                                    retained_queries.insert(EffectId(s));
                                }
                            }
                        }
                        Some(SyntaxKind::KW_RETAIN_EVIDENCE) => {
                            if let Some(list) = first_child(&child, SyntaxKind::LIST_EXPR) {
                                for s in self.lower_string_list(&list) {
                                    retained_evidence_keys.insert(s);
                                }
                            }
                        }
                        Some(SyntaxKind::KW_RETAIN_AGGREGATE) => {
                            if retains_aggregate_summary.is_some() {
                                self.err_node(&child, "duplicate `retain_aggregate` declaration");
                            } else if let Some(b) = toks.get(1) {
                                retains_aggregate_summary = Some(b.kind() == SyntaxKind::KW_TRUE);
                            }
                        }
                        _ => {}
                    }
                }
                SyntaxKind::PURE_FN_DECL => {
                    if let Some(pfn) = self.lower_pure_fn(&child)
                        && pure_fns.insert(pfn.name.clone(), pfn.clone()).is_some()
                    {
                        self.err_node(&child, format!("duplicate pure fn `{}`", pfn.name));
                    }
                }
                SyntaxKind::WORKFLOW_DECL => {
                    if workflow.is_some() {
                        self.err_node(&child, "duplicate workflow declaration");
                    } else {
                        workflow = Some(self.lower_workflow(&child));
                    }
                }
                SyntaxKind::HANDLER_DECL => {
                    let toks = non_trivia_tokens(&child);
                    let handler = self.lower_handler(&child);
                    match toks.first().map(SyntaxToken::kind) {
                        Some(SyntaxKind::KW_ON_LATE_EVENT) => {
                            if on_late_event.is_some() {
                                self.err_node(&child, "duplicate `on_late_event` handler declaration");
                            } else {
                                on_late_event = Some(handler);
                            }
                        }
                        Some(SyntaxKind::KW_ON_UNKNOWN_RECOVERY) => {
                            if on_unknown_recovery.is_some() {
                                self.err_node(
                                    &child,
                                    "duplicate `on_unknown_recovery` handler declaration",
                                );
                            } else {
                                on_unknown_recovery = Some(handler);
                            }
                        }
                        _ => {}
                    }
                }
                SyntaxKind::VOW_DECL => {
                    let v = self.lower_vow(&child);
                    if seen_vow_ids.insert(v.vow_id.clone()) {
                        vow_ids.push(v.vow_id);
                    }
                    for s in v.safety_templates {
                        let key = serde_json::to_string(&s).unwrap_or_default();
                        if seen_safety.insert(key) {
                            vow_safety.push(s);
                        }
                    }
                    for c in v.future_commitments {
                        let key = serde_json::to_string(&c).unwrap_or_default();
                        if seen_commitments.insert(key) {
                            vow_commitments.push(c);
                        }
                    }
                }
                _ => {}
            }
        }

        let frozen_vow = if vow_ids.is_empty() {
            FrozenVow::empty()
        } else {
            FrozenVow {
                vow_id: vow_ids.join("+"),
                safety_templates: vow_safety,
                future_commitments: vow_commitments,
            }
        };

        let artifact_id = match artifact_id {
            Some(id) => id,
            None => {
                self.err_node(root, "missing required `artifact \"...\";` header");
                ArtifactId("unnamed".to_string())
            }
        };

        let mut wf = match workflow {
            Some(w) => w,
            None => {
                self.err_node(root, "missing required `workflow <name>(...) { ... }` declaration");
                WorkflowDef {
                    name: "main".to_string(),
                    params: Vec::new(),
                    body: CoreExpr::Return(PureExpr::Lit(Val::Unit)),
                    on_late_event: None,
                    on_unknown_recovery: None,
                }
            }
        };
        wf.on_late_event = on_late_event;
        wf.on_unknown_recovery = on_unknown_recovery;

        Program {
            artifact_id,
            core_semantics_ver: core_semantics_ver.unwrap_or(1),
            contracts,
            retained_queries,
            retained_evidence_keys,
            retains_aggregate_summary: retains_aggregate_summary.unwrap_or(true),
            pure_fns,
            workflow: wf,
            frozen_vow,
            fuel_limit: fuel_limit.unwrap_or(10_000),
        }
    }

    fn lower_effect_decl(&mut self, node: &SyntaxNode) -> Option<EffectContract> {
        let toks = non_trivia_tokens(node);
        let name_tok = toks.iter().find(|t| t.kind() == SyntaxKind::STRING)?;
        let id = EffectId(self.unquote(name_tok));
        let kind = if toks.iter().any(|t| t.kind() == SyntaxKind::KW_READ_ONLY) {
            EffectKind::ReadOnly
        } else {
            EffectKind::ExternalWrite
        };

        let mut version: Option<u32> = None;
        let mut delivery: Option<DeliveryPolicy> = None;
        let mut dedup: Option<DedupGuarantee> = None;
        let mut reconcile: Option<EffectId> = None;
        let mut compensate: Option<EffectId> = None;

        for field in node.children().filter(|c| c.kind() == SyntaxKind::EFFECT_FIELD) {
            let ft = non_trivia_tokens(&field);
            match ft.first().map(SyntaxToken::kind) {
                Some(SyntaxKind::KW_VERSION) => {
                    if version.is_some() {
                        self.err_node(&field, format!("duplicate `version` field in effect `{}`", id.0));
                    } else if let Some(n) = ft.iter().find(|t| t.kind() == SyntaxKind::INT) {
                        version = Some(self.parse_u32(n));
                    }
                }
                Some(SyntaxKind::KW_DELIVERY) => {
                    if delivery.is_some() {
                        self.err_node(&field, format!("duplicate `delivery` field in effect `{}`", id.0));
                    } else if ft.iter().any(|t| t.kind() == SyntaxKind::KW_AUTO_RETRY) {
                        let ints: Vec<&SyntaxToken> =
                            ft.iter().filter(|t| t.kind() == SyntaxKind::INT).collect();
                        if ints.len() >= 2 {
                            delivery = Some(DeliveryPolicy::AutoRetry {
                                max_attempts: self.parse_u32(ints[0]),
                                backoff_ms: self.parse_u64(ints[1]),
                            });
                        }
                    } else {
                        delivery = Some(DeliveryPolicy::NoAutoRetry);
                    }
                }
                Some(SyntaxKind::KW_DEDUP) => {
                    if dedup.is_some() {
                        self.err_node(&field, format!("duplicate `dedup` field in effect `{}`", id.0));
                    } else if ft.iter().any(|t| t.kind() == SyntaxKind::KW_IDEMPOTENT_BY) {
                        let s = ft.iter().find(|t| t.kind() == SyntaxKind::STRING);
                        let n = ft.iter().find(|t| t.kind() == SyntaxKind::INT);
                        if let (Some(st), Some(nt)) = (s, n) {
                            dedup = Some(DedupGuarantee::IdempotentBy {
                                key_field: self.unquote(st),
                                ttl_ms: self.parse_u64(nt),
                            });
                        }
                    } else if ft.iter().any(|t| t.kind() == SyntaxKind::KW_TRANSACTIONAL) {
                        if let Some(st) = ft.iter().find(|t| t.kind() == SyntaxKind::STRING) {
                            dedup = Some(DedupGuarantee::Transactional {
                                domain: self.unquote(st),
                            });
                        }
                    } else {
                        dedup = Some(DedupGuarantee::None);
                    }
                }
                Some(SyntaxKind::KW_RECONCILE) => {
                    if reconcile.is_some() {
                        self.err_node(&field, format!("duplicate `reconcile` field in effect `{}`", id.0));
                    } else if let Some(st) = ft.iter().find(|t| t.kind() == SyntaxKind::STRING) {
                        reconcile = Some(EffectId(self.unquote(st)));
                    }
                }
                Some(SyntaxKind::KW_COMPENSATE) => {
                    if compensate.is_some() {
                        self.err_node(&field, format!("duplicate `compensate` field in effect `{}`", id.0));
                    } else if let Some(st) = ft.iter().find(|t| t.kind() == SyntaxKind::STRING) {
                        compensate = Some(EffectId(self.unquote(st)));
                    }
                }
                _ => {}
            }
        }

        Some(EffectContract {
            id,
            version: version.unwrap_or(1),
            kind,
            delivery: delivery.unwrap_or(DeliveryPolicy::NoAutoRetry),
            dedup: dedup.unwrap_or(DedupGuarantee::None),
            reconcile,
            compensate,
            payload_mode: PayloadMode::InlineJson,
        })
    }

    fn lower_string_list(&mut self, list: &SyntaxNode) -> Vec<String> {
        non_trivia_tokens(list)
            .into_iter()
            .filter(|t| t.kind() == SyntaxKind::STRING)
            .map(|t| self.unquote(&t))
            .collect()
    }

    fn lower_param_list(&mut self, node: &SyntaxNode) -> Vec<String> {
        let Some(plist) = first_child(node, SyntaxKind::PARAM_LIST) else {
            return Vec::new();
        };
        let mut params = Vec::new();
        let mut seen = BTreeSet::new();
        for tok in non_trivia_tokens(&plist)
            .into_iter()
            .filter(|t| t.kind() == SyntaxKind::IDENT)
        {
            let name = tok.text().to_string();
            if !seen.insert(name.clone()) {
                self.err_tok(&tok, format!("duplicate parameter `{name}`"));
            }
            params.push(name);
        }
        params
    }

    fn lower_pure_fn(&mut self, node: &SyntaxNode) -> Option<PureFnDef> {
        let toks = non_trivia_tokens(node);
        let name_tok = toks.iter().find(|t| t.kind() == SyntaxKind::IDENT)?;
        let name = name_tok.text().to_string();
        // Enforce consistent namespace policy (closes P0-04!):
        // Uppercase names are Variant constructors; `len` / `concat` are built-ins.
        if name.chars().next().is_some_and(char::is_uppercase) {
            self.err_tok(
                name_tok,
                format!(
                    "pure fn name `{name}` cannot start with an uppercase letter (reserved for Variant constructors)"
                ),
            );
        }
        if matches!(name.as_str(), "len" | "concat") {
            self.err_tok(
                name_tok,
                format!("pure fn name `{name}` collides with reserved built-in `{name}`"),
            );
        }
        let params = self.lower_param_list(node);
        let body_node = node.children().find(|c| is_pure_expr_kind(c.kind()))?;
        let body = self.lower_pure_expr(&body_node, 0);
        Some(PureFnDef { name, params, body })
    }

    fn lower_workflow(&mut self, node: &SyntaxNode) -> WorkflowDef {
        let toks = non_trivia_tokens(node);
        let name = toks
            .iter()
            .find(|t| t.kind() == SyntaxKind::IDENT)
            .map_or_else(|| "main".to_string(), |t| t.text().to_string());
        let params = self.lower_param_list(node);
        let body = match first_child(node, SyntaxKind::BLOCK) {
            Some(b) => self.lower_block(&b, 0),
            None => CoreExpr::Return(PureExpr::Lit(Val::Unit)),
        };
        WorkflowDef {
            name,
            params,
            body,
            on_late_event: None,
            on_unknown_recovery: None,
        }
    }

    fn lower_handler(&mut self, node: &SyntaxNode) -> LateEventHandler {
        let params = self.lower_param_list(node);
        if params.len() != 2 {
            self.err_node(
                node,
                format!("handler requires exactly 2 params `(event, op_ref)`, got {}", params.len()),
            );
        }
        let event_param = params.first().cloned().unwrap_or_else(|| "ev".to_string());
        let op_ref_param = params.get(1).cloned().unwrap_or_else(|| "op_ref".to_string());
        let body = match first_child(node, SyntaxKind::BLOCK) {
            Some(b) => self.lower_block(&b, 0),
            None => CoreExpr::Return(PureExpr::Lit(Val::Unit)),
        };
        LateEventHandler {
            event_param,
            op_ref_param,
            body,
        }
    }

    fn lower_vow(&mut self, node: &SyntaxNode) -> FrozenVow {
        let toks = non_trivia_tokens(node);
        let vow_id = toks
            .iter()
            .find(|t| t.kind() == SyntaxKind::STRING)
            .map(|t| self.unquote(t))
            .unwrap_or_else(|| "vow:unnamed".to_string());
        let mut safety_templates = Vec::new();
        let mut future_commitments = Vec::new();

        for rule in node.children().filter(|c| c.kind() == SyntaxKind::VOW_RULE) {
            let rt = non_trivia_tokens(&rule);
            let strs: Vec<String> = rt
                .iter()
                .filter(|t| t.kind() == SyntaxKind::STRING)
                .map(|t| self.unquote(t))
                .collect();
            match rt.get(1).map(SyntaxToken::kind) {
                Some(SyntaxKind::KW_AT_MOST_ONCE) if !strs.is_empty() => {
                    safety_templates.push(SafetyTemplate::AtMostOnceCommit {
                        effect: EffectId(strs[0].clone()),
                    });
                }
                Some(SyntaxKind::KW_NO_UNSETTLED_AFTER_CANCEL) if strs.len() >= 2 => {
                    safety_templates.push(SafetyTemplate::NoUnsettledChargeAfterCancel {
                        charge_effect: EffectId(strs[0].clone()),
                        refund_effect: EffectId(strs[1].clone()),
                    });
                }
                Some(SyntaxKind::KW_REFUND_AT_MOST_ONCE) if !strs.is_empty() => {
                    safety_templates.push(SafetyTemplate::RefundAtMostOncePerCharge {
                        refund_effect: EffectId(strs[0].clone()),
                    });
                }
                Some(SyntaxKind::KW_NO_BLIND_RETRY_AFTER_EXPIRY) if !strs.is_empty() => {
                    safety_templates.push(SafetyTemplate::NoBlindRetryAfterDedupExpiry {
                        effect: EffectId(strs[0].clone()),
                    });
                }
                Some(SyntaxKind::KW_CANCEL_ANY) if strs.len() >= 2 => {
                    let keys = first_child(&rule, SyntaxKind::LIST_EXPR)
                        .map(|l| self.lower_string_list(&l))
                        .unwrap_or_default();
                    future_commitments.push(FutureCommitment::CancelAnyItem {
                        item_keys: keys,
                        charge_effect: EffectId(strs[0].clone()),
                        refund_effect: EffectId(strs[1].clone()),
                    });
                }
                Some(SyntaxKind::KW_CANCEL_SPECIFIC) if strs.len() >= 2 => {
                    let keys = first_child(&rule, SyntaxKind::LIST_EXPR)
                        .map(|l| self.lower_string_list(&l))
                        .unwrap_or_default();
                    future_commitments.push(FutureCommitment::CancelSpecificItems {
                        allowed_keys: keys,
                        charge_effect: EffectId(strs[0].clone()),
                        refund_effect: EffectId(strs[1].clone()),
                    });
                }
                Some(SyntaxKind::KW_AGGREGATE_ONLY) if !strs.is_empty() => {
                    future_commitments.push(FutureCommitment::AggregateOnly {
                        charge_effect: EffectId(strs[0].clone()),
                    });
                }
                Some(SyntaxKind::KW_STATE_MACHINE) if !strs.is_empty() => {
                    let lists: Vec<SyntaxNode> = rule
                        .children()
                        .filter(|c| c.kind() == SyntaxKind::LIST_EXPR)
                        .collect();
                    let states = lists
                        .first()
                        .map(|l| self.lower_string_list(l))
                        .unwrap_or_default();
                    let item_keys = lists
                        .get(1)
                        .map(|l| self.lower_string_list(l))
                        .unwrap_or_default();
                    let mut uniq_states = BTreeSet::new();
                    let mut has_dup_or_empty = false;
                    for s in &states {
                        if s.is_empty() || !uniq_states.insert(s.as_str()) {
                            has_dup_or_empty = true;
                        }
                    }
                    if has_dup_or_empty {
                        self.err_node(
                            &rule,
                            "state_machine state names must be non-empty and unique",
                        );
                    } else if states.len() < 2 || states.len() > 16 {
                        self.err_node(
                            &rule,
                            "state_machine requires between 2 and 16 distinct states",
                        );
                    } else {
                        future_commitments.push(FutureCommitment::MultiStateLifecycle {
                            effect: EffectId(strs[0].clone()),
                            states,
                            item_keys,
                        });
                    }
                }
                Some(SyntaxKind::KW_COUPLED_INVARIANT) if strs.len() >= 4 => {
                    let item_keys = first_child(&rule, SyntaxKind::LIST_EXPR)
                        .map(|l| self.lower_string_list(&l))
                        .unwrap_or_default();
                    future_commitments.push(FutureCommitment::CrossEffectCoupled {
                        lhs_effect: EffectId(strs[0].clone()),
                        lhs_state: strs[1].clone(),
                        rhs_effect: EffectId(strs[2].clone()),
                        rhs_state: strs[3].clone(),
                        item_keys,
                    });
                }
                _ => self.err_node(&rule, "malformed frozen_vow rule"),
            }
        }

        FrozenVow {
            vow_id,
            safety_templates,
            future_commitments,
        }
    }

    /// Iterative flat statement lowering emitting `CoreExpr::Block` (O(1) stack & JSON depth! Closes P0-01 & P1-03!).
    fn lower_block(&mut self, block: &SyntaxNode, depth: usize) -> CoreExpr {
        if depth > MAX_IR_DEPTH {
            self.err_node(
                block,
                format!("block nesting exceeds maximum depth ({MAX_IR_DEPTH})"),
            );
            return CoreExpr::Return(PureExpr::Lit(Val::Unit));
        }
        let stmts: Vec<SyntaxNode> = block.children().collect();
        self.lower_stmt_seq(&stmts, depth)
    }

    fn lower_stmt_seq(&mut self, stmts: &[SyntaxNode], depth: usize) -> CoreExpr {
        if depth > MAX_IR_DEPTH {
            if let Some(first) = stmts.first() {
                self.err_node(
                    first,
                    format!("statement nesting exceeds maximum depth ({MAX_IR_DEPTH})"),
                );
            }
            return CoreExpr::Return(PureExpr::Lit(Val::Unit));
        }
        let mut steps: Vec<CoreStep> = Vec::new();
        let mut tail: Option<CoreExpr> = None;

        for (idx, stmt) in stmts.iter().enumerate() {
            let rest = &stmts[idx + 1..];
            match stmt.kind() {
                SyntaxKind::RETURN_STMT => {
                    if !rest.is_empty() {
                        self.err_node(&rest[0], "unreachable statement after `return`");
                    }
                    let expr = stmt
                        .children()
                        .find(|c| is_pure_expr_kind(c.kind()))
                        .map(|c| self.lower_pure_expr(&c, 0))
                        .unwrap_or(PureExpr::Lit(Val::Unit));
                    tail = Some(CoreExpr::Return(expr));
                    break;
                }
                SyntaxKind::LET_STMT => {
                    let name = extract_bind_name(stmt);
                    let expr = stmt
                        .children()
                        .find(|c| is_pure_expr_kind(c.kind()))
                        .map(|c| self.lower_pure_expr(&c, 0))
                        .unwrap_or(PureExpr::Lit(Val::Unit));
                    steps.push(CoreStep::Let { name, expr });
                }
                SyntaxKind::TRY_STMT => {
                    let bind_ok = extract_bind_name(stmt);
                    let expr = stmt
                        .children()
                        .find(|c| is_pure_expr_kind(c.kind()))
                        .map(|c| self.lower_pure_expr(&c, 0))
                        .unwrap_or(PureExpr::Lit(Val::Unit));
                    steps.push(CoreStep::TryResult { expr, bind_ok });
                }
                SyntaxKind::PERFORM_STMT => {
                    let toks = non_trivia_tokens(stmt);
                    let site_id = toks
                        .iter()
                        .find(|t| t.kind() == SyntaxKind::SITE_TAG)
                        .map(|t| SiteId(t.text().trim_start_matches('@').to_string()))
                        .unwrap_or_else(|| SiteId("unnamed_site".to_string()));
                    let effect = toks
                        .iter()
                        .find(|t| t.kind() == SyntaxKind::STRING)
                        .map(|t| EffectId(self.unquote(t)))
                        .unwrap_or_else(|| EffectId("unknown".to_string()));
                    let bind = extract_arrow_bind(stmt);
                    let pexprs: Vec<SyntaxNode> = stmt
                        .children()
                        .filter(|c| is_pure_expr_kind(c.kind()))
                        .collect();
                    let business_key = pexprs
                        .first()
                        .map(|c| self.lower_pure_expr(c, 0))
                        .unwrap_or(PureExpr::Lit(Val::Str(String::new())));
                    let input = pexprs
                        .get(1)
                        .map(|c| self.lower_pure_expr(c, 0))
                        .unwrap_or(PureExpr::Lit(Val::Unit));
                    steps.push(CoreStep::Perform {
                        site_id,
                        effect,
                        business_key,
                        input,
                        bind,
                    });
                }
                SyntaxKind::OBLIGATION_STMT => {
                    let toks = non_trivia_tokens(stmt);
                    let site_id = toks
                        .iter()
                        .find(|t| t.kind() == SyntaxKind::SITE_TAG)
                        .map(|t| SiteId(t.text().trim_start_matches('@').to_string()))
                        .unwrap_or_else(|| SiteId("obl_site".to_string()));
                    let bind = extract_arrow_bind(stmt);
                    let pexprs: Vec<SyntaxNode> = stmt
                        .children()
                        .filter(|c| is_pure_expr_kind(c.kind()))
                        .collect();
                    let target_ref = pexprs
                        .first()
                        .map(|c| self.lower_pure_expr(c, 0))
                        .unwrap_or(PureExpr::Lit(Val::Unit));
                    let str_toks: Vec<&SyntaxToken> = toks
                        .iter()
                        .filter(|t| t.kind() == SyntaxKind::STRING)
                        .collect();
                    let action = if toks.iter().any(|t| t.kind() == SyntaxKind::KW_SETTLE) {
                        ObligationAction::Settle
                    } else if toks.iter().any(|t| t.kind() == SyntaxKind::KW_ESCALATE) {
                        let queue = str_toks
                            .first()
                            .map(|t| self.unquote(t))
                            .unwrap_or_else(|| "ops".to_string());
                        let reason = pexprs
                            .get(1)
                            .map(|c| self.lower_pure_expr(c, 0))
                            .unwrap_or(PureExpr::Lit(Val::Unit));
                        ObligationAction::Escalate { queue, reason }
                    } else if toks.iter().any(|t| t.kind() == SyntaxKind::KW_RECONCILE) {
                        let query_effect = str_toks
                            .first()
                            .map(|t| EffectId(self.unquote(t)))
                            .unwrap_or_else(|| EffectId("unknown.query".to_string()));
                        ObligationAction::Reconcile { query_effect }
                    } else if toks.iter().any(|t| t.kind() == SyntaxKind::KW_COMPENSATE) {
                        let comp_effect = str_toks
                            .first()
                            .map(|t| EffectId(self.unquote(t)))
                            .unwrap_or_else(|| EffectId("unknown.comp".to_string()));
                        let comp_business_key = pexprs
                            .get(1)
                            .map(|c| self.lower_pure_expr(c, 0))
                            .unwrap_or(PureExpr::Lit(Val::Str(String::new())));
                        let comp_input = pexprs
                            .get(2)
                            .map(|c| self.lower_pure_expr(c, 0))
                            .unwrap_or(PureExpr::Lit(Val::Unit));
                        ObligationAction::Compensate {
                            comp_effect,
                            comp_business_key,
                            comp_input,
                        }
                    } else {
                        self.err_node(stmt, "unknown obligation action");
                        ObligationAction::Settle
                    };
                    steps.push(CoreStep::ObligationOp {
                        site_id,
                        target_ref,
                        action,
                        bind,
                    });
                }
                SyntaxKind::RACE_STMT => {
                    let toks = non_trivia_tokens(stmt);
                    let site_id = toks
                        .iter()
                        .find(|t| t.kind() == SyntaxKind::SITE_TAG)
                        .map(|t| SiteId(t.text().trim_start_matches('@').to_string()))
                        .unwrap_or_else(|| SiteId("race_site".to_string()));
                    let blocks: Vec<SyntaxNode> = stmt
                        .children()
                        .filter(|c| c.kind() == SyntaxKind::BLOCK)
                        .collect();
                    let left = blocks
                        .first()
                        .map(|b| self.lower_block(b, depth + 1))
                        .unwrap_or(CoreExpr::Return(PureExpr::Lit(Val::Unit)));
                    let right = blocks
                        .get(1)
                        .map(|b| self.lower_block(b, depth + 1))
                        .unwrap_or(CoreExpr::Return(PureExpr::Lit(Val::Unit)));
                    let binds = extract_race_binds(stmt);
                    if binds.0 == binds.1 {
                        self.err_node(
                            stmt,
                            format!(
                                "duplicate race binding `{}` for winner and pending_refs",
                                binds.0
                            ),
                        );
                    }
                    steps.push(CoreStep::Race {
                        site_id,
                        left: Box::new(left),
                        right: Box::new(right),
                        bind_winner: binds.0,
                        bind_pending_refs: binds.1,
                    });
                }
                SyntaxKind::IF_EXPR => {
                    if !rest.is_empty() {
                        self.err_node(
                            &rest[0],
                            "`if/else` is a terminal core branch; put continuation inside branches",
                        );
                    }
                    tail = Some(self.lower_if_expr(stmt, depth + 1));
                    break;
                }
                SyntaxKind::MATCH_EXPR => {
                    if !rest.is_empty() {
                        self.err_node(
                            &rest[0],
                            "`match` is a terminal core branch; put continuation inside arms",
                        );
                    }
                    tail = Some(self.lower_match_expr(stmt, depth + 1));
                    break;
                }
                SyntaxKind::BLOCK => {
                    if !rest.is_empty() {
                        self.err_node(&rest[0], "trailing statements after nested block");
                    }
                    tail = Some(self.lower_block(stmt, depth + 1));
                    break;
                }
                _ => {
                    self.err_node(
                        stmt,
                        format!("cannot lower unexpected node `{:?}`", stmt.kind()),
                    );
                }
            }
        }

        let tail_expr = tail.unwrap_or(CoreExpr::Return(PureExpr::Lit(Val::Unit)));
        if steps.is_empty() {
            tail_expr
        } else {
            CoreExpr::Block {
                steps,
                tail: Box::new(tail_expr),
            }
        }
    }

    fn lower_if_expr(&mut self, node: &SyntaxNode, depth: usize) -> CoreExpr {
        if depth > MAX_IR_DEPTH {
            self.err_node(
                node,
                format!("`if` nesting exceeds maximum depth ({MAX_IR_DEPTH})"),
            );
            return CoreExpr::Return(PureExpr::Lit(Val::Unit));
        }
        let cond = node
            .children()
            .find(|c| is_pure_expr_kind(c.kind()))
            .map(|c| self.lower_pure_expr(&c, 0))
            .unwrap_or(PureExpr::Lit(Val::Bool(false)));
        let mut branch_nodes = node
            .children()
            .filter(|c| matches!(c.kind(), SyntaxKind::BLOCK | SyntaxKind::IF_EXPR));
        let then_branch = branch_nodes
            .next()
            .map(|n| self.lower_branch_node(&n, depth + 1))
            .unwrap_or(CoreExpr::Return(PureExpr::Lit(Val::Unit)));
        let else_branch = branch_nodes
            .next()
            .map(|n| self.lower_branch_node(&n, depth + 1))
            .unwrap_or(CoreExpr::Return(PureExpr::Lit(Val::Unit)));
        CoreExpr::If {
            cond,
            then_branch: Box::new(then_branch),
            else_branch: Box::new(else_branch),
        }
    }

    fn lower_branch_node(&mut self, node: &SyntaxNode, depth: usize) -> CoreExpr {
        match node.kind() {
            SyntaxKind::BLOCK => self.lower_block(node, depth),
            SyntaxKind::IF_EXPR => self.lower_if_expr(node, depth),
            _ => self.lower_stmt_seq(std::slice::from_ref(node), depth),
        }
    }

    fn lower_match_expr(&mut self, node: &SyntaxNode, depth: usize) -> CoreExpr {
        if depth > MAX_IR_DEPTH {
            self.err_node(
                node,
                format!("`match` nesting exceeds maximum depth ({MAX_IR_DEPTH})"),
            );
            return CoreExpr::Return(PureExpr::Lit(Val::Unit));
        }
        let scrutinee = node
            .children()
            .find(|c| is_pure_expr_kind(c.kind()))
            .map(|c| self.lower_pure_expr(&c, 0))
            .unwrap_or(PureExpr::Lit(Val::Unit));
        let mut arms = Vec::new();
        for arm in node.children().filter(|c| c.kind() == SyntaxKind::MATCH_ARM) {
            let pat = first_child(&arm, SyntaxKind::PAT)
                .map(|p| self.lower_pat(&p))
                .unwrap_or(Pat::Wild);
            let body_node = arm.children().find(|c| c.kind() != SyntaxKind::PAT);
            let body = match body_node {
                Some(b) => self.lower_branch_node(&b, depth + 1),
                None => CoreExpr::Return(PureExpr::Lit(Val::Unit)),
            };
            arms.push(MatchArm { pat, body });
        }
        CoreExpr::Match { scrutinee, arms }
    }

    fn lower_pat(&mut self, node: &SyntaxNode) -> Pat {
        let toks = non_trivia_tokens(node);
        match toks.first().map(SyntaxToken::kind) {
            Some(SyntaxKind::UNDERSCORE) => Pat::Wild,
            Some(SyntaxKind::KW_TRUE) => Pat::Lit(Val::Bool(true)),
            Some(SyntaxKind::KW_FALSE) => Pat::Lit(Val::Bool(false)),
            Some(SyntaxKind::KW_UNIT) => Pat::Lit(Val::Unit),
            Some(SyntaxKind::INT) => Pat::Lit(Val::Int(self.parse_i64(&toks[0]))),
            Some(SyntaxKind::MINUS) => {
                // Directly parse negative literal including i64::MIN (closes P1-05!)
                let n = toks.get(1).map_or(0, |t| self.parse_signed_i64(true, t));
                Pat::Lit(Val::Int(n))
            }
            Some(SyntaxKind::STRING) => Pat::Lit(Val::Str(self.unquote(&toks[0]))),
            Some(SyntaxKind::KW_OK) => Pat::ResultOk(extract_paren_bind(&toks)),
            Some(SyntaxKind::KW_ERR) => Pat::ResultErr(extract_paren_bind(&toks)),
            Some(SyntaxKind::KW_COMMITTED) => Pat::OutcomeCommitted(extract_paren_bind(&toks)),
            Some(SyntaxKind::KW_FAILED) => Pat::OutcomeFailed(extract_paren_bind(&toks)),
            Some(SyntaxKind::KW_UNKNOWN) => Pat::OutcomeUnknown(extract_paren_bind(&toks)),
            Some(SyntaxKind::IDENT) => {
                if toks.get(1).map(SyntaxToken::kind) == Some(SyntaxKind::L_PAREN) {
                    Pat::Variant {
                        tag: toks[0].text().to_string(),
                        bind: extract_paren_bind(&toks),
                    }
                } else {
                    Pat::Var(toks[0].text().to_string())
                }
            }
            _ => {
                self.err_node(node, "invalid match pattern");
                Pat::Wild
            }
        }
    }

    fn lower_pure_expr(&mut self, node: &SyntaxNode, depth: usize) -> PureExpr {
        if depth > MAX_PURE_DEPTH {
            self.err_node(
                node,
                format!("pure expression exceeds maximum nesting depth ({MAX_PURE_DEPTH})"),
            );
            return PureExpr::Lit(Val::Unit);
        }
        match node.kind() {
            SyntaxKind::PURE_EXPR => {
                let toks = non_trivia_tokens(node);
                match toks.first().map(SyntaxToken::kind) {
                    Some(SyntaxKind::INT) => PureExpr::Lit(Val::Int(self.parse_i64(&toks[0]))),
                    Some(SyntaxKind::STRING) => PureExpr::Lit(Val::Str(self.unquote(&toks[0]))),
                    Some(SyntaxKind::KW_TRUE) => PureExpr::Lit(Val::Bool(true)),
                    Some(SyntaxKind::KW_FALSE) => PureExpr::Lit(Val::Bool(false)),
                    Some(SyntaxKind::KW_UNIT) => PureExpr::Lit(Val::Unit),
                    Some(SyntaxKind::IDENT) => PureExpr::Var(toks[0].text().to_string()),
                    _ => PureExpr::Lit(Val::Unit),
                }
            }
            SyntaxKind::PAREN_EXPR => node
                .children()
                .find(|c| is_pure_expr_kind(c.kind()))
                .map(|c| self.lower_pure_expr(&c, depth + 1))
                .unwrap_or(PureExpr::Lit(Val::Unit)),
            SyntaxKind::UNARY_EXPR => {
                let toks = non_trivia_tokens(node);
                let inner_node = node.children().find(|c| is_pure_expr_kind(c.kind()));
                match toks.first().map(SyntaxToken::kind) {
                    Some(SyntaxKind::BANG) => {
                        let inner = inner_node
                            .map(|c| self.lower_pure_expr(&c, depth + 1))
                            .unwrap_or(PureExpr::Lit(Val::Unit));
                        PureExpr::Not(Box::new(inner))
                    }
                    Some(SyntaxKind::MINUS) => {
                        // Directly fold `-<INT>` including `-9223372036854775808` (i64::MIN) without overflow (closes P1-05!)
                        if let Some(ref child) = inner_node
                            && child.kind() == SyntaxKind::PURE_EXPR
                        {
                            let ctoks = non_trivia_tokens(child);
                            if let Some(int_tok) = ctoks.first()
                                && int_tok.kind() == SyntaxKind::INT
                            {
                                return PureExpr::Lit(Val::Int(self.parse_signed_i64(true, int_tok)));
                            }
                        }
                        let inner = inner_node
                            .map(|c| self.lower_pure_expr(&c, depth + 1))
                            .unwrap_or(PureExpr::Lit(Val::Unit));
                        match inner {
                            PureExpr::Lit(Val::Int(n)) => match n.checked_neg() {
                                Some(neg) => PureExpr::Lit(Val::Int(neg)),
                                None => {
                                    self.err_node(
                                        node,
                                        "integer negation overflow (cannot negate i64::MIN)",
                                    );
                                    PureExpr::Lit(Val::Int(0))
                                }
                            },
                            other => {
                                PureExpr::Sub(Box::new(PureExpr::Lit(Val::Int(0))), Box::new(other))
                            }
                        }
                    }
                    _ => inner_node
                        .map(|c| self.lower_pure_expr(&c, depth + 1))
                        .unwrap_or(PureExpr::Lit(Val::Unit)),
                }
            }
            SyntaxKind::BINARY_EXPR => {
                let kids: Vec<SyntaxNode> = node
                    .children()
                    .filter(|c| is_pure_expr_kind(c.kind()))
                    .collect();
                let lhs = kids
                    .first()
                    .map(|c| self.lower_pure_expr(c, depth + 1))
                    .unwrap_or(PureExpr::Lit(Val::Unit));
                let rhs = kids
                    .get(1)
                    .map(|c| self.lower_pure_expr(c, depth + 1))
                    .unwrap_or(PureExpr::Lit(Val::Unit));
                let op = non_trivia_tokens(node)
                    .into_iter()
                    .find(|t| {
                        matches!(
                            t.kind(),
                            SyntaxKind::PLUS
                                | SyntaxKind::MINUS
                                | SyntaxKind::EQ_EQ
                                | SyntaxKind::BANG_EQ
                                | SyntaxKind::GT
                                | SyntaxKind::LT
                                | SyntaxKind::AMP_AMP
                                | SyntaxKind::PIPE_PIPE
                        )
                    })
                    .map(|t| t.kind());
                match op {
                    Some(SyntaxKind::PLUS) => PureExpr::Add(Box::new(lhs), Box::new(rhs)),
                    Some(SyntaxKind::MINUS) => PureExpr::Sub(Box::new(lhs), Box::new(rhs)),
                    Some(SyntaxKind::EQ_EQ) => PureExpr::Eq(Box::new(lhs), Box::new(rhs)),
                    Some(SyntaxKind::BANG_EQ) => PureExpr::Ne(Box::new(lhs), Box::new(rhs)),
                    Some(SyntaxKind::GT) => PureExpr::Gt(Box::new(lhs), Box::new(rhs)),
                    Some(SyntaxKind::LT) => PureExpr::Lt(Box::new(lhs), Box::new(rhs)),
                    Some(SyntaxKind::AMP_AMP) => PureExpr::And(Box::new(lhs), Box::new(rhs)),
                    Some(SyntaxKind::PIPE_PIPE) => PureExpr::Or(Box::new(lhs), Box::new(rhs)),
                    _ => lhs,
                }
            }
            SyntaxKind::FIELD_EXPR => {
                let base = node
                    .children()
                    .find(|c| is_pure_expr_kind(c.kind()))
                    .map(|c| self.lower_pure_expr(&c, depth + 1))
                    .unwrap_or(PureExpr::Lit(Val::Unit));
                let field = non_trivia_tokens(node)
                    .into_iter()
                    .rev()
                    .find(|t| t.kind() == SyntaxKind::IDENT)
                    .map_or_else(String::new, |t| t.text().to_string());
                PureExpr::Field(Box::new(base), field)
            }
            SyntaxKind::RECORD_EXPR => {
                let mut fields = Vec::new();
                let mut seen_keys = BTreeSet::new();
                for f in node.children().filter(|c| c.kind() == SyntaxKind::RECORD_FIELD) {
                    let ft = non_trivia_tokens(&f);
                    let key = match ft.first() {
                        Some(t) if t.kind() == SyntaxKind::STRING => self.unquote(t),
                        Some(t) => t.text().to_string(),
                        None => String::new(),
                    };
                    if !seen_keys.insert(key.clone()) {
                        self.err_node(&f, format!("duplicate record field key `{key}`"));
                    }
                    let val = f
                        .children()
                        .find(|c| is_pure_expr_kind(c.kind()))
                        .map(|c| self.lower_pure_expr(&c, depth + 1))
                        .unwrap_or(PureExpr::Lit(Val::Unit));
                    fields.push((key, val));
                }
                PureExpr::MakeRecord(fields)
            }
            SyntaxKind::LIST_EXPR => {
                let items = node
                    .children()
                    .filter(|c| is_pure_expr_kind(c.kind()))
                    .map(|c| self.lower_pure_expr(&c, depth + 1))
                    .collect();
                PureExpr::MakeList(items)
            }
            SyntaxKind::VARIANT_EXPR => {
                let tag = non_trivia_tokens(node)
                    .first()
                    .map_or_else(String::new, |t| t.text().to_string());
                let args = self.lower_arg_list(node, depth + 1);
                // Enforce exact arity: nullary Variant() -> Unit, unary Variant(payload), >=2 -> ERROR (closes P0-03!)
                if args.len() > 1 {
                    self.err_node(
                        node,
                        format!(
                            "variant constructor `{tag}` expects 0 or 1 argument, got {}",
                            args.len()
                        ),
                    );
                }
                let payload = args.into_iter().next().unwrap_or(PureExpr::Lit(Val::Unit));
                PureExpr::MakeVariant {
                    tag,
                    payload: Box::new(payload),
                }
            }
            SyntaxKind::CALL_EXPR => {
                let toks = non_trivia_tokens(node);
                let args = self.lower_arg_list(node, depth + 1);
                match toks.first().map(SyntaxToken::kind) {
                    Some(SyntaxKind::KW_OK) => {
                        if args.len() != 1 {
                            self.err_node(
                                node,
                                format!("`Ok(...)` requires exactly 1 argument, got {}", args.len()),
                            );
                        }
                        PureExpr::MakeOk(Box::new(
                            args.into_iter().next().unwrap_or(PureExpr::Lit(Val::Unit)),
                        ))
                    }
                    Some(SyntaxKind::KW_ERR) => {
                        if args.len() != 1 {
                            self.err_node(
                                node,
                                format!(
                                    "`Err(...)` requires exactly 1 argument, got {}",
                                    args.len()
                                ),
                            );
                        }
                        PureExpr::MakeErr(Box::new(
                            args.into_iter().next().unwrap_or(PureExpr::Lit(Val::Unit)),
                        ))
                    }
                    Some(SyntaxKind::IDENT) => {
                        let name = toks[0].text();
                        match name {
                            "concat" => {
                                if args.is_empty() {
                                    self.err_node(
                                        node,
                                        "`concat(...)` requires at least 1 argument, got 0",
                                    );
                                }
                                PureExpr::ConcatStr(args)
                            }
                            "len" => {
                                if args.len() != 1 {
                                    self.err_node(
                                        node,
                                        format!(
                                            "`len(...)` requires exactly 1 argument, got {}",
                                            args.len()
                                        ),
                                    );
                                }
                                PureExpr::ListLen(Box::new(
                                    args.into_iter()
                                        .next()
                                        .unwrap_or(PureExpr::Lit(Val::List(Vec::new()))),
                                ))
                            }
                            _ => PureExpr::PureCall {
                                func: name.to_string(),
                                args,
                            },
                        }
                    }
                    _ => PureExpr::Lit(Val::Unit),
                }
            }
            _ => PureExpr::Lit(Val::Unit),
        }
    }

    fn lower_arg_list(&mut self, parent: &SyntaxNode, depth: usize) -> Vec<PureExpr> {
        let Some(al) = first_child(parent, SyntaxKind::ARG_LIST) else {
            return Vec::new();
        };
        al.children()
            .filter(|c| is_pure_expr_kind(c.kind()))
            .map(|c| self.lower_pure_expr(&c, depth))
            .collect()
    }
}

fn is_pure_expr_kind(k: SyntaxKind) -> bool {
    matches!(
        k,
        SyntaxKind::PURE_EXPR
            | SyntaxKind::BINARY_EXPR
            | SyntaxKind::UNARY_EXPR
            | SyntaxKind::CALL_EXPR
            | SyntaxKind::FIELD_EXPR
            | SyntaxKind::RECORD_EXPR
            | SyntaxKind::LIST_EXPR
            | SyntaxKind::VARIANT_EXPR
            | SyntaxKind::PAREN_EXPR
    )
}

fn first_child(node: &SyntaxNode, kind: SyntaxKind) -> Option<SyntaxNode> {
    node.children().find(|c| c.kind() == kind)
}

fn non_trivia_tokens(node: &SyntaxNode) -> Vec<SyntaxToken> {
    node.children_with_tokens()
        .filter_map(|el| el.into_token())
        .filter(|t| !t.kind().is_trivia())
        .collect()
}

fn extract_bind_name(node: &SyntaxNode) -> String {
    non_trivia_tokens(node)
        .into_iter()
        .skip(1)
        .find(|t| matches!(t.kind(), SyntaxKind::IDENT | SyntaxKind::UNDERSCORE))
        .map_or_else(|| "_".to_string(), |t| t.text().to_string())
}

fn extract_arrow_bind(node: &SyntaxNode) -> String {
    let toks = non_trivia_tokens(node);
    if let Some(pos) = toks.iter().position(|t| t.kind() == SyntaxKind::ARROW)
        && let Some(b) = toks.get(pos + 1)
    {
        return b.text().to_string();
    }
    "_".to_string()
}

fn extract_race_binds(node: &SyntaxNode) -> (String, String) {
    let toks = non_trivia_tokens(node);
    if let Some(pos) = toks.iter().position(|t| t.kind() == SyntaxKind::ARROW) {
        let idents: Vec<String> = toks[pos + 1..]
            .iter()
            .filter(|t| matches!(t.kind(), SyntaxKind::IDENT | SyntaxKind::UNDERSCORE))
            .map(|t| t.text().to_string())
            .collect();
        return (
            idents.first().cloned().unwrap_or_else(|| "winner".to_string()),
            idents.get(1).cloned().unwrap_or_else(|| "pending".to_string()),
        );
    }
    ("winner".to_string(), "pending".to_string())
}

fn extract_paren_bind(toks: &[SyntaxToken]) -> String {
    if let Some(pos) = toks.iter().position(|t| t.kind() == SyntaxKind::L_PAREN)
        && let Some(b) = toks.get(pos + 1)
    {
        return b.text().to_string();
    }
    "_".to_string()
}
