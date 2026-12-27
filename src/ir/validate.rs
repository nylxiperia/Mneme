//! Flow-sensitive static structural & Outcome-exhaustiveness validation (`Program::static_validate`).

use crate::ir::{
    CoreExpr, CoreStep, EffectKind, MAX_IR_DEPTH, MAX_PURE_DEPTH, ObligationAction, OutcomeVal,
    Pat, Program, PureExpr, Val,
};
use std::collections::{BTreeMap, BTreeSet};

impl Program {
    /// Flow-sensitive static structural & Outcome-exhaustiveness validation (fixes P0-06, P0-12, P0-13, P1-06, P1-07):
    /// - Enforces shared nesting depth budget (`MAX_IR_DEPTH`) across CoreExpr and PureExpr.
    /// - Rejects forged `Val::OpRef` / `Val::Outcome` literals, empty matches, duplicate record keys,
    ///   unresolved/wrong-arity pure calls, and unbound lexical variables.
    /// - Enforces contract kinds on `reconcile`, `compensate`, `retained_queries`, and `ObligationOp`.
    /// - Tracks every ExternalWrite Outcome by binding identity (only bare `PureExpr::Var` aliases propagate it).
    /// - Rejects shadowing ANY live unhandled Outcome (including `let x = x == x`) and rejects dropping/returning
    ///   unhandled Outcomes without an explicit 3-arm `OutcomeCommitted`/`OutcomeFailed`/`OutcomeUnknown` match.
    pub fn static_validate(&self) -> Result<(), Vec<String>> {
        let mut errors = Vec::new();
        for pfn in self.pure_fns.values() {
            let mut param_scope = BTreeSet::new();
            for p in &pfn.params {
                if !param_scope.insert(p.clone()) {
                    errors.push(format!(
                        "Pure fn `{}` has duplicate parameter `{p}`",
                        pfn.name
                    ));
                }
            }
            self.validate_pure_expr(
                &pfn.body,
                &param_scope,
                0,
                &format!("Pure fn `{}`", pfn.name),
                &mut errors,
            );
        }
        // Validate contract metadata references (`reconcile` / `compensate`) point to declared contracts!
        for c in self.contracts.values() {
            if let Some(ref rec_id) = c.reconcile {
                match self.contracts.get(rec_id) {
                    Some(rc) if rc.kind == EffectKind::ReadOnly => {}
                    Some(_) => errors.push(format!(
                        "Contract `{}` reconcile `{}` must be a ReadOnly contract",
                        c.id.0, rec_id.0
                    )),
                    None => errors.push(format!(
                        "Contract `{}` reconcile references undeclared contract `{}`",
                        c.id.0, rec_id.0
                    )),
                }
            }
            if let Some(ref comp_id) = c.compensate {
                match self.contracts.get(comp_id) {
                    Some(cc) if cc.kind == EffectKind::ExternalWrite => {}
                    Some(_) => errors.push(format!(
                        "Contract `{}` compensate `{}` must be an ExternalWrite contract",
                        c.id.0, comp_id.0
                    )),
                    None => errors.push(format!(
                        "Contract `{}` compensate references undeclared contract `{}`",
                        c.id.0, comp_id.0
                    )),
                }
            }
        }
        // Validate retained_queries reference declared ReadOnly contracts (closes P1-07!).
        for q in &self.retained_queries {
            match self.contracts.get(q) {
                Some(qc) if qc.kind == EffectKind::ReadOnly => {}
                Some(_) => errors.push(format!(
                    "Retained query `{}` must be a ReadOnly contract",
                    q.0
                )),
                None => errors.push(format!(
                    "Retained query `{}` references undeclared contract",
                    q.0
                )),
            }
        }
        // Validate M7 MultiStateLifecycle domain uniqueness, size bounds (2..=16), and same-effect consistency (closes B-P1-03!).
        let mut seen_mv_domains: BTreeMap<&str, &[String]> = BTreeMap::new();
        for comm in &self.frozen_vow.future_commitments {
            if let crate::ir::FutureCommitment::MultiStateLifecycle { effect, states, .. } = comm {
                if states.len() < 2 || states.len() > 16 {
                    errors.push(format!(
                        "MultiStateLifecycle for `{}` must declare 2..=16 states (got {})",
                        effect.0,
                        states.len()
                    ));
                }
                let mut uniq = BTreeSet::new();
                for s in states {
                    if s.is_empty() {
                        errors.push(format!(
                            "MultiStateLifecycle for `{}` contains an empty state name",
                            effect.0
                        ));
                    } else if !uniq.insert(s.as_str()) {
                        errors.push(format!(
                            "MultiStateLifecycle for `{}` contains duplicate state `{s}`",
                            effect.0
                        ));
                    }
                }
                if let Some(prev) = seen_mv_domains.get(effect.0.as_str()) {
                    if *prev != states.as_slice() {
                        errors.push(format!(
                            "Conflicting MultiStateLifecycle domains declared for `{}`: {prev:?} vs {states:?}",
                            effect.0
                        ));
                    }
                } else {
                    seen_mv_domains.insert(effect.0.as_str(), states.as_slice());
                }
            }
        }
        let mut wf_scope = BTreeSet::new();
        for p in &self.workflow.params {
            if !wf_scope.insert(p.clone()) {
                errors.push(format!(
                    "Workflow `{}` has duplicate parameter `{p}`",
                    self.workflow.name
                ));
            }
        }
        let mut next_oid = 0usize;
        self.validate_expr(
            &self.workflow.body,
            &OutcomeTracker::default(),
            &wf_scope,
            0,
            &mut next_oid,
            &mut errors,
        );
        if let Some(h) = &self.workflow.on_late_event {
            let mut h_scope = BTreeSet::new();
            h_scope.insert(h.event_param.clone());
            if !h_scope.insert(h.op_ref_param.clone()) {
                errors.push(format!(
                    "on_late_event has duplicate parameter `{}`",
                    h.op_ref_param
                ));
            }
            let mut h_tracker = OutcomeTracker::default();
            set_val_shape(&mut h_tracker.shapes, &h.op_ref_param, ValShape::OpRefAlias);
            self.validate_expr(
                &h.body,
                &h_tracker,
                &h_scope,
                0,
                &mut next_oid,
                &mut errors,
            );
        }
        if let Some(h) = &self.workflow.on_unknown_recovery {
            let mut h_scope = BTreeSet::new();
            h_scope.insert(h.event_param.clone());
            if !h_scope.insert(h.op_ref_param.clone()) {
                errors.push(format!(
                    "on_unknown_recovery has duplicate parameter `{}`",
                    h.op_ref_param
                ));
            }
            let mut h_tracker = OutcomeTracker::default();
            set_val_shape(&mut h_tracker.shapes, &h.op_ref_param, ValShape::OpRefAlias);
            self.validate_expr(
                &h.body,
                &h_tracker,
                &h_scope,
                0,
                &mut next_oid,
                &mut errors,
            );
        }
        // Guarantee EVERY statically valid Program reloads cleanly through the exact public JSON
        // deserializer (closes combined CoreExpr + PureExpr JSON nesting divergence between check & emit-ir!).
        // Fast path: serde_json's recursion limit is 128; programs with max combined AST/Val nesting
        // < 16 are mathematically guaranteed (< 4 + 16*4 = 68 < 128) to deserialize without hitting it.
        if errors.is_empty() && max_program_nesting_depth(self) >= 16 {
            match serde_json::to_vec(self) {
                Ok(raw) => {
                    if let Err(e) = serde_json::from_slice::<Program>(&raw) {
                        errors.push(format!(
                            "Program exceeds serializable IR nesting limit (cannot reload emitted JSON): {e}"
                        ));
                    }
                }
                Err(e) => {
                    errors.push(format!("Program failed IR serialization check: {e}"));
                }
            }
        }
        if errors.is_empty() {
            Ok(())
        } else {
            Err(errors)
        }
    }

    fn validate_pure_expr(
        &self,
        expr: &PureExpr,
        scope: &BTreeSet<String>,
        depth: usize,
        ctx: &str,
        errors: &mut Vec<String>,
    ) {
        if depth > MAX_PURE_DEPTH {
            errors.push(format!(
                "{ctx} exceeds maximum pure expression nesting depth ({MAX_PURE_DEPTH})"
            ));
            return;
        }
        match expr {
            PureExpr::Lit(v) => {
                if v.contains_forged_handle() {
                    errors.push(format!("{ctx} contains forged OpRef/Outcome literal"));
                }
            }
            PureExpr::Var(v) => {
                if !scope.contains(v) {
                    errors.push(format!("{ctx} references unbound variable `{v}`"));
                }
            }
            PureExpr::Field(b, _)
            | PureExpr::MakeVariant { payload: b, .. }
            | PureExpr::MakeOk(b)
            | PureExpr::MakeErr(b)
            | PureExpr::Not(b)
            | PureExpr::ListLen(b) => {
                self.validate_pure_expr(b, scope, depth + 1, ctx, errors);
            }
            PureExpr::MakeRecord(fs) => {
                let mut seen_keys = BTreeSet::new();
                for (k, e) in fs {
                    if !seen_keys.insert(k.as_str()) {
                        errors.push(format!("{ctx} record contains duplicate key `{k}`"));
                    }
                    self.validate_pure_expr(e, scope, depth + 1, ctx, errors);
                }
            }
            PureExpr::MakeList(xs) | PureExpr::ConcatStr(xs) => {
                for e in xs {
                    self.validate_pure_expr(e, scope, depth + 1, ctx, errors);
                }
            }
            PureExpr::Add(a, b)
            | PureExpr::Sub(a, b)
            | PureExpr::Eq(a, b)
            | PureExpr::Ne(a, b)
            | PureExpr::Gt(a, b)
            | PureExpr::Lt(a, b)
            | PureExpr::And(a, b)
            | PureExpr::Or(a, b) => {
                self.validate_pure_expr(a, scope, depth + 1, ctx, errors);
                self.validate_pure_expr(b, scope, depth + 1, ctx, errors);
            }
            PureExpr::PureCall { func, args } => {
                match self.pure_fns.get(func) {
                    Some(pfn) => {
                        if args.len() != pfn.params.len() {
                            errors.push(format!(
                                "{ctx} calls pure fn `{func}` with {} arg(s), expected {}",
                                args.len(),
                                pfn.params.len()
                            ));
                        }
                    }
                    None => {
                        errors.push(format!("{ctx} calls undeclared pure fn `{func}`"));
                    }
                }
                for a in args {
                    self.validate_pure_expr(a, scope, depth + 1, ctx, errors);
                }
            }
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn validate_step(
        &self,
        step: &CoreStep,
        tracker: &mut OutcomeTracker,
        scope: &mut BTreeSet<String>,
        depth: usize,
        next_oid: &mut usize,
        errors: &mut Vec<String>,
    ) {
        match step {
            CoreStep::Let { name, expr } => {
                self.validate_pure_expr(expr, scope, 0, &format!("Let `{name}`"), errors);
                // NEVER allow shadowing any live unhandled Outcome (even `let x = x == x`! Closes P0-06!).
                if tracker.var_to_id.contains_key(name) {
                    errors.push(format!(
                        "Variable `{name}` shadows an unhandled Outcome without matching it"
                    ));
                } else if let PureExpr::Var(src) = expr
                    && let Some(&oid) = tracker.var_to_id.get(src)
                {
                    // ONLY a bare variable alias propagates an Outcome identity!
                    tracker.var_to_id.insert(name.clone(), oid);
                }
                let shape = eval_val_shape(expr, &tracker.shapes);
                set_val_shape(&mut tracker.shapes, name, shape);
                scope.insert(name.clone());
            }
            CoreStep::TryResult { expr, bind_ok } => {
                self.validate_pure_expr(expr, scope, 0, "TryResult", errors);
                let outcome_vars: BTreeSet<String> = tracker.var_to_id.keys().cloned().collect();
                if expr.references_any(&outcome_vars) {
                    errors.push(
                        "Static error: TryResult (`?`) cannot operate on or wrap an external Outcome (cannot swallow Unknown)".to_string(),
                    );
                }
                if !tracker.live_ids.is_empty() {
                    errors.push(format!(
                        "Static error: TryResult (`?`) early-return edge would drop unhandled Outcome variable(s): {:?}",
                        outcome_vars
                    ));
                }
                if tracker.var_to_id.contains_key(bind_ok) {
                    errors.push(format!(
                        "TryResult binding `{bind_ok}` shadows an unhandled Outcome"
                    ));
                }
                let operand_shape = eval_val_shape(expr, &tracker.shapes);
                if operand_shape.is_definitely_not_result() {
                    errors.push(
                        "Static error: TryResult (`?`) operand is statically not a Result"
                            .to_string(),
                    );
                }
                let inner_shape = operand_shape.ok_payload();
                set_val_shape(&mut tracker.shapes, bind_ok, inner_shape);
                scope.insert(bind_ok.clone());
            }
            CoreStep::Perform {
                site_id,
                effect,
                business_key,
                input,
                bind,
            } => {
                let ctx = format!("Site `{}` Perform", site_id.0);
                self.validate_pure_expr(business_key, scope, 0, &ctx, errors);
                self.validate_pure_expr(input, scope, 0, &ctx, errors);
                if tracker.var_to_id.contains_key(bind) {
                    errors.push(format!(
                        "Site `{}` shadows unhandled Outcome `{bind}`",
                        site_id.0
                    ));
                }
                match self.contracts.get(effect) {
                    Some(c) => {
                        if c.kind == EffectKind::ExternalWrite {
                            let oid = *next_oid;
                            *next_oid += 1;
                            tracker.live_ids.insert(oid);
                            tracker.var_to_id.insert(bind.clone(), oid);
                            set_val_shape(&mut tracker.shapes, bind, ValShape::NonOpRef);
                        } else {
                            tracker.shapes.remove(bind);
                        }
                    }
                    None => {
                        errors.push(format!(
                            "Site `{}` references undeclared effect `{}`",
                            site_id.0, effect.0
                        ));
                    }
                }
                scope.insert(bind.clone());
            }
            CoreStep::Race {
                site_id,
                left,
                right,
                bind_winner,
                bind_pending_refs,
            } => {
                if bind_winner == bind_pending_refs {
                    errors.push(format!(
                        "Site `{}` Race uses duplicate binding name `{bind_winner}` for winner and pending refs",
                        site_id.0
                    ));
                }
                if tracker.var_to_id.contains_key(bind_winner) {
                    errors.push(format!(
                        "Site `{}` Race binding `{bind_winner}` shadows an unhandled Outcome",
                        site_id.0
                    ));
                }
                if tracker.var_to_id.contains_key(bind_pending_refs) {
                    errors.push(format!(
                        "Site `{}` Race binding `{bind_pending_refs}` shadows an unhandled Outcome",
                        site_id.0
                    ));
                }
                self.validate_expr(left, tracker, scope, depth + 1, next_oid, errors);
                self.validate_expr(right, tracker, scope, depth + 1, next_oid, errors);
                tracker.shapes.remove(bind_winner);
                set_val_shape(&mut tracker.shapes, bind_pending_refs, ValShape::NonOpRef);
                scope.insert(bind_winner.clone());
                scope.insert(bind_pending_refs.clone());
            }
            CoreStep::ObligationOp {
                site_id,
                target_ref,
                action,
                bind,
            } => {
                let ctx = format!("Site `{}` ObligationOp", site_id.0);
                self.validate_pure_expr(target_ref, scope, 0, &ctx, errors);
                if eval_val_shape(target_ref, &tracker.shapes).is_definitely_not_opref() {
                    errors.push(format!(
                        "Site `{}` ObligationOp target is statically not an OpRef",
                        site_id.0
                    ));
                }
                if tracker.var_to_id.contains_key(bind) {
                    errors.push(format!(
                        "Site `{}` ObligationOp binding `{bind}` shadows an unhandled Outcome",
                        site_id.0
                    ));
                }
                match action {
                    ObligationAction::Reconcile { query_effect } => match self.contracts.get(query_effect) {
                        Some(c) if c.kind == EffectKind::ReadOnly => {}
                        Some(_) => errors.push(format!(
                            "Site `{}` Reconcile query `{}` must be a ReadOnly contract",
                            site_id.0, query_effect.0
                        )),
                        None => errors.push(format!(
                            "Site `{}` Reconcile references undeclared query `{}`",
                            site_id.0, query_effect.0
                        )),
                    },
                    ObligationAction::Compensate {
                        comp_effect,
                        comp_business_key,
                        comp_input,
                    } => {
                        self.validate_pure_expr(comp_business_key, scope, 0, &ctx, errors);
                        self.validate_pure_expr(comp_input, scope, 0, &ctx, errors);
                        match self.contracts.get(comp_effect) {
                            Some(c) if c.kind == EffectKind::ExternalWrite => {}
                            Some(_) => errors.push(format!(
                                "Site `{}` Compensate effect `{}` must be an ExternalWrite contract",
                                site_id.0, comp_effect.0
                            )),
                            None => errors.push(format!(
                                "Site `{}` Compensate references undeclared effect `{}`",
                                site_id.0, comp_effect.0
                            )),
                        }
                    }
                    ObligationAction::Escalate { reason, .. } => {
                        self.validate_pure_expr(reason, scope, 0, &ctx, errors);
                    }
                    ObligationAction::Settle => {}
                }
                set_val_shape(
                    &mut tracker.shapes,
                    bind,
                    obligation_action_result_shape(action),
                );
                scope.insert(bind.clone());
            }
        }
    }

    fn validate_expr(
        &self,
        expr: &CoreExpr,
        tracker: &OutcomeTracker,
        scope: &BTreeSet<String>,
        depth: usize,
        next_oid: &mut usize,
        errors: &mut Vec<String>,
    ) {
        if depth > MAX_IR_DEPTH {
            errors.push(format!(
                "Core expression exceeds maximum structural nesting depth ({MAX_IR_DEPTH})"
            ));
            return;
        }
        match expr {
            CoreExpr::Return(p) => {
                self.validate_pure_expr(p, scope, 0, "Return", errors);
                if !tracker.live_ids.is_empty() {
                    let vars: BTreeSet<&String> = tracker.var_to_id.keys().collect();
                    errors.push(format!(
                        "Unhandled external Outcome variable(s) dropped/returned without exhaustive 3-way match: {vars:?}"
                    ));
                }
            }
            CoreExpr::Block { steps, tail } => {
                let mut cur_tracker = tracker.clone();
                let mut cur_scope = scope.clone();
                for step in steps {
                    self.validate_step(
                        step,
                        &mut cur_tracker,
                        &mut cur_scope,
                        depth,
                        next_oid,
                        errors,
                    );
                }
                self.validate_expr(tail, &cur_tracker, &cur_scope, depth + 1, next_oid, errors);
            }
            CoreExpr::Let { name, expr, next } => {
                let mut cur_tracker = tracker.clone();
                let mut cur_scope = scope.clone();
                let step = CoreStep::Let {
                    name: name.clone(),
                    expr: expr.clone(),
                };
                self.validate_step(&step, &mut cur_tracker, &mut cur_scope, depth, next_oid, errors);
                self.validate_expr(next, &cur_tracker, &cur_scope, depth + 1, next_oid, errors);
            }
            CoreExpr::If {
                cond,
                then_branch,
                else_branch,
            } => {
                self.validate_pure_expr(cond, scope, 0, "If condition", errors);
                self.validate_expr(then_branch, tracker, scope, depth + 1, next_oid, errors);
                self.validate_expr(else_branch, tracker, scope, depth + 1, next_oid, errors);
            }
            CoreExpr::Match { scrutinee, arms } => {
                self.validate_pure_expr(scrutinee, scope, 0, "Match scrutinee", errors);
                if arms.is_empty() {
                    errors.push("Match expression must have at least one arm".to_string());
                    return;
                }
                let scrutinee_outcome_id = match scrutinee {
                    PureExpr::Var(v) => tracker.var_to_id.get(v).copied(),
                    _ => None,
                };
                let mut has_committed = false;
                let mut has_failed = false;
                let mut has_unknown = false;
                let mut touches_outcome = scrutinee_outcome_id.is_some();
                let mut catchall_before_complete = false;

                for arm in arms {
                    match &arm.pat {
                        Pat::OutcomeCommitted(_) => {
                            touches_outcome = true;
                            has_committed = true;
                        }
                        Pat::OutcomeFailed(_) => {
                            touches_outcome = true;
                            has_failed = true;
                        }
                        Pat::OutcomeUnknown(_) => {
                            touches_outcome = true;
                            has_unknown = true;
                        }
                        Pat::Wild | Pat::Var(_) => {
                            if touches_outcome && !(has_committed && has_failed && has_unknown) {
                                catchall_before_complete = true;
                            }
                        }
                        Pat::Lit(v) if v.contains_forged_handle() => {
                            errors.push("Match pattern contains forged OpRef/Outcome literal".to_string());
                        }
                        _ => {}
                    }
                }

                if touches_outcome {
                    if catchall_before_complete {
                        errors.push(
                            "Wildcard/Var arm precedes complete 3-way Outcome match (cannot swallow Outcome::Unknown)".to_string(),
                        );
                    }
                    if !(has_committed && has_failed && has_unknown) {
                        errors.push(
                            "Non-exhaustive Outcome match: Committed, Failed, and Unknown must all be explicitly handled".to_string(),
                        );
                    }
                }

                let mut arm_tracker = tracker.clone();
                if let Some(oid) = scrutinee_outcome_id
                    && has_committed
                    && has_failed
                    && has_unknown
                    && !catchall_before_complete
                {
                    arm_tracker.live_ids.remove(&oid);
                    arm_tracker.var_to_id.retain(|_, id| *id != oid);
                }
                let scr_shape = eval_val_shape(scrutinee, &arm_tracker.shapes);
                let is_result_of = matches!(scr_shape, ValShape::ResultOf { .. });
                let mut seen_res_ok = false;
                let mut seen_res_err = false;
                let mut seen_res_catchall = false;
                for arm in arms {
                    if is_result_of {
                        if seen_res_catchall || (seen_res_ok && seen_res_err) {
                            errors.push(
                                "Static error: Unreachable match arm after exhaustive Result match"
                                    .to_string(),
                            );
                        } else {
                            match &arm.pat {
                                Pat::ResultOk(_) => {
                                    if seen_res_ok {
                                        errors.push(
                                            "Static error: Duplicate Ok arm in Result match"
                                                .to_string(),
                                        );
                                    }
                                    seen_res_ok = true;
                                }
                                Pat::ResultErr(_) => {
                                    if seen_res_err {
                                        errors.push(
                                            "Static error: Duplicate Err arm in Result match"
                                                .to_string(),
                                        );
                                    }
                                    seen_res_err = true;
                                }
                                Pat::Wild | Pat::Var(_) => {
                                    seen_res_catchall = true;
                                }
                                _ => {
                                    errors.push(
                                        "Static error: Match arm pattern is incompatible with Result scrutinee"
                                            .to_string(),
                                    );
                                }
                            }
                        }
                    }
                    let mut arm_scope = scope.clone();
                    let mut this_arm_tracker = arm_tracker.clone();
                    if let Some(bind) = pat_binding_name(&arm.pat) {
                        if this_arm_tracker.var_to_id.contains_key(bind) {
                            errors.push(format!(
                                "Match arm binding `{bind}` shadows an unhandled Outcome"
                            ));
                        }
                        let bound_shape = match &arm.pat {
                            Pat::Var(_) => scr_shape.clone(),
                            Pat::ResultOk(_) => scr_shape.ok_payload(),
                            Pat::ResultErr(_) => scr_shape.err_payload(),
                            Pat::OutcomeUnknown(_) => ValShape::OpRefAlias,
                            _ => ValShape::Unknown,
                        };
                        set_val_shape(&mut this_arm_tracker.shapes, bind, bound_shape);
                        arm_scope.insert(bind.to_string());
                    }
                    self.validate_expr(
                        &arm.body,
                        &this_arm_tracker,
                        &arm_scope,
                        depth + 1,
                        next_oid,
                        errors,
                    );
                }
                if is_result_of && !seen_res_catchall && !(seen_res_ok && seen_res_err) {
                    errors.push(
                        "Static error: Non-exhaustive Result match (must handle both Ok and Err)"
                            .to_string(),
                    );
                }
            }
            CoreExpr::TryResult {
                expr,
                bind_ok,
                next,
            } => {
                let mut cur_tracker = tracker.clone();
                let mut cur_scope = scope.clone();
                let step = CoreStep::TryResult {
                    expr: expr.clone(),
                    bind_ok: bind_ok.clone(),
                };
                self.validate_step(&step, &mut cur_tracker, &mut cur_scope, depth, next_oid, errors);
                self.validate_expr(next, &cur_tracker, &cur_scope, depth + 1, next_oid, errors);
            }
            CoreExpr::Perform {
                site_id,
                effect,
                business_key,
                input,
                bind,
                next,
            } => {
                let mut cur_tracker = tracker.clone();
                let mut cur_scope = scope.clone();
                let step = CoreStep::Perform {
                    site_id: site_id.clone(),
                    effect: effect.clone(),
                    business_key: business_key.clone(),
                    input: input.clone(),
                    bind: bind.clone(),
                };
                self.validate_step(&step, &mut cur_tracker, &mut cur_scope, depth, next_oid, errors);
                self.validate_expr(next, &cur_tracker, &cur_scope, depth + 1, next_oid, errors);
            }
            CoreExpr::Race {
                site_id,
                left,
                right,
                bind_winner,
                bind_pending_refs,
                next,
            } => {
                let mut cur_tracker = tracker.clone();
                let mut cur_scope = scope.clone();
                let step = CoreStep::Race {
                    site_id: site_id.clone(),
                    left: left.clone(),
                    right: right.clone(),
                    bind_winner: bind_winner.clone(),
                    bind_pending_refs: bind_pending_refs.clone(),
                };
                self.validate_step(&step, &mut cur_tracker, &mut cur_scope, depth, next_oid, errors);
                self.validate_expr(next, &cur_tracker, &cur_scope, depth + 1, next_oid, errors);
            }
            CoreExpr::ObligationOp {
                site_id,
                target_ref,
                action,
                bind,
                next,
            } => {
                let mut cur_tracker = tracker.clone();
                let mut cur_scope = scope.clone();
                let step = CoreStep::ObligationOp {
                    site_id: site_id.clone(),
                    target_ref: target_ref.clone(),
                    action: action.clone(),
                    bind: bind.clone(),
                };
                self.validate_step(&step, &mut cur_tracker, &mut cur_scope, depth, next_oid, errors);
                self.validate_expr(next, &cur_tracker, &cur_scope, depth + 1, next_oid, errors);
            }
        }
    }
}


/// Recursive value-shape abstract domain preserving arbitrary nesting of `Ok(...)` / `Err(...)`,
/// `OpRef` provenance, and non-Result discrimination across `let`, `try`, and `match` (closes P0-06!).
#[derive(Debug, Clone, PartialEq, Eq)]
pub(super) enum ValShape {
    Unknown,
    OpRefAlias,
    OtherOpRef,
    NonOpRef,
    ResultOf {
        ok: Box<ValShape>,
        err: Box<ValShape>,
    },
    Ok(Box<ValShape>),
    Err(Box<ValShape>),
}

impl ValShape {
    pub(super) fn is_definitely_not_opref(&self) -> bool {
        !matches!(
            self,
            ValShape::Unknown | ValShape::OpRefAlias | ValShape::OtherOpRef
        )
    }

    pub(super) fn is_definitely_not_result(&self) -> bool {
        matches!(
            self,
            ValShape::OpRefAlias | ValShape::OtherOpRef | ValShape::NonOpRef
        )
    }

    pub(super) fn ok_payload(&self) -> ValShape {
        match self {
            ValShape::Ok(inner) | ValShape::ResultOf { ok: inner, .. } => (**inner).clone(),
            _ => ValShape::Unknown,
        }
    }

    pub(super) fn err_payload(&self) -> ValShape {
        match self {
            ValShape::Err(inner) | ValShape::ResultOf { err: inner, .. } => (**inner).clone(),
            _ => ValShape::Unknown,
        }
    }
}

/// Exact runtime return shape of `ObligationAction` matching `src/ledger/obligations.rs` & `src/sim.rs`:
/// - `Settle` -> `Val::Bool` (`NonOpRef`, NOT a Result)
/// - `Escalate` / `Compensate` -> `Val::OpRef` (`OtherOpRef`, valid OpRef, NOT a Result)
/// - `Reconcile` -> query `Result<Bool, Str>` (`ResultOf { ok: NonOpRef, err: NonOpRef }`, NOT an OpRef)
pub(super) fn obligation_action_result_shape(action: &ObligationAction) -> ValShape {
    match action {
        ObligationAction::Settle => ValShape::NonOpRef,
        ObligationAction::Escalate { .. } | ObligationAction::Compensate { .. } => {
            ValShape::OtherOpRef
        }
        ObligationAction::Reconcile { .. } => ValShape::ResultOf {
            ok: Box::new(ValShape::NonOpRef),
            err: Box::new(ValShape::NonOpRef),
        },
    }
}

pub(super) fn val_shape_of_val(v: &Val) -> ValShape {
    match v {
        Val::OpRef(_) => ValShape::OpRefAlias,
        Val::ResultOk(inner) => ValShape::Ok(Box::new(val_shape_of_val(inner))),
        Val::ResultErr(inner) => ValShape::Err(Box::new(val_shape_of_val(inner))),
        _ => ValShape::NonOpRef,
    }
}

pub(super) fn eval_val_shape(expr: &PureExpr, shapes: &BTreeMap<String, ValShape>) -> ValShape {
    match expr {
        PureExpr::Lit(v) => val_shape_of_val(v),
        PureExpr::Var(name) => shapes.get(name).cloned().unwrap_or(ValShape::Unknown),
        PureExpr::MakeOk(inner) => ValShape::Ok(Box::new(eval_val_shape(inner, shapes))),
        PureExpr::MakeErr(inner) => ValShape::Err(Box::new(eval_val_shape(inner, shapes))),
        PureExpr::Field(_, _) | PureExpr::PureCall { .. } => ValShape::Unknown,
        PureExpr::MakeVariant { .. }
        | PureExpr::Not(_)
        | PureExpr::ListLen(_)
        | PureExpr::MakeRecord(_)
        | PureExpr::MakeList(_)
        | PureExpr::ConcatStr(_)
        | PureExpr::Add(_, _)
        | PureExpr::Sub(_, _)
        | PureExpr::Eq(_, _)
        | PureExpr::Ne(_, _)
        | PureExpr::Gt(_, _)
        | PureExpr::Lt(_, _)
        | PureExpr::And(_, _)
        | PureExpr::Or(_, _) => ValShape::NonOpRef,
    }
}

pub(super) fn set_val_shape(shapes: &mut BTreeMap<String, ValShape>, name: &str, shape: ValShape) {
    if matches!(shape, ValShape::Unknown) {
        shapes.remove(name);
    } else {
        shapes.insert(name.to_string(), shape);
    }
}

#[derive(Debug, Clone, Default)]
struct OutcomeTracker {
    var_to_id: BTreeMap<String, usize>,
    live_ids: BTreeSet<usize>,
    shapes: BTreeMap<String, ValShape>,
}

pub(super) fn pat_binding_name(pat: &Pat) -> Option<&str> {
    match pat {
        Pat::Var(b)
        | Pat::Variant { bind: b, .. }
        | Pat::ResultOk(b)
        | Pat::ResultErr(b)
        | Pat::OutcomeCommitted(b)
        | Pat::OutcomeFailed(b)
        | Pat::OutcomeUnknown(b) => Some(b.as_str()),
        Pat::Wild | Pat::Lit(_) => None,
    }
}


fn max_val_depth(v: &Val) -> usize {
    match v {
        Val::Unit | Val::Bool(_) | Val::Int(_) | Val::Str(_) | Val::OpRef(_) => 1,
        Val::List(xs) => 1 + xs.iter().map(max_val_depth).max().unwrap_or(0),
        Val::Record(m) => 1 + m.values().map(max_val_depth).max().unwrap_or(0),
        Val::Variant { payload, .. } | Val::ResultOk(payload) | Val::ResultErr(payload) => {
            1 + max_val_depth(payload)
        }
        Val::Outcome(OutcomeVal::Committed(p) | OutcomeVal::Failed(p)) => 1 + max_val_depth(p),
        Val::Outcome(OutcomeVal::Unknown(_)) => 2,
    }
}

fn max_pure_depth(e: &PureExpr) -> usize {
    match e {
        PureExpr::Lit(v) => 1 + max_val_depth(v),
        PureExpr::Var(_) => 1,
        PureExpr::Field(b, _)
        | PureExpr::MakeVariant { payload: b, .. }
        | PureExpr::MakeOk(b)
        | PureExpr::MakeErr(b)
        | PureExpr::Not(b)
        | PureExpr::ListLen(b) => 1 + max_pure_depth(b),
        PureExpr::MakeRecord(fs) => 1 + fs.iter().map(|(_, x)| max_pure_depth(x)).max().unwrap_or(0),
        PureExpr::MakeList(xs) | PureExpr::ConcatStr(xs) => {
            1 + xs.iter().map(max_pure_depth).max().unwrap_or(0)
        }
        PureExpr::Add(a, b)
        | PureExpr::Sub(a, b)
        | PureExpr::Eq(a, b)
        | PureExpr::Ne(a, b)
        | PureExpr::Gt(a, b)
        | PureExpr::Lt(a, b)
        | PureExpr::And(a, b)
        | PureExpr::Or(a, b) => 1 + max_pure_depth(a).max(max_pure_depth(b)),
        PureExpr::PureCall { args, .. } => 1 + args.iter().map(max_pure_depth).max().unwrap_or(0),
    }
}

fn max_obligation_action_depth(a: &ObligationAction) -> usize {
    match a {
        ObligationAction::Settle | ObligationAction::Reconcile { .. } => 1,
        ObligationAction::Escalate { reason, .. } => 1 + max_pure_depth(reason),
        ObligationAction::Compensate {
            comp_business_key,
            comp_input,
            ..
        } => 1 + max_pure_depth(comp_business_key).max(max_pure_depth(comp_input)),
    }
}

fn max_step_depth(s: &CoreStep) -> usize {
    match s {
        CoreStep::Let { expr, .. } | CoreStep::TryResult { expr, .. } => 1 + max_pure_depth(expr),
        CoreStep::Perform {
            business_key,
            input,
            ..
        } => 1 + max_pure_depth(business_key).max(max_pure_depth(input)),
        CoreStep::Race { left, right, .. } => 1 + max_core_depth(left).max(max_core_depth(right)),
        CoreStep::ObligationOp {
            target_ref, action, ..
        } => 1 + max_pure_depth(target_ref).max(max_obligation_action_depth(action)),
    }
}

fn max_core_depth(e: &CoreExpr) -> usize {
    match e {
        CoreExpr::Return(p) => 1 + max_pure_depth(p),
        CoreExpr::Block { steps, tail } => {
            let sd = steps.iter().map(max_step_depth).max().unwrap_or(0);
            1 + sd.max(max_core_depth(tail))
        }
        CoreExpr::Let { expr, next, .. } | CoreExpr::TryResult { expr, next, .. } => {
            1 + max_pure_depth(expr).max(max_core_depth(next))
        }
        CoreExpr::If {
            cond,
            then_branch,
            else_branch,
        } => {
            1 + max_pure_depth(cond)
                .max(max_core_depth(then_branch))
                .max(max_core_depth(else_branch))
        }
        CoreExpr::Match { scrutinee, arms } => {
            let ad = arms
                .iter()
                .map(|a| {
                    let pd = match &a.pat {
                        Pat::Lit(v) => max_val_depth(v),
                        _ => 1,
                    };
                    pd.max(max_core_depth(&a.body))
                })
                .max()
                .unwrap_or(0);
            1 + max_pure_depth(scrutinee).max(ad)
        }
        CoreExpr::Perform {
            business_key,
            input,
            next,
            ..
        } => {
            1 + max_pure_depth(business_key)
                .max(max_pure_depth(input))
                .max(max_core_depth(next))
        }
        CoreExpr::Race {
            left, right, next, ..
        } => {
            1 + max_core_depth(left)
                .max(max_core_depth(right))
                .max(max_core_depth(next))
        }
        CoreExpr::ObligationOp {
            target_ref,
            action,
            next,
            ..
        } => {
            1 + max_pure_depth(target_ref)
                .max(max_obligation_action_depth(action))
                .max(max_core_depth(next))
        }
    }
}

fn max_program_nesting_depth(prog: &Program) -> usize {
    let mut d = max_core_depth(&prog.workflow.body);
    if let Some(h) = &prog.workflow.on_late_event {
        d = d.max(max_core_depth(&h.body));
    }
    if let Some(h) = &prog.workflow.on_unknown_recovery {
        d = d.max(max_core_depth(&h.body));
    }
    for pfn in prog.pure_fns.values() {
        d = d.max(max_pure_depth(&pfn.body));
    }
    d
}
