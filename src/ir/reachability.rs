//! Constant-propagating abstract reachability analysis for late-event and recovery handlers.

use crate::ir::validate::{
    ValShape, eval_val_shape, obligation_action_result_shape, pat_binding_name, set_val_shape,
    val_shape_of_val,
};
use crate::ir::{
    CoreExpr, CoreStep, EffectContract, EffectId, EffectKind, ObligationAction, Pat, PureExpr, Val,
};
use std::collections::BTreeMap;

impl CoreExpr {
    /// Constant-propagating reachability check for actionable external/obligation handling (closes P0-4!).
    /// Rejects dead branches such as `let x = false; if x { Settle }`, `if false { Perform }`,
    /// `TryResult(MakeErr(Var(event))) -> Settle`, and constant-folded dead match arms.
    pub fn has_reachable_actionable_disposition(&self) -> bool {
        let env = BTreeMap::new();
        let shapes = BTreeMap::new();
        self.has_reachable_actionable_with_env(&env, None, false, &shapes)
    }

    /// Contract-aware reachability check: only `ObligationOp` or `ExternalWrite` `Perform`
    /// count directly as actionable dispositions; `ReadOnly` queries must lead to a reachable
    /// disposition in `next` (closes P0-4!).
    pub fn has_reachable_actionable_disposition_for(
        &self,
        contracts: &BTreeMap<EffectId, EffectContract>,
    ) -> bool {
        let env = BTreeMap::new();
        let shapes = BTreeMap::new();
        self.has_reachable_actionable_with_env(&env, Some(contracts), false, &shapes)
    }

    fn obligation_op_actionable(
        target_ref: &PureExpr,
        action: &ObligationAction,
        contracts: Option<&BTreeMap<EffectId, EffectContract>>,
        require_tracked_opref: bool,
        shapes: &BTreeMap<String, ValShape>,
    ) -> Option<bool> {
        let shape = eval_val_shape(target_ref, shapes);
        if shape.is_definitely_not_opref() {
            return Some(false);
        }
        if let Some(cmap) = contracts {
            match action {
                ObligationAction::Reconcile { query_effect } => {
                    if !cmap
                        .get(query_effect)
                        .is_some_and(|c| c.kind == EffectKind::ReadOnly)
                    {
                        return Some(false);
                    }
                }
                ObligationAction::Compensate { comp_effect, .. } => {
                    if !cmap
                        .get(comp_effect)
                        .is_some_and(|c| c.kind == EffectKind::ExternalWrite)
                    {
                        return Some(false);
                    }
                }
                ObligationAction::Settle | ObligationAction::Escalate { .. } => {}
            }
        }
        if require_tracked_opref {
            if matches!(shape, ValShape::OpRefAlias) {
                return Some(true);
            }
            return None;
        }
        Some(true)
    }

    pub(super) fn has_reachable_actionable_with_env(
        &self,
        env: &BTreeMap<String, ConstAbs>,
        contracts: Option<&BTreeMap<EffectId, EffectContract>>,
        require_tracked_opref: bool,
        shapes: &BTreeMap<String, ValShape>,
    ) -> bool {
        match self {
            CoreExpr::Return(_) => false,
            CoreExpr::Block { steps, tail } => {
                let mut cur_env = env.clone();
                let mut cur_shapes = shapes.clone();
                for step in steps {
                    match step {
                        CoreStep::Let { name, expr } => {
                            if let Some(v) = eval_const_abs(expr, &cur_env) {
                                cur_env.insert(name.clone(), v);
                            } else {
                                cur_env.remove(name);
                            }
                            let shape = eval_val_shape(expr, &cur_shapes);
                            set_val_shape(&mut cur_shapes, name, shape);
                        }
                        CoreStep::TryResult { expr, bind_ok } => {
                            let shape = eval_val_shape(expr, &cur_shapes);
                            if matches!(shape, ValShape::Err(_)) || shape.is_definitely_not_result() {
                                return false;
                            }
                            match eval_const_abs(expr, &cur_env) {
                                Some(ConstAbs::Exact(Val::ResultErr(_)))
                                | Some(ConstAbs::KnownErr) => return false,
                                Some(ConstAbs::Exact(Val::ResultOk(inner))) => {
                                    let inner_shape = val_shape_of_val(&inner);
                                    cur_env.insert(bind_ok.clone(), ConstAbs::Exact(*inner));
                                    set_val_shape(&mut cur_shapes, bind_ok, inner_shape);
                                }
                                _ => {
                                    cur_env.remove(bind_ok);
                                    let inner_shape = shape.ok_payload();
                                    set_val_shape(&mut cur_shapes, bind_ok, inner_shape);
                                }
                            }
                        }
                        CoreStep::ObligationOp {
                            target_ref,
                            action,
                            bind,
                            ..
                        } => {
                            if let Some(res) = Self::obligation_op_actionable(
                                target_ref,
                                action,
                                contracts,
                                require_tracked_opref,
                                &cur_shapes,
                            ) {
                                return res;
                            }
                            cur_env.remove(bind);
                            set_val_shape(
                                &mut cur_shapes,
                                bind,
                                obligation_action_result_shape(action),
                            );
                        }
                        CoreStep::Perform { effect, bind, .. } => {
                            if !require_tracked_opref
                                && let Some(cmap) = contracts
                                && cmap
                                    .get(effect)
                                    .is_some_and(|c| c.kind == EffectKind::ExternalWrite)
                            {
                                return true;
                            }
                            cur_env.remove(bind);
                            if contracts
                                .and_then(|c| c.get(effect))
                                .is_some_and(|c| c.kind == EffectKind::ExternalWrite)
                            {
                                set_val_shape(&mut cur_shapes, bind, ValShape::NonOpRef);
                            } else {
                                cur_shapes.remove(bind);
                            }
                        }
                        CoreStep::Race {
                            left,
                            right,
                            bind_winner,
                            bind_pending_refs,
                            ..
                        } => {
                            if left.has_reachable_actionable_with_env(
                                &cur_env,
                                contracts,
                                require_tracked_opref,
                                &cur_shapes,
                            ) || right.has_reachable_actionable_with_env(
                                &cur_env,
                                contracts,
                                require_tracked_opref,
                                &cur_shapes,
                            ) {
                                return true;
                            }
                            cur_env.remove(bind_winner);
                            cur_env.remove(bind_pending_refs);
                            cur_shapes.remove(bind_winner);
                            set_val_shape(&mut cur_shapes, bind_pending_refs, ValShape::NonOpRef);
                        }
                    }
                }
                tail.has_reachable_actionable_with_env(
                    &cur_env,
                    contracts,
                    require_tracked_opref,
                    &cur_shapes,
                )
            }
            CoreExpr::Let { name, expr, next } => {
                let mut child = env.clone();
                if let Some(v) = eval_const_abs(expr, env) {
                    child.insert(name.clone(), v);
                } else {
                    child.remove(name);
                }
                let mut child_shapes = shapes.clone();
                set_val_shape(&mut child_shapes, name, eval_val_shape(expr, shapes));
                next.has_reachable_actionable_with_env(
                    &child,
                    contracts,
                    require_tracked_opref,
                    &child_shapes,
                )
            }
            CoreExpr::TryResult {
                expr,
                bind_ok,
                next,
            } => {
                let shape = eval_val_shape(expr, shapes);
                if matches!(shape, ValShape::Err(_)) || shape.is_definitely_not_result() {
                    return false;
                }
                match eval_const_abs(expr, env) {
                    // `MakeErr(anything)` ALWAYS early-returns Err regardless of dynamic payload!
                    Some(ConstAbs::Exact(Val::ResultErr(_))) | Some(ConstAbs::KnownErr) => false,
                    Some(ConstAbs::Exact(Val::ResultOk(inner))) => {
                        let mut child = env.clone();
                        let mut child_shapes = shapes.clone();
                        let inner_shape = val_shape_of_val(&inner);
                        child.insert(bind_ok.clone(), ConstAbs::Exact(*inner));
                        set_val_shape(&mut child_shapes, bind_ok, inner_shape);
                        next.has_reachable_actionable_with_env(
                            &child,
                            contracts,
                            require_tracked_opref,
                            &child_shapes,
                        )
                    }
                    _ => {
                        let mut child = env.clone();
                        child.remove(bind_ok);
                        let mut child_shapes = shapes.clone();
                        let inner_shape = shape.ok_payload();
                        set_val_shape(&mut child_shapes, bind_ok, inner_shape);
                        next.has_reachable_actionable_with_env(
                            &child,
                            contracts,
                            require_tracked_opref,
                            &child_shapes,
                        )
                    }
                }
            }
            CoreExpr::If {
                cond,
                then_branch,
                else_branch,
            } => match eval_const_abs(cond, env) {
                Some(ConstAbs::Exact(Val::Bool(true))) => then_branch
                    .has_reachable_actionable_with_env(env, contracts, require_tracked_opref, shapes),
                Some(ConstAbs::Exact(Val::Bool(false))) => else_branch
                    .has_reachable_actionable_with_env(env, contracts, require_tracked_opref, shapes),
                _ => {
                    then_branch.has_reachable_actionable_with_env(
                        env,
                        contracts,
                        require_tracked_opref,
                        shapes,
                    ) || else_branch.has_reachable_actionable_with_env(
                        env,
                        contracts,
                        require_tracked_opref,
                        shapes,
                    )
                }
            },
            CoreExpr::Match { scrutinee, arms } => {
                let scr_shape = eval_val_shape(scrutinee, shapes);
                match eval_const_abs(scrutinee, env) {
                    Some(ConstAbs::Exact(sv)) => {
                        for arm in arms {
                            if let Some(binding) = match_const_pat(&arm.pat, &sv) {
                                let mut child = env.clone();
                                let mut child_shapes = shapes.clone();
                                if let Some((k, v)) = binding {
                                    let s = val_shape_of_val(&v);
                                    set_val_shape(&mut child_shapes, &k, s);
                                    child.insert(k, ConstAbs::Exact(v));
                                }
                                return arm.body.has_reachable_actionable_with_env(
                                    &child,
                                    contracts,
                                    require_tracked_opref,
                                    &child_shapes,
                                );
                            }
                        }
                        false
                    }
                    Some(ConstAbs::KnownErr) => {
                        for arm in arms {
                            match &arm.pat {
                                Pat::ResultErr(bind) => {
                                    let mut child = env.clone();
                                    child.remove(bind);
                                    let mut child_shapes = shapes.clone();
                                    let inner = scr_shape.err_payload();
                                    set_val_shape(&mut child_shapes, bind, inner);
                                    return arm.body.has_reachable_actionable_with_env(
                                        &child,
                                        contracts,
                                        require_tracked_opref,
                                        &child_shapes,
                                    );
                                }
                                Pat::Wild => {
                                    return arm.body.has_reachable_actionable_with_env(
                                        env,
                                        contracts,
                                        require_tracked_opref,
                                        shapes,
                                    );
                                }
                                Pat::Var(bind) => {
                                    let mut child = env.clone();
                                    child.insert(bind.clone(), ConstAbs::KnownErr);
                                    let mut child_shapes = shapes.clone();
                                    set_val_shape(&mut child_shapes, bind, scr_shape.clone());
                                    return arm.body.has_reachable_actionable_with_env(
                                        &child,
                                        contracts,
                                        require_tracked_opref,
                                        &child_shapes,
                                    );
                                }
                                _ => {}
                            }
                        }
                        false
                    }
                    Some(ConstAbs::KnownOk) => {
                        for arm in arms {
                            match &arm.pat {
                                Pat::ResultOk(bind) => {
                                    let mut child = env.clone();
                                    child.remove(bind);
                                    let mut child_shapes = shapes.clone();
                                    let inner = scr_shape.ok_payload();
                                    set_val_shape(&mut child_shapes, bind, inner);
                                    return arm.body.has_reachable_actionable_with_env(
                                        &child,
                                        contracts,
                                        require_tracked_opref,
                                        &child_shapes,
                                    );
                                }
                                Pat::Wild => {
                                    return arm.body.has_reachable_actionable_with_env(
                                        env,
                                        contracts,
                                        require_tracked_opref,
                                        shapes,
                                    );
                                }
                                Pat::Var(bind) => {
                                    let mut child = env.clone();
                                    child.insert(bind.clone(), ConstAbs::KnownOk);
                                    let mut child_shapes = shapes.clone();
                                    set_val_shape(&mut child_shapes, bind, scr_shape.clone());
                                    return arm.body.has_reachable_actionable_with_env(
                                        &child,
                                        contracts,
                                        require_tracked_opref,
                                        &child_shapes,
                                    );
                                }
                                _ => {}
                            }
                        }
                        false
                    }
                    Some(ConstAbs::KnownVariant(ref tag)) => {
                        for arm in arms {
                            match &arm.pat {
                                Pat::Variant { tag: pt, bind } if pt == tag => {
                                    let mut child = env.clone();
                                    child.remove(bind);
                                    let mut child_shapes = shapes.clone();
                                    child_shapes.remove(bind);
                                    return arm.body.has_reachable_actionable_with_env(
                                        &child,
                                        contracts,
                                        require_tracked_opref,
                                        &child_shapes,
                                    );
                                }
                                Pat::Wild => {
                                    return arm.body.has_reachable_actionable_with_env(
                                        env,
                                        contracts,
                                        require_tracked_opref,
                                        shapes,
                                    );
                                }
                                Pat::Var(bind) => {
                                    let mut child = env.clone();
                                    child.insert(bind.clone(), ConstAbs::KnownVariant(tag.clone()));
                                    let mut child_shapes = shapes.clone();
                                    set_val_shape(&mut child_shapes, bind, ValShape::NonOpRef);
                                    return arm.body.has_reachable_actionable_with_env(
                                        &child,
                                        contracts,
                                        require_tracked_opref,
                                        &child_shapes,
                                    );
                                }
                                _ => {}
                            }
                        }
                        false
                    }
                    None => {
                        let scrutinee_is_opref = matches!(scr_shape, ValShape::OpRefAlias);
                        let mut seen_pats: Vec<&Pat> = Vec::new();
                        for arm in arms {
                            let is_irrefutable = matches!(arm.pat, Pat::Wild | Pat::Var(_))
                                || (matches!(scr_shape, ValShape::Ok(_))
                                    && matches!(arm.pat, Pat::ResultOk(_)))
                                || (matches!(scr_shape, ValShape::Err(_))
                                    && matches!(arm.pat, Pat::ResultErr(_)));
                            let impossible_for_shape = (scrutinee_is_opref
                                && !matches!(arm.pat, Pat::Wild | Pat::Var(_) | Pat::Lit(Val::OpRef(_))))
                                || (matches!(scr_shape, ValShape::Ok(_))
                                    && !matches!(arm.pat, Pat::Wild | Pat::Var(_) | Pat::ResultOk(_)))
                                || (matches!(scr_shape, ValShape::Err(_))
                                    && !matches!(arm.pat, Pat::Wild | Pat::Var(_) | Pat::ResultErr(_)))
                                || (matches!(scr_shape, ValShape::ResultOf { .. })
                                    && !matches!(
                                        arm.pat,
                                        Pat::Wild | Pat::Var(_) | Pat::ResultOk(_) | Pat::ResultErr(_)
                                    ));
                            let shadowed = matches!(
                                &arm.pat,
                                Pat::Lit(_)
                                    | Pat::Variant { .. }
                                    | Pat::ResultOk(_)
                                    | Pat::ResultErr(_)
                                    | Pat::OutcomeCommitted(_)
                                    | Pat::OutcomeFailed(_)
                                    | Pat::OutcomeUnknown(_)
                            ) && seen_pats.iter().any(|p| match (p, &arm.pat) {
                                (Pat::Lit(a), Pat::Lit(b)) => a == b,
                                (Pat::Variant { tag: a, .. }, Pat::Variant { tag: b, .. }) => a == b,
                                (Pat::ResultOk(_), Pat::ResultOk(_)) => true,
                                (Pat::ResultErr(_), Pat::ResultErr(_)) => true,
                                (Pat::OutcomeCommitted(_), Pat::OutcomeCommitted(_)) => true,
                                (Pat::OutcomeFailed(_), Pat::OutcomeFailed(_)) => true,
                                (Pat::OutcomeUnknown(_), Pat::OutcomeUnknown(_)) => true,
                                _ => false,
                            });
                            if !shadowed && !impossible_for_shape {
                                let mut child = env.clone();
                                let mut child_shapes = shapes.clone();
                                if let Some(bind) = pat_binding_name(&arm.pat) {
                                    child.remove(bind);
                                    let bound_shape = match &arm.pat {
                                        Pat::Var(_) => scr_shape.clone(),
                                        Pat::ResultOk(_) => scr_shape.ok_payload(),
                                        Pat::ResultErr(_) => scr_shape.err_payload(),
                                        _ => ValShape::Unknown,
                                    };
                                    set_val_shape(&mut child_shapes, bind, bound_shape);
                                }
                                if arm.body.has_reachable_actionable_with_env(
                                    &child,
                                    contracts,
                                    require_tracked_opref,
                                    &child_shapes,
                                ) {
                                    return true;
                                }
                                seen_pats.push(&arm.pat);
                            }
                            let result_exhausted = matches!(scr_shape, ValShape::ResultOf { .. })
                                && seen_pats.iter().any(|p| matches!(p, Pat::ResultOk(_)))
                                && seen_pats.iter().any(|p| matches!(p, Pat::ResultErr(_)));
                            if is_irrefutable || result_exhausted {
                                break;
                            }
                        }
                        false
                    }
                }
            }
            CoreExpr::ObligationOp {
                target_ref,
                action,
                bind,
                next,
                ..
            } => {
                if let Some(res) = Self::obligation_op_actionable(
                    target_ref,
                    action,
                    contracts,
                    require_tracked_opref,
                    shapes,
                ) {
                    return res;
                }
                let mut child = env.clone();
                child.remove(bind);
                let mut child_shapes = shapes.clone();
                set_val_shape(
                    &mut child_shapes,
                    bind,
                    obligation_action_result_shape(action),
                );
                next.has_reachable_actionable_with_env(
                    &child,
                    contracts,
                    require_tracked_opref,
                    &child_shapes,
                )
            }
            CoreExpr::Perform {
                effect, bind, next, ..
            } => {
                if !require_tracked_opref
                    && let Some(cmap) = contracts
                    && cmap
                        .get(effect)
                        .is_some_and(|c| c.kind == EffectKind::ExternalWrite)
                {
                    return true;
                }
                let mut child = env.clone();
                child.remove(bind);
                let mut child_shapes = shapes.clone();
                if contracts
                    .and_then(|c| c.get(effect))
                    .is_some_and(|c| c.kind == EffectKind::ExternalWrite)
                {
                    set_val_shape(&mut child_shapes, bind, ValShape::NonOpRef);
                } else {
                    child_shapes.remove(bind);
                }
                next.has_reachable_actionable_with_env(
                    &child,
                    contracts,
                    require_tracked_opref,
                    &child_shapes,
                )
            }
            CoreExpr::Race {
                left,
                right,
                bind_winner,
                bind_pending_refs,
                next,
                ..
            } => {
                if left.has_reachable_actionable_with_env(
                    env,
                    contracts,
                    require_tracked_opref,
                    shapes,
                ) || right.has_reachable_actionable_with_env(
                    env,
                    contracts,
                    require_tracked_opref,
                    shapes,
                ) {
                    return true;
                }
                let mut child = env.clone();
                child.remove(bind_winner);
                child.remove(bind_pending_refs);
                let mut child_shapes = shapes.clone();
                child_shapes.remove(bind_winner);
                set_val_shape(&mut child_shapes, bind_pending_refs, ValShape::NonOpRef);
                next.has_reachable_actionable_with_env(
                    &child,
                    contracts,
                    require_tracked_opref,
                    &child_shapes,
                )
            }
        }
    }

    pub fn contains_race(&self) -> bool {
        match self {
            CoreExpr::Race { .. } => true,
            CoreExpr::Return(_) => false,
            CoreExpr::Block { steps, tail } => {
                steps.iter().any(|s| matches!(s, CoreStep::Race { .. })) || tail.contains_race()
            }
            CoreExpr::Let { next, .. }
            | CoreExpr::TryResult { next, .. }
            | CoreExpr::Perform { next, .. }
            | CoreExpr::ObligationOp { next, .. } => next.contains_race(),
            CoreExpr::If {
                then_branch,
                else_branch,
                ..
            } => then_branch.contains_race() || else_branch.contains_race(),
            CoreExpr::Match { arms, .. } => arms.iter().any(|a| a.body.contains_race()),
        }
    }
}


#[derive(Debug, Clone)]
pub(super) enum ConstAbs {
    Exact(Val),
    KnownOk,
    KnownErr,
    KnownVariant(String),
}

fn eval_const_abs(expr: &PureExpr, env: &BTreeMap<String, ConstAbs>) -> Option<ConstAbs> {
    match expr {
        PureExpr::Lit(v) => Some(ConstAbs::Exact(v.clone())),
        PureExpr::Var(name) => env.get(name).cloned(),
        PureExpr::Field(base, field) => match eval_const_abs(base, env)? {
            ConstAbs::Exact(v) => v.get_field(field).cloned().map(ConstAbs::Exact),
            _ => None,
        },
        PureExpr::MakeOk(inner) => match eval_const_abs(inner, env) {
            Some(ConstAbs::Exact(v)) => Some(ConstAbs::Exact(Val::ResultOk(Box::new(v)))),
            _ => Some(ConstAbs::KnownOk),
        },
        PureExpr::MakeErr(inner) => match eval_const_abs(inner, env) {
            Some(ConstAbs::Exact(v)) => Some(ConstAbs::Exact(Val::ResultErr(Box::new(v)))),
            _ => Some(ConstAbs::KnownErr),
        },
        PureExpr::MakeVariant { tag, payload } => match eval_const_abs(payload, env) {
            Some(ConstAbs::Exact(v)) => Some(ConstAbs::Exact(Val::Variant {
                tag: tag.clone(),
                payload: Box::new(v),
            })),
            _ => Some(ConstAbs::KnownVariant(tag.clone())),
        },
        PureExpr::Not(a) => match eval_const_abs(a, env)? {
            ConstAbs::Exact(v) => Some(ConstAbs::Exact(Val::Bool(!v.as_bool()?))),
            _ => None,
        },
        PureExpr::And(a, b) => {
            let ConstAbs::Exact(va_v) = eval_const_abs(a, env)? else {
                return None;
            };
            let va = va_v.as_bool()?;
            if !va {
                return Some(ConstAbs::Exact(Val::Bool(false)));
            }
            let ConstAbs::Exact(vb_v) = eval_const_abs(b, env)? else {
                return None;
            };
            Some(ConstAbs::Exact(Val::Bool(vb_v.as_bool()?)))
        }
        PureExpr::Or(a, b) => {
            let ConstAbs::Exact(va_v) = eval_const_abs(a, env)? else {
                return None;
            };
            let va = va_v.as_bool()?;
            if va {
                return Some(ConstAbs::Exact(Val::Bool(true)));
            }
            let ConstAbs::Exact(vb_v) = eval_const_abs(b, env)? else {
                return None;
            };
            Some(ConstAbs::Exact(Val::Bool(vb_v.as_bool()?)))
        }
        PureExpr::Eq(a, b) => match (eval_const_abs(a, env)?, eval_const_abs(b, env)?) {
            (ConstAbs::Exact(x), ConstAbs::Exact(y)) => Some(ConstAbs::Exact(Val::Bool(x == y))),
            _ => None,
        },
        PureExpr::Ne(a, b) => match (eval_const_abs(a, env)?, eval_const_abs(b, env)?) {
            (ConstAbs::Exact(x), ConstAbs::Exact(y)) => Some(ConstAbs::Exact(Val::Bool(x != y))),
            _ => None,
        },
        PureExpr::Gt(a, b) => match (eval_const_abs(a, env)?, eval_const_abs(b, env)?) {
            (ConstAbs::Exact(x), ConstAbs::Exact(y)) => {
                Some(ConstAbs::Exact(Val::Bool(x.as_int()? > y.as_int()?)))
            }
            _ => None,
        },
        PureExpr::Lt(a, b) => match (eval_const_abs(a, env)?, eval_const_abs(b, env)?) {
            (ConstAbs::Exact(x), ConstAbs::Exact(y)) => {
                Some(ConstAbs::Exact(Val::Bool(x.as_int()? < y.as_int()?)))
            }
            _ => None,
        },
        PureExpr::Add(a, b) => match (eval_const_abs(a, env)?, eval_const_abs(b, env)?) {
            (ConstAbs::Exact(x), ConstAbs::Exact(y)) => x
                .as_int()?
                .checked_add(y.as_int()?)
                .map(|n| ConstAbs::Exact(Val::Int(n))),
            _ => None,
        },
        PureExpr::Sub(a, b) => match (eval_const_abs(a, env)?, eval_const_abs(b, env)?) {
            (ConstAbs::Exact(x), ConstAbs::Exact(y)) => x
                .as_int()?
                .checked_sub(y.as_int()?)
                .map(|n| ConstAbs::Exact(Val::Int(n))),
            _ => None,
        },
        _ => None,
    }
}

fn match_const_pat(pat: &Pat, val: &Val) -> Option<Option<(String, Val)>> {
    match pat {
        Pat::Wild => Some(None),
        Pat::Var(name) => Some(Some((name.clone(), val.clone()))),
        Pat::Lit(lit) => (lit == val).then_some(None),
        Pat::Variant { tag, bind } => match val {
            Val::Variant { tag: vt, payload } if vt == tag => {
                Some(Some((bind.clone(), (**payload).clone())))
            }
            _ => None,
        },
        Pat::ResultOk(bind) => match val {
            Val::ResultOk(inner) => Some(Some((bind.clone(), (**inner).clone()))),
            _ => None,
        },
        Pat::ResultErr(bind) => match val {
            Val::ResultErr(inner) => Some(Some((bind.clone(), (**inner).clone()))),
            _ => None,
        },
        _ => None,
    }
}

