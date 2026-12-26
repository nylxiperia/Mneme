//! Single authoritative deterministic Typed ANF Core interpreter with fuel & call-depth guards,
//! plus strictly ordered Replay Cursor (`ReplayHandler`, fixing P0-05 & P1-05).

use crate::ir::{
    CoreExpr, EffectContract, EffectId, EffectKind, OperationId, OutcomeVal, Pat, Program,
    PureExpr, SiteId, Val,
};
mod replay;

pub use replay::ReplayHandler;

use crate::ledger::LedgerError;
use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, BTreeSet};

const MAX_PURE_CALL_DEPTH: usize = 64;
const MAX_VAL_DEPTH: usize = 48;

fn val_depth_exceeds(val: &Val, limit: usize) -> bool {
    let mut stack = vec![(val, 0usize)];
    while let Some((cur, d)) = stack.pop() {
        if d > limit {
            return true;
        }
        match cur {
            Val::List(xs) => {
                for x in xs {
                    stack.push((x, d + 1));
                }
            }
            Val::Record(map) => {
                for x in map.values() {
                    stack.push((x, d + 1));
                }
            }
            Val::Variant { payload, .. } | Val::ResultOk(payload) | Val::ResultErr(payload) => {
                stack.push((payload, d + 1));
            }
            Val::Outcome(OutcomeVal::Committed(p) | OutcomeVal::Failed(p)) => {
                stack.push((p, d + 1));
            }
            _ => {}
        }
    }
    false
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub enum MachineError {
    FuelExhausted { limit: u64 },
    CallDepthExceeded { limit: usize },
    UnboundVar(String),
    UnknownPureFn(String),
    UnknownEffect(String),
    TypeMismatch(String),
    ArithmeticOverflow,
    NonExhaustiveMatch(String),
    ForbiddenTryOnOutcome,
    ReplayInputDivergence {
        op_key: String,
        recorded_digest: String,
        attempted_digest: String,
    },
    /// Ordered replay detected reordered/inserted operation before recorded prefix was consumed (P0-05!).
    ReplayOrderDivergence {
        cursor: usize,
        expected_op_key: String,
        attempted_op_key: String,
    },
    /// Ordered replay ended while recorded historical operations remained unconsumed (P0-05!).
    ReplayIncompleteHistory {
        consumed: usize,
        total_recorded: usize,
        first_omitted_op_key: String,
    },
    ReplayUnrecordedOp {
        op_key: String,
        site_id: String,
    },
    /// Explicit honest boundary for features not yet modeled in M1 replay (P1-05!).
    OutOfModel(String),
    HandlerError(String),
}


impl std::fmt::Display for MachineError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            MachineError::FuelExhausted { limit } => write!(f, "fuel exhausted (limit={limit})"),
            MachineError::CallDepthExceeded { limit } => {
                write!(f, "pure call depth exceeded (limit={limit})")
            }
            MachineError::UnboundVar(v) => write!(f, "unbound variable `{v}`"),
            MachineError::UnknownPureFn(name) => write!(f, "unknown pure function `{name}`"),
            MachineError::UnknownEffect(eff) => write!(f, "unknown effect `{eff}`"),
            MachineError::TypeMismatch(m) => write!(f, "type mismatch: {m}"),
            MachineError::ArithmeticOverflow => write!(f, "checked i64 arithmetic overflow"),
            MachineError::NonExhaustiveMatch(m) => write!(f, "non-exhaustive match: {m}"),
            MachineError::ForbiddenTryOnOutcome => {
                write!(f, "try (`?`) cannot unwrap an external Outcome")
            }
            MachineError::ReplayInputDivergence {
                op_key,
                recorded_digest,
                attempted_digest,
            } => write!(
                f,
                "replay input divergence on `{op_key}` (recorded={recorded_digest}, attempted={attempted_digest})"
            ),
            MachineError::ReplayOrderDivergence {
                cursor,
                expected_op_key,
                attempted_op_key,
            } => write!(
                f,
                "replay order divergence at cursor {cursor}: expected `{expected_op_key}`, got `{attempted_op_key}`"
            ),
            MachineError::ReplayIncompleteHistory {
                consumed,
                total_recorded,
                first_omitted_op_key,
            } => write!(
                f,
                "replay incomplete: consumed {consumed}/{total_recorded}, first omitted `{first_omitted_op_key}`"
            ),
            MachineError::ReplayUnrecordedOp { op_key, site_id } => {
                write!(f, "unrecorded op `{op_key}` at site `{site_id}`")
            }
            MachineError::OutOfModel(m) => write!(f, "out of model: {m}"),
            MachineError::HandlerError(m) => write!(f, "handler error: {m}"),
        }
    }
}

impl std::error::Error for MachineError {}

impl From<LedgerError> for MachineError {
    fn from(e: LedgerError) -> Self {
        match e {
            LedgerError::InputDigestMismatch {
                op_key,
                recorded_digest,
                attempted_digest,
            } => MachineError::ReplayInputDivergence {
                op_key,
                recorded_digest,
                attempted_digest,
            },
            other => MachineError::HandlerError(format!("{other:?}")),
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct TraceStep {
    pub site_id: String,
    pub op_key: String,
    pub effect_id: String,
    pub input_digest: String,
    pub result_digest: String,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct RunResult {
    pub value: Val,
    pub fuel_used: u64,
    pub trace: Vec<TraceStep>,
    pub trace_hash: String,
    pub touched_ops: BTreeSet<String>,
    pub has_unpinned_write: bool,
}

#[derive(Debug, Clone)]
pub struct RaceResolution {
    pub winner_is_left: bool,
    /// When true, execute the loser branch (capturing its touched ops) before binding winner + pending refs.
    pub execute_loser_for_pending: bool,
}

pub trait InteractionHandler {
    fn instance_id(&self) -> &str;

    fn on_perform(
        &mut self,
        site_id: &SiteId,
        contract: &EffectContract,
        op_id: &OperationId,
        input: &Val,
    ) -> Result<Val, MachineError>;

    fn on_race_start(
        &mut self,
        site_id: &SiteId,
        left: &CoreExpr,
        right: &CoreExpr,
    ) -> Result<RaceResolution, MachineError>;

    fn on_race_finish(
        &mut self,
        site_id: &SiteId,
        winner_is_left: bool,
        loser_executed: bool,
        loser_touched_ops: &[OperationId],
    ) -> Result<Vec<OperationId>, MachineError>;

    fn on_obligation_op(
        &mut self,
        site_id: &SiteId,
        target_ref: &OperationId,
        action: &crate::ir::ObligationAction,
        comp_contract: Option<&EffectContract>,
        evaluated_comp_key: Option<String>,
        evaluated_payload: Option<Val>,
    ) -> Result<Val, MachineError>;
}

pub struct Machine<'a, H: InteractionHandler> {
    program: &'a Program,
    handler: &'a mut H,
    fuel_used: u64,
    trace: Vec<TraceStep>,
    touched_ops: BTreeSet<String>,
    /// Branch-scoped Race op capture stack: inner Race pops its own ops so outer Race never double-attributes!
    race_scope_stack: Vec<Vec<OperationId>>,
    /// Ops already claimed as `pending_loser_ops` by an inner Race (never double-attributed to an outer Race; closes P0-3!).
    race_claimed_ops: BTreeSet<String>,
    has_unpinned_write: bool,
}

impl<'a, H: InteractionHandler> Machine<'a, H> {
    pub fn new(program: &'a Program, handler: &'a mut H) -> Self {
        Self {
            program,
            handler,
            fuel_used: 0,
            trace: Vec::new(),
            touched_ops: BTreeSet::new(),
            race_scope_stack: Vec::new(),
            race_claimed_ops: BTreeSet::new(),
            has_unpinned_write: false,
        }
    }

    pub fn run_workflow(&mut self, args: Vec<Val>) -> Result<RunResult, MachineError> {
        if let Err(errs) = self.program.static_validate() {
            return Err(MachineError::HandlerError(format!(
                "static validation failed: {}",
                errs.join("; ")
            )));
        }
        self.run_workflow_validated(args)
    }

    /// Execute workflow assuming the caller has ALREADY validated `self.program.static_validate()`.
    pub fn run_workflow_validated(&mut self, args: Vec<Val>) -> Result<RunResult, MachineError> {
        let mut env = BTreeMap::new();
        if args.len() != self.program.workflow.params.len() {
            return Err(MachineError::TypeMismatch(format!(
                "workflow `{}` expected {} args, got {}",
                self.program.workflow.name,
                self.program.workflow.params.len(),
                args.len()
            )));
        }
        for (p, v) in self.program.workflow.params.iter().zip(args) {
            env.insert(p.clone(), v);
        }
        let value = self.eval_core(&self.program.workflow.body, &mut env)?;
        Ok(self.finish(value))
    }

    pub fn run_late_event(
        &mut self,
        event: Val,
        op_ref: OperationId,
    ) -> Result<Option<RunResult>, MachineError> {
        let Some(late) = &self.program.workflow.on_late_event else {
            return Ok(None);
        };
        let mut env = BTreeMap::new();
        env.insert(late.event_param.clone(), event);
        env.insert(late.op_ref_param.clone(), Val::OpRef(Box::new(op_ref)));
        let value = self.eval_core(&late.body, &mut env)?;
        Ok(Some(self.finish(value)))
    }

    pub fn run_unknown_recovery(
        &mut self,
        event: Val,
        op_ref: OperationId,
    ) -> Result<Option<RunResult>, MachineError> {
        let Some(rec) = &self.program.workflow.on_unknown_recovery else {
            return Ok(None);
        };
        let mut env = BTreeMap::new();
        env.insert(rec.event_param.clone(), event);
        env.insert(rec.op_ref_param.clone(), Val::OpRef(Box::new(op_ref)));
        let value = self.eval_core(&rec.body, &mut env)?;
        Ok(Some(self.finish(value)))
    }

    fn finish(&self, value: Val) -> RunResult {
        let mut hasher = blake3::Hasher::new();
        for step in &self.trace {
            hasher.update(step.op_key.as_bytes());
            hasher.update(&[0]);
            hasher.update(step.effect_id.as_bytes());
            hasher.update(&[0]);
            hasher.update(step.input_digest.as_bytes());
            hasher.update(&[0]);
            hasher.update(step.result_digest.as_bytes());
            hasher.update(&[0xFF]);
        }
        RunResult {
            value,
            fuel_used: self.fuel_used,
            trace: self.trace.clone(),
            trace_hash: hasher.finalize().to_hex().to_string(),
            touched_ops: self.touched_ops.clone(),
            has_unpinned_write: self.has_unpinned_write,
        }
    }

    fn tick(&mut self) -> Result<(), MachineError> {
        self.fuel_used += 1;
        if self.fuel_used > self.program.fuel_limit {
            Err(MachineError::FuelExhausted {
                limit: self.program.fuel_limit,
            })
        } else {
            Ok(())
        }
    }

    fn eval_core(
        &mut self,
        expr: &CoreExpr,
        env: &mut BTreeMap<String, Val>,
    ) -> Result<Val, MachineError> {
        self.tick()?;
        match expr {
            CoreExpr::Return(p) => self.eval_pure(p, env, 0),
            CoreExpr::Block { steps, tail } => {
                for step in steps {
                    self.tick()?;
                    if let Some(early_ret) = self.eval_step(step, env)? {
                        return Ok(early_ret);
                    }
                }
                self.eval_core(tail, env)
            }
            CoreExpr::Let { name, expr, next } => {
                let v = self.eval_pure(expr, env, 0)?;
                env.insert(name.clone(), v);
                self.eval_core(next, env)
            }
            CoreExpr::If {
                cond,
                then_branch,
                else_branch,
            } => {
                let c = self.eval_pure(cond, env, 0)?;
                let b = c
                    .as_bool()
                    .ok_or_else(|| MachineError::TypeMismatch(format!("expected bool, got {c:?}")))?;
                if b {
                    self.eval_core(then_branch, env)
                } else {
                    self.eval_core(else_branch, env)
                }
            }
            CoreExpr::Match { scrutinee, arms } => {
                let v = self.eval_pure(scrutinee, env, 0)?;
                for arm in arms {
                    if let Some(binding) = match_pat(&arm.pat, &v) {
                        // Terminal branch: mutate `env` directly instead of cloning the full BTreeMap!
                        if let Some((k, bv)) = binding {
                            env.insert(k, bv);
                        }
                        return self.eval_core(&arm.body, env);
                    }
                }
                Err(MachineError::NonExhaustiveMatch(format!(
                    "no match arm for value {v:?}"
                )))
            }
            CoreExpr::TryResult {
                expr,
                bind_ok,
                next,
            } => {
                if let Some(early) = self.exec_try_result(expr, bind_ok, env)? {
                    return Ok(early);
                }
                self.eval_core(next, env)
            }
            CoreExpr::Perform {
                site_id,
                effect,
                business_key,
                input,
                bind,
                next,
            } => {
                self.exec_perform(site_id, effect, business_key, input, bind, env)?;
                self.eval_core(next, env)
            }
            CoreExpr::Race {
                site_id,
                left,
                right,
                bind_winner,
                bind_pending_refs,
                next,
            } => {
                self.exec_race(site_id, left, right, bind_winner, bind_pending_refs, env)?;
                self.eval_core(next, env)
            }
            CoreExpr::ObligationOp {
                site_id,
                target_ref,
                action,
                bind,
                next,
            } => {
                self.exec_obligation_op(site_id, target_ref, action, bind, env)?;
                self.eval_core(next, env)
            }
        }
    }

    fn eval_step(
        &mut self,
        step: &crate::ir::CoreStep,
        env: &mut BTreeMap<String, Val>,
    ) -> Result<Option<Val>, MachineError> {
        match step {
            crate::ir::CoreStep::Let { name, expr } => {
                let v = self.eval_pure(expr, env, 0)?;
                env.insert(name.clone(), v);
                Ok(None)
            }
            crate::ir::CoreStep::TryResult { expr, bind_ok } => {
                self.exec_try_result(expr, bind_ok, env)
            }
            crate::ir::CoreStep::Perform {
                site_id,
                effect,
                business_key,
                input,
                bind,
            } => {
                self.exec_perform(site_id, effect, business_key, input, bind, env)?;
                Ok(None)
            }
            crate::ir::CoreStep::Race {
                site_id,
                left,
                right,
                bind_winner,
                bind_pending_refs,
            } => {
                self.exec_race(site_id, left, right, bind_winner, bind_pending_refs, env)?;
                Ok(None)
            }
            crate::ir::CoreStep::ObligationOp {
                site_id,
                target_ref,
                action,
                bind,
            } => {
                self.exec_obligation_op(site_id, target_ref, action, bind, env)?;
                Ok(None)
            }
        }
    }

    fn exec_try_result(
        &mut self,
        expr: &PureExpr,
        bind_ok: &str,
        env: &mut BTreeMap<String, Val>,
    ) -> Result<Option<Val>, MachineError> {
        let v = self.eval_pure(expr, env, 0)?;
        match v {
            Val::ResultOk(inner) => {
                env.insert(bind_ok.to_string(), *inner);
                Ok(None)
            }
            Val::ResultErr(e) => Ok(Some(Val::ResultErr(e))),
            Val::Outcome(_) => Err(MachineError::ForbiddenTryOnOutcome),
            other => Err(MachineError::TypeMismatch(format!(
                "TryResult expects ResultOk/ResultErr, got {other:?}"
            ))),
        }
    }

    fn exec_perform(
        &mut self,
        site_id: &SiteId,
        effect: &EffectId,
        business_key: &PureExpr,
        input: &PureExpr,
        bind: &str,
        env: &mut BTreeMap<String, Val>,
    ) -> Result<(), MachineError> {
        let contract = self
            .program
            .contracts
            .get(effect)
            .ok_or_else(|| MachineError::UnknownEffect(effect.0.clone()))?;
        let key_val = self.eval_pure(business_key, env, 0)?;
        let key_str = key_val
            .as_str()
            .ok_or_else(|| {
                MachineError::TypeMismatch(format!(
                    "business_key must evaluate to Str, got {key_val:?}"
                ))
            })?
            .to_string();
        if contract.kind == EffectKind::ExternalWrite && key_str.trim().is_empty() {
            self.has_unpinned_write = true;
        }
        let input_val = self.eval_pure(input, env, 0)?;
        let op_id = OperationId::new(
            self.handler.instance_id().to_string(),
            effect.0.clone(),
            key_str,
        );
        let result = self.handler.on_perform(site_id, contract, &op_id, &input_val)?;
        let key = op_id.canonical_key();
        self.touched_ops.insert(key.clone());
        if !self.race_claimed_ops.contains(&key)
            && let Some(frame) = self.race_scope_stack.last_mut()
        {
            frame.push(op_id);
        }
        self.trace.push(TraceStep {
            site_id: site_id.0.clone(),
            op_key: key,
            effect_id: effect.0.clone(),
            input_digest: input_val.canonical_digest(),
            result_digest: result.canonical_digest(),
        });
        env.insert(bind.to_string(), result);
        Ok(())
    }

    fn exec_race(
        &mut self,
        site_id: &SiteId,
        left: &CoreExpr,
        right: &CoreExpr,
        bind_winner: &str,
        bind_pending_refs: &str,
        env: &mut BTreeMap<String, Val>,
    ) -> Result<(), MachineError> {
        let res = self.handler.on_race_start(site_id, left, right)?;
        let mut loser_ops = Vec::new();
        if res.execute_loser_for_pending {
            self.race_scope_stack.push(Vec::new());
            let mut loser_env = env.clone();
            let loser_expr = if res.winner_is_left { right } else { left };
            let eval_res = self.eval_core(loser_expr, &mut loser_env);
            let raw_loser_ops = self.race_scope_stack.pop().unwrap_or_default();
            eval_res?;
            let mut seen = BTreeSet::new();
            for op in raw_loser_ops {
                let k = op.canonical_key();
                if !self.race_claimed_ops.contains(&k) && seen.insert(k) {
                    loser_ops.push(op);
                }
            }
        }
        let pending = self.handler.on_race_finish(
            site_id,
            res.winner_is_left,
            res.execute_loser_for_pending,
            &loser_ops,
        )?;
        for p in &pending {
            self.race_claimed_ops.insert(p.canonical_key());
        }
        let mut winner_env = env.clone();
        let winner_val = if res.winner_is_left {
            self.eval_core(left, &mut winner_env)?
        } else {
            self.eval_core(right, &mut winner_env)?
        };
        let pending_vals = pending
            .into_iter()
            .map(|op| Val::OpRef(Box::new(op)))
            .collect::<Vec<_>>();
        env.insert(bind_winner.to_string(), winner_val);
        env.insert(bind_pending_refs.to_string(), Val::List(pending_vals));
        Ok(())
    }

    fn exec_obligation_op(
        &mut self,
        site_id: &SiteId,
        target_ref: &PureExpr,
        action: &crate::ir::ObligationAction,
        bind: &str,
        env: &mut BTreeMap<String, Val>,
    ) -> Result<(), MachineError> {
        let tref_val = self.eval_pure(target_ref, env, 0)?;
        let op_id = match tref_val {
            Val::OpRef(id) => id,
            other => {
                return Err(MachineError::TypeMismatch(format!(
                    "ObligationOp target_ref must be OpRef, got {other:?}"
                )));
            }
        };
        let (comp_key, payload) = match action {
            crate::ir::ObligationAction::Compensate {
                comp_business_key,
                comp_input,
                ..
            } => {
                let kv = self.eval_pure(comp_business_key, env, 0)?;
                let ks = kv
                    .as_str()
                    .ok_or_else(|| {
                        MachineError::TypeMismatch(
                            "comp_business_key must evaluate to Str".to_string(),
                        )
                    })?
                    .to_string();
                let pv = self.eval_pure(comp_input, env, 0)?;
                (Some(ks), Some(pv))
            }
            crate::ir::ObligationAction::Escalate { reason, .. } => {
                (None, Some(self.eval_pure(reason, env, 0)?))
            }
            crate::ir::ObligationAction::Reconcile { .. }
            | crate::ir::ObligationAction::Settle => (None, None),
        };
        let comp_contract = match action {
            crate::ir::ObligationAction::Compensate { comp_effect, .. } => {
                let c = self
                    .program
                    .contracts
                    .get(comp_effect)
                    .ok_or_else(|| MachineError::UnknownEffect(comp_effect.0.clone()))?;
                Some(c)
            }
            _ => None,
        };
        let out = self.handler.on_obligation_op(
            site_id,
            &op_id,
            action,
            comp_contract,
            comp_key,
            payload,
        )?;
        self.touched_ops.insert(op_id.canonical_key());
        env.insert(bind.to_string(), out);
        Ok(())
    }

    /// Zero-recursion heap-stack evaluator for `PureExpr`.
    /// Uses O(1) Rust call stack regardless of expression/call depth, so even on Windows 1MB debug
    /// stacks a deep expression or recursive pure function cleanly returns `CallDepthExceeded`
    /// without EVER overflowing the OS thread stack!
    fn eval_pure<'e>(
        &mut self,
        root: &'e PureExpr,
        init_env: &BTreeMap<String, Val>,
        _depth: usize,
    ) -> Result<Val, MachineError>
    where
        'a: 'e,
    {
        #[derive(Clone, Copy)]
        enum BinOp {
            Add,
            Sub,
            Eq,
            Ne,
            Gt,
            Lt,
            And,
            Or,
        }

        enum PureCont<'e> {
            Field(&'e str),
            Record {
                done: BTreeMap<String, Val>,
                cur_key: &'e str,
                rest: std::slice::Iter<'e, (String, PureExpr)>,
            },
            List {
                done: Vec<Val>,
                rest: std::slice::Iter<'e, PureExpr>,
            },
            Variant(&'e str),
            MakeOk,
            MakeErr,
            BinLhs {
                op: BinOp,
                rhs: &'e PureExpr,
            },
            BinRhs {
                op: BinOp,
                lhs: Val,
            },
            Not,
            Concat {
                buf: String,
                rest: std::slice::Iter<'e, PureExpr>,
            },
            ListLen,
            CallArgs {
                params: &'e [String],
                body: &'e PureExpr,
                done: BTreeMap<String, Val>,
                cur_param: &'e str,
                param_idx: usize,
                rest_args: std::slice::Iter<'e, PureExpr>,
            },
            PopEnv(Option<BTreeMap<String, Val>>),
        }

        enum Step<'e> {
            Eval(&'e PureExpr),
            Apply(Val),
        }

        let mut env_owned: Option<BTreeMap<String, Val>> = None;
        let mut stack: Vec<PureCont<'e>> = Vec::new();
        let mut call_depth: usize = 0;
        let mut state = Step::Eval(root);

        loop {
            match state {
                Step::Eval(expr) => {
                    self.tick()?;
                    if call_depth > MAX_PURE_CALL_DEPTH || stack.len() > MAX_PURE_CALL_DEPTH * 2 {
                        return Err(MachineError::CallDepthExceeded {
                            limit: MAX_PURE_CALL_DEPTH,
                        });
                    }
                    let cur_env = env_owned.as_ref().unwrap_or(init_env);
                    match expr {
                        PureExpr::Lit(v) => state = Step::Apply(v.clone()),
                        PureExpr::Var(name) => {
                            let v = cur_env
                                .get(name)
                                .cloned()
                                .ok_or_else(|| MachineError::UnboundVar(name.clone()))?;
                            state = Step::Apply(v);
                        }
                        PureExpr::Field(base, field) => {
                            stack.push(PureCont::Field(field.as_str()));
                            state = Step::Eval(base);
                        }
                        PureExpr::MakeRecord(fields) => {
                            let mut iter = fields.iter();
                            if let Some((k, e)) = iter.next() {
                                stack.push(PureCont::Record {
                                    done: BTreeMap::new(),
                                    cur_key: k.as_str(),
                                    rest: iter,
                                });
                                state = Step::Eval(e);
                            } else {
                                state = Step::Apply(Val::Record(BTreeMap::new()));
                            }
                        }
                        PureExpr::MakeList(items) => {
                            let mut iter = items.iter();
                            if let Some(e) = iter.next() {
                                stack.push(PureCont::List {
                                    done: Vec::with_capacity(items.len()),
                                    rest: iter,
                                });
                                state = Step::Eval(e);
                            } else {
                                state = Step::Apply(Val::List(Vec::new()));
                            }
                        }
                        PureExpr::MakeVariant { tag, payload } => {
                            stack.push(PureCont::Variant(tag.as_str()));
                            state = Step::Eval(payload);
                        }
                        PureExpr::MakeOk(inner) => {
                            stack.push(PureCont::MakeOk);
                            state = Step::Eval(inner);
                        }
                        PureExpr::MakeErr(inner) => {
                            stack.push(PureCont::MakeErr);
                            state = Step::Eval(inner);
                        }
                        PureExpr::Add(a, b) => {
                            stack.push(PureCont::BinLhs { op: BinOp::Add, rhs: b });
                            state = Step::Eval(a);
                        }
                        PureExpr::Sub(a, b) => {
                            stack.push(PureCont::BinLhs { op: BinOp::Sub, rhs: b });
                            state = Step::Eval(a);
                        }
                        PureExpr::Eq(a, b) => {
                            stack.push(PureCont::BinLhs { op: BinOp::Eq, rhs: b });
                            state = Step::Eval(a);
                        }
                        PureExpr::Ne(a, b) => {
                            stack.push(PureCont::BinLhs { op: BinOp::Ne, rhs: b });
                            state = Step::Eval(a);
                        }
                        PureExpr::Gt(a, b) => {
                            stack.push(PureCont::BinLhs { op: BinOp::Gt, rhs: b });
                            state = Step::Eval(a);
                        }
                        PureExpr::Lt(a, b) => {
                            stack.push(PureCont::BinLhs { op: BinOp::Lt, rhs: b });
                            state = Step::Eval(a);
                        }
                        PureExpr::And(a, b) => {
                            stack.push(PureCont::BinLhs { op: BinOp::And, rhs: b });
                            state = Step::Eval(a);
                        }
                        PureExpr::Or(a, b) => {
                            stack.push(PureCont::BinLhs { op: BinOp::Or, rhs: b });
                            state = Step::Eval(a);
                        }
                        PureExpr::Not(a) => {
                            stack.push(PureCont::Not);
                            state = Step::Eval(a);
                        }
                        PureExpr::ConcatStr(parts) => {
                            let mut iter = parts.iter();
                            if let Some(p) = iter.next() {
                                stack.push(PureCont::Concat {
                                    buf: String::new(),
                                    rest: iter,
                                });
                                state = Step::Eval(p);
                            } else {
                                state = Step::Apply(Val::Str(String::new()));
                            }
                        }
                        PureExpr::ListLen(e) => {
                            stack.push(PureCont::ListLen);
                            state = Step::Eval(e);
                        }
                        PureExpr::PureCall { func, args } => {
                            let def = self
                                .program
                                .pure_fns
                                .get(func)
                                .ok_or_else(|| MachineError::UnknownPureFn(func.clone()))?;
                            if def.params.len() != args.len() {
                                return Err(MachineError::TypeMismatch(format!(
                                    "pure fn `{func}` expected {} args, got {}",
                                    def.params.len(),
                                    args.len()
                                )));
                            }
                            let mut arg_iter = args.iter();
                            if let Some(first_arg) = arg_iter.next() {
                                stack.push(PureCont::CallArgs {
                                    params: &def.params,
                                    body: &def.body,
                                    done: BTreeMap::new(),
                                    cur_param: def.params[0].as_str(),
                                    param_idx: 1,
                                    rest_args: arg_iter,
                                });
                                state = Step::Eval(first_arg);
                            } else {
                                call_depth += 1;
                                if call_depth > MAX_PURE_CALL_DEPTH {
                                    return Err(MachineError::CallDepthExceeded {
                                        limit: MAX_PURE_CALL_DEPTH,
                                    });
                                }
                                let saved = env_owned.replace(BTreeMap::new());
                                stack.push(PureCont::PopEnv(saved));
                                state = Step::Eval(&def.body);
                            }
                        }
                    }
                }
                Step::Apply(val) => {
                    let Some(cont) = stack.pop() else {
                        return Ok(val);
                    };
                    match cont {
                        PureCont::Field(field) => {
                            let fv = val.get_field(field).cloned().ok_or_else(|| {
                                MachineError::TypeMismatch(format!(
                                    "missing field `{field}` on {val:?}"
                                ))
                            })?;
                            state = Step::Apply(fv);
                        }
                        PureCont::Record {
                            mut done,
                            cur_key,
                            mut rest,
                        } => {
                            if val_depth_exceeds(&val, MAX_VAL_DEPTH - 1) {
                                return Err(MachineError::CallDepthExceeded {
                                    limit: MAX_VAL_DEPTH,
                                });
                            }
                            done.insert(cur_key.to_string(), val);
                            if let Some((nk, ne)) = rest.next() {
                                stack.push(PureCont::Record {
                                    done,
                                    cur_key: nk.as_str(),
                                    rest,
                                });
                                state = Step::Eval(ne);
                            } else {
                                state = Step::Apply(Val::Record(done));
                            }
                        }
                        PureCont::List { mut done, mut rest } => {
                            if val_depth_exceeds(&val, MAX_VAL_DEPTH - 1) {
                                return Err(MachineError::CallDepthExceeded {
                                    limit: MAX_VAL_DEPTH,
                                });
                            }
                            done.push(val);
                            if let Some(ne) = rest.next() {
                                stack.push(PureCont::List { done, rest });
                                state = Step::Eval(ne);
                            } else {
                                state = Step::Apply(Val::List(done));
                            }
                        }
                        PureCont::Variant(tag) => {
                            if val_depth_exceeds(&val, MAX_VAL_DEPTH - 1) {
                                return Err(MachineError::CallDepthExceeded {
                                    limit: MAX_VAL_DEPTH,
                                });
                            }
                            state = Step::Apply(Val::Variant {
                                tag: tag.to_string(),
                                payload: Box::new(val),
                            });
                        }
                        PureCont::MakeOk => {
                            if val_depth_exceeds(&val, MAX_VAL_DEPTH - 1) {
                                return Err(MachineError::CallDepthExceeded {
                                    limit: MAX_VAL_DEPTH,
                                });
                            }
                            state = Step::Apply(Val::ResultOk(Box::new(val)));
                        }
                        PureCont::MakeErr => {
                            if val_depth_exceeds(&val, MAX_VAL_DEPTH - 1) {
                                return Err(MachineError::CallDepthExceeded {
                                    limit: MAX_VAL_DEPTH,
                                });
                            }
                            state = Step::Apply(Val::ResultErr(Box::new(val)));
                        }
                        PureCont::BinLhs { op, rhs } => match op {
                            BinOp::And => {
                                let b = val.as_bool().ok_or_else(|| {
                                    MachineError::TypeMismatch("And expects Bool".to_string())
                                })?;
                                if !b {
                                    state = Step::Apply(Val::Bool(false));
                                } else {
                                    stack.push(PureCont::BinRhs {
                                        op,
                                        lhs: Val::Bool(true),
                                    });
                                    state = Step::Eval(rhs);
                                }
                            }
                            BinOp::Or => {
                                let b = val.as_bool().ok_or_else(|| {
                                    MachineError::TypeMismatch("Or expects Bool".to_string())
                                })?;
                                if b {
                                    state = Step::Apply(Val::Bool(true));
                                } else {
                                    stack.push(PureCont::BinRhs {
                                        op,
                                        lhs: Val::Bool(false),
                                    });
                                    state = Step::Eval(rhs);
                                }
                            }
                            _ => {
                                stack.push(PureCont::BinRhs { op, lhs: val });
                                state = Step::Eval(rhs);
                            }
                        },
                        PureCont::BinRhs { op, lhs } => {
                            let res = match op {
                                BinOp::Add => {
                                    let va = lhs.as_int().ok_or_else(|| {
                                        MachineError::TypeMismatch("Add expects Int".to_string())
                                    })?;
                                    let vb = val.as_int().ok_or_else(|| {
                                        MachineError::TypeMismatch("Add expects Int".to_string())
                                    })?;
                                    va.checked_add(vb)
                                        .map(Val::Int)
                                        .ok_or(MachineError::ArithmeticOverflow)?
                                }
                                BinOp::Sub => {
                                    let va = lhs.as_int().ok_or_else(|| {
                                        MachineError::TypeMismatch("Sub expects Int".to_string())
                                    })?;
                                    let vb = val.as_int().ok_or_else(|| {
                                        MachineError::TypeMismatch("Sub expects Int".to_string())
                                    })?;
                                    va.checked_sub(vb)
                                        .map(Val::Int)
                                        .ok_or(MachineError::ArithmeticOverflow)?
                                }
                                BinOp::Eq => Val::Bool(lhs == val),
                                BinOp::Ne => Val::Bool(lhs != val),
                                BinOp::Gt => {
                                    let va = lhs.as_int().ok_or_else(|| {
                                        MachineError::TypeMismatch("Gt expects Int".to_string())
                                    })?;
                                    let vb = val.as_int().ok_or_else(|| {
                                        MachineError::TypeMismatch("Gt expects Int".to_string())
                                    })?;
                                    Val::Bool(va > vb)
                                }
                                BinOp::Lt => {
                                    let va = lhs.as_int().ok_or_else(|| {
                                        MachineError::TypeMismatch("Lt expects Int".to_string())
                                    })?;
                                    let vb = val.as_int().ok_or_else(|| {
                                        MachineError::TypeMismatch("Lt expects Int".to_string())
                                    })?;
                                    Val::Bool(va < vb)
                                }
                                BinOp::And => {
                                    let vb = val.as_bool().ok_or_else(|| {
                                        MachineError::TypeMismatch("And expects Bool".to_string())
                                    })?;
                                    Val::Bool(vb)
                                }
                                BinOp::Or => {
                                    let vb = val.as_bool().ok_or_else(|| {
                                        MachineError::TypeMismatch("Or expects Bool".to_string())
                                    })?;
                                    Val::Bool(vb)
                                }
                            };
                            state = Step::Apply(res);
                        }
                        PureCont::Not => {
                            let b = val.as_bool().ok_or_else(|| {
                                MachineError::TypeMismatch("Not expects Bool".to_string())
                            })?;
                            state = Step::Apply(Val::Bool(!b));
                        }
                        PureCont::Concat { mut buf, mut rest } => {
                            match val {
                                Val::Str(part) => buf.push_str(&part),
                                Val::Int(n) => buf.push_str(&n.to_string()),
                                other => {
                                    return Err(MachineError::TypeMismatch(format!(
                                        "ConcatStr expects Str/Int, got {other:?}"
                                    )));
                                }
                            }
                            if let Some(np) = rest.next() {
                                stack.push(PureCont::Concat { buf, rest });
                                state = Step::Eval(np);
                            } else {
                                state = Step::Apply(Val::Str(buf));
                            }
                        }
                        PureCont::ListLen => match val {
                            Val::List(xs) => state = Step::Apply(Val::Int(xs.len() as i64)),
                            other => {
                                return Err(MachineError::TypeMismatch(format!(
                                    "ListLen expects List, got {other:?}"
                                )));
                            }
                        },
                        PureCont::CallArgs {
                            params,
                            body,
                            mut done,
                            cur_param,
                            param_idx,
                            mut rest_args,
                        } => {
                            done.insert(cur_param.to_string(), val);
                            if let Some(next_arg) = rest_args.next() {
                                stack.push(PureCont::CallArgs {
                                    params,
                                    body,
                                    done,
                                    cur_param: params[param_idx].as_str(),
                                    param_idx: param_idx + 1,
                                    rest_args,
                                });
                                state = Step::Eval(next_arg);
                            } else {
                                call_depth += 1;
                                if call_depth > MAX_PURE_CALL_DEPTH {
                                    return Err(MachineError::CallDepthExceeded {
                                        limit: MAX_PURE_CALL_DEPTH,
                                    });
                                }
                                let saved = env_owned.replace(done);
                                stack.push(PureCont::PopEnv(saved));
                                state = Step::Eval(body);
                            }
                        }
                        PureCont::PopEnv(prev_env) => {
                            call_depth = call_depth.saturating_sub(1);
                            env_owned = prev_env;
                            state = Step::Apply(val);
                        }
                    }
                }
            }
        }
    }
}

fn match_pat(pat: &Pat, val: &Val) -> Option<Option<(String, Val)>> {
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
        Pat::OutcomeCommitted(bind) => match val {
            Val::Outcome(OutcomeVal::Committed(inner)) => {
                Some(Some((bind.clone(), (**inner).clone())))
            }
            _ => None,
        },
        Pat::OutcomeFailed(bind) => match val {
            Val::Outcome(OutcomeVal::Failed(inner)) => {
                Some(Some((bind.clone(), (**inner).clone())))
            }
            _ => None,
        },
        Pat::OutcomeUnknown(bind) => match val {
            Val::Outcome(OutcomeVal::Unknown(op_id)) => {
                Some(Some((bind.clone(), Val::OpRef(op_id.clone()))))
            }
            _ => None,
        },
    }
}

