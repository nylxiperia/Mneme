//! Declarative 40-line TOML Contract Compiler + Adversarial Crash-Cut Injector.
//!
//! Compiles human-readable ~40-line operational contracts (API deprecation, IAM privilege
//! downgrade, DB primary-replica cutover, Agent tool handoff) into pure `mneme-kernel`
//! `KernelModel<MAX_D>` instances, with optional automatic `kill -9` Crash-Cut injection!

use mneme_kernel::{
    AssumptionRef, BoundaryId, EffectId, GuardedEffect, KernelModel, Objective, ObsId, ResidualVec,
    StateId, StateSet, TransferCatalogItem,
};
use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, BTreeSet};
use std::fmt;

/// Fixed compile-time residual dimension for contracts (up to 4 coordinates; unused dims = 0).
pub const CONTRACT_DIM: usize = 4;

#[derive(Clone, Eq, PartialEq, Debug)]
pub enum ContractError {
    Parse(String),
    UnknownState { context: String, state: String },
    DuplicateState(String),
    DuplicateEffect(String),
    UnknownEffect { context: String, effect: String },
    TooManyDimensions { got: usize, max: usize },
    DimensionMismatch { context: String, expected: usize, got: usize },
    EmptyStates,
    EmptyInitial,
    InvalidCatalogItem(String),
    IndexOverflow(String),
}

impl fmt::Display for ContractError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{self:?}")
    }
}

impl std::error::Error for ContractError {}

#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct ContractSpec {
    pub name: String,
    #[serde(default)]
    pub description: String,
    pub states: Vec<String>,
    pub initial: Vec<String>,
    pub goal: Vec<String>,
    #[serde(default)]
    pub residual_names: Vec<String>,
    pub residual_caps: Vec<u64>,
    pub max_steps: u16,
    #[serde(default = "default_max_expanded")]
    pub max_expanded_states: usize,
    #[serde(default = "default_max_sender_steps")]
    pub max_sender_steps: u16,
    #[serde(default)]
    pub assumptions: Vec<AssumptionSpec>,
    pub effects: Vec<EffectSpec>,
    #[serde(default)]
    pub catalog: Vec<CatalogItemSpec>,
}

fn default_max_expanded() -> usize {
    50_000
}

fn default_max_sender_steps() -> u16 {
    3
}

#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct AssumptionSpec {
    pub id: String,
    pub description: String,
}

#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct TransitionSpec {
    pub from: String,
    pub obs: String,
    pub cost: Vec<u64>,
    pub to: String,
}

#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct EffectSpec {
    pub name: String,
    pub pre: Vec<String>,
    #[serde(default)]
    pub handoff_boundary: Option<String>,
    /// If true, `--crash-cuts` injects adversarial `kill -9` crash-and-recovery branches
    /// (`__crash_uncertain` -> nondeterministically `{from, to}`!) for every state-changing edge.
    #[serde(default)]
    pub crash_cut: bool,
    /// If true, this effect is disabled by default unless enabled by a `[[catalog]]` item.
    #[serde(default)]
    pub optional: bool,
    pub transitions: Vec<TransitionSpec>,
}

#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct SplitHandoffPatch {
    pub effect: String,
    pub from: String,
    pub new_obs: String,
}

#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct CatalogItemSpec {
    pub id: String,
    pub cost: u64,
    #[serde(default)]
    pub description: String,
    /// Enable an `optional = true` effect (e.g. retain a legacy inspection/repair capability).
    #[serde(default)]
    pub enable_effect: Option<String>,
    /// Split a handoff observation for a state (e.g. transfer a 1-bit certified receipt across handoff).
    #[serde(default)]
    pub split_handoff: Option<SplitHandoffPatch>,
}

/// Compiled contract together with bidirectional symbol tables for human/JSON diagnostics.
#[derive(Clone, Debug)]
pub struct CompiledContract {
    pub name: String,
    pub dim: usize,
    pub residual_names: Vec<String>,
    pub state_to_id: BTreeMap<String, StateId>,
    pub id_to_state: Vec<String>,
    pub boundary_to_id: BTreeMap<String, BoundaryId>,
    pub id_to_boundary: Vec<String>,
    pub obs_to_id: BTreeMap<String, ObsId>,
    pub id_to_obs: Vec<String>,
    pub model: KernelModel<CONTRACT_DIM>,
    pub objective: Objective<CONTRACT_DIM>,
    pub max_sender_steps: u16,
    pub crash_cuts_injected: usize,
}

impl ContractSpec {
    pub fn from_toml_str(src: &str) -> Result<Self, ContractError> {
        toml::from_str(src).map_err(|e| ContractError::Parse(e.to_string()))
    }

    pub fn catalog_items(&self) -> Vec<TransferCatalogItem> {
        self.catalog
            .iter()
            .map(|c| TransferCatalogItem {
                id: c.id.clone(),
                cost: c.cost,
                description: c.description.clone(),
            })
            .collect()
    }

    /// Compile contract into a pure `KernelModel<CONTRACT_DIM>` + `Objective<CONTRACT_DIM>`.
    /// - `inject_crash_cuts`: inject adversarial `kill -9` uncertain-commit edges on `crash_cut = true` effects.
    /// - `catalog_selection`: optional boolean slice selecting active `[[catalog]]` items.
    pub fn compile(
        &self,
        inject_crash_cuts: bool,
        catalog_selection: Option<&[bool]>,
    ) -> Result<CompiledContract, ContractError> {
        if self.states.is_empty() {
            return Err(ContractError::EmptyStates);
        }
        if self.initial.is_empty() {
            return Err(ContractError::EmptyInitial);
        }
        let dim = self.residual_caps.len();
        if dim == 0 || dim > CONTRACT_DIM {
            return Err(ContractError::TooManyDimensions {
                got: dim,
                max: CONTRACT_DIM,
            });
        }

        // Separate base-state lookup table for source contract references (fixes Regression #3:
        // generated `@post_crash` names NEVER enter the source-contract namespace!).
        let mut base_state_to_id = BTreeMap::new();
        for (i, name) in self.states.iter().enumerate() {
            let sid = u16::try_from(i)
                .map_err(|_| ContractError::IndexOverflow("state index exceeds u16::MAX".into()))?;
            if base_state_to_id.insert(name.clone(), StateId(sid)).is_some() {
                return Err(ContractError::DuplicateState(name.clone()));
            }
        }
        // Determine active catalog modifications (P0-3: injective, item-indexed monotone refinement!)
        // Storing `(catalog_idx, split.new_obs)` keyed by `(effect, from)` guarantees two different
        // catalog items can NEVER merge previously separated source states!
        let mut enabled_optional_effects: BTreeSet<String> = BTreeSet::new();
        let mut handoff_splits: BTreeMap<(String, String), BTreeSet<(usize, String)>> =
            BTreeMap::new();
        if let Some(sel) = catalog_selection {
            for (idx, &active) in sel.iter().enumerate() {
                if !active {
                    continue;
                }
                let Some(item) = self.catalog.get(idx) else {
                    return Err(ContractError::InvalidCatalogItem(format!(
                        "catalog index {idx} out of range"
                    )));
                };
                if let Some(eff_name) = &item.enable_effect {
                    enabled_optional_effects.insert(eff_name.clone());
                }
                if let Some(split) = &item.split_handoff {
                    handoff_splits
                        .entry((split.effect.clone(), split.from.clone()))
                        .or_default()
                        .insert((idx, split.new_obs.clone()));
                }
            }
        }

        let has_crash_cut_effects = inject_crash_cuts
            && self
                .effects
                .iter()
                .any(|e| e.crash_cut && (!e.optional || enabled_optional_effects.contains(&e.name)));
        let base_n = self.states.len();
        let num_states = if has_crash_cut_effects {
            base_n
                .checked_mul(2)
                .ok_or_else(|| ContractError::IndexOverflow("crash-product state count overflow".into()))?
        } else {
            base_n
        };
        if num_states > u16::MAX as usize {
            return Err(ContractError::IndexOverflow(format!(
                "compiled state count {num_states} exceeds u16::MAX"
            )));
        }
        let mut state_to_id = base_state_to_id.clone();
        let mut id_to_state = self.states.clone();
        if has_crash_cut_effects {
            for (i, s) in self.states.iter().enumerate() {
                let post_name = format!("{s}@post_crash");
                let pid = u16::try_from(base_n + i).map_err(|_| {
                    ContractError::IndexOverflow("post_crash state index exceeds u16::MAX".into())
                })?;
                if state_to_id.insert(post_name.clone(), StateId(pid)).is_some() {
                    return Err(ContractError::DuplicateState(post_name));
                }
                id_to_state.push(post_name);
            }
        }

        // Source-contract resolution uses strictly `base_state_to_id`!
        let lookup_state = |ctx: &str, name: &str| -> Result<StateId, ContractError> {
            base_state_to_id.get(name).copied().ok_or_else(|| {
                ContractError::UnknownState {
                    context: ctx.into(),
                    state: name.into(),
                }
            })
        };

        let mut init_set = StateSet::empty(num_states);
        for s in &self.initial {
            init_set.insert(lookup_state("initial", s)?);
        }
        let mut goal_set = StateSet::empty(num_states);
        for s in &self.goal {
            let gid = lookup_state("goal", s)?;
            goal_set.insert(gid);
            if has_crash_cut_effects {
                goal_set.insert(StateId(gid.0 + base_n as u16));
            }
        }

        let mut caps_arr = [0u64; CONTRACT_DIM];
        for (i, &c) in self.residual_caps.iter().enumerate() {
            caps_arr[i] = c;
        }
        let residual_names = if self.residual_names.len() == dim {
            self.residual_names.clone()
        } else {
            (0..dim).map(|i| format!("r{i}")).collect()
        };

        // Validate catalog references against declared effects
        let known_effect_names: BTreeSet<&str> =
            self.effects.iter().map(|e| e.name.as_str()).collect();
        for item in &self.catalog {
            if let Some(en) = &item.enable_effect
                && !known_effect_names.contains(en.as_str())
            {
                return Err(ContractError::UnknownEffect {
                    context: format!("catalog '{}'", item.id),
                    effect: en.clone(),
                });
            }
            if let Some(sp) = &item.split_handoff {
                if !known_effect_names.contains(sp.effect.as_str()) {
                    return Err(ContractError::UnknownEffect {
                        context: format!("catalog '{}'", item.id),
                        effect: sp.effect.clone(),
                    });
                }
                let _ = lookup_state(&format!("catalog '{}'", item.id), &sp.from)?;
            }
        }

        let mut boundary_to_id: BTreeMap<String, BoundaryId> = BTreeMap::new();
        let mut id_to_boundary: Vec<String> = Vec::new();
        let mut obs_to_id: BTreeMap<String, ObsId> = BTreeMap::new();
        let mut id_to_obs: Vec<String> = Vec::new();
        let mut seen_effects = BTreeSet::new();
        let mut compiled_effects = Vec::new();
        let mut crash_cuts_injected = 0usize;

        let mut intern_obs = |name: &str| -> Result<ObsId, ContractError> {
            if let Some(&id) = obs_to_id.get(name) {
                return Ok(id);
            }
            let raw = u16::try_from(id_to_obs.len())
                .map_err(|_| ContractError::IndexOverflow("observation count exceeds u16::MAX".into()))?;
            let id = ObsId(raw);
            id_to_obs.push(name.to_string());
            obs_to_id.insert(name.to_string(), id);
            Ok(id)
        };

        for eff in &self.effects {
            if !seen_effects.insert(eff.name.as_str()) {
                return Err(ContractError::DuplicateEffect(eff.name.clone()));
            }
            if eff.optional && !enabled_optional_effects.contains(&eff.name) {
                continue;
            }

            let boundary_id = match &eff.handoff_boundary {
                None => None,
                Some(bname) => {
                    if let Some(&id) = boundary_to_id.get(bname) {
                        Some(id)
                    } else {
                        let raw = u16::try_from(id_to_boundary.len()).map_err(|_| {
                            ContractError::IndexOverflow("boundary count exceeds u16::MAX".into())
                        })?;
                        let id = BoundaryId(raw);
                        id_to_boundary.push(bname.clone());
                        boundary_to_id.insert(bname.clone(), id);
                        Some(id)
                    }
                }
            };

            let mut pre = StateSet::empty(num_states);
            for ps in &eff.pre {
                let sid = lookup_state(&format!("effect '{}'.pre", eff.name), ps)?;
                pre.insert(sid);
                if has_crash_cut_effects {
                    pre.insert(StateId(sid.0 + base_n as u16));
                }
            }

            let mut transitions: Vec<Vec<(ObsId, ResidualVec<CONTRACT_DIM>, StateId)>> =
                vec![Vec::new(); num_states];

            for tr in &eff.transitions {
                let from_id = lookup_state(&format!("effect '{}'.from", eff.name), &tr.from)?;
                let to_id = lookup_state(&format!("effect '{}'.to", eff.name), &tr.to)?;
                if tr.cost.len() != dim {
                    return Err(ContractError::DimensionMismatch {
                        context: format!("effect '{}'", eff.name),
                        expected: dim,
                        got: tr.cost.len(),
                    });
                }
                let mut r_arr = [0u64; CONTRACT_DIM];
                for (i, &v) in tr.cost.iter().enumerate() {
                    r_arr[i] = v;
                }
                let res = ResidualVec(r_arr);

                // P0-3: Globally injective item-indexed JSON-tuple observation refinement!
                // On handoff effects with any catalog splits, EVERY transition is encoded as
                // `serde_json::to_string(&(base_obs, [(item_idx, tag), ...]))`, making cross-state
                // tag collisions AND string/delimiter collisions mathematically impossible!
                let obs_name_owned: String;
                let obs_name = if eff.handoff_boundary.is_some() && !handoff_splits.is_empty() {
                    let entries: Vec<(usize, &str)> = handoff_splits
                        .get(&(eff.name.clone(), tr.from.clone()))
                        .map(|tags| tags.iter().map(|(i, t)| (*i, t.as_str())).collect())
                        .unwrap_or_default();
                    obs_name_owned = serde_json::to_string(&(tr.obs.as_str(), entries))
                        .map_err(|e| ContractError::Parse(e.to_string()))?;
                    obs_name_owned.as_str()
                } else {
                    tr.obs.as_str()
                };
                let obs_id = intern_obs(obs_name)?;

                transitions[from_id.0 as usize].push((obs_id, res, to_id));
                if has_crash_cut_effects {
                    let from_post = StateId(from_id.0 + base_n as u16);
                    let to_post = StateId(to_id.0 + base_n as u16);
                    transitions[from_post.0 as usize].push((obs_id, res, to_post));

                    // Crash-Cut Injection (F10 K=1 fault-bounded):
                    // From crash-available state `from_id`, `kill -9` after remote dispatch before ACK
                    // emits `__crash_uncertain` transitioning nondeterministically to `{from_post, to_post}`!
                    if eff.crash_cut && from_id != to_id {
                        let crash_obs = intern_obs("__crash_uncertain")?;
                        transitions[from_id.0 as usize].push((crash_obs, res, from_post));
                        transitions[from_id.0 as usize].push((crash_obs, res, to_post));
                        crash_cuts_injected += 1;
                    }
                }
            }

            let eid = u16::try_from(compiled_effects.len())
                .map_err(|_| ContractError::IndexOverflow("effect count exceeds u16::MAX".into()))?;
            compiled_effects.push(GuardedEffect {
                id: EffectId(eid),
                label: eff.name.clone(),
                pre,
                transitions,
                handoff_boundary: boundary_id,
            });
        }

        let mut assumptions: Vec<AssumptionRef> = self
            .assumptions
            .iter()
            .map(|a| AssumptionRef {
                id: a.id.clone(),
                description: a.description.clone(),
            })
            .collect();
        if crash_cuts_injected > 0 {
            assumptions.push(AssumptionRef {
                id: "CRASH-K1".into(),
                description:
                    "Adversarial kill -9 crash-cut model assumes at most 1 process crash within horizon (F10) and durable recovery state/progress persisted across crash"
                        .into(),
            });
        }

        let model = KernelModel {
            num_states,
            state_labels: id_to_state.clone(),
            goal: goal_set,
            effects: compiled_effects,
            assumptions,
        };
        let objective = Objective {
            initial_belief: init_set,
            residual_caps: ResidualVec(caps_arr),
            max_steps: self.max_steps,
            max_expanded_states: self.max_expanded_states,
        };

        Ok(CompiledContract {
            name: self.name.clone(),
            dim,
            residual_names,
            state_to_id,
            id_to_state,
            boundary_to_id,
            id_to_boundary,
            obs_to_id,
            id_to_obs,
            model,
            objective,
            max_sender_steps: self.max_sender_steps,
            crash_cuts_injected,
        })
    }
}
