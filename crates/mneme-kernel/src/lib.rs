//! `mneme-kernel`: Pure, domain-agnostic 3-primitive open-world epistemic kernel.
//!
//! Core mathematical triad `K = (S, E, Φ)`:
//! 1. Augmented finite state space `S` (`StateId`, `StateSet`)
//! 2. Guarded labelled effects with checked rectangular residuals `T_a ⊆ S × Σ × N^D × S`
//! 3. Bounded adversarial winning objective `Φ = (G, R_max, H)`
//!
//! Zero domain vocabulary, zero `rusqlite`/`rowan`/`tokio`, zero `unsafe`.
//! Every synthesized strategy can be independently audited by `verifier::verify_strategy_pathwise`.

pub mod model;
pub mod quotient;
pub mod solver;
pub mod verifier;

pub use model::{
    AssumptionRef, EffectId, GuardedEffect, KernelModel, KernelVerdict, ModelError, Objective,
    ObsId, ResidualVec, StateId, StateSet, StrategyNode, UnsolvableReason,
};
pub use quotient::{
    BisimulationResult, StaticAtomQuotient, StaticQueryModel, bisimulation_quotient,
    static_observational_atom_quotient,
};
pub use solver::{
    StaticTwoPassResult, solve, solve_fast_obs_determined, solve_joint_k, solve_static_two_pass,
};
pub use verifier::{PathwiseError, PathwiseReport, verify_strategy_pathwise};
