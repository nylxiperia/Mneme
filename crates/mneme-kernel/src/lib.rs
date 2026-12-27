//! `mneme-kernel`: Pure, zero-domain-word 3-primitive open-world epistemic microkernel.
//!
//! Core mathematical triad `K = (S, E, Φ)`:
//! 1. Augmented finite state space `S` (`StateId`, `StateSet`)
//! 2. Guarded labelled effects with checked rectangular residuals `T_a ⊆ S × Σ × N^D × S`
//!    and optional explicit F11 `BoundaryId` handoff projections
//! 3. Bounded adversarial winning objective `Φ = (G, R_max, H)`
//!
//! Zero domain vocabulary, zero C/FFI, zero `rusqlite`/`rowan`/`tokio`, `#![forbid(unsafe_code)]`.
//! Every synthesized DAG `Policy` can be independently certified by:
//! - `verifier::verify_policy_n3` (N3 Max-Plus linear-in-product backward certificate)
//! - `verifier::verify_policy_pathwise` (independent concrete pathwise oracle)

pub mod digest;
pub mod model;
pub mod quotient;
pub mod solver;
pub mod static_query;
pub mod verifier;

pub use digest::ModelDigest;
pub use model::{
    AssumptionRef, BoundaryId, EffectId, GuardedEffect, KernelModel, KernelVerdict,
    MAX_SAFE_HORIZON, ModelError, NodeId, Objective, ObsId, Policy, PolicyNode, ResidualVec,
    StateId, StateSet, UnsolvableReason, ViewId,
};
pub use quotient::{BisimulationResult, bisimulation_quotient};
pub use solver::{
    EffectGateReport, EffectViability, HandoffSearchConfig, MinimalHandoffResult, MinimizeOutcome,
    ResidualEnvelope, TransferCatalogItem, minimize_handoff_catalog, solve, solve_handoff_exact,
    solve_handoff_fixed_sender, viable_first_effects,
};
pub use static_query::{
    StaticAtomQuotient, StaticQueryError, StaticQueryModel, StaticTwoPassResult,
    solve_static_two_pass, static_observational_atom_quotient,
};
pub use verifier::{
    N3Certificate, PathwiseReport, StateRequirement, VerifyError, verify_policy_n3,
    verify_policy_pathwise,
};
