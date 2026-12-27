//! `mneme-gate`: 40-line Contract Compiler, Crash-Cut Auditor, F13 Zero-Trust Takeover Verifier,
//! and High-Fidelity Adversarial Simulation Range.

pub mod contract;
pub mod sim;
pub mod takeover;

pub use contract::{
    AssumptionSpec, CONTRACT_DIM, CatalogItemSpec, CompiledContract, ContractError, ContractSpec,
    EffectSpec, SplitHandoffPatch, TransitionSpec,
};
pub use sim::{SimulationReport, simulate_adversarial};
pub use takeover::{
    EvidenceFinality, EvidenceRecord, TakeoverError, TakeoverWitness, VerifiedTakeover,
    verify_takeover_zero_trust,
};
