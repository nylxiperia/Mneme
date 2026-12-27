/-!
# MnemeVerify: Mechanized Lean 4 Proof of Mneme's Mathematical Kernel & Reference Verifier

Mechanically certifies the four core mathematical theorems of Mneme's reference specification
over unbounded `Nat` with ZERO `sorry` and ZERO non-standard axioms (verified via `lake env leanchecker`).

> **Scope note (honest TCB boundary)**: These proofs certify the mathematical specification and
> executable reference verifier (`n3Req`, `SafeFrom`, N1 envelope equivalence, execution-level F11
> uniformity, and set-based paired-signature bisimulation) over unbounded `Nat`. Rust's checked-`u64`
> implementation in `crates/mneme-kernel` mirrors these rules and is differentially tested against them
> (prepared for future Charon+Aeneas extraction).

1. `n1_envelope_admissibility_iff` — **N1 Max-Plus Residual Envelope Equivalence**.
2. `n3_certificate_sound` — **N3 Max-Plus Backward DAG Certificate Soundness (with F11 + F12)**.
3. `f11_safe_execution_uniformity` — **Execution-Level F11 Receiver-Uniformity**:
   Any two `SafeFrom` executions crossing boundary `b` from arbitrary sender nodes/states/histories
   with the same receiver view `obs` are guaranteed to dispatch the EXACT SAME unique receiver
   continuation node `recvRoot`, which is simultaneously `SafeFrom` for both post-handoff histories!
4. `paired_bisim_preserves_n3` — **Set-Based Paired-Signature Bisimulation Preservation**:
   Exact set-membership `(obs, dr, π s')` bisimulation (invariant to transition list ordering and
   duplicates, matching Rust's `BTreeSet` quotient!) preserves `n3Req` identically for all policies.
-/

namespace MnemeVerify

/-! ## 1. Fixed-Dimension Non-Negative Residual Vectors & N1 Max-Plus Envelope -/

abbrev RVec (D : Nat) := Fin D → Nat

def RVec.zero {D : Nat} : RVec D := fun _ => 0

def RVec.add {D : Nat} (a b : RVec D) : RVec D := fun i => a i + b i

def RVec.max {D : Nat} (a b : RVec D) : RVec D := fun i => Nat.max (a i) (b i)

def RVec.le {D : Nat} (a b : RVec D) : Prop := ∀ i : Fin D, a i ≤ b i

def envelope {D : Nat} (K : List (RVec D)) : RVec D :=
  K.foldl RVec.max RVec.zero

private theorem foldl_max_coord {D : Nat} (init : RVec D) (K : List (RVec D)) (i : Fin D) (bound : Nat) :
    K.foldl RVec.max init i ≤ bound ↔ init i ≤ bound ∧ ∀ r ∈ K, r i ≤ bound := by
  induction K generalizing init with
  | nil =>
    simp
  | cons x xs ih =>
    simp only [List.foldl_cons, List.mem_cons]
    rw [ih (RVec.max init x)]
    simp only [RVec.max, Nat.max_le]
    constructor
    · rintro ⟨⟨hi, hx⟩, hxs⟩
      refine ⟨hi, ?_⟩
      rintro r (rfl | hr)
      · exact hx
      · exact hxs r hr
    · rintro ⟨hi, hall⟩
      refine ⟨⟨hi, hall x (Or.inl rfl)⟩, ?_⟩
      intro r hr
      exact hall r (Or.inr hr)

private theorem envelope_le_coord {D : Nat} (K : List (RVec D)) (i : Fin D) (bound : Nat) :
    envelope K i ≤ bound ↔ ∀ r ∈ K, r i ≤ bound := by
  unfold envelope
  rw [foldl_max_coord]
  simp [RVec.zero]

/-- **Theorem 1 (N1 Max-Plus Envelope Equivalence)**:
    For any finite list `K` of accumulated residual vectors at a physical state `s`,
    any future path residual `f`, and any rectangular cap `C`:
    every `(r ∈ K)` admits continuation `f` within `C` iff the single componentwise
    maximum envelope `envelope K` admits `f` within `C` (assuming `K ≠ []`). -/
theorem n1_envelope_admissibility_iff {D : Nat} (K : List (RVec D)) (hne : K ≠ [])
    (f C : RVec D) :
    (∀ r ∈ K, RVec.le (RVec.add r f) C) ↔ RVec.le (RVec.add (envelope K) f) C := by
  cases K with
  | nil => exact absurd rfl hne
  | cons x xs =>
    constructor
    · intro hall i
      have hsub : ∀ r ∈ (x :: xs), r i ≤ C i - f i := by
        intro r hr
        have h := hall r hr i
        exact Nat.le_sub_of_add_le h
      have henv : envelope (x :: xs) i ≤ C i - f i :=
        (envelope_le_coord (x :: xs) i (C i - f i)).2 hsub
      have hfx : f i ≤ C i := by
        have hx := hall x (List.mem_cons_self ..) i
        dsimp [RVec.add] at hx
        omega
      dsimp [RVec.add]
      omega
    · intro henv r hr i
      have hle : r i ≤ envelope (x :: xs) i := by
        have h := (envelope_le_coord (x :: xs) i (envelope (x :: xs) i)).1 (Nat.le_refl _)
        exact h r hr
      have hc := henv i
      dsimp [RVec.add] at hc ⊢
      omega

/-! ## 2. 3-Primitive Kernel Model & Explicit F11 DAG Policy -/

structure Effect (D : Nat) where
  pre : Nat → Bool
  handoffBoundary : Option Nat
  transitions : Nat → List (Nat × RVec D × Nat)

structure Model (D : Nat) where
  goal : Nat → Bool
  effects : Nat → Option (Effect D)

/-- Arena DAG policy node mirroring `crates/mneme-kernel/src/model.rs`:
    `handoff` intentionally carries NO local `branches` map (F11 by construction). -/
inductive PolicyNode where
  | done
  | effect (effId : Nat) (branches : Nat → Option Nat)
  | handoff (effId : Nat) (boundary : Nat)

structure Policy where
  nodes : Nat → Option PolicyNode
  receiverRoots : Nat → Nat → Option Nat

/-! ## 3. Concrete Execution Safety Semantics (`SafeFrom`) -/

/-- Inductive concrete path safety predicate: EVERY concrete execution path starting from
    `(s, acc, steps)` at DAG node `u` satisfies universal guards, total support, checked
    rectangular caps `caps`, explicit F12 horizon `maxSteps`, F11 uniform handoff dispatch,
    and terminal goal membership. -/
inductive SafeFrom {D : Nat} (M : Model D) (pol : Policy) (caps : RVec D) (maxSteps : Nat) :
    Nat → RVec D → Nat → Nat → Prop where
  | done {s acc steps u} :
      pol.nodes u = some PolicyNode.done →
      M.goal s = true →
      steps ≤ maxSteps →
      RVec.le acc caps →
      SafeFrom M pol caps maxSteps s acc steps u
  | effect {s acc steps u effId branches e} :
      pol.nodes u = some (PolicyNode.effect effId branches) →
      M.effects effId = some e →
      e.handoffBoundary = none →
      e.pre s = true →
      e.transitions s ≠ [] →
      steps < maxSteps →
      RVec.le acc caps →
      (∀ obs dr ns, (obs, dr, ns) ∈ e.transitions s → (branches obs).isSome = true) →
      (∀ obs dr ns child, (obs, dr, ns) ∈ e.transitions s → branches obs = some child →
        SafeFrom M pol caps maxSteps ns (RVec.add acc dr) (steps + 1) child) →
      SafeFrom M pol caps maxSteps s acc steps u
  | handoff {s acc steps u effId b e} :
      pol.nodes u = some (PolicyNode.handoff effId b) →
      M.effects effId = some e →
      e.handoffBoundary = some b →
      e.pre s = true →
      e.transitions s ≠ [] →
      steps < maxSteps →
      RVec.le acc caps →
      (∀ obs dr ns, (obs, dr, ns) ∈ e.transitions s → (pol.receiverRoots b obs).isSome = true) →
      (∀ obs dr ns recvRoot, (obs, dr, ns) ∈ e.transitions s → pol.receiverRoots b obs = some recvRoot →
        SafeFrom M pol caps maxSteps ns (RVec.add acc dr) (steps + 1) recvRoot) →
      SafeFrom M pol caps maxSteps s acc steps u

/-! ## 4. Executable N3 Max-Plus Backward DAG Certificate Verifier -/

def mergeEdges {D : Nat} (childReq : Nat → Nat → Option (Nat × RVec D))
    (edges : List (Nat × RVec D × Nat)) : Option (Nat × RVec D) :=
  match edges with
  | [] => some (0, RVec.zero)
  | (obs, dr, ns) :: rest =>
    match childReq obs ns, mergeEdges childReq rest with
    | some (st, res), some (rst, rres) =>
      some (Nat.max (st + 1) rst, RVec.max (RVec.add dr res) rres)
    | _, _ => none

/-- Fuel-indexed executable N3 backward reference recurrence over unbounded `Nat`
    (mathematical specification corresponding to `verify_policy_n3`).
    For an acyclic DAG of depth `< fuel`, computes the exact worst-case future `(steps, residuals)`
    required from `(u, s)` or returns `none` on any guard, branch, F11, or goal failure. -/
def n3Req {D : Nat} : Nat → Model D → Policy → Nat → Nat → Option (Nat × RVec D)
  | 0, _, _, _, _ => none
  | fuel + 1, M, pol, u, s =>
    match pol.nodes u with
    | none => none
    | some PolicyNode.done =>
      if M.goal s then some (0, RVec.zero) else none
    | some (PolicyNode.effect effId branches) =>
      match M.effects effId with
      | none => none
      | some e =>
        match e.handoffBoundary with
        | some _ => none
        | none =>
          if e.pre s && !(e.transitions s).isEmpty then
            mergeEdges
              (fun obs ns =>
                match branches obs with
                | none => none
                | some child => n3Req fuel M pol child ns)
              (e.transitions s)
          else none
    | some (PolicyNode.handoff effId b) =>
      match M.effects effId with
      | none => none
      | some e =>
        if e.handoffBoundary == some b && e.pre s && !(e.transitions s).isEmpty then
          mergeEdges
            (fun obs ns =>
              match pol.receiverRoots b obs with
              | none => none
              | some recvRoot => n3Req fuel M pol recvRoot ns)
            (e.transitions s)
        else none

private theorem mergeEdges_spec {D : Nat}
    (childReq : Nat → Nat → Option (Nat × RVec D))
    (edges : List (Nat × RVec D × Nat))
    (reqSteps : Nat) (reqRes : RVec D)
    (hm : mergeEdges childReq edges = some (reqSteps, reqRes)) :
    ∀ obs dr ns, (obs, dr, ns) ∈ edges →
      ∃ st res,
        childReq obs ns = some (st, res) ∧
        st + 1 ≤ reqSteps ∧
        RVec.le (RVec.add dr res) reqRes := by
  induction edges generalizing reqSteps reqRes with
  | nil =>
    intro obs dr ns hmem
    cases hmem
  | cons hd tl ih =>
    rcases hd with ⟨o0, d0, n0⟩
    simp only [mergeEdges] at hm
    cases hc : childReq o0 n0 with
    | none =>
      rw [hc] at hm
      cases hm
    | some p =>
      rcases p with ⟨st0, res0⟩
      rw [hc] at hm
      cases hr : mergeEdges childReq tl with
      | none =>
        rw [hr] at hm
        cases hm
      | some q =>
        rcases q with ⟨rst, rres⟩
        rw [hr] at hm
        cases hm
        intro obs dr ns hmem
        simp only [List.mem_cons] at hmem
        rcases hmem with hhead | htail
        · rcases hhead with ⟨rfl, rfl, rfl⟩
          refine ⟨st0, res0, hc, Nat.le_max_left _ _, ?_⟩
          intro i
          exact Nat.le_max_left _ _
        · obtain ⟨st, res, hch, hst, hle⟩ := ih rst rres hr obs dr ns htail
          refine ⟨st, res, hch, Nat.le_trans hst (Nat.le_max_right _ _), ?_⟩
          intro i
          exact Nat.le_trans (hle i) (Nat.le_max_right _ _)

private theorem nonempty_of_not_isEmpty {α : Type} {l : List α} (h : (!l.isEmpty) = true) :
    l ≠ [] := by
  cases l with
  | nil => simp at h
  | cons _ _ => exact List.cons_ne_nil _ _

private theorem mergeEdges_pos_steps {D : Nat}
    (childReq : Nat → Nat → Option (Nat × RVec D))
    (edges : List (Nat × RVec D × Nat)) (hne : edges ≠ [])
    (reqSteps : Nat) (reqRes : RVec D)
    (hm : mergeEdges childReq edges = some (reqSteps, reqRes)) :
    1 ≤ reqSteps := by
  cases edges with
  | nil => exact absurd rfl hne
  | cons hd tl =>
    rcases hd with ⟨o0, d0, n0⟩
    have ⟨st, _, _, hst, _⟩ := mergeEdges_spec childReq ((o0, d0, n0) :: tl) reqSteps reqRes hm o0 d0 n0 (List.mem_cons_self ..)
    omega

/-- **Theorem 2 (N3 Max-Plus Backward DAG Certificate Soundness — Core TCB Theorem)**:
    If `n3Req` returns `some (reqSteps, reqRes)` for node `u` and state `s`, and the
    incoming state satisfies `steps + reqSteps ≤ maxSteps` and `acc + reqRes ≤ caps`,
    then EVERY concrete execution path from `(s, acc, steps)` at `u` is `SafeFrom`. -/
theorem n3_certificate_sound {D : Nat} (fuel : Nat) (M : Model D) (pol : Policy)
    (caps : RVec D) (maxSteps : Nat) (u s : Nat) (acc : RVec D) (steps : Nat)
    (reqSteps : Nat) (reqRes : RVec D)
    (hreq : n3Req fuel M pol u s = some (reqSteps, reqRes))
    (hsteps : steps + reqSteps ≤ maxSteps)
    (hres : RVec.le (RVec.add acc reqRes) caps) :
    SafeFrom M pol caps maxSteps s acc steps u := by
  induction fuel generalizing u s acc steps reqSteps reqRes with
  | zero =>
    simp [n3Req] at hreq
  | succ k ih =>
    unfold n3Req at hreq
    cases hnode : pol.nodes u with
    | none =>
      rw [hnode] at hreq
      cases hreq
    | some node =>
      rw [hnode] at hreq
      cases node with
      | done =>
        dsimp only at hreq
        cases hgoal : M.goal s with
        | false =>
          rw [hgoal] at hreq
          simp at hreq
        | true =>
          rw [hgoal] at hreq
          simp only [ite_true, Option.some.injEq, Prod.mk.injEq] at hreq
          rcases hreq with ⟨rfl, rfl⟩
          apply SafeFrom.done hnode hgoal (by omega)
          intro i
          have h := hres i
          dsimp [RVec.add, RVec.zero] at h
          omega
      | effect effId branches =>
        dsimp only at hreq
        cases heff : M.effects effId with
        | none =>
          rw [heff] at hreq
          cases hreq
        | some e =>
          rw [heff] at hreq
          dsimp only at hreq
          cases hb : e.handoffBoundary with
          | some _ =>
            rw [hb] at hreq
            cases hreq
          | none =>
            rw [hb] at hreq
            dsimp only at hreq
            by_cases hcond : (e.pre s && !(e.transitions s).isEmpty) = true
            · rw [hcond] at hreq
              simp only [ite_true] at hreq
              have ⟨hpre, hne_b⟩ := (Bool.and_eq_true _ _).mp hcond
              have hne : e.transitions s ≠ [] := nonempty_of_not_isEmpty hne_b
              have hpos : 1 ≤ reqSteps := mergeEdges_pos_steps _ _ hne reqSteps reqRes hreq
              have hacc : RVec.le acc caps := by
                intro i
                have h := hres i
                dsimp [RVec.add] at h
                omega
              apply SafeFrom.effect hnode heff hb hpre hne (by omega) hacc
              · intro obs dr ns hmem
                obtain ⟨_, _, hch, _, _⟩ :=
                  mergeEdges_spec _ _ reqSteps reqRes hreq obs dr ns hmem
                cases hbr : branches obs with
                | none => rw [hbr] at hch; cases hch
                | some _ => rfl
              · intro obs dr ns child hmem hbr
                obtain ⟨st, res, hch, hst, hle⟩ :=
                  mergeEdges_spec _ _ reqSteps reqRes hreq obs dr ns hmem
                rw [hbr] at hch
                refine ih child ns (RVec.add acc dr) (steps + 1) st res hch (by omega) ?_
                intro i
                have h1 := hle i
                have h2 := hres i
                dsimp [RVec.add] at h1 h2 ⊢
                omega
            · have hfalse : (e.pre s && !(e.transitions s).isEmpty) = false := by
                cases h : (e.pre s && !(e.transitions s).isEmpty) <;> simp_all
              rw [hfalse] at hreq
              simp at hreq
      | handoff effId b =>
        dsimp only at hreq
        cases heff : M.effects effId with
        | none =>
          rw [heff] at hreq
          cases hreq
        | some e =>
          rw [heff] at hreq
          dsimp only at hreq
          by_cases hcond : ((e.handoffBoundary == some b) && e.pre s && !(e.transitions s).isEmpty) = true
          · rw [hcond] at hreq
            simp only [ite_true] at hreq
            have ⟨h12, hne_b⟩ := (Bool.and_eq_true _ _).mp hcond
            have ⟨hb_beq, hpre⟩ := (Bool.and_eq_true _ _).mp h12
            have hb : e.handoffBoundary = some b := beq_iff_eq.mp hb_beq
            have hne : e.transitions s ≠ [] := nonempty_of_not_isEmpty hne_b
            have hpos : 1 ≤ reqSteps := mergeEdges_pos_steps _ _ hne reqSteps reqRes hreq
            have hacc : RVec.le acc caps := by
              intro i
              have h := hres i
              dsimp [RVec.add] at h
              omega
            apply SafeFrom.handoff hnode heff hb hpre hne (by omega) hacc
            · intro obs dr ns hmem
              obtain ⟨_, _, hch, _, _⟩ :=
                mergeEdges_spec _ _ reqSteps reqRes hreq obs dr ns hmem
              cases hrr : pol.receiverRoots b obs with
              | none => rw [hrr] at hch; cases hch
              | some _ => rfl
            · intro obs dr ns recvRoot hmem hrr
              obtain ⟨st, res, hch, hst, hle⟩ :=
                mergeEdges_spec _ _ reqSteps reqRes hreq obs dr ns hmem
              rw [hrr] at hch
              refine ih recvRoot ns (RVec.add acc dr) (steps + 1) st res hch (by omega) ?_
              intro i
              have h1 := hle i
              have h2 := hres i
              dsimp [RVec.add] at h1 h2 ⊢
              omega
          · have hfalse : ((e.handoffBoundary == some b) && e.pre s && !(e.transitions s).isEmpty) = false := by
              cases h : ((e.handoffBoundary == some b) && e.pre s && !(e.transitions s).isEmpty) <;> simp_all
            rw [hfalse] at hreq
            simp at hreq

/-! ## 5. Execution-Level F11 Receiver-Uniformity -/

/-- **Theorem 3 (Execution-Level F11 Receiver-Uniformity)**:
    Given ANY two `SafeFrom` executions crossing the same handoff boundary `b` from arbitrary
    (possibly distinct) sender nodes `u1, u2`, states `s1, s2`, accumulated residuals `acc1, acc2`,
    and step depths `t1, t2`, emitting the same receiver view `obs` to post-states `ns1, ns2`:
    there exists a SINGLE unique receiver continuation node `recvRoot` such that BOTH post-handoff
    executions are `SafeFrom` starting at `recvRoot`, and any dispatched receiver roots `r1, r2`
    must satisfy `r1 = recvRoot ∧ r2 = recvRoot`! -/
theorem f11_safe_execution_uniformity {D : Nat} (M : Model D) (pol : Policy)
    (caps : RVec D) (maxSteps : Nat) (b obs : Nat)
    (u1 u2 eff1 eff2 s1 s2 ns1 ns2 t1 t2 : Nat)
    (acc1 acc2 dr1 dr2 : RVec D) (e1 e2 : Effect D)
    (hsafe1 : SafeFrom M pol caps maxSteps s1 acc1 t1 u1)
    (hsafe2 : SafeFrom M pol caps maxSteps s2 acc2 t2 u2)
    (hu1 : pol.nodes u1 = some (PolicyNode.handoff eff1 b))
    (hu2 : pol.nodes u2 = some (PolicyNode.handoff eff2 b))
    (he1 : M.effects eff1 = some e1)
    (he2 : M.effects eff2 = some e2)
    (htr1 : (obs, dr1, ns1) ∈ e1.transitions s1)
    (htr2 : (obs, dr2, ns2) ∈ e2.transitions s2) :
    ∃ recvRoot,
      pol.receiverRoots b obs = some recvRoot ∧
      SafeFrom M pol caps maxSteps ns1 (RVec.add acc1 dr1) (t1 + 1) recvRoot ∧
      SafeFrom M pol caps maxSteps ns2 (RVec.add acc2 dr2) (t2 + 1) recvRoot ∧
      (∀ r, pol.receiverRoots b obs = some r → r = recvRoot) := by
  cases hsafe1 with
  | done h1 _ _ _ => rw [hu1] at h1; cases h1
  | effect h1 _ _ _ _ _ _ _ _ => rw [hu1] at h1; cases h1
  | handoff h1 he1' _ _ _ _ _ hcov1 hcont1 =>
    rw [hu1] at h1
    injection h1 with h1'
    cases h1'
    rw [he1] at he1'
    injection he1' with he1''
    subst he1''
    cases hsafe2 with
    | done h2 _ _ _ => rw [hu2] at h2; cases h2
    | effect h2 _ _ _ _ _ _ _ _ => rw [hu2] at h2; cases h2
    | handoff h2 he2' _ _ _ _ _ _ hcont2 =>
      rw [hu2] at h2
      injection h2 with h2'
      cases h2'
      rw [he2] at he2'
      injection he2' with he2''
      subst he2''
      have hisSome := hcov1 obs dr1 ns1 htr1
      cases hrr : pol.receiverRoots b obs with
      | none => rw [hrr] at hisSome; cases hisSome
      | some recvRoot =>
        refine ⟨recvRoot, rfl, hcont1 obs dr1 ns1 recvRoot htr1 hrr,
          hcont2 obs dr2 ns2 recvRoot htr2 hrr, ?_⟩
        intro r hr
        exact (Option.some.inj hr).symm

/-! ## 6. Set-Based Paired-Signature Bisimulation Preservation (Order- & Duplicate-Invariant!) -/

/-- Repaired Set-Based Paired-Signature Bisimulation (`B1 / F3`, matching Rust's `BTreeSet` quotient!):
    Preserves `goal`, `pre`, `handoffBoundary`, and the exact SET of `(obs, dr, π ns)` triples
    on every enabled state `e1.pre s = true` (off-guard transitions are irrelevant, matching Rust!). -/
structure IsPairedBisim {D : Nat} (M1 M2 : Model D) (π : Nat → Nat) : Prop where
  goal_eq : ∀ s, M1.goal s = M2.goal (π s)
  eff_none : ∀ eid, M1.effects eid = none ↔ M2.effects eid = none
  eff_some : ∀ eid e1 e2,
    M1.effects eid = some e1 → M2.effects eid = some e2 →
      e1.handoffBoundary = e2.handoffBoundary ∧
      (∀ s, e1.pre s = e2.pre (π s)) ∧
      (∀ s, e1.pre s = true → ∀ obs dr ns',
        (∃ ns, (obs, dr, ns) ∈ e1.transitions s ∧ π ns = ns') ↔ (obs, dr, ns') ∈ e2.transitions (π s))

private theorem mergeEdges_isSome_iff {D : Nat}
    (f : Nat → Nat → Option (Nat × RVec D))
    (edges : List (Nat × RVec D × Nat)) :
    (mergeEdges f edges).isSome = true ↔
      ∀ obs dr ns, (obs, dr, ns) ∈ edges → (f obs ns).isSome = true := by
  induction edges with
  | nil => simp [mergeEdges]
  | cons hd tl ih =>
    rcases hd with ⟨o0, d0, n0⟩
    simp only [mergeEdges, List.mem_cons]
    cases h0 : f o0 n0 with
    | none =>
      simp only [Option.isSome_none, Bool.false_eq_true, false_iff]
      intro hall
      have h := hall o0 d0 n0 (Or.inl rfl)
      rw [h0] at h
      simp at h
    | some p0 =>
      cases htl : mergeEdges f tl with
      | none =>
        simp only [Option.isSome_none, Bool.false_eq_true, false_iff]
        intro hall
        have h : (mergeEdges f tl).isSome = true :=
          ih.2 (fun obs dr ns hm => hall obs dr ns (Or.inr hm))
        rw [htl] at h
        simp at h
      | some ptl =>
        simp only [Option.isSome_some, true_iff]
        intro obs dr ns hm
        rcases hm with hhd | hmem
        · rcases hhd with ⟨rfl, rfl, rfl⟩
          rw [h0]; rfl
        · have h : (mergeEdges f tl).isSome = true := by rw [htl]; rfl
          exact ih.1 h obs dr ns hmem

private theorem mergeEdges_le_of_bound {D : Nat}
    (f : Nat → Nat → Option (Nat × RVec D))
    (edges : List (Nat × RVec D × Nat))
    (st : Nat) (res : RVec D) (bst : Nat) (bres : RVec D)
    (hm : mergeEdges f edges = some (st, res))
    (hbound : ∀ obs dr ns cst cres,
      (obs, dr, ns) ∈ edges → f obs ns = some (cst, cres) →
        cst + 1 ≤ bst ∧ RVec.le (RVec.add dr cres) bres) :
    st ≤ bst ∧ RVec.le res bres := by
  induction edges generalizing st res with
  | nil =>
    simp only [mergeEdges, Option.some.injEq, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl, rfl⟩
    exact ⟨Nat.zero_le _, fun _ => Nat.zero_le _⟩
  | cons hd tl ih =>
    rcases hd with ⟨o0, d0, n0⟩
    simp only [mergeEdges] at hm
    cases h0 : f o0 n0 with
    | none => rw [h0] at hm; cases hm
    | some p0 =>
      rcases p0 with ⟨cst0, cres0⟩
      rw [h0] at hm
      cases htl : mergeEdges f tl with
      | none => rw [htl] at hm; cases hm
      | some ptl =>
        rcases ptl with ⟨rst, rres⟩
        rw [htl] at hm
        cases hm
        have ⟨hb0_st, hb0_res⟩ := hbound o0 d0 n0 cst0 cres0 (List.mem_cons_self ..) h0
        have ⟨hbtl_st, hbtl_res⟩ := ih rst rres htl (fun obs dr ns c1 c2 hm' hf =>
          hbound obs dr ns c1 c2 (List.mem_cons_of_mem _ hm') hf)
        exact ⟨Nat.max_le.2 ⟨hb0_st, hbtl_st⟩, fun i => Nat.max_le.2 ⟨hb0_res i, hbtl_res i⟩⟩

private theorem mergeEdges_set_equiv {D : Nat}
    (f1 f2 : Nat → Nat → Option (Nat × RVec D))
    (π : Nat → Nat)
    (hf : ∀ obs ns, f1 obs ns = f2 obs (π ns))
    (e1 e2 : List (Nat × RVec D × Nat))
    (hset : ∀ obs dr ns', (∃ ns, (obs, dr, ns) ∈ e1 ∧ π ns = ns') ↔ (obs, dr, ns') ∈ e2) :
    mergeEdges f1 e1 = mergeEdges f2 e2 := by
  cases h1 : mergeEdges f1 e1 with
  | none =>
    cases h2 : mergeEdges f2 e2 with
    | none => rfl
    | some p2 =>
      exfalso
      have h2some : (mergeEdges f2 e2).isSome = true := by rw [h2]; rfl
      have h2all := (mergeEdges_isSome_iff f2 e2).1 h2some
      have h1some : (mergeEdges f1 e1).isSome = true := by
        apply (mergeEdges_isSome_iff f1 e1).2
        intro obs dr ns hm1
        rw [hf obs ns]
        exact h2all obs dr (π ns) ((hset obs dr (π ns)).1 ⟨ns, hm1, rfl⟩)
      rw [h1] at h1some
      simp at h1some
  | some p1 =>
    rcases p1 with ⟨st1, res1⟩
    have h1some : (mergeEdges f1 e1).isSome = true := by rw [h1]; rfl
    have h1all := (mergeEdges_isSome_iff f1 e1).1 h1some
    have h2some : (mergeEdges f2 e2).isSome = true := by
      apply (mergeEdges_isSome_iff f2 e2).2
      intro obs dr ns' hm2
      obtain ⟨ns, hm1, rfl⟩ := (hset obs dr ns').2 hm2
      rw [← hf obs ns]
      exact h1all obs dr ns hm1
    cases h2 : mergeEdges f2 e2 with
    | none => rw [h2] at h2some; simp at h2some
    | some p2 =>
      rcases p2 with ⟨st2, res2⟩
      have h12 : st1 ≤ st2 ∧ RVec.le res1 res2 := by
        apply mergeEdges_le_of_bound f1 e1 st1 res1 st2 res2 h1
        intro obs dr ns cst cres hm1 hf1
        have hm2 := (hset obs dr (π ns)).1 ⟨ns, hm1, rfl⟩
        obtain ⟨cst', cres', hf2, hst', hle'⟩ := mergeEdges_spec f2 e2 st2 res2 h2 obs dr (π ns) hm2
        rw [hf obs ns] at hf1
        rw [hf1] at hf2
        cases hf2
        exact ⟨hst', hle'⟩
      have h21 : st2 ≤ st1 ∧ RVec.le res2 res1 := by
        apply mergeEdges_le_of_bound f2 e2 st2 res2 st1 res1 h2
        intro obs dr ns' cst cres hm2 hf2
        obtain ⟨ns, hm1, rfl⟩ := (hset obs dr ns').2 hm2
        obtain ⟨cst', cres', hf1, hst', hle'⟩ := mergeEdges_spec f1 e1 st1 res1 h1 obs dr ns hm1
        rw [hf obs ns] at hf1
        rw [hf1] at hf2
        cases hf2
        exact ⟨hst', hle'⟩
      have hst_eq : st1 = st2 := Nat.le_antisymm h12.1 h21.1
      have hres_eq : res1 = res2 := funext fun i => Nat.le_antisymm (h12.2 i) (h21.2 i)
      subst hst_eq
      subst hres_eq
      rfl

private theorem isEmpty_eq_of_set_equiv {D : Nat} {π : Nat → Nat}
    {e1 e2 : List (Nat × RVec D × Nat)}
    (hset : ∀ obs dr ns', (∃ ns, (obs, dr, ns) ∈ e1 ∧ π ns = ns') ↔ (obs, dr, ns') ∈ e2) :
    e1.isEmpty = e2.isEmpty := by
  cases e1 with
  | nil =>
    cases e2 with
    | nil => rfl
    | cons hd tl =>
      rcases hd with ⟨obs, dr, ns'⟩
      obtain ⟨_, hm, _⟩ := (hset obs dr ns').2 (List.mem_cons_self ..)
      cases hm
  | cons hd tl =>
    cases e2 with
    | nil =>
      rcases hd with ⟨obs, dr, ns⟩
      have hm := (hset obs dr (π ns)).1 ⟨ns, List.mem_cons_self .., rfl⟩
      cases hm
    | cons _ _ => rfl

/-- **Theorem 4 (Set-Based Paired-Signature Bisimulation Invariance)**:
    Under ANY set-based paired-signature bisimulation `π` (order- and duplicate-invariant,
    matching Rust's `BTreeSet` quotient!), `n3Req` returns the EXACT same requirement on `M1` and `M2`! -/
theorem paired_bisim_preserves_n3 {D : Nat} (fuel : Nat) (M1 M2 : Model D) (π : Nat → Nat)
    (hbisim : IsPairedBisim M1 M2 π) (pol : Policy) (u s : Nat) :
    n3Req fuel M1 pol u s = n3Req fuel M2 pol u (π s) := by
  induction fuel generalizing u s with
  | zero => rfl
  | succ k ih =>
    unfold n3Req
    cases hnode : pol.nodes u with
    | none => rfl
    | some node =>
      cases node with
      | done =>
        simp [hbisim.goal_eq s]
      | effect effId branches =>
        dsimp only
        cases he1 : M1.effects effId with
        | none =>
          have he2 : M2.effects effId = none := (hbisim.eff_none effId).1 he1
          simp [he2]
        | some e1 =>
          cases he2 : M2.effects effId with
          | none =>
            have : M1.effects effId = none := (hbisim.eff_none effId).2 he2
            rw [he1] at this
            cases this
          | some e2 =>
            dsimp only
            obtain ⟨hb, hpre, hset⟩ := hbisim.eff_some effId e1 e2 he1 he2
            rw [← hb, ← hpre s]
            cases e1.handoffBoundary with
            | some _ => rfl
            | none =>
              dsimp only
              cases hpre1 : e1.pre s with
              | false => simp
              | true =>
                have hempty := isEmpty_eq_of_set_equiv (hset s hpre1)
                rw [hempty]
                split
                · apply mergeEdges_set_equiv _ _ π _ _ _ (hset s hpre1)
                  intro obs ns
                  cases branches obs with
                  | none => rfl
                  | some child => exact ih child ns
                · rfl
      | handoff effId b =>
        dsimp only
        cases he1 : M1.effects effId with
        | none =>
          have he2 : M2.effects effId = none := (hbisim.eff_none effId).1 he1
          simp [he2]
        | some e1 =>
          cases he2 : M2.effects effId with
          | none =>
            have : M1.effects effId = none := (hbisim.eff_none effId).2 he2
            rw [he1] at this
            cases this
          | some e2 =>
            dsimp only
            obtain ⟨hb, hpre, hset⟩ := hbisim.eff_some effId e1 e2 he1 he2
            rw [← hb, ← hpre s]
            cases hpre1 : e1.pre s with
            | false => simp
            | true =>
              have hempty := isEmpty_eq_of_set_equiv (hset s hpre1)
              rw [hempty]
              split
              · apply mergeEdges_set_equiv _ _ π _ _ _ (hset s hpre1)
                intro obs ns
                cases pol.receiverRoots b obs with
                | none => rfl
                | some rr => exact ih rr ns
              · rfl

end MnemeVerify
