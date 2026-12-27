/-
  ConstellationCore.TrustedClosure — Pillar 24: Palomar Kernel #6 (`#trusted_closure`)
  Statement-TCB Soundness, Proof-Body Irrelevance, Anti-Goodhart Dual Bounds & QED_LEAF Gate
  Pure-Init Lean 4.37.0 | 0 Mathlib | 0 Classical.choice | 0 Quot.sound | 0 sorryAx | <= {propext}

  Formalizes the kernel-level transitive statement-closure semantics:
    T_stmt(theta) = Closure_env(typeRoots(theta))
  proving structurally that proof-body dependencies never alter statement closure or
  smuggling counts, that hoisting a smuggled definition into Tier-1 `Spec/` preserves
  closure membership while monotonically reducing smuggling, that `beta_kernel_ex_vendor`
  and `beta_loc_ex_vendor` satisfy complementary dual Anti-Goodhart inequalities, and that
  the QED_LEAF release gate is fail-closed across all 10 clauses.
-/
import ConstellationCore.RatQ

namespace ConstellationCore.TrustedClosure

/-- Kernel module provenance stratum for every declaration in a Lean environment. -/
inductive Stratum where
  | initKernel
  | vendoredCanon
  | tier1Spec
  | bugInjection
  | smuggled
  deriving DecidableEq, Repr

/-- Whether a declaration stratum is trusted inside a theorem's statement closure.
    `bugInjection` declarations are permitted strictly inside `BugInjection.*` theorems. -/
def isTrustedStratum (inBugInj : Bool) : Stratum → Bool
  | .initKernel => true
  | .vendoredCanon => true
  | .tier1Spec => true
  | .bugInjection => inBugInj
  | .smuggled => false

/-- Complement predicate: true iff a declaration constitutes statement-closure smuggling. -/
def isSmuggledStratum (inBugInj : Bool) (s : Stratum) : Bool :=
  !(isTrustedStratum inBugInj s)

/-- Abstract environment node separating statement type dependencies from proof-body dependencies. -/
structure DeclNode where
  id : Nat
  stratum : Stratum
  typeDeps : List Nat
  proofDeps : List Nat
  deriving DecidableEq, Repr

/-- Lookup the statement-level dependencies of `target` in `env` (never reads `proofDeps`). -/
def lookupTypeDeps : List DeclNode → Nat → List Nat
  | [], _ => []
  | d :: ds, target =>
    match Nat.beq d.id target with
    | true => d.typeDeps
    | false => lookupTypeDeps ds target

/-- Lookup the provenance stratum of `target` in `env` (defaults to `.initKernel` for builtins). -/
def lookupStratum : List DeclNode → Nat → Stratum
  | [], _ => .initKernel
  | d :: ds, target =>
    match Nat.beq d.id target with
    | true => d.stratum
    | false => lookupStratum ds target

/-- Constructive membership test on `List Nat`. -/
def memNat (x : Nat) : List Nat → Bool
  | [] => false
  | h :: t =>
    match Nat.beq h x with
    | true => true
    | false => memNat x t

/-- Duplicate-free insertion preserving existing elements. -/
def insertUnique (x : Nat) (xs : List Nat) : List Nat :=
  match memNat x xs with
  | true => xs
  | false => x :: xs

/-- Left-folded duplicate-free list union. -/
def unionUnique : List Nat → List Nat → List Nat
  | [], acc => acc
  | x :: xs, acc => unionUnique xs (insertUnique x acc)

/-- Single hop of transitive statement-dependency expansion. -/
def expandStep (env : List DeclNode) (frontier : List Nat) : List Nat :=
  unionUnique (frontier.flatMap (lookupTypeDeps env)) frontier

/-- Fuel-bounded transitive statement-closure computation from `roots`. -/
def stmtClosure (env : List DeclNode) (roots : List Nat) : Nat → List Nat
  | 0 => roots
  | fuel + 1 => stmtClosure env (expandStep env roots) fuel

/-- Count declarations in `closure` whose stratum is smuggled for the theorem context. -/
def countSmuggled (env : List DeclNode) (inBugInj : Bool) : List Nat → Nat
  | [] => 0
  | id :: rest =>
    (match isSmuggledStratum inBugInj (lookupStratum env id) with
     | true => 1
     | false => 0) + countSmuggled env inBugInj rest

/-- Replace every declaration's `proofDeps` arbitrarily while leaving `id`, `stratum`, `typeDeps` fixed. -/
def replaceProofDeps (f : Nat → List Nat) : List DeclNode → List DeclNode
  | [] => []
  | d :: ds => { d with proofDeps := f d.id } :: replaceProofDeps f ds

/-- Hoist declaration `target` into Tier-1 `Spec/` without modifying `id`, `typeDeps`, or `proofDeps`. -/
def hoistDeclToTier1 (target : Nat) : List DeclNode → List DeclNode
  | [] => []
  | d :: ds =>
    (match Nat.beq d.id target with
     | true => { d with stratum := .tier1Spec }
     | false => d) :: hoistDeclToTier1 target ds

/-- Exact inputs to the fail-closed QED_LEAF release gate (`palomar.trusted_closure.v1`). -/
structure QedLeafInputs where
  targetThms : Nat
  checkedThms : Nat
  missingThms : Nat
  axiomStubs : Nat
  incompleteCount : Nat
  forbiddenAxioms : Nat
  smuggledCount : Nat
  betaKernelNum : Nat
  betaKernelDen : Nat
  betaCapNum : Nat
  betaCapDen : Nat
  deriving DecidableEq, Repr

/-- Fail-closed QED_LEAF release gate matching `evaluate_qed_leaf_gate` (`TC01-TC06`). -/
def evalQedLeafGate (inp : QedLeafInputs) : Bool :=
  Nat.ble 1 inp.targetThms &&
  Nat.beq inp.checkedThms inp.targetThms &&
  Nat.beq inp.missingThms 0 &&
  Nat.beq inp.axiomStubs 0 &&
  Nat.beq inp.incompleteCount 0 &&
  Nat.beq inp.forbiddenAxioms 0 &&
  Nat.beq inp.smuggledCount 0 &&
  Nat.ble 1 inp.betaKernelDen &&
  Nat.ble 1 inp.betaCapDen &&
  Nat.ble (inp.betaKernelNum * inp.betaCapDen) (inp.betaCapNum * inp.betaKernelDen)

/-! ### 1. Stratum Provenance & Scoping Laws -/

theorem isTrustedStratum_smuggled_false (inBugInj : Bool) :
    isTrustedStratum inBugInj .smuggled = false := by
  cases inBugInj <;> rfl

theorem isTrustedStratum_bugInjection_eq (inBugInj : Bool) :
    isTrustedStratum inBugInj .bugInjection = inBugInj := by
  cases inBugInj <;> rfl

theorem isSmuggledStratum_iff_not_trusted (inBugInj : Bool) (s : Stratum) :
    isSmuggledStratum inBugInj s = true ↔ isTrustedStratum inBugInj s = false := by
  cases inBugInj <;> cases s <;> decide

/-! ### 2. Proof-Body Irrelevance of Transitive Statement Closure -/

theorem lookupTypeDeps_replaceProofDeps (f : Nat → List Nat) (env : List DeclNode) (target : Nat) :
    lookupTypeDeps (replaceProofDeps f env) target = lookupTypeDeps env target := by
  induction env with
  | nil => rfl
  | cons d ds ih =>
    simp only [replaceProofDeps, lookupTypeDeps]
    cases Nat.beq d.id target with
    | true => rfl
    | false => exact ih

theorem lookupStratum_replaceProofDeps (f : Nat → List Nat) (env : List DeclNode) (target : Nat) :
    lookupStratum (replaceProofDeps f env) target = lookupStratum env target := by
  induction env with
  | nil => rfl
  | cons d ds ih =>
    simp only [replaceProofDeps, lookupStratum]
    cases Nat.beq d.id target with
    | true => rfl
    | false => exact ih

private theorem flatMap_eq_of_pointwise {α β : Type} (g1 g2 : α → List β)
    (h : ∀ x, g1 x = g2 x) (xs : List α) :
    xs.flatMap g1 = xs.flatMap g2 := by
  induction xs with
  | nil => rfl
  | cons a as ih =>
    simp only [List.flatMap_cons, h a, ih]

theorem stmtClosure_ignores_proof_body (f : Nat → List Nat) (env : List DeclNode)
    (roots : List Nat) (fuel : Nat) :
    stmtClosure (replaceProofDeps f env) roots fuel = stmtClosure env roots fuel := by
  induction fuel generalizing roots with
  | zero => rfl
  | succ k ih =>
    simp only [stmtClosure, expandStep]
    have hfm :
        roots.flatMap (lookupTypeDeps (replaceProofDeps f env)) =
        roots.flatMap (lookupTypeDeps env) :=
      flatMap_eq_of_pointwise _ _ (lookupTypeDeps_replaceProofDeps f env) roots
    rw [hfm]
    exact ih (unionUnique (roots.flatMap (lookupTypeDeps env)) roots)

private theorem countSmuggled_replaceProofDeps_list (f : Nat → List Nat) (env : List DeclNode)
    (inBugInj : Bool) (xs : List Nat) :
    countSmuggled (replaceProofDeps f env) inBugInj xs = countSmuggled env inBugInj xs := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    simp only [countSmuggled, lookupStratum_replaceProofDeps, ih]

theorem countSmuggled_ignores_proof_body (f : Nat → List Nat) (env : List DeclNode)
    (inBugInj : Bool) (roots : List Nat) (fuel : Nat) :
    countSmuggled (replaceProofDeps f env) inBugInj
        (stmtClosure (replaceProofDeps f env) roots fuel) =
      countSmuggled env inBugInj (stmtClosure env roots fuel) := by
  rw [stmtClosure_ignores_proof_body]
  exact countSmuggled_replaceProofDeps_list f env inBugInj (stmtClosure env roots fuel)

/-! ### 3. Root Preservation & Zero-Smuggle Exact Characterization -/

theorem memNat_insertUnique_of_mem (x y : Nat) (xs : List Nat) (h : memNat y xs = true) :
    memNat y (insertUnique x xs) = true := by
  unfold insertUnique
  cases hmx : memNat x xs with
  | true => exact h
  | false =>
    simp only [memNat]
    cases Nat.beq x y with
    | true => rfl
    | false => exact h

theorem memNat_unionUnique_right (xs acc : List Nat) (y : Nat) (h : memNat y acc = true) :
    memNat y (unionUnique xs acc) = true := by
  induction xs generalizing acc with
  | nil => exact h
  | cons x rest ih =>
    simp only [unionUnique]
    exact ih (insertUnique x acc) (memNat_insertUnique_of_mem x y acc h)

theorem stmtClosure_preserves_roots (env : List DeclNode) (roots : List Nat) (fuel y : Nat)
    (h : memNat y roots = true) :
    memNat y (stmtClosure env roots fuel) = true := by
  induction fuel generalizing roots with
  | zero => exact h
  | succ k ih =>
    simp only [stmtClosure, expandStep]
    exact ih _ (memNat_unionUnique_right _ roots y h)

private theorem add_eq_zero_left {a b : Nat} (h : a + b = 0) : a = 0 ∧ b = 0 := by
  cases a with
  | zero =>
    rw [Nat.zero_add] at h
    exact ⟨rfl, h⟩
  | succ k =>
    rw [Nat.succ_add] at h
    exact False.elim (Nat.noConfusion h)

theorem countSmuggled_zero_iff_all_trusted (env : List DeclNode) (inBugInj : Bool) (xs : List Nat) :
    countSmuggled env inBugInj xs = 0 ↔
      ∀ id, memNat id xs = true → isTrustedStratum inBugInj (lookupStratum env id) = true := by
  induction xs with
  | nil =>
    constructor
    · intro _ id hid
      exact False.elim (Bool.noConfusion hid)
    · intro _
      rfl
  | cons x rest ih =>
    constructor
    · intro hcnt id hid
      simp only [countSmuggled] at hcnt
      have hpair := add_eq_zero_left hcnt
      have hxTrusted : isTrustedStratum inBugInj (lookupStratum env x) = true := by
        cases hsm : isSmuggledStratum inBugInj (lookupStratum env x) with
        | false =>
          unfold isSmuggledStratum at hsm
          cases ht : isTrustedStratum inBugInj (lookupStratum env x) with
          | true => rfl
          | false => rw [ht] at hsm; exact False.elim (Bool.noConfusion hsm)
        | true =>
          rw [hsm] at hpair
          exact False.elim (Nat.noConfusion hpair.1)
      simp only [memNat] at hid
      cases hxeq : Nat.beq x id with
      | true =>
        have heq : x = id := Nat.eq_of_beq_eq_true hxeq
        rw [← heq]
        exact hxTrusted
      | false =>
        rw [hxeq] at hid
        exact ih.mp hpair.2 id hid
    · intro hall
      have hxMem : memNat x (x :: rest) = true := by
        simp only [memNat, Nat.beq_refl]
      have hxTrusted : isTrustedStratum inBugInj (lookupStratum env x) = true := hall x hxMem
      have hxSmug : isSmuggledStratum inBugInj (lookupStratum env x) = false := by
        unfold isSmuggledStratum
        rw [hxTrusted]
        rfl
      have hrest : ∀ id, memNat id rest = true → isTrustedStratum inBugInj (lookupStratum env id) = true := by
        intro id hid
        apply hall id
        simp only [memNat]
        cases Nat.beq x id with
        | true => rfl
        | false => exact hid
      simp only [countSmuggled, hxSmug, ih.mpr hrest]

/-! ### 4. Surgical Hoisting into Tier-1 `Spec/` Monotonically Cures Smuggling -/

theorem hoistDeclToTier1_preserves_typeDeps (target : Nat) (env : List DeclNode) (id : Nat) :
    lookupTypeDeps (hoistDeclToTier1 target env) id = lookupTypeDeps env id := by
  induction env with
  | nil => rfl
  | cons d ds ih =>
    simp only [hoistDeclToTier1, lookupTypeDeps]
    cases hdt : Nat.beq d.id target with
    | true =>
      cases Nat.beq d.id id with
      | true => rfl
      | false => exact ih
    | false =>
      cases Nat.beq d.id id with
      | true => rfl
      | false => exact ih

theorem hoistDeclToTier1_preserves_stmtClosure (target : Nat) (env : List DeclNode)
    (roots : List Nat) (fuel : Nat) :
    stmtClosure (hoistDeclToTier1 target env) roots fuel = stmtClosure env roots fuel := by
  induction fuel generalizing roots with
  | zero => rfl
  | succ k ih =>
    simp only [stmtClosure, expandStep]
    have hfm :
        roots.flatMap (lookupTypeDeps (hoistDeclToTier1 target env)) =
        roots.flatMap (lookupTypeDeps env) :=
      flatMap_eq_of_pointwise _ _ (hoistDeclToTier1_preserves_typeDeps target env) roots
    rw [hfm]
    exact ih (unionUnique (roots.flatMap (lookupTypeDeps env)) roots)

private theorem lookupStratum_hoist_smug_le (target : Nat) (env : List DeclNode)
    (inBugInj : Bool) (id : Nat) :
    (match isSmuggledStratum inBugInj (lookupStratum (hoistDeclToTier1 target env) id) with
     | true => 1
     | false => 0) ≤
    (match isSmuggledStratum inBugInj (lookupStratum env id) with
     | true => 1
     | false => 0) := by
  induction env with
  | nil => exact Nat.le_refl 0
  | cons d ds ih =>
    simp only [hoistDeclToTier1, lookupStratum]
    cases hdt : Nat.beq d.id target with
    | true =>
      cases hdi : Nat.beq d.id id with
      | true =>
        have ht : isSmuggledStratum inBugInj .tier1Spec = false := by
          cases inBugInj <;> rfl
        rw [ht]
        exact Nat.zero_le _
      | false => exact ih
    | false =>
      cases hdi : Nat.beq d.id id with
      | true => exact Nat.le_refl _
      | false => exact ih

theorem hoistDeclToTier1_le_countSmuggled (target : Nat) (env : List DeclNode)
    (inBugInj : Bool) (xs : List Nat) :
    countSmuggled (hoistDeclToTier1 target env) inBugInj xs ≤
      countSmuggled env inBugInj xs := by
  induction xs with
  | nil => exact Nat.le_refl 0
  | cons x rest ih =>
    simp only [countSmuggled]
    exact Nat.add_le_add (lookupStratum_hoist_smug_le target env inBugInj x) ih

/-! ### 5. Dual Anti-Goodhart Kernel & LOC TCB Inequalities -/

/-- Exact kernel statement-closure ratio dominance:
    `beta_kernel_ex_vendor = ownClos / ownEnv <= (ownClos + venClos) / (ownEnv + venClos) = beta_kernel_inclusive`
    whenever `ownClos <= ownEnv`. -/
theorem betaKernel_ex_le_inclusive (ownClos ownEnv venClos : Nat)
    (h : ownClos ≤ ownEnv) :
    ownClos * (ownEnv + venClos) ≤ (ownClos + venClos) * ownEnv := by
  rw [Nat.mul_add, Nat.add_mul]
  have h1 : ownClos * venClos ≤ venClos * ownEnv := by
    rw [Nat.mul_comm venClos ownEnv]
    exact Nat.mul_le_mul_right venClos h
  exact Nat.add_le_add_left h1 (ownClos * ownEnv)

/-- Exact LOC Anti-Goodhart dominance:
    adding vendored LOC `venLoc` to the denominator can only dilute `tier1Loc / (ownLoc + venLoc) <= tier1Loc / ownLoc`. -/
theorem betaLoc_inclusive_le_ex_vendor (tier1Loc ownLoc venLoc : Nat) :
    tier1Loc * ownLoc ≤ tier1Loc * (ownLoc + venLoc) :=
  Nat.mul_le_mul_left tier1Loc (Nat.le_add_right ownLoc venLoc)

/-! ### 6. Fail-Closed QED_LEAF Release Gate Soundness (`TC01-TC06`) -/

private theorem ble_eq_true_le {a b : Nat} (h : Nat.ble a b = true) : a ≤ b :=
  Nat.le_of_ble_eq_true h

theorem evalQedLeafGate_sound (inp : QedLeafInputs) (h : evalQedLeafGate inp = true) :
    1 ≤ inp.targetThms ∧
    inp.checkedThms = inp.targetThms ∧
    inp.missingThms = 0 ∧
    inp.axiomStubs = 0 ∧
    inp.incompleteCount = 0 ∧
    inp.forbiddenAxioms = 0 ∧
    inp.smuggledCount = 0 ∧
    1 ≤ inp.betaKernelDen ∧
    1 ≤ inp.betaCapDen ∧
    inp.betaKernelNum * inp.betaCapDen ≤ inp.betaCapNum * inp.betaKernelDen := by
  unfold evalQedLeafGate at h
  have h1 := Bool.and_eq_true_iff.mp h
  have h2 := Bool.and_eq_true_iff.mp h1.1
  have h3 := Bool.and_eq_true_iff.mp h2.1
  have h4 := Bool.and_eq_true_iff.mp h3.1
  have h5 := Bool.and_eq_true_iff.mp h4.1
  have h6 := Bool.and_eq_true_iff.mp h5.1
  have h7 := Bool.and_eq_true_iff.mp h6.1
  have h8 := Bool.and_eq_true_iff.mp h7.1
  have h9 := Bool.and_eq_true_iff.mp h8.1
  exact ⟨ble_eq_true_le h9.1,
         Nat.eq_of_beq_eq_true h9.2,
         Nat.eq_of_beq_eq_true h8.2,
         Nat.eq_of_beq_eq_true h7.2,
         Nat.eq_of_beq_eq_true h6.2,
         Nat.eq_of_beq_eq_true h5.2,
         Nat.eq_of_beq_eq_true h4.2,
         ble_eq_true_le h3.2,
         ble_eq_true_le h2.2,
         ble_eq_true_le h1.2⟩

private theorem evalQedLeafGate_false_of_contradiction (inp : QedLeafInputs)
    (hcontra : evalQedLeafGate inp = true → False) :
    evalQedLeafGate inp = false := by
  cases hg : evalQedLeafGate inp with
  | false => rfl
  | true => exact False.elim (hcontra hg)

theorem evalQedLeafGate_rejects_smuggle (inp : QedLeafInputs) (hsm : 1 ≤ inp.smuggledCount) :
    evalQedLeafGate inp = false := by
  apply evalQedLeafGate_false_of_contradiction
  intro hg
  have hs := (evalQedLeafGate_sound inp hg).2.2.2.2.2.2.1
  rw [hs] at hsm
  exact Nat.not_succ_le_zero 0 hsm

theorem evalQedLeafGate_rejects_axiom_stub (inp : QedLeafInputs) (hst : 1 ≤ inp.axiomStubs) :
    evalQedLeafGate inp = false := by
  apply evalQedLeafGate_false_of_contradiction
  intro hg
  have ha := (evalQedLeafGate_sound inp hg).2.2.2.1
  rw [ha] at hst
  exact Nat.not_succ_le_zero 0 hst

theorem evalQedLeafGate_rejects_incomplete (inp : QedLeafInputs) (hso : 1 ≤ inp.incompleteCount) :
    evalQedLeafGate inp = false := by
  apply evalQedLeafGate_false_of_contradiction
  intro hg
  have ha := (evalQedLeafGate_sound inp hg).2.2.2.2.1
  rw [ha] at hso
  exact Nat.not_succ_le_zero 0 hso

theorem evalQedLeafGate_rejects_forbidden_axiom (inp : QedLeafInputs)
    (hfa : 1 ≤ inp.forbiddenAxioms) :
    evalQedLeafGate inp = false := by
  apply evalQedLeafGate_false_of_contradiction
  intro hg
  have ha := (evalQedLeafGate_sound inp hg).2.2.2.2.2.1
  rw [ha] at hfa
  exact Nat.not_succ_le_zero 0 hfa

/-- Concrete end-to-end witness: a smuggled `Proofs.*` invariant fails the QED_LEAF gate,
    and hoisting it into Tier-1 `Spec/` preserves statement closure while clearing smuggling to 0. -/
theorem trustedClosure_concrete_witness :
    let envBefore : List DeclNode :=
      [ { id := 1, stratum := .tier1Spec, typeDeps := [2], proofDeps := [99] }
      , { id := 2, stratum := .smuggled,  typeDeps := [3], proofDeps := [88] }
      , { id := 3, stratum := .initKernel, typeDeps := [], proofDeps := [] } ]
    let envAfter := hoistDeclToTier1 2 envBefore
    let closBefore := stmtClosure envBefore [1] 3
    let closAfter := stmtClosure envAfter [1] 3
    closBefore = closAfter ∧
    countSmuggled envBefore false closBefore = 1 ∧
    countSmuggled envAfter false closAfter = 0 ∧
    evalQedLeafGate ⟨74, 74, 0, 0, 0, 0, 1, 172, 519, 1, 1⟩ = false ∧
    evalQedLeafGate ⟨74, 74, 0, 0, 0, 0, 0, 172, 519, 1, 1⟩ = true := by
  decide

end ConstellationCore.TrustedClosure
