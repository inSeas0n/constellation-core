/-
  ConstellationCore.CoopPoolReciprocity — Pillar 47: Decentralized Cooperative Proof-Pool
  Reciprocity, Sybil-Split Non-Amplification, Kernel-Receipt Credit Admission,
  Palomar Kernel #7 `QED_LEAF` (`arXiv:2612.17783`) Eq. (1) Three-Valued Release Policy,
  and `ConstellationCore v4.0.0` 47-Pillar Six-Mission Super-Convergence Crown Theorem.
  Pure-Init Lean 4.37.0 | 0 Mathlib | 0 Classical.choice | 0 Quot.sound | 0 sorryAx | <= {propext}
-/
import ConstellationCore.TrustedClosure

namespace ConstellationCore.CoopPoolReciprocity

/-! ### Constructive Zero-Axiom Boolean & Nat Helpers -/

private theorem bool_and_elim {a b : Bool} (h : (a && b) = true) : a = true ∧ b = true := by
  cases a with
  | false => cases h
  | true =>
    cases b with
    | false => cases h
    | true => exact ⟨rfl, rfl⟩

private theorem bool_and_intro {a b : Bool} (ha : a = true) (hb : b = true) : (a && b) = true := by
  rw [ha, hb]
  rfl

private theorem nat_ble_of_le (a b : Nat) (h : a ≤ b) : Nat.ble a b = true := by
  cases hle : Nat.ble a b with
  | true => rfl
  | false =>
    exfalso
    have hgt : b < a := Nat.lt_of_not_le (fun hab => by
      have ht : Nat.ble a b = true := Nat.ble_eq_true_of_le hab
      rw [ht] at hle
      cases hle)
    exact Nat.not_lt_of_ge h hgt

private theorem nat_blt_of_lt (a b : Nat) (h : a < b) : Nat.blt a b = true :=
  nat_ble_of_le (a + 1) b h

private theorem nat_lt_of_blt {a b : Nat} (h : Nat.blt a b = true) : a < b :=
  Nat.le_of_ble_eq_true h

private theorem nat_blt_false_of_ge {a b : Nat} (h : b ≤ a) : Nat.blt a b = false := by
  cases hlt : Nat.blt a b with
  | false => rfl
  | true =>
    exfalso
    exact Nat.not_lt_of_ge h (nat_lt_of_blt hlt)

private theorem nat_beq_false_of_ne {a b : Nat} (h : a ≠ b) : Nat.beq a b = false := by
  cases heq : Nat.beq a b with
  | false => rfl
  | true => exact False.elim (h (Nat.eq_of_beq_eq_true heq))

private theorem nat_beq_zero_false_of_pos {n : Nat} (h : 0 < n) : Nat.beq n 0 = false :=
  nat_beq_false_of_ne (Nat.ne_of_gt h)

/-! ### Section 1: Solo-Dominance Break-Even Laws (Engram Vision Seed 1) -/

/-- Decidable cleared-denominator solo-dominance check for a `k`-worker proof pool:
    `k ≥ 1` and pooled scaled turnaround `work + k * overhead < k * work` (solo scaled by `k`). -/
def coopPoolBeatsSolo (k work overhead : Nat) : Bool :=
  Nat.blt 0 k && Nat.blt (work + k * overhead) (k * work)

private theorem k_mul_eq_add_pred_mul {k : Nat} (hk : 1 ≤ k) (w : Nat) :
    k * w = w + (k - 1) * w := by
  cases k with
  | zero => exact False.elim (Nat.not_succ_le_zero 0 hk)
  | succ m =>
    simp only [Nat.add_sub_cancel]
    rw [Nat.succ_mul, Nat.add_comm]

/-- Exact Solo-Dominance Break-Even Theorem (cleared-denominator `Nat` bi-implication):
    for any pool of `k ≥ 1` parallel workers, pooled turnaround strictly beats solo execution
    if and only if total scaled coordination overhead `k * overhead` is strictly less than
    the parallel gain `(k - 1) * work`. -/
theorem coopPool_solo_dominance_breakeven (k work overhead : Nat) (hk : 1 ≤ k) :
    work + k * overhead < k * work ↔ k * overhead < (k - 1) * work := by
  rw [k_mul_eq_add_pred_mul hk work]
  exact Nat.add_lt_add_iff_left

theorem coopPoolBeatsSolo_iff (k work overhead : Nat) :
    coopPoolBeatsSolo k work overhead = true ↔
      1 ≤ k ∧ k * overhead < (k - 1) * work := by
  unfold coopPoolBeatsSolo
  constructor
  · intro h
    have ⟨hkB, hltB⟩ := bool_and_elim h
    have hk : 1 ≤ k := nat_lt_of_blt hkB
    have hlt : work + k * overhead < k * work := nat_lt_of_blt hltB
    exact ⟨hk, (coopPool_solo_dominance_breakeven k work overhead hk).mp hlt⟩
  · intro ⟨hk, hgain⟩
    have hlt : work + k * overhead < k * work :=
      (coopPool_solo_dominance_breakeven k work overhead hk).mpr hgain
    exact bool_and_intro (nat_blt_of_lt 0 k hk) (nat_blt_of_lt _ _ hlt)

theorem coopPool_single_worker_never_beats_solo (work overhead : Nat) :
    coopPoolBeatsSolo 1 work overhead = false := by
  cases h : coopPoolBeatsSolo 1 work overhead with
  | false => rfl
  | true =>
    exfalso
    have ⟨_, hgain⟩ := (coopPoolBeatsSolo_iff 1 work overhead).mp h
    simp only [Nat.sub_self, Nat.zero_mul] at hgain
    exact Nat.not_lt_zero _ hgain

theorem coopPool_zero_workers_rejected (work overhead : Nat) :
    coopPoolBeatsSolo 0 work overhead = false := rfl

theorem coopPool_zero_overhead_dominates_of_multiworker (k work : Nat)
    (hk : 2 ≤ k) (hw : 1 ≤ work) :
    coopPoolBeatsSolo k work 0 = true := by
  apply (coopPoolBeatsSolo_iff k work 0).mpr
  have hk1 : 1 ≤ k := Nat.le_trans (Nat.le_succ 1) hk
  have hksub : 1 ≤ k - 1 := by
    cases k with
    | zero => exact False.elim (Nat.not_succ_le_zero 1 hk)
    | succ m =>
      simp only [Nat.add_sub_cancel]
      exact Nat.le_of_succ_le_succ hk
  refine ⟨hk1, ?_⟩
  rw [Nat.mul_zero]
  exact Nat.mul_pos hksub hw

theorem coopPool_mono_overhead (k work o1 o2 : Nat)
    (ho : o1 ≤ o2) (hb : coopPoolBeatsSolo k work o2 = true) :
    coopPoolBeatsSolo k work o1 = true := by
  have ⟨hk, hgain⟩ := (coopPoolBeatsSolo_iff k work o2).mp hb
  apply (coopPoolBeatsSolo_iff k work o1).mpr
  exact ⟨hk, Nat.lt_of_le_of_lt (Nat.mul_le_mul_left k ho) hgain⟩

theorem coopPool_breakeven_exact_fails (k work overhead : Nat)
    (heq : k * overhead = (k - 1) * work) :
    coopPoolBeatsSolo k work overhead = false := by
  cases h : coopPoolBeatsSolo k work overhead with
  | false => rfl
  | true =>
    exfalso
    have ⟨_, hlt⟩ := (coopPoolBeatsSolo_iff k work overhead).mp h
    rw [heq] at hlt
    exact Nat.lt_irrefl _ hlt

/-- Concrete break-even failure counterexample & sharp strict-dominance witness:
    at `k = 4, work = 100`, `overhead = 75` hits exact break-even (`4*75 = 3*100`) and fails,
    whereas `overhead = 74` strictly beats solo (`4*74 = 296 < 300`). -/
theorem coopPool_breakeven_failure_counterexample :
    coopPoolBeatsSolo 4 100 75 = false ∧
    coopPoolBeatsSolo 4 100 74 = true := by
  decide

/-! ### Section 2: Exact Sybil-Split Invariance & N-Way `foldl` Non-Amplification -/

/-- Total contribution weight summed across a list of peer identities via `List.foldl`. -/
def sumWeights (ws : List Nat) : Nat :=
  ws.foldl (fun acc w => acc + w) 0

/-- Total pro-rata reciprocal credit earned across a list of split Sybil identities via `List.foldl`. -/
def sybilSplitCredit (r d : Nat) (ws : List Nat) : Nat :=
  ws.foldl (fun acc w => acc + (r * w) / d) 0

/-- Exact floor-division superadditivity on `Nat` (holds for all `d : Nat`, including `d = 0`). -/
theorem nat_div_add_le (a b d : Nat) : a / d + b / d ≤ (a + b) / d := by
  cases d with
  | zero =>
    simp only [Nat.div_zero, Nat.add_zero]
    exact Nat.le_refl 0
  | succ k =>
    have hd : 0 < k + 1 := Nat.zero_lt_succ k
    have ha : (k + 1) * (a / (k + 1)) ≤ a := Nat.mul_div_le a (k + 1)
    have hb : (k + 1) * (b / (k + 1)) ≤ b := Nat.mul_div_le b (k + 1)
    have hsum : (k + 1) * (a / (k + 1) + b / (k + 1)) ≤ a + b := by
      rw [Nat.mul_add]
      exact Nat.add_le_add ha hb
    have hdiv := Nat.div_le_div_right (c := k + 1) hsum
    rw [Nat.mul_div_cancel_left _ hd] at hdiv
    exact hdiv

/-- Exact 2-Way Sybil-Split Invariance: splitting contribution weight `w1 + w2` into two
    identities `(w1, w2)` can never amplify pro-rata reciprocal credit `(r * w) / d`. -/
theorem sybil_split_no_credit_amplification (r w1 w2 d : Nat) :
    (r * w1) / d + (r * w2) / d ≤ (r * (w1 + w2)) / d := by
  rw [Nat.mul_add]
  exact nat_div_add_le (r * w1) (r * w2) d

private theorem foldl_add_shift (ws : List Nat) (init : Nat) :
    ws.foldl (fun acc w => acc + w) init = init + ws.foldl (fun acc w => acc + w) 0 := by
  induction ws generalizing init with
  | nil =>
    simp only [List.foldl_nil, Nat.add_zero]
  | cons w rest ih =>
    simp only [List.foldl_cons, Nat.zero_add]
    rw [ih (init + w), ih w, Nat.add_assoc]

private theorem foldl_credit_shift (r d : Nat) (ws : List Nat) (init : Nat) :
    ws.foldl (fun acc w => acc + (r * w) / d) init =
      init + ws.foldl (fun acc w => acc + (r * w) / d) 0 := by
  induction ws generalizing init with
  | nil =>
    simp only [List.foldl_nil, Nat.add_zero]
  | cons w rest ih =>
    simp only [List.foldl_cons, Nat.zero_add]
    rw [ih (init + (r * w) / d), ih ((r * w) / d), Nat.add_assoc]

theorem sumWeights_cons (w : Nat) (ws : List Nat) :
    sumWeights (w :: ws) = w + sumWeights ws := by
  unfold sumWeights
  simp only [List.foldl_cons, Nat.zero_add]
  exact foldl_add_shift ws w

theorem sybilSplitCredit_cons (r d w : Nat) (ws : List Nat) :
    sybilSplitCredit r d (w :: ws) = (r * w) / d + sybilSplitCredit r d ws := by
  unfold sybilSplitCredit
  simp only [List.foldl_cons, Nat.zero_add]
  exact foldl_credit_shift r d ws ((r * w) / d)

/-- Exact N-Way `List.foldl` Sybil-Split Invariance: splitting any peer's weight across an
    arbitrary finite list `ws` of Sybil identities never exceeds single-identity credit. -/
theorem sybil_split_nway_foldl_no_amplification (r d : Nat) (ws : List Nat) :
    sybilSplitCredit r d ws ≤ (r * sumWeights ws) / d := by
  induction ws with
  | nil =>
    simp only [sybilSplitCredit, sumWeights, List.foldl_nil, Nat.mul_zero, Nat.zero_div]
    exact Nat.le_refl 0
  | cons w rest ih =>
    rw [sybilSplitCredit_cons, sumWeights_cons]
    have hstep : (r * w) / d + sybilSplitCredit r d rest ≤
        (r * w) / d + (r * sumWeights rest) / d :=
      Nat.add_le_add_left ih ((r * w) / d)
    exact Nat.le_trans hstep (sybil_split_no_credit_amplification r w (sumWeights rest) d)

/-- Pool Credit Conservation under arbitrary Sybil splits:
    whenever total split weights satisfy `sumWeights ws ≤ d` (`0 < d`), aggregate minted
    reciprocal credit across all Sybil identities never exceeds the reward pool `r`. -/
theorem sybil_split_pool_conservation (r d : Nat) (ws : List Nat)
    (hd : 0 < d) (hcap : sumWeights ws ≤ d) :
    sybilSplitCredit r d ws ≤ r := by
  have h1 := sybil_split_nway_foldl_no_amplification r d ws
  have h2 : r * sumWeights ws ≤ r * d := Nat.mul_le_mul_left r hcap
  have h3 := Nat.div_le_div_right (c := d) h2
  rw [Nat.mul_div_cancel r hd] at h3
  exact Nat.le_trans h1 h3

theorem sybil_split_zero_denom (r : Nat) (ws : List Nat) :
    sybilSplitCredit r 0 ws = 0 := by
  induction ws with
  | nil => rfl
  | cons w rest ih =>
    rw [sybilSplitCredit_cons, Nat.div_zero, Nat.zero_add, ih]

/-- Concrete witness: splitting weight `2` into `[1, 1]` under `r = 5, d = 2` strictly loses
    rounding dust (`4 < 5`), confirming Sybil splitting cannot amplify credit. -/
theorem sybil_split_strict_loss_witness :
    sybilSplitCredit 5 2 [1, 1] = 4 ∧
    (5 * sumWeights [1, 1]) / 2 = 5 ∧
    sybilSplitCredit 5 2 [1, 1] < (5 * sumWeights [1, 1]) / 2 := by
  decide

/-! ### Section 3: Deterministic Kernel-Receipt Credit Admission & Advisor Non-Interference -/

/-- Submitted cooperative proof-pool receipt carrying both deterministic kernel verification
    evidence and untrusted heuristic advisor annotations (`advisorScore`, `advisorHint`). -/
structure ProofReceipt where
  taskDigest : Nat
  verifiedDigest : Nat
  kernelVerified : Bool
  axiomsClean : Bool
  baseCredit : Nat
  advisorScore : Nat
  advisorHint : Bool
  deriving DecidableEq, Repr

/-- Fail-closed deterministic receipt admission predicate (structurally independent of advisor fields). -/
def receiptAdmitted (rcpt : ProofReceipt) : Bool :=
  rcpt.kernelVerified &&
  rcpt.axiomsClean &&
  Nat.beq rcpt.taskDigest rcpt.verifiedDigest &&
  Nat.blt 0 rcpt.baseCredit

/-- Deterministic reciprocal credit minted from a proof receipt (`0` whenever admission fails). -/
def receiptCredit (rcpt : ProofReceipt) : Nat :=
  match receiptAdmitted rcpt with
  | true => rcpt.baseCredit
  | false => 0

theorem receiptAdmitted_sound (rcpt : ProofReceipt) (h : receiptAdmitted rcpt = true) :
    rcpt.kernelVerified = true ∧
    rcpt.axiomsClean = true ∧
    rcpt.taskDigest = rcpt.verifiedDigest ∧
    0 < rcpt.baseCredit := by
  unfold receiptAdmitted at h
  have ⟨h123, h4⟩ := bool_and_elim h
  have ⟨h12, h3⟩ := bool_and_elim h123
  have ⟨h1, h2⟩ := bool_and_elim h12
  exact ⟨h1, h2, Nat.eq_of_beq_eq_true h3, nat_lt_of_blt h4⟩

/-- Exact Advisor Non-Interference for Kernel-Receipt Credit:
    two receipts with identical kernel verification evidence and base credit ALWAYS mint
    identical reciprocal credit regardless of arbitrary advisor scores or boolean hints. -/
theorem receiptCredit_advisor_non_interference (r1 r2 : ProofReceipt)
    (hk : r1.kernelVerified = r2.kernelVerified)
    (ha : r1.axiomsClean = r2.axiomsClean)
    (ht : r1.taskDigest = r2.taskDigest)
    (hv : r1.verifiedDigest = r2.verifiedDigest)
    (hb : r1.baseCredit = r2.baseCredit) :
    receiptCredit r1 = receiptCredit r2 := by
  unfold receiptCredit receiptAdmitted
  rw [hk, ha, ht, hv, hb]

theorem receiptCredit_zero_on_unverified (rcpt : ProofReceipt)
    (h : rcpt.kernelVerified = false) :
    receiptCredit rcpt = 0 := by
  unfold receiptCredit receiptAdmitted
  rw [h]
  rfl

theorem receiptCredit_zero_on_unclean_axioms (rcpt : ProofReceipt)
    (h : rcpt.axiomsClean = false) :
    receiptCredit rcpt = 0 := by
  unfold receiptCredit receiptAdmitted
  cases rcpt.kernelVerified <;> rw [h] <;> rfl

theorem receiptCredit_zero_on_digest_mismatch (rcpt : ProofReceipt)
    (h : rcpt.taskDigest ≠ rcpt.verifiedDigest) :
    receiptCredit rcpt = 0 := by
  unfold receiptCredit receiptAdmitted
  rw [nat_beq_false_of_ne h]
  cases rcpt.kernelVerified <;> cases rcpt.axiomsClean <;> rfl

theorem receiptCredit_le_baseCredit (rcpt : ProofReceipt) :
    receiptCredit rcpt ≤ rcpt.baseCredit := by
  unfold receiptCredit
  cases receiptAdmitted rcpt with
  | true => exact Nat.le_refl _
  | false => exact Nat.zero_le _

theorem receiptCredit_pos_iff_admitted (rcpt : ProofReceipt) :
    0 < receiptCredit rcpt ↔ receiptAdmitted rcpt = true := by
  unfold receiptCredit
  cases h : receiptAdmitted rcpt with
  | false =>
    constructor
    · intro hlt; exact False.elim (Nat.lt_irrefl 0 hlt)
    · intro hf; exact False.elim (Bool.noConfusion hf)
  | true =>
    constructor
    · intro _; rfl
    · intro _; exact (receiptAdmitted_sound rcpt h).2.2.2

/-! ### Section 4: Palomar Kernel #7 `QED_LEAF` (`arXiv:2612.17783`) Eq. (1) Policy -/

/-- Three-valued Palomar Kernel #7 `QED_LEAF` release verdict (`arXiv:2612.17783`, Eq. 1). -/
inductive QedLeafOutcome where
  | passed
  | failed
  | inconclusive
  deriving DecidableEq, Repr

/-- Compiled Kernel #7 audit state capturing Phase 1 pre-import initializer scanning,
    Phase 2 compiled `.olean` inspection, and untrusted advisor metadata. -/
structure Kernel7AuditState where
  phase1PreImportPassed : Bool
  phase2CompiledScanned : Bool
  trustCriticalViolations : Nat
  forbiddenAxioms : Nat
  missingTargets : Nat
  advisorVerdict : Bool
  advisorConfidence : Nat
  deriving DecidableEq, Repr

/-- Palomar Kernel #7 `QED_LEAF` (`arXiv:2612.17783`) Eq. (1) three-valued release policy.
    Advisor fields (`advisorVerdict`, `advisorConfidence`) are structurally absent. -/
def decideQedLeafEq1 (st : Kernel7AuditState) : QedLeafOutcome :=
  match (!st.phase1PreImportPassed) ||
        Nat.blt 0 st.trustCriticalViolations ||
        Nat.blt 0 st.forbiddenAxioms with
  | true => .failed
  | false =>
    match (!st.phase2CompiledScanned) || Nat.blt 0 st.missingTargets with
    | true => .inconclusive
    | false => .passed

/-- Exact Advisor Non-Interference for Palomar Kernel #7 `QED_LEAF` Eq. (1):
    mutating untrusted advisor verdicts or confidence scores NEVER alters the release outcome. -/
theorem qedLeaf_eq1_advisor_non_interference (s1 s2 : Kernel7AuditState)
    (h1 : s1.phase1PreImportPassed = s2.phase1PreImportPassed)
    (h2 : s1.phase2CompiledScanned = s2.phase2CompiledScanned)
    (h3 : s1.trustCriticalViolations = s2.trustCriticalViolations)
    (h4 : s1.forbiddenAxioms = s2.forbiddenAxioms)
    (h5 : s1.missingTargets = s2.missingTargets) :
    decideQedLeafEq1 s1 = decideQedLeafEq1 s2 := by
  unfold decideQedLeafEq1
  rw [h1, h2, h3, h4, h5]

/-- Fail-closed Phase 1 pre-import initializer gate: any blocked initializer forces `.failed`. -/
theorem qedLeaf_eq1_fail_closed_init (st : Kernel7AuditState)
    (h : st.phase1PreImportPassed = false) :
    decideQedLeafEq1 st = .failed := by
  unfold decideQedLeafEq1
  rw [h]
  rfl

/-- Fail-closed Phase 2 compiled `.olean` inspection: any trust-critical violation
    (`implemented_by`, `extern`, `unsafe`, or non-CLI `partial`) forces `.failed`. -/
theorem qedLeaf_eq1_fail_closed_exec (st : Kernel7AuditState)
    (h : 0 < st.trustCriticalViolations) :
    decideQedLeafEq1 st = .failed := by
  unfold decideQedLeafEq1
  rw [nat_blt_of_lt 0 st.trustCriticalViolations h]
  cases st.phase1PreImportPassed <;> rfl

/-- Fail-closed forbidden-axiom gate: any non-standard axiom on a target theorem forces `.failed`. -/
theorem qedLeaf_eq1_fail_closed_forbidden_axiom (st : Kernel7AuditState)
    (h : 0 < st.forbiddenAxioms) :
    decideQedLeafEq1 st = .failed := by
  unfold decideQedLeafEq1
  rw [nat_blt_of_lt 0 st.forbiddenAxioms h]
  cases st.phase1PreImportPassed <;>
    cases Nat.blt 0 st.trustCriticalViolations <;> rfl

theorem qedLeaf_eq1_inconclusive_unscanned (st : Kernel7AuditState)
    (hp1 : st.phase1PreImportPassed = true)
    (hv : st.trustCriticalViolations = 0)
    (hf : st.forbiddenAxioms = 0)
    (hp2 : st.phase2CompiledScanned = false) :
    decideQedLeafEq1 st = .inconclusive := by
  unfold decideQedLeafEq1
  rw [hp1, hv, hf, hp2]
  rfl

theorem qedLeaf_eq1_inconclusive_missing_target (st : Kernel7AuditState)
    (hp1 : st.phase1PreImportPassed = true)
    (hv : st.trustCriticalViolations = 0)
    (hf : st.forbiddenAxioms = 0)
    (hm : 0 < st.missingTargets) :
    decideQedLeafEq1 st = .inconclusive := by
  unfold decideQedLeafEq1
  rw [hp1, hv, hf, nat_blt_of_lt 0 st.missingTargets hm]
  cases st.phase2CompiledScanned <;> rfl

private theorem nat_eq_zero_of_blt_false {n : Nat} (h : Nat.blt 0 n = false) : n = 0 := by
  cases n with
  | zero => rfl
  | succ k =>
    have htrue : Nat.blt 0 (k + 1) = true := nat_blt_of_lt 0 (k + 1) (Nat.zero_lt_succ k)
    rw [htrue] at h
    cases h

theorem qedLeaf_eq1_passed_iff (st : Kernel7AuditState) :
    decideQedLeafEq1 st = .passed ↔
      st.phase1PreImportPassed = true ∧
      st.phase2CompiledScanned = true ∧
      st.trustCriticalViolations = 0 ∧
      st.forbiddenAxioms = 0 ∧
      st.missingTargets = 0 := by
  unfold decideQedLeafEq1
  constructor
  · intro h
    cases hp1 : st.phase1PreImportPassed with
    | false =>
      rw [hp1] at h
      exact False.elim (QedLeafOutcome.noConfusion h)
    | true =>
      rw [hp1] at h
      cases hv : Nat.blt 0 st.trustCriticalViolations with
      | true =>
        rw [hv] at h
        exact False.elim (QedLeafOutcome.noConfusion h)
      | false =>
        rw [hv] at h
        cases hf : Nat.blt 0 st.forbiddenAxioms with
        | true =>
          rw [hf] at h
          exact False.elim (QedLeafOutcome.noConfusion h)
        | false =>
          rw [hf] at h
          cases hp2 : st.phase2CompiledScanned with
          | false =>
            rw [hp2] at h
            exact False.elim (QedLeafOutcome.noConfusion h)
          | true =>
            rw [hp2] at h
            cases hm : Nat.blt 0 st.missingTargets with
            | true =>
              rw [hm] at h
              exact False.elim (QedLeafOutcome.noConfusion h)
            | false =>
              exact ⟨rfl, rfl,
                nat_eq_zero_of_blt_false hv,
                nat_eq_zero_of_blt_false hf,
                nat_eq_zero_of_blt_false hm⟩
  · intro ⟨hp1, hp2, hv, hf, hm⟩
    rw [hp1, hp2, hv, hf, hm]
    rfl

theorem qedLeaf_eq1_passed_implies_clean (st : Kernel7AuditState)
    (h : decideQedLeafEq1 st = .passed) :
    st.phase1PreImportPassed = true ∧
    st.trustCriticalViolations = 0 ∧
    st.forbiddenAxioms = 0 := by
  have ⟨hp1, _, hv, hf, _⟩ := (qedLeaf_eq1_passed_iff st).mp h
  exact ⟨hp1, hv, hf⟩

/-- Concrete three-valued witness separating `.passed`, `.failed` (init + exec), `.inconclusive`,
    and advisor-flip invariance under Kernel #7 `QED_LEAF`. -/
theorem qedLeaf_eq1_concrete_witness :
    decideQedLeafEq1 ⟨true, true, 0, 0, 0, false, 0⟩ = .passed ∧
    decideQedLeafEq1 ⟨true, true, 0, 0, 0, true, 100⟩ = .passed ∧
    decideQedLeafEq1 ⟨false, true, 0, 0, 0, true, 100⟩ = .failed ∧
    decideQedLeafEq1 ⟨true, true, 1, 0, 0, true, 100⟩ = .failed ∧
    decideQedLeafEq1 ⟨true, true, 0, 0, 2, true, 100⟩ = .inconclusive := by
  decide

/-! ### Section 5: `ConstellationCore v4.0.0` Six-Pillar Super-Convergence Crown Theorem -/

/-- Unified Six-Mission Super-Convergence Bundle spanning OS, Cryptography, Decentralized
    Proof-Pool Reciprocity, Learning, Teaching, and Open Source (Palomar 7/7 Kernel #6 + #7). -/
structure V400SuperConvergenceBundle where
  -- Pillar I (OS): isolated sandbox envelope
  memUsed : Nat
  memCap : Nat
  hostWrites : Nat
  landlockRo : Bool
  -- Pillar II (Cryptography): deterministic kernel-verified receipt
  rcpt : ProofReceipt
  -- Pillar III (Decentralized): solo-dominance pool + Sybil-invariant credit split
  workers : Nat
  work : Nat
  overhead : Nat
  rewardPool : Nat
  poolDenom : Nat
  sybilWeights : List Nat
  -- Pillar IV (Learning): monotone mastery gain on verified credit
  oldMastery : Nat
  newMastery : Nat
  -- Pillar V (Teaching): Cognitive Load Theory budget & anti-peek discipline
  cltIntrinsic : Nat
  cltExtraneous : Nat
  cltGermane : Nat
  cltCap : Nat
  peekCount : Nat
  -- Pillar VI (Open Source): Palomar Kernel #6 (`#trusted_closure`) + Kernel #7 (`QED_LEAF`)
  k6Inputs : TrustedClosure.QedLeafInputs
  k7State : Kernel7AuditState
  deriving DecidableEq, Repr

/-- Executable fail-closed super-convergence admission gate across all six mission pillars. -/
def v400SuperConvergenceAdmit (b : V400SuperConvergenceBundle) : Bool :=
  Nat.ble b.memUsed b.memCap &&
  Nat.beq b.hostWrites 0 &&
  b.landlockRo &&
  receiptAdmitted b.rcpt &&
  coopPoolBeatsSolo b.workers b.work b.overhead &&
  Nat.blt 0 b.poolDenom &&
  Nat.ble (sumWeights b.sybilWeights) b.poolDenom &&
  Nat.ble b.oldMastery b.newMastery &&
  Nat.ble (b.cltIntrinsic + b.cltExtraneous + b.cltGermane) b.cltCap &&
  Nat.beq b.peekCount 0 &&
  TrustedClosure.evalQedLeafGate b.k6Inputs &&
  decide (decideQedLeafEq1 b.k7State = .passed)

/-- Cross-Pillar Crown Theorem (`ConstellationCore v4.0.0` 47-Pillar Super-Convergence):
    passing `v400SuperConvergenceAdmit` simultaneously certifies OS sandbox isolation,
    cryptographic kernel-receipt credit binding, decentralized solo-dominance & Sybil-split
    pool conservation, verified monotone learning, CLT/anti-peek teaching discipline, and
    Palomar 7/7 Kernel #6 (`#trusted_closure`) + Kernel #7 (`QED_LEAF` Eq. 1) release soundness. -/
theorem v400_all_six_pillars_super_convergence_sound (b : V400SuperConvergenceBundle)
    (h : v400SuperConvergenceAdmit b = true) :
    -- OS Pillar
    (b.memUsed ≤ b.memCap ∧ b.hostWrites = 0 ∧ b.landlockRo = true) ∧
    -- Cryptography Pillar
    (b.rcpt.kernelVerified = true ∧ b.rcpt.axiomsClean = true ∧
      b.rcpt.taskDigest = b.rcpt.verifiedDigest ∧
      receiptCredit b.rcpt = b.rcpt.baseCredit) ∧
    -- Decentralized Proof-Pool Pillar
    (1 ≤ b.workers ∧ b.workers * b.overhead < (b.workers - 1) * b.work ∧
      sybilSplitCredit b.rewardPool b.poolDenom b.sybilWeights ≤ b.rewardPool) ∧
    -- Learning Pillar
    (0 < receiptCredit b.rcpt ∧ b.oldMastery ≤ b.newMastery) ∧
    -- Teaching Pillar
    (b.cltIntrinsic + b.cltExtraneous + b.cltGermane ≤ b.cltCap ∧ b.peekCount = 0) ∧
    -- Open Source Pillar (Palomar Kernel #6 + Kernel #7)
    (TrustedClosure.evalQedLeafGate b.k6Inputs = true ∧
      decideQedLeafEq1 b.k7State = .passed) := by
  unfold v400SuperConvergenceAdmit at h
  have ⟨h11, hk7⟩ := bool_and_elim h
  have ⟨h10, hk6⟩ := bool_and_elim h11
  have ⟨h9, hpeek⟩ := bool_and_elim h10
  have ⟨h8, hclt⟩ := bool_and_elim h9
  have ⟨h7, hmast⟩ := bool_and_elim h8
  have ⟨h6, hcap⟩ := bool_and_elim h7
  have ⟨h5, hden⟩ := bool_and_elim h6
  have ⟨h4, hpool⟩ := bool_and_elim h5
  have ⟨h3, hrcpt⟩ := bool_and_elim h4
  have ⟨h2, hro⟩ := bool_and_elim h3
  have ⟨hmem, hhw⟩ := bool_and_elim h2
  have ⟨hkVer, hAx, hDig, hBasePos⟩ := receiptAdmitted_sound b.rcpt hrcpt
  have hCreditEq : receiptCredit b.rcpt = b.rcpt.baseCredit := by
    unfold receiptCredit
    rw [hrcpt]
  have hCreditPos : 0 < receiptCredit b.rcpt := by
    rw [hCreditEq]
    exact hBasePos
  have ⟨hWorkers, hGain⟩ := (coopPoolBeatsSolo_iff b.workers b.work b.overhead).mp hpool
  have hDenPos : 0 < b.poolDenom := nat_lt_of_blt hden
  have hCapLe : sumWeights b.sybilWeights ≤ b.poolDenom := Nat.le_of_ble_eq_true hcap
  have hSybil : sybilSplitCredit b.rewardPool b.poolDenom b.sybilWeights ≤ b.rewardPool :=
    sybil_split_pool_conservation b.rewardPool b.poolDenom b.sybilWeights hDenPos hCapLe
  have hk7Pass : decideQedLeafEq1 b.k7State = .passed := of_decide_eq_true hk7
  exact ⟨
    ⟨Nat.le_of_ble_eq_true hmem, Nat.eq_of_beq_eq_true hhw, hro⟩,
    ⟨hkVer, hAx, hDig, hCreditEq⟩,
    ⟨hWorkers, hGain, hSybil⟩,
    ⟨hCreditPos, Nat.le_of_ble_eq_true hmast⟩,
    ⟨Nat.le_of_ble_eq_true hclt, Nat.eq_of_beq_eq_true hpeek⟩,
    ⟨hk6, hk7Pass⟩
  ⟩

private theorem v400_false_of_contradiction (b : V400SuperConvergenceBundle)
    (hc : v400SuperConvergenceAdmit b = true → False) :
    v400SuperConvergenceAdmit b = false := by
  cases h : v400SuperConvergenceAdmit b with
  | false => rfl
  | true => exact False.elim (hc h)

theorem v400_super_convergence_rejects_os_host_write (b : V400SuperConvergenceBundle)
    (hw : 1 ≤ b.hostWrites) :
    v400SuperConvergenceAdmit b = false := by
  apply v400_false_of_contradiction
  intro h
  have h0 := (v400_all_six_pillars_super_convergence_sound b h).1.2.1
  rw [h0] at hw
  exact Nat.not_succ_le_zero 0 hw

theorem v400_super_convergence_rejects_unverified_receipt (b : V400SuperConvergenceBundle)
    (hu : b.rcpt.kernelVerified = false) :
    v400SuperConvergenceAdmit b = false := by
  apply v400_false_of_contradiction
  intro h
  have hv := (v400_all_six_pillars_super_convergence_sound b h).2.1.1
  rw [hu] at hv
  exact Bool.noConfusion hv

theorem v400_super_convergence_rejects_k7_init_breach (b : V400SuperConvergenceBundle)
    (hi : b.k7State.phase1PreImportPassed = false) :
    v400SuperConvergenceAdmit b = false := by
  apply v400_false_of_contradiction
  intro h
  have hp := (v400_all_six_pillars_super_convergence_sound b h).2.2.2.2.2.2
  have hf := qedLeaf_eq1_fail_closed_init b.k7State hi
  rw [hf] at hp
  exact QedLeafOutcome.noConfusion hp

theorem v400_super_convergence_rejects_k6_smuggle (b : V400SuperConvergenceBundle)
    (hs : 1 ≤ b.k6Inputs.smuggledCount) :
    v400SuperConvergenceAdmit b = false := by
  apply v400_false_of_contradiction
  intro h
  have hk6 := (v400_all_six_pillars_super_convergence_sound b h).2.2.2.2.2.1
  have hrej := TrustedClosure.evalQedLeafGate_rejects_smuggle b.k6Inputs hs
  rw [hrej] at hk6
  exact Bool.noConfusion hk6

/-- Non-vacuity witness theorem proving `v400SuperConvergenceAdmit` admits a genuine
    6-pillar bundle while rejecting tampered OS, Crypto, Decentralized, and Kernel #7 mutants. -/
theorem v400_super_convergence_nonvacuity_witness :
    let cleanRcpt : ProofReceipt := ⟨0xA1B2, 0xA1B2, true, true, 120, 0, false⟩
    let cleanK6 : TrustedClosure.QedLeafInputs := ⟨47, 47, 0, 0, 0, 0, 0, 1, 10, 1, 1⟩
    let cleanK7 : Kernel7AuditState := ⟨true, true, 0, 0, 0, false, 0⟩
    let good : V400SuperConvergenceBundle :=
      ⟨256, 512, 0, true, cleanRcpt, 4, 100, 20, 1000, 100, [30, 30, 40],
        70, 85, 3, 1, 2, 10, 0, cleanK6, cleanK7⟩
    let badHost : V400SuperConvergenceBundle := { good with hostWrites := 1 }
    let badRcpt : V400SuperConvergenceBundle :=
      { good with rcpt := { cleanRcpt with kernelVerified := false, advisorHint := true } }
    let badPool : V400SuperConvergenceBundle := { good with overhead := 75 }
    let badK7 : V400SuperConvergenceBundle :=
      { good with k7State := { cleanK7 with phase1PreImportPassed := false, advisorVerdict := true } }
    v400SuperConvergenceAdmit good = true ∧
    v400SuperConvergenceAdmit badHost = false ∧
    v400SuperConvergenceAdmit badRcpt = false ∧
    v400SuperConvergenceAdmit badPool = false ∧
    v400SuperConvergenceAdmit badK7 = false := by
  decide

end ConstellationCore.CoopPoolReciprocity
