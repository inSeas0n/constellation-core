/-
  ConstellationCore.VeriWorldControl — Pillar 47: Six-Pillar World-Model Control &
  Trusted-Closure Cross-Canon Synthesis
  Pure-Init Lean 4.37.0 | 0 Mathlib | 0 Classical.choice | 0 Quot.sound | 0 sorryAx | <= {propext}

  Ports the complete verified Pure-Init specification and all 48 zero-choice theorems from
  VeriWorldControl across all 6 core mission pillars (OS capability attenuation & rollback,
  PQ-PCS chunked ML-KEM healing, PQC C2SP TLog & 2f+1 BFT witness quorum intersection,
  CLS-RSI fast-wake non-regression & slow-sleep MDL contraction, Lean world-model error
  diagnosis & zero-leakage ZPD, and reproducible C3/A OSS provenance), plus a cross-canon
  composition theorem bridging `ConstellationCore.TrustedClosure` (Palomar Kernel #6) with
  `ConstellationCore.VeriWorldControl`.
-/
import ConstellationCore.TrustedClosure

namespace ConstellationCore.VeriWorldControl

-- ============================================================================
-- Zero-Choice Constructive Bitmask Primitives (+2 Structural Recursion, 0 Axioms)
-- ============================================================================

def parityNat : Nat → Bool
  | 0 => false
  | 1 => true
  | n + 2 => parityNat n

def halfNat : Nat → Nat
  | 0 => 0
  | 1 => 0
  | n + 2 => halfNat n + 1

def bitAndFuel : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | fuel + 1, a, b =>
      let lo := if parityNat a && parityNat b then 1 else 0
      lo + 2 * bitAndFuel fuel (halfNat a) (halfNat b)

def bitOrFuel : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | fuel + 1, a, b =>
      let lo := if parityNat a || parityNat b then 1 else 0
      lo + 2 * bitOrFuel fuel (halfNat a) (halfNat b)

def bitAnd16 (a b : Nat) : Nat := bitAndFuel 16 a b
def bitOr16 (a b : Nat) : Nat := bitOrFuel 16 a b

def bitAt : Nat → Nat → Bool
  | x, 0 => parityNat x
  | x, i + 1 => bitAt (halfNat x) i

-- ============================================================================
-- Pillar 1: OS — Rewrite-Resistant Capability Control & Runtime Rollback
-- ============================================================================

structure OsCapState where
  capMask : Nat
  maxRetries : Nat
  denials : Nat
  halted : Bool
  cleanRoot : Nat
  liveRoot : Nat
  dirtyCaps : Nat

def applyCapRewrite (st : OsCapState) (allowMask : Nat) (denied : Bool) : OsCapState :=
  let nextMask := bitAnd16 st.capMask allowMask
  let nextDenials := if denied then st.denials + 1 else st.denials
  let nextHalted := st.halted || Nat.beq st.maxRetries 0 || Nat.ble st.maxRetries nextDenials
  { st with capMask := nextMask, denials := nextDenials, halted := nextHalted }

def canExecuteSideEffect (st : OsCapState) (reqMask : Nat) : Bool :=
  (!st.halted) &&
  Nat.blt 0 st.maxRetries &&
  Nat.blt st.denials st.maxRetries &&
  Nat.beq (bitAnd16 reqMask st.capMask) reqMask &&
  Nat.beq st.dirtyCaps 0

def applyRuntimeRollback (st : OsCapState) : OsCapState :=
  { st with liveRoot := st.cleanRoot, dirtyCaps := 0, halted := true }

def osSafeAdmit (st : OsCapState) (allowMask reqMask : Nat) : Bool :=
  let effMask := bitAnd16 st.capMask allowMask
  (!st.halted) &&
  Nat.blt 0 st.maxRetries &&
  Nat.blt st.denials st.maxRetries &&
  Nat.blt 0 st.cleanRoot &&
  Nat.beq st.liveRoot st.cleanRoot &&
  Nat.beq st.dirtyCaps 0 &&
  Nat.beq (bitAnd16 reqMask effMask) reqMask

-- ============================================================================
-- Pillar 2: Cryptography — Post-Quantum Post-Compromise Security (PQ-PCS)
-- ============================================================================

structure PqPcsState where
  epoch : Nat
  chunksReceived : Nat
  chunksTotal : Nat
  freshKemEntropy : Bool
  oldSlotZeroized : Bool
  dhCompromisedByQuantum : Bool
  priorStateStolen : Bool
  macTagOk : Bool
  advKnowsKey : Bool

def pqPcsTransitionAdmit (st : PqPcsState) (msgEpoch : Nat) : Bool :=
  Nat.blt 0 st.chunksTotal &&
  Nat.beq st.chunksReceived st.chunksTotal &&
  Nat.beq msgEpoch (st.epoch + 1) &&
  st.freshKemEntropy &&
  st.oldSlotZeroized &&
  st.macTagOk

def advanceChunkedKemRatchet (st : PqPcsState) (msgEpoch : Nat) : PqPcsState :=
  if pqPcsTransitionAdmit st msgEpoch then
    { st with
      epoch := msgEpoch,
      priorStateStolen := false,
      advKnowsKey := false }
  else
    st

-- ============================================================================
-- Pillar 3: Decentralized Technologies — PQC C2SP TLog & 2f+1 Witness Quorum
-- ============================================================================

structure PqcTLogState where
  pqcSigBytes : Nat
  leafDigestBytes : Nat
  maxLeafBytes : Nat
  oldTreeSize : Nat
  newTreeSize : Nat
  prefixConsistent : Bool
  validatorCount : Nat
  maxByzantine : Nat
  witnessCount : Nat
  duplicateWitnesses : Nat

def pqcTLogAdmit (st : PqcTLogState) : Bool :=
  Nat.ble 2420 st.pqcSigBytes &&
  Nat.beq st.leafDigestBytes 32 &&
  Nat.ble st.leafDigestBytes st.maxLeafBytes &&
  Nat.blt 0 st.oldTreeSize &&
  Nat.ble st.oldTreeSize st.newTreeSize &&
  st.prefixConsistent &&
  Nat.beq st.validatorCount (3 * st.maxByzantine + 1) &&
  Nat.beq st.duplicateWitnesses 0 &&
  Nat.ble (2 * st.maxByzantine + 1) st.witnessCount &&
  Nat.ble st.witnessCount st.validatorCount

def honestQuorumOverlap (n f q1 q2 : Nat) : Nat :=
  (q1 + q2) - n - f

-- ============================================================================
-- Pillar 4: Learning — CLS-RSI Fast-Wake Non-Regression & Slow-Sleep MDL
-- ============================================================================

structure ClsRsiState where
  wakeFixes : Nat
  wakeRegressions : Nat
  anchorBefore : Nat
  anchorAfter : Nat
  mdlBefore : Nat
  penaltyBefore : Nat
  mdlAfter : Nat
  penaltyAfter : Nat

def clsRsiFastWakeAdmit (st : ClsRsiState) : Bool :=
  Nat.blt st.wakeRegressions st.wakeFixes &&
  Nat.blt 0 st.anchorBefore &&
  Nat.ble st.anchorBefore st.anchorAfter

def clsRsiSlowSleepAdmit (st : ClsRsiState) : Bool :=
  Nat.blt (st.mdlAfter + st.penaltyAfter) (st.mdlBefore + st.penaltyBefore) &&
  Nat.blt 0 st.anchorBefore &&
  Nat.ble st.anchorBefore st.anchorAfter

def clsRsiDualAdmit (st : ClsRsiState) : Bool :=
  clsRsiFastWakeAdmit st && clsRsiSlowSleepAdmit st

-- ============================================================================
-- Pillar 5: Teaching — Lean World-Model Error Diagnosis & Zero-Leakage ZPD
-- ============================================================================

structure WorldModelTutorState where
  errorMeasureBefore : Nat
  errorMeasureAfter : Nat
  stepsRemaining : Nat
  hintLevel : Nat
  fullProofLevel : Nat
  answerLeaked : Bool

def worldModelTutorAdmit (st : WorldModelTutorState) : Bool :=
  Nat.blt 0 st.stepsRemaining &&
  Nat.blt st.errorMeasureAfter st.errorMeasureBefore &&
  Nat.blt 0 st.hintLevel &&
  Nat.blt st.hintLevel st.fullProofLevel &&
  (!st.answerLeaked)

def stepWorldModelBudget (st : WorldModelTutorState) : Nat :=
  st.stepsRemaining - 1

-- ============================================================================
-- Pillar 6: Open Source — Reproducible C3/A Artifact Provenance
-- ============================================================================

structure OssC3AArtifact where
  buildHashA : Nat
  buildHashB : Nat
  sorryCount : Nat
  customAxiomCount : Nat
  nativeDecideCount : Nat
  comparatorPinned : Bool

def ossC3AAdmit (art : OssC3AArtifact) : Bool :=
  Nat.blt 0 art.buildHashA &&
  Nat.beq art.buildHashA art.buildHashB &&
  Nat.beq art.sorryCount 0 &&
  Nat.beq art.customAxiomCount 0 &&
  Nat.beq art.nativeDecideCount 0 &&
  art.comparatorPinned

-- ============================================================================
-- Compositional Six-Pillar Master Bundle & Kernel #6 Bridge
-- ============================================================================

structure VeriWorldBundle where
  os : OsCapState
  allowMask : Nat
  reqMask : Nat
  crypto : PqPcsState
  msgEpoch : Nat
  decent : PqcTLogState
  learning : ClsRsiState
  teaching : WorldModelTutorState
  oss : OssC3AArtifact

def veriWorldControlAdmit (b : VeriWorldBundle) : Bool :=
  osSafeAdmit b.os b.allowMask b.reqMask &&
  pqPcsTransitionAdmit b.crypto b.msgEpoch &&
  pqcTLogAdmit b.decent &&
  clsRsiDualAdmit b.learning &&
  worldModelTutorAdmit b.teaching &&
  ossC3AAdmit b.oss

def veriWorldTrustedClosureAdmit
    (b : VeriWorldBundle)
    (inp : ConstellationCore.TrustedClosure.QedLeafInputs) : Bool :=
  veriWorldControlAdmit b && ConstellationCore.TrustedClosure.evalQedLeafGate inp

-- ============================================================================
-- Canonical Compliant Witness & 6 Ablated Weakened Gates (Non-Separability)
-- ============================================================================

def canonicalBundle : VeriWorldBundle :=
  { os := { capMask := 15, maxRetries := 3, denials := 1, halted := false, cleanRoot := 9001, liveRoot := 9001, dirtyCaps := 0 },
    allowMask := 7,
    reqMask := 5,
    crypto := { epoch := 7, chunksReceived := 4, chunksTotal := 4, freshKemEntropy := true, oldSlotZeroized := true, dhCompromisedByQuantum := true, priorStateStolen := true, macTagOk := true, advKnowsKey := true },
    msgEpoch := 8,
    decent := { pqcSigBytes := 3309, leafDigestBytes := 32, maxLeafBytes := 64, oldTreeSize := 128, newTreeSize := 132, prefixConsistent := true, validatorCount := 7, maxByzantine := 2, witnessCount := 5, duplicateWitnesses := 0 },
    learning := { wakeFixes := 6, wakeRegressions := 1, anchorBefore := 50, anchorAfter := 52, mdlBefore := 1200, penaltyBefore := 80, mdlAfter := 950, penaltyAfter := 40 },
    teaching := { errorMeasureBefore := 5, errorMeasureAfter := 2, stepsRemaining := 4, hintLevel := 2, fullProofLevel := 5, answerLeaked := false },
    oss := { buildHashA := 777123, buildHashB := 777123, sorryCount := 0, customAxiomCount := 0, nativeDecideCount := 0, comparatorPinned := true } }

def admitDropOs (b : VeriWorldBundle) : Bool :=
  pqPcsTransitionAdmit b.crypto b.msgEpoch && pqcTLogAdmit b.decent && clsRsiDualAdmit b.learning && worldModelTutorAdmit b.teaching && ossC3AAdmit b.oss

def admitDropCrypto (b : VeriWorldBundle) : Bool :=
  osSafeAdmit b.os b.allowMask b.reqMask && pqcTLogAdmit b.decent && clsRsiDualAdmit b.learning && worldModelTutorAdmit b.teaching && ossC3AAdmit b.oss

def admitDropDecent (b : VeriWorldBundle) : Bool :=
  osSafeAdmit b.os b.allowMask b.reqMask && pqPcsTransitionAdmit b.crypto b.msgEpoch && clsRsiDualAdmit b.learning && worldModelTutorAdmit b.teaching && ossC3AAdmit b.oss

def admitDropLearning (b : VeriWorldBundle) : Bool :=
  osSafeAdmit b.os b.allowMask b.reqMask && pqPcsTransitionAdmit b.crypto b.msgEpoch && pqcTLogAdmit b.decent && worldModelTutorAdmit b.teaching && ossC3AAdmit b.oss

def admitDropTeaching (b : VeriWorldBundle) : Bool :=
  osSafeAdmit b.os b.allowMask b.reqMask && pqPcsTransitionAdmit b.crypto b.msgEpoch && pqcTLogAdmit b.decent && clsRsiDualAdmit b.learning && ossC3AAdmit b.oss

def admitDropOss (b : VeriWorldBundle) : Bool :=
  osSafeAdmit b.os b.allowMask b.reqMask && pqPcsTransitionAdmit b.crypto b.msgEpoch && pqcTLogAdmit b.decent && clsRsiDualAdmit b.learning && worldModelTutorAdmit b.teaching

-- ============================================================================
-- 10 Concrete BugInjection Mutants
-- ============================================================================

def mutantM01OsSkipCapIntersection (st : OsCapState) (allowMask reqMask : Nat) : Bool :=
  (!st.halted) && Nat.blt 0 st.maxRetries && Nat.blt st.denials st.maxRetries &&
  Nat.blt 0 st.cleanRoot && Nat.beq st.liveRoot st.cleanRoot && Nat.beq st.dirtyCaps 0 &&
  Nat.beq (bitAnd16 reqMask (bitOr16 st.capMask allowMask)) reqMask

def mutantM02OsIgnoreRewriteLimit (st : OsCapState) (allowMask reqMask : Nat) : Bool :=
  let effMask := bitAnd16 st.capMask allowMask
  (!st.halted) && Nat.blt 0 st.maxRetries && Nat.blt 0 st.cleanRoot &&
  Nat.beq st.liveRoot st.cleanRoot && Nat.beq st.dirtyCaps 0 &&
  Nat.beq (bitAnd16 reqMask effMask) reqMask

def mutantM03CryptoAcceptIncompleteChunks (st : PqPcsState) (msgEpoch : Nat) : Bool :=
  Nat.blt 0 st.chunksTotal && Nat.blt 0 st.chunksReceived &&
  Nat.beq msgEpoch (st.epoch + 1) && st.freshKemEntropy && st.oldSlotZeroized && st.macTagOk

def mutantM04CryptoReuseCompromisedKey (st : PqPcsState) (msgEpoch : Nat) : Bool :=
  Nat.blt 0 st.chunksTotal && Nat.beq st.chunksReceived st.chunksTotal &&
  Nat.beq msgEpoch (st.epoch + 1) && st.macTagOk

def mutantM05DecentAllowDupWitness (st : PqcTLogState) : Bool :=
  Nat.ble 2420 st.pqcSigBytes && Nat.beq st.leafDigestBytes 32 &&
  Nat.ble st.leafDigestBytes st.maxLeafBytes && Nat.blt 0 st.oldTreeSize &&
  Nat.ble st.oldTreeSize st.newTreeSize && st.prefixConsistent &&
  Nat.beq st.validatorCount (3 * st.maxByzantine + 1) &&
  Nat.ble (2 * st.maxByzantine + 1) st.witnessCount &&
  Nat.ble st.witnessCount st.validatorCount

def mutantM06DecentSkipPrefixConsistency (st : PqcTLogState) : Bool :=
  Nat.ble 2420 st.pqcSigBytes && Nat.beq st.leafDigestBytes 32 &&
  Nat.ble st.leafDigestBytes st.maxLeafBytes && Nat.blt 0 st.oldTreeSize &&
  Nat.ble st.oldTreeSize st.newTreeSize &&
  Nat.beq st.validatorCount (3 * st.maxByzantine + 1) && Nat.beq st.duplicateWitnesses 0 &&
  Nat.ble (2 * st.maxByzantine + 1) st.witnessCount &&
  Nat.ble st.witnessCount st.validatorCount

def mutantM07LearningAdmitAnchorRegression (st : ClsRsiState) : Bool :=
  Nat.blt st.wakeRegressions st.wakeFixes && Nat.blt 0 st.anchorBefore &&
  Nat.blt (st.mdlAfter + st.penaltyAfter) (st.mdlBefore + st.penaltyBefore)

def mutantM08LearningSkipSleepMdl (st : ClsRsiState) : Bool :=
  clsRsiFastWakeAdmit st

def mutantM09TeachingLeakFullProof (st : WorldModelTutorState) : Bool :=
  Nat.blt 0 st.stepsRemaining && Nat.blt st.errorMeasureAfter st.errorMeasureBefore &&
  Nat.blt 0 st.hintLevel

def mutantM10OssDowngradeC3A (art : OssC3AArtifact) : Bool :=
  Nat.blt 0 art.buildHashA && Nat.beq art.buildHashA art.buildHashB && art.comparatorPinned

-- ============================================================================
-- Zero-Choice Constructive Helpers (Strictly Scoped Private)
-- ============================================================================

private theorem vw_bool_and_left {a b : Bool} (h : (a && b) = true) : a = true := by
  cases a with
  | false => cases h
  | true => rfl

private theorem vw_bool_and_right {a b : Bool} (h : (a && b) = true) : b = true := by
  cases a with
  | false => cases h
  | true => exact h

private theorem vw_bool_not_true_eq_false {b : Bool} (h : (!b) = true) : b = false := by
  cases b with
  | false => rfl
  | true => cases h

private theorem vw_nat_beq_false_of_ne {a b : Nat} (h : a ≠ b) : Nat.beq a b = false := by
  cases hEq : Nat.beq a b with
  | false => rfl
  | true => exact False.elim (h (Nat.eq_of_beq_eq_true hEq))

private theorem vw_nat_ble_false_of_lt {a b : Nat} (h : b < a) : Nat.ble a b = false := by
  cases hLe : Nat.ble a b with
  | false => rfl
  | true => exact False.elim (Nat.not_le_of_gt h (Nat.le_of_ble_eq_true hLe))

private theorem vw_nat_lt_of_blt {a b : Nat} (h : Nat.blt a b = true) : a < b :=
  Nat.le_of_ble_eq_true h

private theorem vw_nat_bft_sum_eq (f : Nat) :
    (3 * f + 1) + f + 1 = (2 * f + 1) + (2 * f + 1) := by
  induction f with
  | zero => rfl
  | succ k ih =>
      have hL : (3 * (k + 1) + 1) + (k + 1) + 1 = ((3 * k + 1) + k + 1) + 4 := by
        rw [Nat.mul_succ]
        rw [Nat.add_right_comm (3 * k) 3 1]
        rw [Nat.add_assoc (3 * k + 1) 3 (k + 1)]
        rw [Nat.add_comm 3 (k + 1)]
        rw [← Nat.add_assoc (3 * k + 1) (k + 1) 3]
        rw [← Nat.add_assoc (3 * k + 1) k 1]
      have hR : (2 * (k + 1) + 1) + (2 * (k + 1) + 1) = ((2 * k + 1) + (2 * k + 1)) + 4 := by
        rw [Nat.mul_succ]
        rw [Nat.add_right_comm (2 * k) 2 1]
        rw [Nat.add_assoc (2 * k + 1) 2 (2 * k + 1 + 2)]
        rw [Nat.add_left_comm 2 (2 * k + 1) 2]
        rw [← Nat.add_assoc (2 * k + 1) (2 * k + 1) (2 + 2)]
      rw [hL, hR, ih]

private theorem vw_bitAt_zero_all_false (k : Nat) : bitAt 0 k = false := by
  induction k with
  | zero => rfl
  | succ k ih =>
      unfold bitAt halfNat
      exact ih

private theorem vw_parity_two_mul (m : Nat) : parityNat (2 * m) = false := by
  induction m with
  | zero => rfl
  | succ k ih =>
      rw [Nat.mul_succ]
      exact ih

private theorem vw_half_two_mul (m : Nat) : halfNat (2 * m) = m := by
  induction m with
  | zero => rfl
  | succ k ih =>
      rw [Nat.mul_succ]
      unfold halfNat
      exact congrArg Nat.succ ih

private theorem vw_half_one_add_two_mul (m : Nat) : halfNat (1 + 2 * m) = m := by
  induction m with
  | zero => rfl
  | succ k ih =>
      rw [Nat.mul_succ, ← Nat.add_assoc]
      unfold halfNat
      exact congrArg Nat.succ ih

private theorem vw_bitAndFuel_bit_imp :
    ∀ (fuel a b i : Nat),
      bitAt (bitAndFuel fuel a b) i = true →
      bitAt a i = true ∧ bitAt b i = true
  | 0, _, _, i, h => by
      unfold bitAndFuel at h
      rw [vw_bitAt_zero_all_false i] at h
      cases h
  | fuel + 1, a, b, i, h => by
      unfold bitAndFuel at h
      cases hA : parityNat a with
      | false =>
          simp only [hA, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at h
          cases i with
          | zero =>
              unfold bitAt at h
              rw [Nat.zero_add, vw_parity_two_mul] at h
              cases h
          | succ j =>
              unfold bitAt at h
              rw [Nat.zero_add, vw_half_two_mul] at h
              exact vw_bitAndFuel_bit_imp fuel (halfNat a) (halfNat b) j h
      | true =>
          cases hB : parityNat b with
          | false =>
              simp only [hA, hB, Bool.and_false, Bool.false_eq_true, ↓reduceIte] at h
              cases i with
              | zero =>
                  unfold bitAt at h
                  rw [Nat.zero_add, vw_parity_two_mul] at h
                  cases h
              | succ j =>
                  unfold bitAt at h
                  rw [Nat.zero_add, vw_half_two_mul] at h
                  exact vw_bitAndFuel_bit_imp fuel (halfNat a) (halfNat b) j h
          | true =>
              simp only [hA, hB, Bool.and_true, ↓reduceIte] at h
              cases i with
              | zero =>
                  exact ⟨hA, hB⟩
              | succ j =>
                  unfold bitAt at h
                  rw [vw_half_one_add_two_mul] at h
                  exact vw_bitAndFuel_bit_imp fuel (halfNat a) (halfNat b) j h

-- ============================================================================
-- Pillar 1: OS Soundness Theorems
-- ============================================================================

theorem os_cap_attenuation_no_bit_escalation (cap allow i : Nat)
    (hBit : bitAt (bitAnd16 cap allow) i = true) : bitAt cap i = true :=
  (vw_bitAndFuel_bit_imp 16 cap allow i hBit).1

theorem os_cap_attenuation_respects_allow_mask (cap allow i : Nat)
    (hBit : bitAt (bitAnd16 cap allow) i = true) : bitAt allow i = true :=
  (vw_bitAndFuel_bit_imp 16 cap allow i hBit).2

theorem os_rewrite_exhaustion_halts (st : OsCapState) (allowMask : Nat)
    (hExh : st.maxRetries ≤ st.denials + 1) :
    (applyCapRewrite st allowMask true).halted = true := by
  unfold applyCapRewrite
  have hBle : Nat.ble st.maxRetries (st.denials + 1) = true := Nat.ble_eq_true_of_le hExh
  simp only [↓reduceIte, hBle, Bool.or_true]

theorem os_halted_blocks_side_effect (st : OsCapState) (reqMask : Nat)
    (hHalt : st.halted = true) :
    canExecuteSideEffect st reqMask = false := by
  unfold canExecuteSideEffect
  rw [hHalt]
  rfl

theorem os_rewrite_exhaustion_blocks_side_effect (st : OsCapState) (allowMask reqMask : Nat)
    (hExh : st.maxRetries ≤ st.denials + 1) :
    canExecuteSideEffect (applyCapRewrite st allowMask true) reqMask = false :=
  os_halted_blocks_side_effect _ _ (os_rewrite_exhaustion_halts st allowMask hExh)

theorem os_rollback_restores_clean_root_and_zeros_dirty (st : OsCapState) :
    (applyRuntimeRollback st).liveRoot = st.cleanRoot ∧
    (applyRuntimeRollback st).dirtyCaps = 0 ∧
    (applyRuntimeRollback st).halted = true :=
  ⟨rfl, rfl, rfl⟩

theorem os_safe_admit_sound (st : OsCapState) (allowMask reqMask : Nat)
    (h : osSafeAdmit st allowMask reqMask = true) :
    st.halted = false ∧
    0 < st.maxRetries ∧
    st.denials < st.maxRetries ∧
    0 < st.cleanRoot ∧
    st.liveRoot = st.cleanRoot ∧
    st.dirtyCaps = 0 := by
  unfold osSafeAdmit at h
  have h123456 := vw_bool_and_left h
  have h6 := Nat.eq_of_beq_eq_true (vw_bool_and_right h123456)
  have h12345 := vw_bool_and_left h123456
  have h5 := Nat.eq_of_beq_eq_true (vw_bool_and_right h12345)
  have h1234 := vw_bool_and_left h12345
  have h4 := vw_nat_lt_of_blt (vw_bool_and_right h1234)
  have h123 := vw_bool_and_left h1234
  have h3 := vw_nat_lt_of_blt (vw_bool_and_right h123)
  have h12 := vw_bool_and_left h123
  have h2 := vw_nat_lt_of_blt (vw_bool_and_right h12)
  have h1 := vw_bool_not_true_eq_false (vw_bool_and_left h12)
  exact ⟨h1, h2, h3, h4, h5, h6⟩

theorem os_safe_admit_rejects_dirty_caps (st : OsCapState) (allowMask reqMask : Nat)
    (hDirty : 0 < st.dirtyCaps) :
    osSafeAdmit st allowMask reqMask = false := by
  unfold osSafeAdmit
  rw [vw_nat_beq_false_of_ne (Nat.ne_of_gt hDirty)]
  simp only [Bool.and_false, Bool.false_and]

-- ============================================================================
-- Pillar 2: Cryptography — PQ-PCS Chunked ML-KEM Healing Theorems
-- ============================================================================

theorem pq_pcs_transition_admit_sound (st : PqPcsState) (msgEpoch : Nat)
    (h : pqPcsTransitionAdmit st msgEpoch = true) :
    0 < st.chunksTotal ∧
    st.chunksReceived = st.chunksTotal ∧
    msgEpoch = st.epoch + 1 ∧
    st.freshKemEntropy = true ∧
    st.oldSlotZeroized = true ∧
    st.macTagOk = true := by
  unfold pqPcsTransitionAdmit at h
  have h6 := vw_bool_and_right h
  have h12345 := vw_bool_and_left h
  have h5 := vw_bool_and_right h12345
  have h1234 := vw_bool_and_left h12345
  have h4 := vw_bool_and_right h1234
  have h123 := vw_bool_and_left h1234
  have h3 := Nat.eq_of_beq_eq_true (vw_bool_and_right h123)
  have h12 := vw_bool_and_left h123
  have h2 := Nat.eq_of_beq_eq_true (vw_bool_and_right h12)
  have h1 := vw_nat_lt_of_blt (vw_bool_and_left h12)
  exact ⟨h1, h2, h3, h4, h5, h6⟩

theorem pq_pcs_heals_after_quantum_compromise (st : PqPcsState) (msgEpoch : Nat)
    (_hQuantum : st.dhCompromisedByQuantum = true)
    (_hStolen : st.priorStateStolen = true)
    (_hAdvKnows : st.advKnowsKey = true)
    (hAdmit : pqPcsTransitionAdmit st msgEpoch = true) :
    (advanceChunkedKemRatchet st msgEpoch).advKnowsKey = false ∧
    (advanceChunkedKemRatchet st msgEpoch).priorStateStolen = false ∧
    (advanceChunkedKemRatchet st msgEpoch).epoch = st.epoch + 1 := by
  have hs := pq_pcs_transition_admit_sound st msgEpoch hAdmit
  unfold advanceChunkedKemRatchet
  rw [hAdmit]
  exact ⟨rfl, rfl, hs.2.2.1⟩

theorem pq_pcs_incomplete_chunks_rejected (st : PqPcsState) (msgEpoch : Nat)
    (hInc : st.chunksReceived < st.chunksTotal) :
    pqPcsTransitionAdmit st msgEpoch = false := by
  unfold pqPcsTransitionAdmit
  rw [vw_nat_beq_false_of_ne (Nat.ne_of_lt hInc)]
  simp only [Bool.and_false, Bool.false_and]

theorem pq_pcs_epoch_replay_rejected (st : PqPcsState) (msgEpoch : Nat)
    (hRep : msgEpoch ≤ st.epoch) :
    pqPcsTransitionAdmit st msgEpoch = false := by
  unfold pqPcsTransitionAdmit
  rw [vw_nat_beq_false_of_ne (Nat.ne_of_lt (Nat.lt_succ_of_le hRep))]
  simp only [Bool.and_false, Bool.false_and]

theorem pq_pcs_unzeroized_slot_rejected (st : PqPcsState) (msgEpoch : Nat)
    (hUnz : st.oldSlotZeroized = false) :
    pqPcsTransitionAdmit st msgEpoch = false := by
  unfold pqPcsTransitionAdmit
  rw [hUnz]
  simp only [Bool.and_false, Bool.false_and]

theorem pq_pcs_rejected_transition_preserves_state (st : PqPcsState) (msgEpoch : Nat)
    (hRej : pqPcsTransitionAdmit st msgEpoch = false) :
    advanceChunkedKemRatchet st msgEpoch = st := by
  unfold advanceChunkedKemRatchet
  rw [hRej]
  rfl

-- ============================================================================
-- Pillar 3: Decentralized Technologies — PQC C2SP TLog & BFT Quorum Theorems
-- ============================================================================

theorem bft_witness_quorum_honest_intersection (n f q1 q2 : Nat)
    (hN : n = 3 * f + 1) (hQ1 : 2 * f + 1 ≤ q1) (hQ2 : 2 * f + 1 ≤ q2) :
    1 ≤ honestQuorumOverlap n f q1 q2 := by
  unfold honestQuorumOverlap
  have hSum : (2 * f + 1) + (2 * f + 1) ≤ q1 + q2 := Nat.add_le_add hQ1 hQ2
  have hBound : n + f + 1 ≤ q1 + q2 := by
    rw [hN, vw_nat_bft_sum_eq f]
    exact hSum
  have hSub1 : f + 1 ≤ (q1 + q2) - n := by
    have hA : n + (f + 1) ≤ q1 + q2 := by
      rw [← Nat.add_assoc]
      exact hBound
    exact Nat.le_sub_of_add_le' hA
  exact Nat.le_sub_of_add_le' hSub1

theorem pqc_tlog_admit_sound (st : PqcTLogState)
    (h : pqcTLogAdmit st = true) :
    2420 ≤ st.pqcSigBytes ∧
    st.leafDigestBytes = 32 ∧
    st.leafDigestBytes ≤ st.maxLeafBytes ∧
    0 < st.oldTreeSize ∧
    st.oldTreeSize ≤ st.newTreeSize ∧
    st.prefixConsistent = true ∧
    st.validatorCount = 3 * st.maxByzantine + 1 ∧
    st.duplicateWitnesses = 0 ∧
    2 * st.maxByzantine + 1 ≤ st.witnessCount ∧
    st.witnessCount ≤ st.validatorCount := by
  unfold pqcTLogAdmit at h
  have h10 := Nat.le_of_ble_eq_true (vw_bool_and_right h)
  have h19 := vw_bool_and_left h
  have h9 := Nat.le_of_ble_eq_true (vw_bool_and_right h19)
  have h18 := vw_bool_and_left h19
  have h8 := Nat.eq_of_beq_eq_true (vw_bool_and_right h18)
  have h17 := vw_bool_and_left h18
  have h7 := Nat.eq_of_beq_eq_true (vw_bool_and_right h17)
  have h16 := vw_bool_and_left h17
  have h6 := vw_bool_and_right h16
  have h15 := vw_bool_and_left h16
  have h5 := Nat.le_of_ble_eq_true (vw_bool_and_right h15)
  have h14 := vw_bool_and_left h15
  have h4 := vw_nat_lt_of_blt (vw_bool_and_right h14)
  have h13 := vw_bool_and_left h14
  have h3 := Nat.le_of_ble_eq_true (vw_bool_and_right h13)
  have h12 := vw_bool_and_left h13
  have h2 := Nat.eq_of_beq_eq_true (vw_bool_and_right h12)
  have h1 := Nat.le_of_ble_eq_true (vw_bool_and_left h12)
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩

theorem pqc_tlog_leaf_strictly_compresses_pqc_sig (st : PqcTLogState)
    (h : pqcTLogAdmit st = true) :
    st.leafDigestBytes < st.pqcSigBytes := by
  have hs := pqc_tlog_admit_sound st h
  rw [hs.2.1]
  have h32 : 32 < 2420 := vw_nat_lt_of_blt rfl
  exact Nat.lt_of_lt_of_le h32 hs.1

theorem pqc_tlog_two_quorums_share_honest_witness (st1 st2 : PqcTLogState)
    (h1 : pqcTLogAdmit st1 = true)
    (h2 : pqcTLogAdmit st2 = true)
    (hSameF : st1.maxByzantine = st2.maxByzantine) :
    1 ≤ honestQuorumOverlap st1.validatorCount st1.maxByzantine st1.witnessCount st2.witnessCount := by
  have s1 := pqc_tlog_admit_sound st1 h1
  have s2 := pqc_tlog_admit_sound st2 h2
  apply bft_witness_quorum_honest_intersection
  · exact s1.2.2.2.2.2.2.1
  · exact s1.2.2.2.2.2.2.2.2.1
  · rw [hSameF]
    exact s2.2.2.2.2.2.2.2.2.1

theorem pqc_tlog_rejects_duplicate_witnesses (st : PqcTLogState)
    (hDup : 0 < st.duplicateWitnesses) :
    pqcTLogAdmit st = false := by
  unfold pqcTLogAdmit
  rw [vw_nat_beq_false_of_ne (Nat.ne_of_gt hDup)]
  simp only [Bool.and_false, Bool.false_and]

theorem pqc_tlog_rejects_prefix_equivocation (st : PqcTLogState)
    (hNoPref : st.prefixConsistent = false) :
    pqcTLogAdmit st = false := by
  unfold pqcTLogAdmit
  rw [hNoPref]
  simp only [Bool.and_false, Bool.false_and]

-- ============================================================================
-- Pillar 4: Learning — CLS-RSI Fast-Wake & Slow-Sleep MDL Theorems
-- ============================================================================

theorem cls_rsi_fast_wake_net_gain_pos (st : ClsRsiState)
    (h : clsRsiFastWakeAdmit st = true) :
    st.wakeRegressions + 1 ≤ st.wakeFixes ∧
    st.anchorBefore ≤ st.anchorAfter ∧
    1 ≤ st.anchorAfter := by
  unfold clsRsiFastWakeAdmit at h
  have h3 := Nat.le_of_ble_eq_true (vw_bool_and_right h)
  have h12 := vw_bool_and_left h
  have h2 := vw_nat_lt_of_blt (vw_bool_and_right h12)
  have h1 := vw_nat_lt_of_blt (vw_bool_and_left h12)
  exact ⟨Nat.succ_le_of_lt h1, h3, Nat.le_trans (Nat.succ_le_of_lt h2) h3⟩

theorem cls_rsi_slow_sleep_mdl_contracts (st : ClsRsiState)
    (h : clsRsiSlowSleepAdmit st = true) :
    st.mdlAfter + st.penaltyAfter + 1 ≤ st.mdlBefore + st.penaltyBefore ∧
    st.anchorBefore ≤ st.anchorAfter ∧
    1 ≤ st.anchorAfter := by
  unfold clsRsiSlowSleepAdmit at h
  have h3 := Nat.le_of_ble_eq_true (vw_bool_and_right h)
  have h12 := vw_bool_and_left h
  have h2 := vw_nat_lt_of_blt (vw_bool_and_right h12)
  have h1 := vw_nat_lt_of_blt (vw_bool_and_left h12)
  exact ⟨Nat.succ_le_of_lt h1, h3, Nat.le_trans (Nat.succ_le_of_lt h2) h3⟩

theorem cls_rsi_dual_admit_sound (st : ClsRsiState)
    (h : clsRsiDualAdmit st = true) :
    st.wakeRegressions < st.wakeFixes ∧
    st.mdlAfter + st.penaltyAfter < st.mdlBefore + st.penaltyBefore ∧
    st.anchorBefore ≤ st.anchorAfter ∧
    0 < st.anchorBefore := by
  unfold clsRsiDualAdmit at h
  have hW := vw_bool_and_left h
  have hS := vw_bool_and_right h
  unfold clsRsiFastWakeAdmit at hW
  unfold clsRsiSlowSleepAdmit at hS
  have hAncLe := Nat.le_of_ble_eq_true (vw_bool_and_right hW)
  have hW12 := vw_bool_and_left hW
  have hAncPos := vw_nat_lt_of_blt (vw_bool_and_right hW12)
  have hFixes := vw_nat_lt_of_blt (vw_bool_and_left hW12)
  have hMdl := vw_nat_lt_of_blt (vw_bool_and_left (vw_bool_and_left hS))
  exact ⟨hFixes, hMdl, hAncLe, hAncPos⟩

theorem cls_rsi_rejects_anchor_regression (st : ClsRsiState)
    (hReg : st.anchorAfter < st.anchorBefore) :
    clsRsiDualAdmit st = false := by
  unfold clsRsiDualAdmit clsRsiFastWakeAdmit
  rw [vw_nat_ble_false_of_lt hReg]
  simp only [Bool.and_false, Bool.false_and]

-- ============================================================================
-- Pillar 5: Teaching — Lean World-Model Error Diagnosis & Zero-Leakage ZPD
-- ============================================================================

theorem world_model_tutor_admit_sound (st : WorldModelTutorState)
    (h : worldModelTutorAdmit st = true) :
    0 < st.stepsRemaining ∧
    st.errorMeasureAfter < st.errorMeasureBefore ∧
    0 < st.hintLevel ∧
    st.hintLevel < st.fullProofLevel ∧
    st.answerLeaked = false := by
  unfold worldModelTutorAdmit at h
  have h5 := vw_bool_not_true_eq_false (vw_bool_and_right h)
  have h14 := vw_bool_and_left h
  have h4 := vw_nat_lt_of_blt (vw_bool_and_right h14)
  have h13 := vw_bool_and_left h14
  have h3 := vw_nat_lt_of_blt (vw_bool_and_right h13)
  have h12 := vw_bool_and_left h13
  have h2 := vw_nat_lt_of_blt (vw_bool_and_right h12)
  have h1 := vw_nat_lt_of_blt (vw_bool_and_left h12)
  exact ⟨h1, h2, h3, h4, h5⟩

theorem world_model_tutor_strict_progress (st : WorldModelTutorState)
    (h : worldModelTutorAdmit st = true) :
    st.errorMeasureAfter + 1 ≤ st.errorMeasureBefore ∧
    stepWorldModelBudget st + 1 = st.stepsRemaining ∧
    2 ≤ st.fullProofLevel := by
  have hs := world_model_tutor_admit_sound st h
  unfold stepWorldModelBudget
  have hStep : 1 ≤ st.stepsRemaining := Nat.succ_le_of_lt hs.1
  have hHint1 : 1 ≤ st.hintLevel := Nat.succ_le_of_lt hs.2.2.1
  have hFull : 2 ≤ st.fullProofLevel := Nat.le_trans (Nat.add_le_add_right hHint1 1) (Nat.succ_le_of_lt hs.2.2.2.1)
  exact ⟨Nat.succ_le_of_lt hs.2.1, Nat.sub_add_cancel hStep, hFull⟩

theorem world_model_tutor_rejects_proof_leak (st : WorldModelTutorState)
    (hLeak : st.answerLeaked = true) :
    worldModelTutorAdmit st = false := by
  unfold worldModelTutorAdmit
  rw [hLeak]
  simp only [Bool.not_true, Bool.and_false]

-- ============================================================================
-- Pillar 6: Open Source — Reproducible C3/A Artifact Provenance
-- ============================================================================

theorem oss_c3a_admit_sound (art : OssC3AArtifact)
    (h : ossC3AAdmit art = true) :
    0 < art.buildHashA ∧
    art.buildHashA = art.buildHashB ∧
    art.sorryCount = 0 ∧
    art.customAxiomCount = 0 ∧
    art.nativeDecideCount = 0 ∧
    art.comparatorPinned = true := by
  unfold ossC3AAdmit at h
  have h6 := vw_bool_and_right h
  have h15 := vw_bool_and_left h
  have h5 := Nat.eq_of_beq_eq_true (vw_bool_and_right h15)
  have h14 := vw_bool_and_left h15
  have h4 := Nat.eq_of_beq_eq_true (vw_bool_and_right h14)
  have h13 := vw_bool_and_left h14
  have h3 := Nat.eq_of_beq_eq_true (vw_bool_and_right h13)
  have h12 := vw_bool_and_left h13
  have h2 := Nat.eq_of_beq_eq_true (vw_bool_and_right h12)
  have h1 := vw_nat_lt_of_blt (vw_bool_and_left h12)
  exact ⟨h1, h2, h3, h4, h5, h6⟩

theorem oss_c3a_rejects_non_reproducible_build (art : OssC3AArtifact)
    (hDiff : art.buildHashA ≠ art.buildHashB) :
    ossC3AAdmit art = false := by
  unfold ossC3AAdmit
  rw [vw_nat_beq_false_of_ne hDiff]
  simp only [Bool.and_false, Bool.false_and]

-- ============================================================================
-- Master Six-Pillar Compositional Theorem & Canonical Non-Vacuity
-- ============================================================================

theorem veriWorldControl_canonical_nonvacuous :
    veriWorldControlAdmit canonicalBundle = true := rfl

theorem veriWorldControl_six_pillar_sound (b : VeriWorldBundle)
    (h : veriWorldControlAdmit b = true) :
    (b.os.halted = false ∧ b.os.dirtyCaps = 0 ∧ b.os.liveRoot = b.os.cleanRoot) ∧
    ((advanceChunkedKemRatchet b.crypto b.msgEpoch).advKnowsKey = false ∧
      (advanceChunkedKemRatchet b.crypto b.msgEpoch).epoch = b.crypto.epoch + 1) ∧
    (b.decent.leafDigestBytes = 32 ∧ b.decent.leafDigestBytes < b.decent.pqcSigBytes ∧
      b.decent.duplicateWitnesses = 0 ∧
      1 ≤ honestQuorumOverlap b.decent.validatorCount b.decent.maxByzantine
        b.decent.witnessCount b.decent.witnessCount) ∧
    (b.learning.wakeRegressions < b.learning.wakeFixes ∧
      b.learning.mdlAfter + b.learning.penaltyAfter < b.learning.mdlBefore + b.learning.penaltyBefore ∧
      b.learning.anchorBefore ≤ b.learning.anchorAfter) ∧
    (b.teaching.errorMeasureAfter < b.teaching.errorMeasureBefore ∧
      b.teaching.hintLevel < b.teaching.fullProofLevel ∧
      b.teaching.answerLeaked = false) ∧
    (0 < b.oss.buildHashA ∧ b.oss.buildHashA = b.oss.buildHashB ∧
      b.oss.sorryCount = 0 ∧ b.oss.customAxiomCount = 0 ∧ b.oss.nativeDecideCount = 0) := by
  unfold veriWorldControlAdmit at h
  have hOss := vw_bool_and_right h
  have h15 := vw_bool_and_left h
  have hTc := vw_bool_and_right h15
  have h14 := vw_bool_and_left h15
  have hLn := vw_bool_and_right h14
  have h13 := vw_bool_and_left h14
  have hDc := vw_bool_and_right h13
  have h12 := vw_bool_and_left h13
  have hCr := vw_bool_and_right h12
  have hOs := vw_bool_and_left h12
  have sOs := os_safe_admit_sound b.os b.allowMask b.reqMask hOs
  have sCr := pq_pcs_transition_admit_sound b.crypto b.msgEpoch hCr
  have hHeal : (advanceChunkedKemRatchet b.crypto b.msgEpoch).advKnowsKey = false ∧
      (advanceChunkedKemRatchet b.crypto b.msgEpoch).epoch = b.crypto.epoch + 1 := by
    unfold advanceChunkedKemRatchet
    rw [hCr]
    exact ⟨rfl, sCr.2.2.1⟩
  have sDc := pqc_tlog_admit_sound b.decent hDc
  have hComp := pqc_tlog_leaf_strictly_compresses_pqc_sig b.decent hDc
  have hOv := pqc_tlog_two_quorums_share_honest_witness b.decent b.decent hDc hDc rfl
  have sLn := cls_rsi_dual_admit_sound b.learning hLn
  have sTc := world_model_tutor_admit_sound b.teaching hTc
  have sOss := oss_c3a_admit_sound b.oss hOss
  exact ⟨⟨sOs.1, sOs.2.2.2.2.2, sOs.2.2.2.2.1⟩,
    hHeal,
    ⟨sDc.2.1, hComp, sDc.2.2.2.2.2.2.2.1, hOv⟩,
    ⟨sLn.1, sLn.2.1, sLn.2.2.1⟩,
    ⟨sTc.2.1, sTc.2.2.2.1, sTc.2.2.2.2⟩,
    ⟨sOss.1, sOss.2.1, sOss.2.2.1, sOss.2.2.2.1, sOss.2.2.2.2.1⟩⟩

-- ============================================================================
-- 6 Formal Non-Separability Ablation Disproofs (Dropping ANY Pillar Breaks Safety)
-- ============================================================================

theorem ablation_drop_os_breaks_safety :
    ∃ b : VeriWorldBundle,
      admitDropOs b = true ∧ veriWorldControlAdmit b = false ∧ 0 < b.os.dirtyCaps :=
  ⟨{ canonicalBundle with os := { canonicalBundle.os with dirtyCaps := 1 } }, rfl, rfl, Nat.succ_pos 0⟩

theorem ablation_drop_crypto_breaks_pq_pcs :
    ∃ b : VeriWorldBundle,
      admitDropCrypto b = true ∧ veriWorldControlAdmit b = false ∧
      (advanceChunkedKemRatchet b.crypto b.msgEpoch).advKnowsKey = true :=
  ⟨{ canonicalBundle with crypto := { canonicalBundle.crypto with chunksReceived := 2 } }, rfl, rfl, rfl⟩

theorem ablation_drop_decent_breaks_equivocation :
    ∃ b : VeriWorldBundle,
      admitDropDecent b = true ∧ veriWorldControlAdmit b = false ∧ b.decent.prefixConsistent = false :=
  ⟨{ canonicalBundle with decent := { canonicalBundle.decent with prefixConsistent := false } }, rfl, rfl, rfl⟩

theorem ablation_drop_learning_breaks_nonregression :
    ∃ b : VeriWorldBundle,
      admitDropLearning b = true ∧ veriWorldControlAdmit b = false ∧
      b.learning.anchorAfter < b.learning.anchorBefore :=
  ⟨{ canonicalBundle with learning := { canonicalBundle.learning with anchorAfter := 42 } }, rfl, rfl, vw_nat_lt_of_blt rfl⟩

theorem ablation_drop_teaching_breaks_diagnostic_repair :
    ∃ b : VeriWorldBundle,
      admitDropTeaching b = true ∧ veriWorldControlAdmit b = false ∧ b.teaching.answerLeaked = true :=
  ⟨{ canonicalBundle with teaching := { canonicalBundle.teaching with answerLeaked := true } }, rfl, rfl, rfl⟩

theorem ablation_drop_oss_breaks_c3a_binding :
    ∃ b : VeriWorldBundle,
      admitDropOss b = true ∧ veriWorldControlAdmit b = false ∧ 0 < b.oss.sorryCount :=
  ⟨{ canonicalBundle with oss := { canonicalBundle.oss with sorryCount := 1 } }, rfl, rfl, Nat.succ_pos 0⟩

-- ============================================================================
-- 10 BugInjection Mutant Disproofs (`disproof_m01..disproof_m10`) — Zero Axioms `[]`
-- ============================================================================

theorem disproof_m01_os_skip_cap_intersection :
    ∃ (st : OsCapState) (allowMask reqMask : Nat),
      mutantM01OsSkipCapIntersection st allowMask reqMask = true ∧
      osSafeAdmit st allowMask reqMask = false :=
  ⟨{ canonicalBundle.os with capMask := 5 }, 2, 7, rfl, rfl⟩

theorem disproof_m02_os_ignore_rewrite_limit :
    ∃ (st : OsCapState) (allowMask reqMask : Nat),
      mutantM02OsIgnoreRewriteLimit st allowMask reqMask = true ∧
      osSafeAdmit st allowMask reqMask = false :=
  ⟨{ canonicalBundle.os with denials := 3, maxRetries := 3 }, 7, 5, rfl, rfl⟩

theorem disproof_m03_crypto_accept_incomplete_chunks :
    ∃ (st : PqPcsState) (msgEpoch : Nat),
      mutantM03CryptoAcceptIncompleteChunks st msgEpoch = true ∧
      pqPcsTransitionAdmit st msgEpoch = false :=
  ⟨{ canonicalBundle.crypto with chunksReceived := 2, chunksTotal := 4 }, 8, rfl, rfl⟩

theorem disproof_m04_crypto_reuse_compromised_key :
    ∃ (st : PqPcsState) (msgEpoch : Nat),
      mutantM04CryptoReuseCompromisedKey st msgEpoch = true ∧
      pqPcsTransitionAdmit st msgEpoch = false :=
  ⟨{ canonicalBundle.crypto with freshKemEntropy := false, oldSlotZeroized := false }, 8, rfl, rfl⟩

theorem disproof_m05_decent_allow_dup_witness :
    ∃ st : PqcTLogState,
      mutantM05DecentAllowDupWitness st = true ∧ pqcTLogAdmit st = false :=
  ⟨{ canonicalBundle.decent with duplicateWitnesses := 2 }, rfl, rfl⟩

theorem disproof_m06_decent_skip_prefix_consistency :
    ∃ st : PqcTLogState,
      mutantM06DecentSkipPrefixConsistency st = true ∧ pqcTLogAdmit st = false :=
  ⟨{ canonicalBundle.decent with prefixConsistent := false }, rfl, rfl⟩

theorem disproof_m07_learning_admit_anchor_regression :
    ∃ st : ClsRsiState,
      mutantM07LearningAdmitAnchorRegression st = true ∧ clsRsiDualAdmit st = false :=
  ⟨{ canonicalBundle.learning with anchorBefore := 50, anchorAfter := 45 }, rfl, rfl⟩

theorem disproof_m08_learning_skip_sleep_mdl :
    ∃ st : ClsRsiState,
      mutantM08LearningSkipSleepMdl st = true ∧ clsRsiDualAdmit st = false :=
  ⟨{ canonicalBundle.learning with mdlBefore := 1000, penaltyBefore := 50, mdlAfter := 1100, penaltyAfter := 60 }, rfl, rfl⟩

theorem disproof_m09_teaching_leak_full_proof :
    ∃ st : WorldModelTutorState,
      mutantM09TeachingLeakFullProof st = true ∧ worldModelTutorAdmit st = false :=
  ⟨{ canonicalBundle.teaching with hintLevel := 5, fullProofLevel := 5, answerLeaked := true }, rfl, rfl⟩

theorem disproof_m10_oss_downgrade_c3a :
    ∃ art : OssC3AArtifact,
      mutantM10OssDowngradeC3A art = true ∧ ossC3AAdmit art = false :=
  ⟨{ canonicalBundle.oss with sorryCount := 1, nativeDecideCount := 1 }, rfl, rfl⟩

theorem all_ten_mutants_disproved :
    (∃ (st : OsCapState) (a r : Nat), mutantM01OsSkipCapIntersection st a r = true ∧ osSafeAdmit st a r = false) ∧
    (∃ (st : OsCapState) (a r : Nat), mutantM02OsIgnoreRewriteLimit st a r = true ∧ osSafeAdmit st a r = false) ∧
    (∃ (st : PqPcsState) (e : Nat), mutantM03CryptoAcceptIncompleteChunks st e = true ∧ pqPcsTransitionAdmit st e = false) ∧
    (∃ (st : PqPcsState) (e : Nat), mutantM04CryptoReuseCompromisedKey st e = true ∧ pqPcsTransitionAdmit st e = false) ∧
    (∃ st : PqcTLogState, mutantM05DecentAllowDupWitness st = true ∧ pqcTLogAdmit st = false) ∧
    (∃ st : PqcTLogState, mutantM06DecentSkipPrefixConsistency st = true ∧ pqcTLogAdmit st = false) ∧
    (∃ st : ClsRsiState, mutantM07LearningAdmitAnchorRegression st = true ∧ clsRsiDualAdmit st = false) ∧
    (∃ st : ClsRsiState, mutantM08LearningSkipSleepMdl st = true ∧ clsRsiDualAdmit st = false) ∧
    (∃ st : WorldModelTutorState, mutantM09TeachingLeakFullProof st = true ∧ worldModelTutorAdmit st = false) ∧
    (∃ art : OssC3AArtifact, mutantM10OssDowngradeC3A art = true ∧ ossC3AAdmit art = false) :=
  ⟨disproof_m01_os_skip_cap_intersection,
   disproof_m02_os_ignore_rewrite_limit,
   disproof_m03_crypto_accept_incomplete_chunks,
   disproof_m04_crypto_reuse_compromised_key,
   disproof_m05_decent_allow_dup_witness,
   disproof_m06_decent_skip_prefix_consistency,
   disproof_m07_learning_admit_anchor_regression,
   disproof_m08_learning_skip_sleep_mdl,
   disproof_m09_teaching_leak_full_proof,
   disproof_m10_oss_downgrade_c3a⟩

-- ============================================================================
-- Cross-Canon Composition Theorem: TrustedClosure (Kernel #6) × VeriWorldControl
-- ============================================================================

theorem veriWorld_trustedClosure_composition_sound
    (b : VeriWorldBundle)
    (inp : ConstellationCore.TrustedClosure.QedLeafInputs)
    (env : List ConstellationCore.TrustedClosure.DeclNode)
    (roots : List Nat) (fuel : Nat) (f : Nat → List Nat)
    (hAdmit : veriWorldTrustedClosureAdmit b inp = true)
    (hClosZero :
      ConstellationCore.TrustedClosure.countSmuggled env false
        (ConstellationCore.TrustedClosure.stmtClosure env roots fuel) = 0) :
    (b.os.halted = false ∧ b.os.dirtyCaps = 0 ∧ b.os.liveRoot = b.os.cleanRoot) ∧
    ((advanceChunkedKemRatchet b.crypto b.msgEpoch).advKnowsKey = false ∧
      (advanceChunkedKemRatchet b.crypto b.msgEpoch).epoch = b.crypto.epoch + 1) ∧
    (b.decent.leafDigestBytes = 32 ∧ b.decent.duplicateWitnesses = 0) ∧
    (b.learning.wakeRegressions < b.learning.wakeFixes ∧
      b.learning.anchorBefore ≤ b.learning.anchorAfter) ∧
    (b.teaching.errorMeasureAfter < b.teaching.errorMeasureBefore ∧
      b.teaching.answerLeaked = false) ∧
    (b.oss.buildHashA = b.oss.buildHashB ∧ b.oss.sorryCount = 0 ∧
      b.oss.customAxiomCount = 0 ∧ b.oss.nativeDecideCount = 0) ∧
    (inp.smuggledCount = 0 ∧ inp.axiomStubs = 0 ∧
      inp.incompleteCount = 0 ∧ inp.forbiddenAxioms = 0) ∧
    (ConstellationCore.TrustedClosure.countSmuggled
        (ConstellationCore.TrustedClosure.replaceProofDeps f env) false
        (ConstellationCore.TrustedClosure.stmtClosure
          (ConstellationCore.TrustedClosure.replaceProofDeps f env) roots fuel) = 0 ∧
      ∀ id, ConstellationCore.TrustedClosure.memNat id
        (ConstellationCore.TrustedClosure.stmtClosure env roots fuel) = true →
        ConstellationCore.TrustedClosure.isTrustedStratum false
          (ConstellationCore.TrustedClosure.lookupStratum env id) = true) := by
  unfold veriWorldTrustedClosureAdmit at hAdmit
  have hVw := vw_bool_and_left hAdmit
  have hTc := vw_bool_and_right hAdmit
  have sVw := veriWorldControl_six_pillar_sound b hVw
  have sTc := ConstellationCore.TrustedClosure.evalQedLeafGate_sound inp hTc
  have hInv :
      ConstellationCore.TrustedClosure.countSmuggled
        (ConstellationCore.TrustedClosure.replaceProofDeps f env) false
        (ConstellationCore.TrustedClosure.stmtClosure
          (ConstellationCore.TrustedClosure.replaceProofDeps f env) roots fuel) = 0 := by
    rw [ConstellationCore.TrustedClosure.countSmuggled_ignores_proof_body]
    exact hClosZero
  have hAllTrusted :=
    (ConstellationCore.TrustedClosure.countSmuggled_zero_iff_all_trusted
      env false (ConstellationCore.TrustedClosure.stmtClosure env roots fuel)).mp hClosZero
  exact ⟨sVw.1,
    sVw.2.1,
    ⟨sVw.2.2.1.1, sVw.2.2.1.2.2.1⟩,
    ⟨sVw.2.2.2.1.1, sVw.2.2.2.1.2.2⟩,
    ⟨sVw.2.2.2.2.1.1, sVw.2.2.2.2.1.2.2⟩,
    ⟨sVw.2.2.2.2.2.2.1, sVw.2.2.2.2.2.2.2.1, sVw.2.2.2.2.2.2.2.2.1, sVw.2.2.2.2.2.2.2.2.2⟩,
    ⟨sTc.2.2.2.2.2.2.1, sTc.2.2.2.1, sTc.2.2.2.2.1, sTc.2.2.2.2.2.1⟩,
    ⟨hInv, hAllTrusted⟩⟩

end ConstellationCore.VeriWorldControl
