/-
  ConstellationCore.ResiliCompress — Pillar 36 (v3.0.0 Six-Pillar Wave 91 Canon)
  Pure-Init Lean 4.37.0 · Zero Mathlib · Zero Classical.choice · Zero Quot.sound · Zero sorryAx.

  Unifies late-2026 breakthroughs across all Core Mission Pillars:
    1. Crypto 1      : ResiliTFHE (arXiv:2612.08522) Alg. 1 NTT ABFT + DMR shadow counters
    2. Crypto 2      : ResiliTFHE Alg. 2 VCMM ABFT + Free-XOR (arXiv:2610.29983) noise budget
    3. Teaching/OSS  : Knowledge Compression Debt (arXiv:2612.04372) exact cross-multiplied order + monolith cap
    4. Learning      : S-Code (arXiv:2612.07455) fail-then-pass experience + 2-evaluator shared skill registry
    5. OS            : mprotect(PROT_READ) immutable NTT twiddle table + SIGSEGV containment + seccomp/rlimit
    6. Decentralized : Outsourced TFHE Byzantine compute quorum (n >= 3f+1, t >= f+1) + SLSA recursive closure
    7. Teaching      : Socratic Commit-Before-Reveal mastery gate + end-to-end 7-domain bundle
-/

namespace ConstellationCore.ResiliCompress

-- =========================================================================
-- Core Specifications & Executable Admission Predicates
-- =========================================================================

/-- Domain 1 (Crypto 1): ResiliTFHE (arXiv:2612.08522) Alg. 1 NTT ABFT + DMR shadow counters. -/
structure NttAbftCase where
  qMod : Nat
  cIn : Nat
  cOut : Nat
  jIdx : Nat
  jShadow : Nat
  iIdx : Nat
  iShadow : Nat
  faultDelta : Nat
  deriving DecidableEq, Repr

def nttAbftAdmit (c : NttAbftCase) : Bool :=
  (c.qMod >= 2) &&
  (c.cIn % c.qMod == c.cOut % c.qMod) &&
  (c.jIdx == c.jShadow) &&
  (c.iIdx == c.iShadow) &&
  (c.faultDelta == 0)

/-- Domain 2 (Crypto 2): ResiliTFHE Alg. 2 VCMM ABFT + Free-XOR (arXiv:2610.29983) noise budget. -/
structure VcmmFreeXorCase where
  qMod : Nat
  c0 : Nat
  c1 : Nat
  muPlus : Nat
  muMinus : Nat
  y0 : Nat
  y1 : Nat
  y2 : Nat
  y3 : Nat
  iIdx : Nat
  iShadow : Nat
  sigmaA : Nat
  sigmaB : Nat
  sigmaMax : Nat
  deriving DecidableEq, Repr

def vcmmFreeXorAdmit (c : VcmmFreeXorCase) : Bool :=
  (c.qMod >= 2) &&
  ((c.c0 * c.muPlus + c.c1 * c.muMinus) % c.qMod == (c.y0 + c.y1 + c.y2 + c.y3) % c.qMod) &&
  (c.iIdx == c.iShadow) &&
  (c.sigmaA + c.sigmaB <= c.sigmaMax)

/-- Domain 3 (Teaching / OSS): arXiv:2612.04372 Knowledge Compression Debt cross-multiplied law. -/
structure CompressionDebtCase where
  sw : Nat
  pu : Nat
  pwNew : Nat
  swRef : Nat
  puRef : Nat
  pwRef : Nat
  deriving DecidableEq, Repr

/-- Exact integer cross-multiplication for delta_new < delta_ref plus anti-monolith cap pwNew < 2 * pwRef. -/
def compressionDebtAdmit (c : CompressionDebtCase) : Bool :=
  (c.sw >= 1) && (c.pu >= 1) && (c.pwNew >= 1) &&
  (c.swRef >= 1) && (c.puRef >= 1) && (c.pwRef >= 1) &&
  (c.pwNew * c.pwNew * c.swRef * c.puRef < c.pwRef * c.pwRef * c.sw * c.pu) &&
  (c.pwNew < 2 * c.pwRef)

/-- Domain 4 (Learning): S-Code (arXiv:2612.07455) Experience + 2-Evaluator Shared Skill Registry. -/
structure SCodeSkillCase where
  checkBeforeFail : Bool
  editApplied : Bool
  checkAfterPass : Bool
  acqTs : Nat
  privacyResetRho : Nat
  ageDays : Nat
  permDelta : Nat
  secretsFound : Nat
  pubId : Nat
  eval1Id : Nat
  eval2Id : Nat
  eval1Pass : Bool
  eval2Pass : Bool
  deriving DecidableEq, Repr

def scodeSkillAdmit (c : SCodeSkillCase) : Bool :=
  c.checkBeforeFail && c.editApplied && c.checkAfterPass &&
  (c.acqTs > c.privacyResetRho) &&
  (c.ageDays <= 90) &&
  (c.permDelta == 0) &&
  (c.secretsFound == 0) &&
  (c.eval1Id != c.pubId) &&
  (c.eval2Id != c.pubId) &&
  (c.eval1Id != c.eval2Id) &&
  c.eval1Pass && c.eval2Pass

/-- Domain 5 (OS): mprotect(PROT_READ) immutable NTT twiddle table & Linux fault containment. -/
structure OsMprotectCase where
  protRead : Bool
  protWrite : Bool
  nnpEnabled : Bool
  seccompArchOk : Bool
  rlimitOk : Bool
  envSanitized : Bool
  sigsegvCaught : Bool
  abftClean : Bool
  deriving DecidableEq, Repr

def osMprotectAdmit (c : OsMprotectCase) : Bool :=
  c.protRead && !c.protWrite && c.nnpEnabled && c.seccompArchOk &&
  c.rlimitOk && c.envSanitized && c.sigsegvCaught && c.abftClean

/-- Domain 6 (Decentralized): Outsourced TFHE Byzantine compute quorum + SLSA recursive closure. -/
structure TfheQuorumCase where
  nWorkers : Nat
  fByz : Nat
  tAgree : Nat
  abftFailCount : Nat
  unhashedDeps : Nat
  attestationSigOk : Bool
  deriving DecidableEq, Repr

def tfheQuorumAdmit (c : TfheQuorumCase) : Bool :=
  (c.nWorkers >= 3 * c.fByz + 1) &&
  (c.tAgree >= c.fByz + 1) &&
  (c.abftFailCount == 0) &&
  (c.unhashedDeps == 0) &&
  c.attestationSigOk

/-- Domain 7 (Teaching): Socratic Commit-Before-Reveal mastery gate. -/
structure PedagogyDrillCase where
  gatePassed : Bool
  commitRound : Nat
  revealRound : Nat
  mutantCaught : Bool
  claimedGain : Nat
  maxGain : Nat
  deriving DecidableEq, Repr

def pedagogyDrillAdmit (c : PedagogyDrillCase) : Bool :=
  c.gatePassed && (c.commitRound < c.revealRound) && c.mutantCaught &&
  (c.claimedGain >= 1) && (c.claimedGain <= c.maxGain)

/-- Unified 7-domain ResiliCompress Sovereign Bundle. -/
structure ResiliCompressBundle where
  ntt : NttAbftCase
  vcmm : VcmmFreeXorCase
  debt : CompressionDebtCase
  scode : SCodeSkillCase
  os : OsMprotectCase
  quorum : TfheQuorumCase
  pedagogy : PedagogyDrillCase
  deriving DecidableEq, Repr

def resiliCompressBundleAdmit (b : ResiliCompressBundle) : Bool :=
  nttAbftAdmit b.ntt &&
  vcmmFreeXorAdmit b.vcmm &&
  compressionDebtAdmit b.debt &&
  scodeSkillAdmit b.scode &&
  osMprotectAdmit b.os &&
  tfheQuorumAdmit b.quorum &&
  pedagogyDrillAdmit b.pedagogy

/-- Deterministic tagged golden-vector union & evaluator for Diffo C3/A parity. -/
inductive GoldenVectorInput where
  | ntt (c : NttAbftCase)
  | vcmm (c : VcmmFreeXorCase)
  | debt (c : CompressionDebtCase)
  | scode (c : SCodeSkillCase)
  | os (c : OsMprotectCase)
  | quorum (c : TfheQuorumCase)
  | pedagogy (c : PedagogyDrillCase)
  | bundle (b : ResiliCompressBundle)
  deriving DecidableEq, Repr

def evalGoldenVector (v : GoldenVectorInput) : Bool :=
  match v with
  | .ntt c => nttAbftAdmit c
  | .vcmm c => vcmmFreeXorAdmit c
  | .debt c => compressionDebtAdmit c
  | .scode c => scodeSkillAdmit c
  | .os c => osMprotectAdmit c
  | .quorum c => tfheQuorumAdmit c
  | .pedagogy c => pedagogyDrillAdmit c
  | .bundle b => resiliCompressBundleAdmit b

-- =========================================================================
-- Mutant Predicates & Concrete Witness Instances (M01..M08 + Table 1 MVT)
-- =========================================================================

def mutantM01NttSkipAbft (c : NttAbftCase) : Bool :=
  (c.qMod >= 2) &&
  (c.jIdx == c.jShadow) &&
  (c.iIdx == c.iShadow) &&
  (c.faultDelta == 0)

def mutantM02VcmmSkipDmr (c : VcmmFreeXorCase) : Bool :=
  (c.qMod >= 2) &&
  ((c.c0 * c.muPlus + c.c1 * c.muMinus) % c.qMod == (c.y0 + c.y1 + c.y2 + c.y3) % c.qMod) &&
  (c.sigmaA + c.sigmaB <= c.sigmaMax)

def mutantM03DebtAdmitMonolith (c : CompressionDebtCase) : Bool :=
  (c.sw >= 1) && (c.pu >= 1) && (c.pwNew >= 1) &&
  (c.swRef >= 1) && (c.puRef >= 1) && (c.pwRef >= 1) &&
  (c.pwNew * c.pwNew * c.swRef * c.puRef < c.pwRef * c.pwRef * c.sw * c.pu)

def mutantM04DebtInvertSign (c : CompressionDebtCase) : Bool :=
  (c.sw >= 1) && (c.pu >= 1) && (c.pwNew >= 1) &&
  (c.swRef >= 1) && (c.puRef >= 1) && (c.pwRef >= 1) &&
  (c.pwNew * c.pwNew * c.swRef * c.puRef > c.pwRef * c.pwRef * c.sw * c.pu) &&
  (c.pwNew < 2 * c.pwRef)

def mutantM05ScodeSelfEval (c : SCodeSkillCase) : Bool :=
  c.checkBeforeFail && c.editApplied && c.checkAfterPass &&
  (c.acqTs > c.privacyResetRho) &&
  (c.ageDays <= 90) &&
  (c.permDelta == 0) &&
  (c.secretsFound == 0) &&
  (c.eval1Id != c.eval2Id) &&
  c.eval1Pass && c.eval2Pass

def mutantM06OsSkipProtWrite (c : OsMprotectCase) : Bool :=
  c.protRead && c.nnpEnabled && c.seccompArchOk &&
  c.rlimitOk && c.envSanitized && c.sigsegvCaught && c.abftClean

def mutantM07QuorumUnderByz (c : TfheQuorumCase) : Bool :=
  (c.nWorkers >= 3 * c.fByz + 1) &&
  (c.tAgree >= 1) &&
  (c.abftFailCount == 0) &&
  (c.unhashedDeps == 0) &&
  c.attestationSigOk

def mutantM08PedagogySkipOrder (c : PedagogyDrillCase) : Bool :=
  c.gatePassed && c.mutantCaught &&
  (c.claimedGain >= 1) && (c.claimedGain <= c.maxGain)

def wM01 : NttAbftCase :=
  { qMod := 12289, cIn := 4120, cOut := 4121,
    jIdx := 8, jShadow := 8, iIdx := 4, iShadow := 4, faultDelta := 0 }

def wM02 : VcmmFreeXorCase :=
  { qMod := 12289, c0 := 5, c1 := 7, muPlus := 10, muMinus := 20,
    y0 := 40, y1 := 50, y2 := 50, y3 := 50,
    iIdx := 3, iShadow := 4, sigmaA := 12, sigmaB := 15, sigmaMax := 40 }

def wM03 : CompressionDebtCase :=
  { sw := 24, pu := 500000, pwNew := 600,
    swRef := 24, puRef := 50000, pwRef := 265 }

def wM04 : CompressionDebtCase :=
  { sw := 24, pu := 249127, pwNew := 350,
    swRef := 24, puRef := 249127, pwRef := 265 }

def wM05 : SCodeSkillCase :=
  { checkBeforeFail := true, editApplied := true, checkAfterPass := true,
    acqTs := 200, privacyResetRho := 100, ageDays := 15,
    permDelta := 0, secretsFound := 0,
    pubId := 10, eval1Id := 10, eval2Id := 20,
    eval1Pass := true, eval2Pass := true }

def wM06 : OsMprotectCase :=
  { protRead := true, protWrite := true, nnpEnabled := true, seccompArchOk := true,
    rlimitOk := true, envSanitized := true, sigsegvCaught := true, abftClean := true }

def wM07 : TfheQuorumCase :=
  { nWorkers := 7, fByz := 2, tAgree := 2,
    abftFailCount := 0, unhashedDeps := 0, attestationSigOk := true }

def wM08 : PedagogyDrillCase :=
  { gatePassed := true, commitRound := 4, revealRound := 4,
    mutantCaught := true, claimedGain := 10, maxGain := 10 }

/-- arXiv:2612.04372 Table 1 Mean Value Theorem refactor witness (factored pw=265 vs bloated pwRef=350). -/
def wMvtTable1Refactor : CompressionDebtCase :=
  { sw := 24, pu := 249127, pwNew := 265,
    swRef := 24, puRef := 249127, pwRef := 350 }

def wCleanBundle : ResiliCompressBundle :=
  { ntt := { qMod := 12289, cIn := 4120, cOut := 4120, jIdx := 8, jShadow := 8, iIdx := 4, iShadow := 4, faultDelta := 0 }
    vcmm := { qMod := 12289, c0 := 5, c1 := 7, muPlus := 10, muMinus := 20, y0 := 40, y1 := 50, y2 := 50, y3 := 50,
              iIdx := 3, iShadow := 3, sigmaA := 12, sigmaB := 15, sigmaMax := 40 }
    debt := wMvtTable1Refactor
    scode := { checkBeforeFail := true, editApplied := true, checkAfterPass := true,
               acqTs := 200, privacyResetRho := 100, ageDays := 15, permDelta := 0, secretsFound := 0,
               pubId := 10, eval1Id := 11, eval2Id := 12, eval1Pass := true, eval2Pass := true }
    os := { protRead := true, protWrite := false, nnpEnabled := true, seccompArchOk := true,
            rlimitOk := true, envSanitized := true, sigsegvCaught := true, abftClean := true }
    quorum := { nWorkers := 7, fByz := 2, tAgree := 3, abftFailCount := 0, unhashedDeps := 0, attestationSigOk := true }
    pedagogy := { gatePassed := true, commitRound := 1, revealRound := 2, mutantCaught := true, claimedGain := 10, maxGain := 10 } }

-- =========================================================================
-- Constructive Pure-Init Helpers (Zero Classical.choice, Zero Quot.sound)
-- =========================================================================

private theorem and_left {a b : Bool} (h : (a && b) = true) : a = true := by
  cases a with
  | true => rfl
  | false => cases h

private theorem and_right {a b : Bool} (h : (a && b) = true) : b = true := by
  cases a with
  | true => exact h
  | false => cases h

private theorem nat_beq_true {a b : Nat} (h : (a == b) = true) : a = b :=
  Nat.eq_of_beq_eq_true h

private theorem nat_beq_false_of_ne {a b : Nat} (h : a ≠ b) : (a == b) = false := by
  cases hq : (a == b) with
  | false => rfl
  | true => exact False.elim (h (Nat.eq_of_beq_eq_true hq))

private theorem nat_beq_zero_false_of_gt {n : Nat} (h : n > 0) : (n == 0) = false := by
  cases n with
  | zero => exact False.elim (Nat.lt_irrefl 0 h)
  | succ _ => rfl

private theorem nat_bne_true {a b : Nat} (h : (a != b) = true) : a ≠ b := by
  intro heq
  rw [heq] at h
  have hself : (b != b) = false := by
    change (!Nat.beq b b) = false
    rw [Nat.beq_refl]
    rfl
  rw [hself] at h
  cases h

private theorem decide_true_of {p : Prop} [inst : Decidable p] (h : p) : decide p = true := by
  cases inst with
  | isTrue _ => rfl
  | isFalse hn => exact False.elim (hn h)

private theorem decide_lt_false {a b : Nat} (h : b ≤ a) : decide (a < b) = false := by
  cases hd : decide (a < b) with
  | false => rfl
  | true => exact False.elim (Nat.not_lt_of_ge h (of_decide_eq_true hd))

private theorem decide_le_false {a b : Nat} (h : b < a) : decide (a ≤ b) = false := by
  cases hd : decide (a ≤ b) with
  | false => rfl
  | true => exact False.elim (Nat.not_le_of_gt h (of_decide_eq_true hd))

private theorem decide_gt_false {a b : Nat} (h : a ≤ b) : decide (a > b) = false :=
  decide_lt_false h

private theorem false_and_left (b : Bool) : (false && b) = false := rfl
private theorem and_false_right (a : Bool) : (a && false) = false := by cases a <;> rfl

-- =========================================================================
-- Domain 1 (Crypto 1): ResiliTFHE Alg. 1 NTT ABFT + DMR Shadow Counters
-- =========================================================================

theorem ntt_abft_requires_valid_modulus (c : NttAbftCase) (h : nttAbftAdmit c = true) :
    c.qMod ≥ 2 := by
  unfold nttAbftAdmit at h
  exact of_decide_eq_true (and_left (and_left (and_left (and_left h))))

theorem ntt_abft_checksum_congruence (c : NttAbftCase) (h : nttAbftAdmit c = true) :
    c.cIn % c.qMod = c.cOut % c.qMod := by
  unfold nttAbftAdmit at h
  exact nat_beq_true (and_right (and_left (and_left (and_left h))))

theorem ntt_abft_dmr_counters_equal (c : NttAbftCase) (h : nttAbftAdmit c = true) :
    c.jIdx = c.jShadow ∧ c.iIdx = c.iShadow := by
  unfold nttAbftAdmit at h
  have h4 := and_left h
  have h3 := and_left h4
  exact ⟨nat_beq_true (and_right h3), nat_beq_true (and_right h4)⟩

theorem ntt_abft_catches_checksum_mismatch (c : NttAbftCase)
    (h : c.cIn % c.qMod ≠ c.cOut % c.qMod) :
    nttAbftAdmit c = false := by
  unfold nttAbftAdmit
  rw [nat_beq_false_of_ne h, and_false_right, false_and_left, false_and_left, false_and_left]

theorem ntt_abft_catches_j_dmr_glitch (c : NttAbftCase) (h : c.jIdx ≠ c.jShadow) :
    nttAbftAdmit c = false := by
  unfold nttAbftAdmit
  rw [nat_beq_false_of_ne h, and_false_right, false_and_left, false_and_left]

theorem ntt_abft_catches_nonzero_fault_delta (c : NttAbftCase) (h : c.faultDelta > 0) :
    nttAbftAdmit c = false := by
  unfold nttAbftAdmit
  rw [nat_beq_zero_false_of_gt h, and_false_right]

-- =========================================================================
-- Domain 2 (Crypto 2): ResiliTFHE Alg. 2 VCMM ABFT + Free-XOR Noise Budget
-- =========================================================================

theorem vcmm_requires_valid_modulus (c : VcmmFreeXorCase) (h : vcmmFreeXorAdmit c = true) :
    c.qMod ≥ 2 := by
  unfold vcmmFreeXorAdmit at h
  exact of_decide_eq_true (and_left (and_left (and_left h)))

theorem vcmm_abft_linear_checksum_exact (c : VcmmFreeXorCase) (h : vcmmFreeXorAdmit c = true) :
    (c.c0 * c.muPlus + c.c1 * c.muMinus) % c.qMod = (c.y0 + c.y1 + c.y2 + c.y3) % c.qMod := by
  unfold vcmmFreeXorAdmit at h
  exact nat_beq_true (and_right (and_left (and_left h)))

theorem vcmm_dmr_rejects_counter_glitch (c : VcmmFreeXorCase) (h : c.iIdx ≠ c.iShadow) :
    vcmmFreeXorAdmit c = false := by
  unfold vcmmFreeXorAdmit
  rw [nat_beq_false_of_ne h, and_false_right, false_and_left]

theorem freexor_noise_budget_bounded (c : VcmmFreeXorCase) (h : vcmmFreeXorAdmit c = true) :
    c.sigmaA + c.sigmaB ≤ c.sigmaMax := by
  unfold vcmmFreeXorAdmit at h
  exact of_decide_eq_true (and_right h)

theorem freexor_rejects_noise_overflow (c : VcmmFreeXorCase)
    (h : c.sigmaA + c.sigmaB > c.sigmaMax) :
    vcmmFreeXorAdmit c = false := by
  unfold vcmmFreeXorAdmit
  rw [decide_le_false h, and_false_right]

-- =========================================================================
-- Domain 3 (Teaching / OSS): arXiv:2612.04372 Knowledge Compression Debt
-- =========================================================================

theorem compression_debt_strict_cross_mul (c : CompressionDebtCase)
    (h : compressionDebtAdmit c = true) :
    c.pwNew * c.pwNew * c.swRef * c.puRef < c.pwRef * c.pwRef * c.sw * c.pu := by
  unfold compressionDebtAdmit at h
  exact of_decide_eq_true (and_right (and_left h))

theorem compression_debt_rejects_monolith_bloat (c : CompressionDebtCase)
    (h : c.pwNew ≥ 2 * c.pwRef) :
    compressionDebtAdmit c = false := by
  unfold compressionDebtAdmit
  rw [decide_lt_false h, and_false_right]

theorem compression_debt_matched_refactor_admits (c : CompressionDebtCase)
    (hsw : c.sw = c.swRef) (hpu : c.pu = c.puRef)
    (hsw1 : c.sw ≥ 1) (hpu1 : c.pu ≥ 1) (hpw1 : c.pwNew ≥ 1)
    (hlt : c.pwNew < c.pwRef) :
    compressionDebtAdmit c = true := by
  have hpwRef1 : c.pwRef ≥ 1 := Nat.le_trans hpw1 (Nat.le_of_lt hlt)
  have hsq : c.pwNew * c.pwNew < c.pwRef * c.pwRef :=
    Nat.lt_of_lt_of_le
      (Nat.mul_lt_mul_of_pos_left hlt hpw1)
      (Nat.mul_le_mul_right c.pwRef (Nat.le_of_lt hlt))
  have hmul1 : c.pwNew * c.pwNew * c.sw < c.pwRef * c.pwRef * c.sw :=
    Nat.mul_lt_mul_of_pos_right hsq hsw1
  have hmul2 : c.pwNew * c.pwNew * c.sw * c.pu < c.pwRef * c.pwRef * c.sw * c.pu :=
    Nat.mul_lt_mul_of_pos_right hmul1 hpu1
  have hcap : c.pwNew < 2 * c.pwRef := by
    rw [Nat.two_mul]
    exact Nat.lt_of_lt_of_le hlt (Nat.le_add_right c.pwRef c.pwRef)
  unfold compressionDebtAdmit
  rw [← hsw, ← hpu]
  rw [decide_true_of hsw1, decide_true_of hpu1, decide_true_of hpw1,
      decide_true_of hpwRef1, decide_true_of hmul2, decide_true_of hcap]
  rfl

theorem compression_debt_matched_regression_rejects (c : CompressionDebtCase)
    (hsw : c.sw = c.swRef) (hpu : c.pu = c.puRef) (hge : c.pwRef ≤ c.pwNew) :
    compressionDebtAdmit c = false := by
  have hsq : c.pwRef * c.pwRef ≤ c.pwNew * c.pwNew := Nat.mul_le_mul hge hge
  have hmul1 : c.pwRef * c.pwRef * c.sw ≤ c.pwNew * c.pwNew * c.sw :=
    Nat.mul_le_mul_right c.sw hsq
  have hmul2 : c.pwRef * c.pwRef * c.sw * c.pu ≤ c.pwNew * c.pwNew * c.sw * c.pu :=
    Nat.mul_le_mul_right c.pu hmul1
  unfold compressionDebtAdmit
  rw [← hsw, ← hpu]
  rw [decide_lt_false hmul2, and_false_right, false_and_left]

theorem compression_debt_rejects_zero_proof (c : CompressionDebtCase) (h : c.pwNew = 0) :
    compressionDebtAdmit c = false := by
  unfold compressionDebtAdmit
  rw [h]
  have hf : decide (0 ≥ 1) = false := rfl
  rw [hf, and_false_right, false_and_left, false_and_left, false_and_left,
      false_and_left, false_and_left]

theorem compression_debt_mvt_table1_beats_monolith :
    compressionDebtAdmit wMvtTable1Refactor = true ∧
    (265 * 265 * 24 * 4713 < 4713 * 4713 * 24 * 249127) := by
  decide

-- =========================================================================
-- Domain 4 (Learning): S-Code (arXiv:2612.07455) Experience & Shared Skills
-- =========================================================================

theorem scode_requires_fail_then_pass (c : SCodeSkillCase) (h : scodeSkillAdmit c = true) :
    c.checkBeforeFail = true ∧ c.editApplied = true ∧ c.checkAfterPass = true := by
  unfold scodeSkillAdmit at h
  have h3 := and_left (and_left (and_left (and_left (and_left (and_left (and_left (and_left (and_left h))))))))
  have h2 := and_left h3
  exact ⟨and_left h2, and_right h2, and_right h3⟩

theorem scode_rejects_pre_reset_experience (c : SCodeSkillCase)
    (h : c.acqTs ≤ c.privacyResetRho) :
    scodeSkillAdmit c = false := by
  unfold scodeSkillAdmit
  rw [decide_gt_false h, and_false_right, false_and_left, false_and_left, false_and_left,
      false_and_left, false_and_left, false_and_left, false_and_left, false_and_left]

theorem scode_rejects_expired_experience (c : SCodeSkillCase) (h : c.ageDays > 90) :
    scodeSkillAdmit c = false := by
  unfold scodeSkillAdmit
  rw [decide_le_false h, and_false_right, false_and_left, false_and_left, false_and_left,
      false_and_left, false_and_left, false_and_left, false_and_left]

theorem scode_forbids_permission_escalation (c : SCodeSkillCase) (h : c.permDelta > 0) :
    scodeSkillAdmit c = false := by
  unfold scodeSkillAdmit
  rw [nat_beq_zero_false_of_gt h, and_false_right, false_and_left, false_and_left,
      false_and_left, false_and_left, false_and_left, false_and_left]

theorem scode_forbids_secret_leak (c : SCodeSkillCase) (h : c.secretsFound > 0) :
    scodeSkillAdmit c = false := by
  unfold scodeSkillAdmit
  rw [nat_beq_zero_false_of_gt h, and_false_right, false_and_left, false_and_left,
      false_and_left, false_and_left, false_and_left]

theorem scode_requires_two_distinct_nonpub_evaluators (c : SCodeSkillCase)
    (h : scodeSkillAdmit c = true) :
    c.eval1Id ≠ c.pubId ∧ c.eval2Id ≠ c.pubId ∧ c.eval1Id ≠ c.eval2Id ∧
    c.eval1Pass = true ∧ c.eval2Pass = true := by
  unfold scodeSkillAdmit at h
  have h11 := and_left h
  have h10 := and_left h11
  have h9 := and_left h10
  have h8 := and_left h9
  exact ⟨nat_bne_true (and_right h8), nat_bne_true (and_right h9),
         nat_bne_true (and_right h10), and_right h11, and_right h⟩

-- =========================================================================
-- Domain 5 (OS): mprotect(PROT_READ) Immutable Table & Fault Containment
-- =========================================================================

theorem os_mprotect_forbids_writable_table (c : OsMprotectCase) (h : c.protWrite = true) :
    osMprotectAdmit c = false := by
  unfold osMprotectAdmit
  rw [h, show (!true) = false from rfl, and_false_right, false_and_left, false_and_left,
      false_and_left, false_and_left, false_and_left, false_and_left]

theorem os_mprotect_requires_sigsegv_containment (c : OsMprotectCase) (h : c.sigsegvCaught = false) :
    osMprotectAdmit c = false := by
  unfold osMprotectAdmit
  rw [h, and_false_right, false_and_left]

theorem os_mprotect_requires_abft_clean (c : OsMprotectCase) (h : c.abftClean = false) :
    osMprotectAdmit c = false := by
  unfold osMprotectAdmit
  rw [h, and_false_right]

theorem os_mprotect_requires_full_hardening (c : OsMprotectCase) (h : osMprotectAdmit c = true) :
    c.protRead = true ∧ c.protWrite = false ∧ c.nnpEnabled = true ∧ c.seccompArchOk = true ∧
    c.rlimitOk = true ∧ c.envSanitized = true ∧ c.sigsegvCaught = true ∧ c.abftClean = true := by
  unfold osMprotectAdmit at h
  have h7 := and_left h
  have h6 := and_left h7
  have h5 := and_left h6
  have h4 := and_left h5
  have h3 := and_left h4
  have h2 := and_left h3
  have hpw : c.protWrite = false := by
    have hnot := and_right h2
    cases hcw : c.protWrite with
    | false => rfl
    | true => rw [hcw] at hnot; cases hnot
  exact ⟨and_left h2, hpw, and_right h3, and_right h4, and_right h5,
         and_right h6, and_right h7, and_right h⟩

-- =========================================================================
-- Domain 6 (Decentralized): Outsourced TFHE Byzantine Quorum + SLSA Closure
-- =========================================================================

theorem tfhe_quorum_guarantees_honest_worker (c : TfheQuorumCase) (h : tfheQuorumAdmit c = true) :
    c.tAgree > c.fByz ∧ c.nWorkers ≥ 3 * c.fByz + 1 := by
  unfold tfheQuorumAdmit at h
  have h2 := and_left (and_left (and_left h))
  have hn : c.nWorkers ≥ 3 * c.fByz + 1 := of_decide_eq_true (and_left h2)
  have ht : c.tAgree ≥ c.fByz + 1 := of_decide_eq_true (and_right h2)
  exact ⟨ht, hn⟩

theorem tfhe_quorum_rejects_abft_fault (c : TfheQuorumCase) (h : c.abftFailCount > 0) :
    tfheQuorumAdmit c = false := by
  unfold tfheQuorumAdmit
  rw [nat_beq_zero_false_of_gt h, and_false_right, false_and_left, false_and_left]

theorem tfhe_quorum_requires_slsa_closure (c : TfheQuorumCase) (h : c.unhashedDeps > 0) :
    tfheQuorumAdmit c = false := by
  unfold tfheQuorumAdmit
  rw [nat_beq_zero_false_of_gt h, and_false_right, false_and_left]

-- =========================================================================
-- Domain 7 (Teaching): Socratic Commit-Before-Reveal Mastery Gate
-- =========================================================================

theorem pedagogy_rejects_precommit_peek (c : PedagogyDrillCase)
    (h : c.commitRound ≥ c.revealRound) :
    pedagogyDrillAdmit c = false := by
  unfold pedagogyDrillAdmit
  rw [decide_lt_false h, and_false_right, false_and_left, false_and_left, false_and_left]

theorem pedagogy_requires_bounded_gain_and_mutant (c : PedagogyDrillCase)
    (h : pedagogyDrillAdmit c = true) :
    c.gatePassed = true ∧ c.mutantCaught = true ∧
    c.claimedGain ≥ 1 ∧ c.claimedGain ≤ c.maxGain := by
  unfold pedagogyDrillAdmit at h
  have h4 := and_left h
  have h3 := and_left h4
  have h2 := and_left h3
  exact ⟨and_left h2, and_right h3, of_decide_eq_true (and_right h4), of_decide_eq_true (and_right h)⟩

-- =========================================================================
-- BugInjection Formal Disproofs (M01..M08) & End-to-End Bundle Soundness
-- =========================================================================

theorem disproof_m01_ntt_abft_bypass :
    mutantM01NttSkipAbft wM01 = true ∧ nttAbftAdmit wM01 = false := by
  decide

theorem disproof_m02_vcmm_dmr_bypass :
    mutantM02VcmmSkipDmr wM02 = true ∧ vcmmFreeXorAdmit wM02 = false := by
  decide

theorem disproof_m03_monolith_debt_admit :
    mutantM03DebtAdmitMonolith wM03 = true ∧ compressionDebtAdmit wM03 = false := by
  decide

theorem disproof_m04_debt_sign_invert :
    mutantM04DebtInvertSign wM04 = true ∧ compressionDebtAdmit wM04 = false := by
  decide

theorem disproof_m05_scode_self_eval :
    mutantM05ScodeSelfEval wM05 = true ∧ scodeSkillAdmit wM05 = false := by
  decide

theorem disproof_m06_os_writable_twiddle :
    mutantM06OsSkipProtWrite wM06 = true ∧ osMprotectAdmit wM06 = false := by
  decide

theorem disproof_m07_quorum_byz_majority :
    mutantM07QuorumUnderByz wM07 = true ∧ tfheQuorumAdmit wM07 = false := by
  decide

theorem disproof_m08_precommit_peek :
    mutantM08PedagogySkipOrder wM08 = true ∧ pedagogyDrillAdmit wM08 = false := by
  decide

theorem resiliCompressBundleAdmit_sound (b : ResiliCompressBundle)
    (h : resiliCompressBundleAdmit b = true) :
    b.ntt.cIn % b.ntt.qMod = b.ntt.cOut % b.ntt.qMod ∧
    b.vcmm.sigmaA + b.vcmm.sigmaB ≤ b.vcmm.sigmaMax ∧
    b.debt.pwNew * b.debt.pwNew * b.debt.swRef * b.debt.puRef <
      b.debt.pwRef * b.debt.pwRef * b.debt.sw * b.debt.pu ∧
    b.scode.eval1Id ≠ b.scode.pubId ∧
    b.scode.eval2Id ≠ b.scode.pubId ∧
    b.scode.eval1Id ≠ b.scode.eval2Id ∧
    b.os.protWrite = false ∧
    b.os.sigsegvCaught = true ∧
    b.quorum.tAgree > b.quorum.fByz ∧
    b.pedagogy.commitRound < b.pedagogy.revealRound := by
  unfold resiliCompressBundleAdmit at h
  have h6 := and_left h
  have h5 := and_left h6
  have h4 := and_left h5
  have h3 := and_left h4
  have h2 := and_left h3
  have hNtt := and_left h2
  have hVcmm := and_right h2
  have hDebt := and_right h3
  have hScode := and_right h4
  have hOs := and_right h5
  have hQuorum := and_right h6
  have hPed := and_right h
  have hSc := scode_requires_two_distinct_nonpub_evaluators b.scode hScode
  have hOsH := os_mprotect_requires_full_hardening b.os hOs
  have hQ := tfhe_quorum_guarantees_honest_worker b.quorum hQuorum
  have hPedOrder : b.pedagogy.commitRound < b.pedagogy.revealRound := by
    unfold pedagogyDrillAdmit at hPed
    exact of_decide_eq_true (and_right (and_left (and_left (and_left hPed))))
  exact ⟨ntt_abft_checksum_congruence b.ntt hNtt,
         freexor_noise_budget_bounded b.vcmm hVcmm,
         compression_debt_strict_cross_mul b.debt hDebt,
         hSc.1, hSc.2.1, hSc.2.2.1,
         hOsH.2.1, hOsH.2.2.2.2.2.2.1,
         hQ.1, hPedOrder⟩

theorem resiliCompress_concrete_witness :
    resiliCompressBundleAdmit wCleanBundle = true ∧
    evalGoldenVector (.bundle wCleanBundle) = true ∧
    resiliCompressBundleAdmit { wCleanBundle with ntt := wM01 } = false ∧
    resiliCompressBundleAdmit { wCleanBundle with vcmm := wM02 } = false ∧
    resiliCompressBundleAdmit { wCleanBundle with debt := wM03 } = false ∧
    resiliCompressBundleAdmit { wCleanBundle with scode := wM05 } = false ∧
    resiliCompressBundleAdmit { wCleanBundle with os := wM06 } = false ∧
    resiliCompressBundleAdmit { wCleanBundle with quorum := wM07 } = false ∧
    resiliCompressBundleAdmit { wCleanBundle with pedagogy := wM08 } = false := by
  decide

end ConstellationCore.ResiliCompress
