/-
  ConstellationCore.RealCodeCvePedagogy — Pillar 52: Proof-Carrying Real-Code CVE Pedagogy
  & Curriculum Scheduling Canon (Promoted from ProofDojo Lab 10 Tier-1 Spec & Core Lemmas).

  Pure-Init Lean 4.37.0 | 0 Mathlib | 0 Classical.choice | 0 Quot.sound | 0 sorryAx | <= {propext}.
  Zero `partial`/`unsafe`/`extern`/`implemented_by`; zero `deriving Repr`/`BEq` on nested
  inductives (100% Palomar Kernel #6 `#trusted_closure` & Kernel #7 `QED_LEAF` clean).

  Dogfoods Pillar 51 (`ConstellationCore.UniversalSixPillarBridge`) and Pillar 24
  (`ConstellationCore.TrustedClosure`) so downstream curricula (e.g. `ProofDojo` Lab 10 / Lab 13)
  import Pillar 52 directly from vendored `ConstellationCoreSingle.lean` with 0 duplicated Spec LOC:
    1. OS (`ioUringCheriOk`): buffer-ring bounds & CHERI capability provenance tag
    2. Cryptography (`openMlsTreeKemOk`): anti-zombie TreeKEM leaf, parent-hash & ratchet mono
    3. Decentralized (`cometBftQuorumMerkleOk`): `3f < n`, `> 2n/3` quorums & `0x00`/`0x01` Merkle tags
    4. Learning (`fsrsRetrievabilityOk`, `outerFringeZpdAdmit`): FSRS-6 retrievability mono,
       Doignon-Falmagne outer-fringe bitmask scheduling, exact integer split-conformal coverage
       `ceil((1 - alpha) * (n + 1)) / (n + 1) >= 1 - alpha`, & Wilson ZPD band containment
    5. Open Source (`tufSnapshotPinOk`): TUF snapshot SHA pinning, non-expiry & anti-rollback
    6. Anti-Peek Commit-Before-Reveal (`cveAntiPeekOk`, `cveAwardedMastery`) & Kernel #6 composition
-/
import ConstellationCore.UniversalSixPillarBridge
import ConstellationCore.TrustedClosure

namespace ConstellationCore.RealCodeCvePedagogy

open ConstellationCore.UniversalSixPillarBridge
open ConstellationCore.TrustedClosure

/-! ### 0. Internal Constructive Boolean & Bitmask Helpers (Zero `Classical.choice`) -/

private theorem bool_and_elim {a b : Bool} (h : (a && b) = true) : a = true ∧ b = true := by
  cases a with
  | false => cases h
  | true =>
    cases b with
    | false => cases h
    | true => exact ⟨rfl, rfl⟩

private theorem bool_and_false_left (b : Bool) : (false && b) = false := rfl

private theorem bool_and_false_right : ∀ (a : Bool), (a && false) = false
  | true => rfl
  | false => rfl

private theorem nat_beq_false_of_pos : ∀ (n : Nat), 0 < n → Nat.beq n 0 = false
  | 0, h => nomatch h
  | _ + 1, _ => rfl

private theorem nat_beq_false_of_ne {a b : Nat} (h : a ≠ b) : Nat.beq a b = false := by
  cases hb : Nat.beq a b with
  | false => rfl
  | true => exact False.elim (h (Nat.eq_of_beq_eq_true hb))

private theorem nat_blt_false_of_ge {a b : Nat} (h : b ≤ a) : Nat.blt a b = false := by
  cases hb : Nat.blt a b with
  | false => rfl
  | true => exact False.elim (Nat.not_lt_of_ge h (Nat.le_of_ble_eq_true hb))

private theorem nat_le_of_add_le_add_right {a b c : Nat} (h : a + c ≤ b + c) : a ≤ b :=
  Nat.le_of_add_le_add_right h

/-- Structural-recursion `d`-bit bitwise AND (`a &&& b` on low `d` bits, 0 `Classical.choice`). -/
def andBits : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | d + 1, a, b => ((a % 2) * (b % 2)) + 2 * andBits d (a / 2) (b / 2)

/-- Structural-recursion `d`-bit bitwise AND-NOT (`a &&& ~~~b` on low `d` bits). -/
def andNotBits : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | d + 1, a, b => ((a % 2) * (1 - b % 2)) + 2 * andNotBits d (a / 2) (b / 2)

theorem andBits_zero_right : ∀ (d a : Nat), andBits d a 0 = 0
  | 0, _ => rfl
  | d + 1, a => by
    unfold andBits
    rw [andBits_zero_right d (a / 2)]
    exact Nat.mul_zero (a % 2)

theorem andNotBits_self_zero : ∀ (d a : Nat), andNotBits d a a = 0
  | 0, _ => rfl
  | d + 1, a => by
    unfold andNotBits
    rw [andNotBits_self_zero d (a / 2)]
    have hbit : (a % 2) * (1 - a % 2) = 0 := by
      have hlt : a % 2 < 2 := Nat.mod_lt a (Nat.succ_pos 1)
      cases hm : a % 2 with
      | zero => rfl
      | succ k =>
        cases k with
        | zero => rfl
        | succ m =>
          rw [hm] at hlt
          exact False.elim (Nat.not_lt_zero m (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ hlt)))
    rw [hbit]

theorem andNotBits_zero_left : ∀ (d b : Nat), andNotBits d 0 b = 0
  | 0, _ => rfl
  | d + 1, b => by
    unfold andNotBits
    rw [andNotBits_zero_left d (b / 2)]
    exact Nat.zero_mul (1 - b % 2)

/-! ### 1. Five Verified Real-Code Constellation CVE Pillars (Tier-1 Spec Definitions) -/

/-- Five real verified Constellation CVE diagnosis pillars (`0..4`). -/
inductive CvePillarKind where
  | ioUringBufCheri
  | openMlsZombieRatchet
  | cometBftQuorumMerkle
  | fsrsStabilityMono
  | tufSnapshotRollback
  deriving DecidableEq

/-- Canonical numeric encoding for the 5 real-code CVE pillars (`0..4`). -/
def cvePillarCode : CvePillarKind → Nat
  | .ioUringBufCheri => 0
  | .openMlsZombieRatchet => 1
  | .cometBftQuorumMerkle => 2
  | .fsrsStabilityMono => 3
  | .tufSnapshotRollback => 4

theorem cvePillarCode_injective (p q : CvePillarKind) (h : cvePillarCode p = cvePillarCode q) :
    p = q := by
  cases p <;> cases q <;> first | rfl | cases h

/-- Pillar 1 (OS — IoUringCodeCert): buffer-ring bounds & CHERI capability provenance tag. -/
def ioUringCheriOk (ringEntries headIdx tailIdx capLen capTag : Nat) : Bool :=
  Nat.ble 1 ringEntries && Nat.blt headIdx ringEntries && Nat.blt tailIdx ringEntries &&
  Nat.beq capTag 1 && Nat.blt tailIdx capLen

/-- Pillar 2 (Cryptography — OpenMlsCodeCert): anti-zombie leaf, parent-hash & ratchet monotonicity. -/
def openMlsTreeKemOk (parentHashOk ratchetMono : Bool) (zombieLeaves epochPrev epochNext : Nat) : Bool :=
  parentHashOk && ratchetMono && Nat.beq zombieLeaves 0 && Nat.beq epochNext (epochPrev + 1)

/-- Pillar 3 (Decentralized — CometBftCodeCert): Pillar 51 `3f < n`, `> 2n/3` quorums & `0x00`/`0x01` Merkle tags. -/
def cometBftQuorumMerkleOk (n f q1 q2 leafTag innerTag : Nat) : Bool :=
  bftSafeConfig n f && hasTwoThirdsQuorum n q1 && hasTwoThirdsQuorum n q2 &&
  merkleDomainTaggedOk leafTag true && merkleDomainTaggedOk innerTag false

/-- Pillar 4 (Learning — FsrsCodeCert): FSRS-6 retrievability monotonicity & bounded stability. -/
def fsrsRetrievabilityOk (t1 t2 ret1Bps ret2Bps stabBps minStabBps maxStabBps : Nat) : Bool :=
  Nat.ble t1 t2 && Nat.ble ret2Bps ret1Bps && Nat.ble ret1Bps 10000 &&
  Nat.ble 1 minStabBps && Nat.ble minStabBps stabBps && Nat.ble stabBps maxStabBps

/-- Pillar 5 (Open Source — DecompVault/TUF): snapshot SHA pinning, non-expiry & anti-rollback. -/
def tufSnapshotPinOk (prevVer newVer tsExpiry nowTime : Nat) (shaPinned : Bool) : Bool :=
  shaPinned && Nat.blt prevVer newVer && Nat.blt nowTime tsExpiry

/-! ### 2. Anti-Peek Commit-Before-Reveal & Outer-Fringe Conformal/ZPD Spec Definitions -/

/-- Anti-peek CVE diagnosis attempt wrapping `PedagogyCommitReveal`. -/
structure CveDrillAttempt where
  commitReveal : PedagogyCommitReveal
  sorryCount : Nat
  bugClassCode : Nat
  expectedBugClassCode : Nat
  pillarPatchOk : Bool
  deriving DecidableEq

/-- Anti-peek & zero-sorry commit-before-reveal gate dogfooding `UniversalSixPillarBridge`. -/
def cveAntiPeekOk (a : CveDrillAttempt) : Bool :=
  pedagogyCommitBeforeRevealOk a.commitReveal &&
  Nat.beq a.sorryCount 0 &&
  Nat.beq a.bugClassCode a.expectedBugClassCode &&
  a.pillarPatchOk

/-- Bounded mastery credit: strictly `0` on peek, `sorry`, wrong bug class, or unkilled mutant. -/
def cveAwardedMastery (a : CveDrillAttempt) : Nat :=
  match cveAntiPeekOk a with
  | false => 0
  | true => pedagogyAwardedMastery a.commitReveal

/-- Exact integer ceiling `ceil((1 - alpha) * (n + 1))` with `alpha = alphaNum / alphaDen`. -/
def conformalMinCovered (calN alphaNum alphaDen : Nat) : Nat :=
  ((alphaDen - alphaNum) * (calN + 1) + (alphaDen - 1)) / alphaDen

/-- Exact integer Wilson ZPD interval `[pLoBps, pHiBps] ⊆ [zpdMinBps, zpdMaxBps]` (bps). -/
def wilsonZpdOk (pHatBps pLoBps pHiBps zpdMinBps zpdMaxBps : Nat) : Bool :=
  Nat.ble pLoBps pHatBps && Nat.ble pHatBps pHiBps && Nat.ble pHiBps 10000 &&
  Nat.ble zpdMinBps pLoBps && Nat.ble pHiBps zpdMaxBps

/-- Doignon-Falmagne outer-fringe + exact split-conformal + Wilson ZPD scheduling state. -/
structure OuterFringeSchedule where
  prereqMask : Nat
  masteredMask : Nat
  targetSkillBit : Nat
  calN : Nat
  alphaNum : Nat
  alphaDen : Nat
  pHatBps : Nat
  pLoBps : Nat
  pHiBps : Nat
  zpdMinBps : Nat
  zpdMaxBps : Nat
  deriving DecidableEq

/-- Missing prerequisite mask (`prereqMask &&& ~~~masteredMask`) in 16-bit knowledge space. -/
def fringeMissingPrereqs (s : OuterFringeSchedule) : Nat :=
  andNotBits 16 s.prereqMask s.masteredMask

/-- Already-mastered overlap for the candidate target skill (`targetSkillBit &&& masteredMask`). -/
def fringeTargetMastered (s : OuterFringeSchedule) : Nat :=
  andBits 16 s.targetSkillBit s.masteredMask

/-- Fail-closed Doignon-Falmagne outer-fringe + split-conformal + Wilson ZPD scheduler gate. -/
def outerFringeZpdAdmit (s : OuterFringeSchedule) : Bool :=
  Nat.beq (fringeMissingPrereqs s) 0 &&
  Nat.blt 0 s.targetSkillBit &&
  Nat.beq (fringeTargetMastered s) 0 &&
  Nat.ble 1 s.calN &&
  Nat.ble 1 s.alphaDen &&
  Nat.ble s.alphaNum s.alphaDen &&
  Nat.ble (conformalMinCovered s.calN s.alphaNum s.alphaDen) (s.calN + 1) &&
  wilsonZpdOk s.pHatBps s.pLoBps s.pHiBps s.zpdMinBps s.zpdMaxBps

/-- Unified CVE pedagogy session admission: anti-peek + mutant kill + outer-fringe ZPD. -/
def realCodeCveSessionAdmit (a : CveDrillAttempt) (s : OuterFringeSchedule) : Bool :=
  cveAntiPeekOk a && a.commitReveal.mutantKilled && outerFringeZpdAdmit s

/-- Tier-1 Spec for Anti-Peek + Outer-Fringe + Exact Conformal Coverage + Wilson ZPD. -/
def RealCodeCveSessionSpec (a : CveDrillAttempt) (s : OuterFringeSchedule) : Prop :=
  a.commitReveal.commitRound < a.commitReveal.revealRound ∧
  a.commitReveal.attemptCommitDigest = a.commitReveal.expectedCommitDigest ∧
  a.commitReveal.preCommitHintPeeks = 0 ∧
  a.commitReveal.cltLoad ≤ a.commitReveal.cltBudget ∧
  a.sorryCount = 0 ∧
  a.bugClassCode = a.expectedBugClassCode ∧
  a.pillarPatchOk = true ∧
  cveAwardedMastery a ≤ a.commitReveal.maxMasteryDelta ∧
  fringeMissingPrereqs s = 0 ∧
  fringeTargetMastered s = 0 ∧
  (s.alphaDen - s.alphaNum) * (s.calN + 1) ≤ conformalMinCovered s.calN s.alphaNum s.alphaDen * s.alphaDen ∧
  s.zpdMinBps ≤ s.pLoBps ∧ s.pLoBps ≤ s.pHatBps ∧ s.pHatBps ≤ s.pHiBps ∧ s.pHiBps ≤ s.zpdMaxBps

/-- Kernel #6 (`TrustedClosure`) + Real-Code CVE Pedagogy certified curriculum release gate. -/
def realCodeCveTrustedReleaseAdmit
    (a : CveDrillAttempt) (s : OuterFringeSchedule) (inp : QedLeafInputs) : Bool :=
  realCodeCveSessionAdmit a s && evalQedLeafGate inp

/-- Concrete canonical clean witnesses for non-vacuity and BugInjection separations. -/
def canonicalLab10CommitReveal : PedagogyCommitReveal :=
  ⟨1, 2, 4242, 4242, 0, true, 15, 20, 4, 7⟩

def canonicalLab10Attempt : CveDrillAttempt :=
  ⟨canonicalLab10CommitReveal, 0, 2, 2, true⟩

def canonicalLab10Schedule : OuterFringeSchedule :=
  ⟨7, 7, 8, 19, 1, 10, 7200, 6100, 8100, 5000, 8500⟩

/-! ### 3. Core Anti-Peek Commit-Before-Reveal Theorems -/

/-- Passing `cveAntiPeekOk` guarantees commit-before-reveal, zero pre-commit peeks,
    CLT budget compliance, zero `sorry`, exact bug-class diagnosis, and passing CVE patch check. -/
theorem cve_anti_peek_commit_before_reveal_sound (a : CveDrillAttempt)
    (h : cveAntiPeekOk a = true) :
    a.commitReveal.commitRound < a.commitReveal.revealRound ∧
    a.commitReveal.attemptCommitDigest = a.commitReveal.expectedCommitDigest ∧
    a.commitReveal.preCommitHintPeeks = 0 ∧
    a.commitReveal.cltLoad ≤ a.commitReveal.cltBudget ∧
    a.sorryCount = 0 ∧
    a.bugClassCode = a.expectedBugClassCode ∧
    a.pillarPatchOk = true := by
  unfold cveAntiPeekOk at h
  obtain ⟨h123, hPatch⟩ := bool_and_elim h
  obtain ⟨h12, hCls⟩ := bool_and_elim h123
  obtain ⟨hCr, hSorry⟩ := bool_and_elim h12
  have hP51 := pedagogy_commit_before_reveal_sound a.commitReveal hCr
  exact ⟨hP51.1, hP51.2.1, hP51.2.2.1, hP51.2.2.2,
         Nat.eq_of_beq_eq_true hSorry, Nat.eq_of_beq_eq_true hCls, hPatch⟩

/-- Peeking at any hint before committing (`0 < preCommitHintPeeks`) fails gate & zeroes mastery. -/
theorem cve_anti_peek_rejects_hint_peek (a : CveDrillAttempt)
    (hpeek : 0 < a.commitReveal.preCommitHintPeeks) :
    cveAntiPeekOk a = false ∧ cveAwardedMastery a = 0 := by
  have hP51 := pedagogy_rejects_peek_before_commit a.commitReveal hpeek
  have hgate : cveAntiPeekOk a = false := by
    unfold cveAntiPeekOk
    rw [hP51.1, bool_and_false_left, bool_and_false_left, bool_and_false_left]
  refine ⟨hgate, ?_⟩
  unfold cveAwardedMastery
  rw [hgate]

/-- Any `sorry` in the learner's submission (`0 < sorryCount`) fails gate & zeroes mastery credit. -/
theorem cve_anti_peek_rejects_sorry (a : CveDrillAttempt) (hsorry : 0 < a.sorryCount) :
    cveAntiPeekOk a = false ∧ cveAwardedMastery a = 0 := by
  have hgate : cveAntiPeekOk a = false := by
    unfold cveAntiPeekOk
    rw [nat_beq_false_of_pos a.sorryCount hsorry, bool_and_false_right,
        bool_and_false_left, bool_and_false_left]
  refine ⟨hgate, ?_⟩
  unfold cveAwardedMastery
  rw [hgate]

/-- Misdiagnosing the CVE bug class (`bugClassCode ≠ expectedBugClassCode`) zeroes mastery credit. -/
theorem cve_anti_peek_rejects_wrong_bug_class (a : CveDrillAttempt)
    (hne : a.bugClassCode ≠ a.expectedBugClassCode) :
    cveAntiPeekOk a = false ∧ cveAwardedMastery a = 0 := by
  have hgate : cveAntiPeekOk a = false := by
    unfold cveAntiPeekOk
    rw [nat_beq_false_of_ne hne, bool_and_false_right, bool_and_false_left]
  refine ⟨hgate, ?_⟩
  unfold cveAwardedMastery
  rw [hgate]

/-- Failing to kill a real-code CVE mutant unconditionally yields zero mastery credit. -/
theorem cve_mastery_zero_without_mutant_kill (a : CveDrillAttempt)
    (hno : a.commitReveal.mutantKilled = false) :
    cveAwardedMastery a = 0 := by
  unfold cveAwardedMastery
  cases cveAntiPeekOk a with
  | false => rfl
  | true => exact pedagogy_awarded_mastery_zero_without_mutant a.commitReveal hno

/-- Mastery awarded on any CVE drill is unconditionally capped by `maxMasteryDelta`. -/
theorem cve_mastery_bounded_by_cap (a : CveDrillAttempt) :
    cveAwardedMastery a ≤ a.commitReveal.maxMasteryDelta := by
  unfold cveAwardedMastery
  cases cveAntiPeekOk a with
  | false => exact Nat.zero_le a.commitReveal.maxMasteryDelta
  | true => exact pedagogy_awarded_mastery_le_cap a.commitReveal

/-! ### 4. Knowledge-Space Outer-Fringe & Exact Rational Split-Conformal / Wilson ZPD Theorems -/

/-- Universal Exact Rational Finite-Sample Split-Conformal Coverage Bound:
    `(alphaDen - alphaNum) * (calN + 1) ≤ conformalMinCovered calN alphaNum alphaDen * alphaDen`. -/
theorem conformal_ceil_coverage_ge_target (calN alphaNum alphaDen : Nat)
    (hDen : 0 < alphaDen) :
    (alphaDen - alphaNum) * (calN + 1) ≤ conformalMinCovered calN alphaNum alphaDen * alphaDen := by
  unfold conformalMinCovered
  let M := (alphaDen - alphaNum) * (calN + 1)
  have hDivMod : alphaDen * ((M + (alphaDen - 1)) / alphaDen) + (M + (alphaDen - 1)) % alphaDen =
      M + (alphaDen - 1) :=
    Nat.div_add_mod (M + (alphaDen - 1)) alphaDen
  have hRemLt : (M + (alphaDen - 1)) % alphaDen < alphaDen :=
    Nat.mod_lt (M + (alphaDen - 1)) hDen
  have hRemLe : (M + (alphaDen - 1)) % alphaDen ≤ alphaDen - 1 := by
    have h1 : (M + (alphaDen - 1)) % alphaDen + 1 ≤ alphaDen := hRemLt
    have h2 : (M + (alphaDen - 1)) % alphaDen + 1 - 1 ≤ alphaDen - 1 := Nat.sub_le_sub_right h1 1
    rw [Nat.add_sub_cancel] at h2
    exact h2
  have hLe : M + (alphaDen - 1) ≤ alphaDen * ((M + (alphaDen - 1)) / alphaDen) + (alphaDen - 1) := by
    have hAdd := Nat.add_le_add_left hRemLe (alphaDen * ((M + (alphaDen - 1)) / alphaDen))
    rw [hDivMod] at hAdd
    exact hAdd
  have hFinal : M ≤ alphaDen * ((M + (alphaDen - 1)) / alphaDen) :=
    nat_le_of_add_le_add_right hLe
  rw [Nat.mul_comm] at hFinal
  exact hFinal

/-- Passing `outerFringeZpdAdmit` guarantees Doignon-Falmagne outer-fringe placement,
    exact split-conformal coverage `>= 1 - alpha`, and full Wilson ZPD containment. -/
theorem outer_fringe_schedule_sound (s : OuterFringeSchedule)
    (h : outerFringeZpdAdmit s = true) :
    fringeMissingPrereqs s = 0 ∧
    0 < s.targetSkillBit ∧
    fringeTargetMastered s = 0 ∧
    (s.alphaDen - s.alphaNum) * (s.calN + 1) ≤ conformalMinCovered s.calN s.alphaNum s.alphaDen * s.alphaDen ∧
    s.zpdMinBps ≤ s.pLoBps ∧ s.pLoBps ≤ s.pHatBps ∧ s.pHatBps ≤ s.pHiBps ∧ s.pHiBps ≤ s.zpdMaxBps := by
  unfold outerFringeZpdAdmit at h
  obtain ⟨h1234567, hWil⟩ := bool_and_elim h
  obtain ⟨h123456, _hCovLe⟩ := bool_and_elim h1234567
  obtain ⟨h12345, _hANum⟩ := bool_and_elim h123456
  obtain ⟨h1234, hADen⟩ := bool_and_elim h12345
  obtain ⟨h123, _hCalN⟩ := bool_and_elim h1234
  obtain ⟨h12, hUnm⟩ := bool_and_elim h123
  obtain ⟨hMiss, hBit⟩ := bool_and_elim h12
  unfold wilsonZpdOk at hWil
  obtain ⟨hw1234, hwHiMax⟩ := bool_and_elim hWil
  obtain ⟨hw123, hwMinLo⟩ := bool_and_elim hw1234
  obtain ⟨hw12, _hwHi10k⟩ := bool_and_elim hw123
  obtain ⟨hwLoHat, hwHatHi⟩ := bool_and_elim hw12
  have hDenPos : 0 < s.alphaDen := Nat.le_of_ble_eq_true hADen
  exact ⟨Nat.eq_of_beq_eq_true hMiss,
         Nat.le_of_ble_eq_true hBit,
         Nat.eq_of_beq_eq_true hUnm,
         conformal_ceil_coverage_ge_target s.calN s.alphaNum s.alphaDen hDenPos,
         Nat.le_of_ble_eq_true hwMinLo,
         Nat.le_of_ble_eq_true hwLoHat,
         Nat.le_of_ble_eq_true hwHatHi,
         Nat.le_of_ble_eq_true hwHiMax⟩

/-- Any missing prerequisite (`0 < fringeMissingPrereqs s`) blocks outer-fringe scheduling. -/
theorem outer_fringe_rejects_missing_prereq (s : OuterFringeSchedule)
    (hmiss : 0 < fringeMissingPrereqs s) :
    outerFringeZpdAdmit s = false := by
  unfold outerFringeZpdAdmit
  rw [nat_beq_false_of_pos (fringeMissingPrereqs s) hmiss]
  rfl

/-- Any already-mastered skill (`0 < fringeTargetMastered s`) is excluded from the outer fringe. -/
theorem outer_fringe_rejects_already_mastered (s : OuterFringeSchedule)
    (hdone : 0 < fringeTargetMastered s) :
    outerFringeZpdAdmit s = false := by
  unfold outerFringeZpdAdmit
  rw [nat_beq_false_of_pos (fringeTargetMastered s) hdone, bool_and_false_right]
  rfl

/-! ### 5. Five Verified Real-Code Constellation CVE Pillar Theorems -/

/-- Pillar 1 (OS — IoUringCodeCert): sound buffer-ring bounds & CHERI provenance tag `1`. -/
theorem ioUring_cheri_admit_sound (ringEntries headIdx tailIdx capLen capTag : Nat)
    (h : ioUringCheriOk ringEntries headIdx tailIdx capLen capTag = true) :
    1 ≤ ringEntries ∧ headIdx < ringEntries ∧ tailIdx < ringEntries ∧ capTag = 1 ∧ tailIdx < capLen := by
  unfold ioUringCheriOk at h
  obtain ⟨h1234, hLen⟩ := bool_and_elim h
  obtain ⟨h123, hTag⟩ := bool_and_elim h1234
  obtain ⟨h12, hTail⟩ := bool_and_elim h123
  obtain ⟨hRing, hHead⟩ := bool_and_elim h12
  exact ⟨Nat.le_of_ble_eq_true hRing, Nat.le_of_ble_eq_true hHead,
         Nat.le_of_ble_eq_true hTail, Nat.eq_of_beq_eq_true hTag, Nat.le_of_ble_eq_true hLen⟩

/-- Pillar 1 negative bound: invalid CHERI provenance tag (`capTag ≠ 1`) fails closed. -/
theorem ioUring_cheri_rejects_bad_tag (ringEntries headIdx tailIdx capLen capTag : Nat)
    (hbad : capTag ≠ 1) :
    ioUringCheriOk ringEntries headIdx tailIdx capLen capTag = false := by
  unfold ioUringCheriOk
  rw [nat_beq_false_of_ne hbad, bool_and_false_right, bool_and_false_left]

/-- Pillar 2 (Cryptography — OpenMlsCodeCert): TreeKEM zero zombie leaves, parent-hash & ratchet mono. -/
theorem openMls_treekem_admit_sound (parentHashOk ratchetMono : Bool)
    (zombieLeaves epochPrev epochNext : Nat)
    (h : openMlsTreeKemOk parentHashOk ratchetMono zombieLeaves epochPrev epochNext = true) :
    parentHashOk = true ∧ ratchetMono = true ∧ zombieLeaves = 0 ∧ epochNext = epochPrev + 1 := by
  unfold openMlsTreeKemOk at h
  obtain ⟨h123, hEp⟩ := bool_and_elim h
  obtain ⟨h12, hZom⟩ := bool_and_elim h123
  obtain ⟨hPh, hRat⟩ := bool_and_elim h12
  exact ⟨hPh, hRat, Nat.eq_of_beq_eq_true hZom, Nat.eq_of_beq_eq_true hEp⟩

/-- Pillar 2 negative bound: any lingering zombie leaf (`0 < zombieLeaves`) fails closed. -/
theorem openMls_treekem_rejects_zombie (parentHashOk ratchetMono : Bool)
    (zombieLeaves epochPrev epochNext : Nat) (hz : 0 < zombieLeaves) :
    openMlsTreeKemOk parentHashOk ratchetMono zombieLeaves epochPrev epochNext = false := by
  unfold openMlsTreeKemOk
  rw [nat_beq_false_of_pos zombieLeaves hz, bool_and_false_right, bool_and_false_left]

/-- Pillar 3 (Decentralized — CometBftCodeCert): Dogfoods Pillar 51 `bft_two_thirds_quorum_intersection_honest`
    and `merkle_leaf_inner_preimage_disjoint` simultaneously. -/
theorem cometBft_quorum_merkle_sound (n f q1 q2 overlap leafTag innerTag : Nat)
    (payload leftHash rightHash : List Nat)
    (h : cometBftQuorumMerkleOk n f q1 q2 leafTag innerTag = true)
    (hInc : q1 + q2 ≤ n + overlap) :
    f < overlap ∧
    leafTag = merkleLeafPrefix ∧
    innerTag = merkleInnerPrefix ∧
    merkleLeafPreimage payload ≠ merkleInnerPreimage leftHash rightHash := by
  unfold cometBftQuorumMerkleOk at h
  obtain ⟨h1234, hInTag⟩ := bool_and_elim h
  obtain ⟨h123, hLfTag⟩ := bool_and_elim h1234
  obtain ⟨h12, hQ2⟩ := bool_and_elim h123
  obtain ⟨hSafe, hQ1⟩ := bool_and_elim h12
  unfold bftSafeConfig at hSafe
  obtain ⟨_, h3f⟩ := bool_and_elim hSafe
  unfold hasTwoThirdsQuorum at hQ1 hQ2
  obtain ⟨hq1Lt, _⟩ := bool_and_elim hQ1
  obtain ⟨hq2Lt, _⟩ := bool_and_elim hQ2
  have hHon := bft_two_thirds_quorum_intersection_honest n f q1 q2 overlap
    (Nat.le_of_ble_eq_true h3f) (Nat.le_of_ble_eq_true hq1Lt) (Nat.le_of_ble_eq_true hq2Lt) hInc
  exact ⟨hHon,
         Nat.eq_of_beq_eq_true hLfTag,
         Nat.eq_of_beq_eq_true hInTag,
         merkle_leaf_inner_preimage_disjoint payload leftHash rightHash⟩

/-- Pillar 4 (Learning — FsrsCodeCert): FSRS-6 retrievability non-increasing in elapsed time & bounded stability. -/
theorem fsrs_retrievability_mono_sound (t1 t2 ret1Bps ret2Bps stabBps minStabBps maxStabBps : Nat)
    (h : fsrsRetrievabilityOk t1 t2 ret1Bps ret2Bps stabBps minStabBps maxStabBps = true) :
    t1 ≤ t2 ∧ ret2Bps ≤ ret1Bps ∧ ret1Bps ≤ 10000 ∧ 1 ≤ minStabBps ∧ minStabBps ≤ stabBps ∧ stabBps ≤ maxStabBps := by
  unfold fsrsRetrievabilityOk at h
  obtain ⟨h12345, hMax⟩ := bool_and_elim h
  obtain ⟨h1234, hMin⟩ := bool_and_elim h12345
  obtain ⟨h123, hPos⟩ := bool_and_elim h1234
  obtain ⟨h12, hCap⟩ := bool_and_elim h123
  obtain ⟨hT, hMono⟩ := bool_and_elim h12
  exact ⟨Nat.le_of_ble_eq_true hT, Nat.le_of_ble_eq_true hMono, Nat.le_of_ble_eq_true hCap,
         Nat.le_of_ble_eq_true hPos, Nat.le_of_ble_eq_true hMin, Nat.le_of_ble_eq_true hMax⟩

/-- Pillar 5 (Open Source — DecompVault/TUF): snapshot SHA pin, strict anti-rollback & non-expiry. -/
theorem tuf_snapshot_pin_sound (prevVer newVer tsExpiry nowTime : Nat) (shaPinned : Bool)
    (h : tufSnapshotPinOk prevVer newVer tsExpiry nowTime shaPinned = true) :
    shaPinned = true ∧ prevVer < newVer ∧ nowTime < tsExpiry := by
  unfold tufSnapshotPinOk at h
  obtain ⟨h12, hExp⟩ := bool_and_elim h
  obtain ⟨hPin, hVer⟩ := bool_and_elim h12
  exact ⟨hPin, Nat.le_of_ble_eq_true hVer, Nat.le_of_ble_eq_true hExp⟩

/-- Pillar 5 negative bound: rollback (`newVer ≤ prevVer`) fails closed. -/
theorem tuf_snapshot_rejects_rollback (prevVer newVer tsExpiry nowTime : Nat) (shaPinned : Bool)
    (hroll : newVer ≤ prevVer) :
    tufSnapshotPinOk prevVer newVer tsExpiry nowTime shaPinned = false := by
  unfold tufSnapshotPinOk
  rw [nat_blt_false_of_ge hroll, bool_and_false_right, bool_and_false_left]

/-! ### 6. Flagship End-to-End Composition, Kernel #6 Closure & Concrete Non-Vacuity -/

/-- Flagship Composition Theorem: passing `realCodeCveSessionAdmit` simultaneously certifies
    anti-peek commit-before-reveal, zero-sorry, exact bug-class repair, bounded mastery,
    Doignon-Falmagne outer-fringe placement, exact split-conformal coverage, and Wilson ZPD containment. -/
theorem realCodeCveLab_full_admit_sound (a : CveDrillAttempt) (s : OuterFringeSchedule)
    (h : realCodeCveSessionAdmit a s = true) :
    RealCodeCveSessionSpec a s := by
  unfold realCodeCveSessionAdmit at h
  obtain ⟨h12, hSched⟩ := bool_and_elim h
  obtain ⟨hPeek, _hMut⟩ := bool_and_elim h12
  have hA := cve_anti_peek_commit_before_reveal_sound a hPeek
  have hS := outer_fringe_schedule_sound s hSched
  exact ⟨hA.1, hA.2.1, hA.2.2.1, hA.2.2.2.1, hA.2.2.2.2.1, hA.2.2.2.2.2.1, hA.2.2.2.2.2.2,
         cve_mastery_bounded_by_cap a,
         hS.1, hS.2.2.1, hS.2.2.2.1,
         hS.2.2.2.2.1, hS.2.2.2.2.2.1, hS.2.2.2.2.2.2.1, hS.2.2.2.2.2.2.2⟩

/-- Unkilled real-code mutant blocks end-to-end session admission (`realCodeCveSessionAdmit = false`). -/
theorem realCodeCve_rejects_unverified_mutant (a : CveDrillAttempt) (s : OuterFringeSchedule)
    (hno : a.commitReveal.mutantKilled = false) :
    realCodeCveSessionAdmit a s = false := by
  unfold realCodeCveSessionAdmit
  rw [hno, bool_and_false_right, bool_and_false_left]

/-- Pillar 52 + Pillar 24 (`TrustedClosure` Kernel #6) composition: passing the certified release gate
    guarantees `RealCodeCveSessionSpec a s` AND zero smuggled constants, zero axiom stubs, zero
    incomplete targets, and zero forbidden axioms in the Kernel #6 `QedLeafInputs` ledger. -/
theorem realCodeCve_trusted_release_sound
    (a : CveDrillAttempt) (s : OuterFringeSchedule) (inp : QedLeafInputs)
    (h : realCodeCveTrustedReleaseAdmit a s inp = true) :
    RealCodeCveSessionSpec a s ∧
    inp.smuggledCount = 0 ∧ inp.axiomStubs = 0 ∧
    inp.incompleteCount = 0 ∧ inp.forbiddenAxioms = 0 := by
  unfold realCodeCveTrustedReleaseAdmit at h
  obtain ⟨hSess, hTc⟩ := bool_and_elim h
  have hQ := evalQedLeafGate_sound inp hTc
  exact ⟨realCodeCveLab_full_admit_sound a s hSess,
         hQ.2.2.2.2.2.2.1, hQ.2.2.2.1, hQ.2.2.2.2.1, hQ.2.2.2.2.2.1⟩

/-- Concrete non-vacuity witness (`cveAwardedMastery = 15`, all 5 real-code CVE pillars inhabited). -/
theorem nonvac_lab10_real_code_cve_session :
    realCodeCveSessionAdmit canonicalLab10Attempt canonicalLab10Schedule = true ∧
    cveAwardedMastery canonicalLab10Attempt = 15 ∧
    ioUringCheriOk 64 2 5 32 1 = true ∧
    openMlsTreeKemOk true true 0 7 8 = true ∧
    cometBftQuorumMerkleOk 7 2 5 5 0 1 = true ∧
    fsrsRetrievabilityOk 3 7 8800 7900 1400 100 36500 = true ∧
    tufSnapshotPinOk 11 12 2000 1500 true = true :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end ConstellationCore.RealCodeCvePedagogy
