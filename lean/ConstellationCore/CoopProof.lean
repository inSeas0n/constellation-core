/-
  ConstellationCore.CoopProof — Pillar 27: Six-Pillar Cooperative Proof-Market & Sandbox Canon
  OS Foreign-Job Landlock/Seccomp/RLIMIT Envelope Stacking ·
  Domain-Separated Rational Commit-Reveal VRF Audit Deterrence ·
  Exact Faster-Than-Solo iff & Converse Honest Kill Boundary ·
  Credit Conservation, Sybil-Split Non-Amplification & Quarantine-Sphincter Federated Cache ·
  Capability Partial-DAG Handoff Monotonicity · Detritivore Mass Balance & Socratic Anti-Peek Mastery ·
  Unified Six-Pillar `coopProofAdmit_sound` & M01..M08 BugInjection Disproof Witnesses
  Pure-Init Lean 4.37.0 | 0 Mathlib | 0 Classical.choice | 0 Quot.sound | 0 sorryAx | <= {propext}
-/
namespace ConstellationCore.CoopProof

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

private theorem bool_and_false_right : ∀ (a : Bool), (a && false) = false
  | true => rfl
  | false => rfl

private theorem nat_lt_of_blt : ∀ (a b : Nat), Nat.blt a b = true → a < b
  | _, _, h => Nat.le_of_ble_eq_true h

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

private theorem nat_beq_false_of_pos : ∀ (n : Nat), 0 < n → Nat.beq n 0 = false
  | 0, h => nomatch h
  | _ + 1, _ => rfl

private theorem nat_blt_false_of_ge (a b : Nat) (h : b ≤ a) : Nat.blt a b = false := by
  cases hlt : Nat.blt a b with
  | false => rfl
  | true =>
    exfalso
    exact Nat.not_lt_of_ge h (nat_lt_of_blt a b hlt)

/-- Constructive zero-axiom `min` on `Nat`. -/
def natMin (a b : Nat) : Nat :=
  match Nat.ble a b with
  | true => a
  | false => b

private theorem natMin_le_left (a b : Nat) : natMin a b ≤ a := by
  unfold natMin
  cases h : Nat.ble a b with
  | true => exact Nat.le_refl a
  | false =>
    exact Nat.le_of_lt (Nat.lt_of_not_le (fun hab => by
      have ht : Nat.ble a b = true := Nat.ble_eq_true_of_le hab
      rw [ht] at h
      cases h))

private theorem natMin_le_right (a b : Nat) : natMin a b ≤ b := by
  unfold natMin
  cases h : Nat.ble a b with
  | true => exact Nat.le_of_ble_eq_true h
  | false => exact Nat.le_refl b

private theorem lt_natMin {c a b : Nat} (ha : c < a) (hb : c < b) : c < natMin a b := by
  unfold natMin
  cases Nat.ble a b with
  | true => exact ha
  | false => exact hb

/-! ### Section 1: Pillar 1 (OS) Foreign-Job Sandbox Envelope Stacking -/

/-- Cryptographic domain-separation tag bytes (distinct across all 4 protocol message types). -/
def tagTask : Nat := 0x60
def tagReceipt : Nat := 0x61
def tagAudit : Nat := 0x62
def tagSlash : Nat := 0x63

/-- Foreign-workload Linux Landlock + Seccomp-BPF + RLIMIT sandbox envelope. -/
structure SandboxEnvelope where
  memOuterMiB : Nat
  memInnerMiB : Nat
  cpuOuterSec : Nat
  cpuInnerSec : Nat
  landlockRo : Bool
  nnpEnabled : Bool
  seccompBlockSocket : Bool
  seccompBlockPtraceMount : Bool
  hostWrites : Nat
  deriving Repr, DecidableEq

/-- Fail-closed foreign-job sandbox admission gate. -/
def sandboxAdmit (s : SandboxEnvelope) : Bool :=
  Nat.blt 0 s.memInnerMiB &&
  Nat.ble s.memInnerMiB s.memOuterMiB &&
  Nat.blt 0 s.cpuInnerSec &&
  Nat.ble s.cpuInnerSec s.cpuOuterSec &&
  s.landlockRo &&
  s.nnpEnabled &&
  s.seccompBlockSocket &&
  s.seccompBlockPtraceMount &&
  Nat.beq s.hostWrites 0

/-- Monotone nested sandbox envelope stacking (`min` of outer and requested memory/CPU). -/
def stackEnvelope (outer : SandboxEnvelope) (reqMem reqCpu : Nat) : SandboxEnvelope :=
  { memOuterMiB := outer.memOuterMiB
    memInnerMiB := natMin outer.memInnerMiB reqMem
    cpuOuterSec := outer.cpuOuterSec
    cpuInnerSec := natMin outer.cpuInnerSec reqCpu
    landlockRo := outer.landlockRo
    nnpEnabled := outer.nnpEnabled
    seccompBlockSocket := outer.seccompBlockSocket
    seccompBlockPtraceMount := outer.seccompBlockPtraceMount
    hostWrites := outer.hostWrites }

theorem sandboxAdmit_sound (s : SandboxEnvelope) (h : sandboxAdmit s = true) :
    0 < s.memInnerMiB ∧ s.memInnerMiB ≤ s.memOuterMiB ∧
    0 < s.cpuInnerSec ∧ s.cpuInnerSec ≤ s.cpuOuterSec ∧
    s.landlockRo = true ∧ s.nnpEnabled = true ∧
    s.seccompBlockSocket = true ∧ s.seccompBlockPtraceMount = true ∧
    s.hostWrites = 0 := by
  unfold sandboxAdmit at h
  have h1 := bool_and_elim h
  have h2 := bool_and_elim h1.1
  have h3 := bool_and_elim h2.1
  have h4 := bool_and_elim h3.1
  have h5 := bool_and_elim h4.1
  have h6 := bool_and_elim h5.1
  have h7 := bool_and_elim h6.1
  have h8 := bool_and_elim h7.1
  exact ⟨nat_lt_of_blt _ _ h8.1, Nat.le_of_ble_eq_true h8.2,
    nat_lt_of_blt _ _ h7.2, Nat.le_of_ble_eq_true h6.2,
    h5.2, h4.2, h3.2, h2.2, Nat.eq_of_beq_eq_true h1.2⟩

theorem sandboxAdmit_rejects_zero_cpu (s : SandboxEnvelope) (h0 : s.cpuInnerSec = 0) :
    sandboxAdmit s = false := by
  unfold sandboxAdmit
  rw [h0]
  change ((((((((Nat.blt 0 s.memInnerMiB && Nat.ble s.memInnerMiB s.memOuterMiB) && false) &&
    Nat.ble 0 s.cpuOuterSec) && s.landlockRo) && s.nnpEnabled) &&
    s.seccompBlockSocket) && s.seccompBlockPtraceMount) && Nat.beq s.hostWrites 0) = false
  rw [bool_and_false_right]
  rfl

theorem sandboxAdmit_rejects_socket_allowed (s : SandboxEnvelope) (hs : s.seccompBlockSocket = false) :
    sandboxAdmit s = false := by
  unfold sandboxAdmit
  rw [hs, bool_and_false_right]
  rfl

theorem sandboxAdmit_rejects_host_write (s : SandboxEnvelope) (hw : 0 < s.hostWrites) :
    sandboxAdmit s = false := by
  unfold sandboxAdmit
  rw [nat_beq_false_of_pos s.hostWrites hw, bool_and_false_right]

theorem stackEnvelope_monotone_mem (outer : SandboxEnvelope) (reqMem reqCpu : Nat) :
    (stackEnvelope outer reqMem reqCpu).memInnerMiB ≤ outer.memInnerMiB :=
  natMin_le_left outer.memInnerMiB reqMem

theorem stackEnvelope_monotone_cpu (outer : SandboxEnvelope) (reqMem reqCpu : Nat) :
    (stackEnvelope outer reqMem reqCpu).cpuInnerSec ≤ outer.cpuInnerSec :=
  natMin_le_left outer.cpuInnerSec reqCpu

theorem stackEnvelope_preserves_admit (outer : SandboxEnvelope) (reqMem reqCpu : Nat)
    (hOuter : sandboxAdmit outer = true) (hMem : 0 < reqMem) (hCpu : 0 < reqCpu) :
    sandboxAdmit (stackEnvelope outer reqMem reqCpu) = true := by
  have ⟨hm1, hm2, hc1, hc2, hll, hnnp, hsock, hpt, hw⟩ := sandboxAdmit_sound outer hOuter
  unfold sandboxAdmit stackEnvelope
  refine bool_and_intro (bool_and_intro (bool_and_intro (bool_and_intro
    (bool_and_intro (bool_and_intro (bool_and_intro (bool_and_intro
      (nat_blt_of_lt 0 _ (lt_natMin hm1 hMem))
      (nat_ble_of_le _ _ (Nat.le_trans (natMin_le_left outer.memInnerMiB reqMem) hm2)))
      (nat_blt_of_lt 0 _ (lt_natMin hc1 hCpu)))
      (nat_ble_of_le _ _ (Nat.le_trans (natMin_le_left outer.cpuInnerSec reqCpu) hc2)))
      hll) hnnp) hsock) hpt) ?_
  rw [hw]
  rfl

/-! ### Section 2: Pillar 2 (Cryptography) Domain Tags & Rational VRF Deterrence -/

/-- Rational commit-reveal VRF spot-check audit parameters. -/
structure VrfAuditReceipt where
  pNum : Nat
  pDen : Nat
  reward : Nat
  workCost : Nat
  slashStake : Nat
  domainTag : Nat
  commitRound : Nat
  revealRound : Nat
  digestBound : Bool
  deriving Repr, DecidableEq

/-- Exact integer-scaled honest expected payoff: `p_den * (R - c)`. -/
def honestScaledPayoff (a : VrfAuditReceipt) : Int :=
  (a.pDen : Int) * ((a.reward : Int) - (a.workCost : Int))

/-- Exact integer-scaled lazy-cheater expected payoff: `(p_den - p_num) * R - p_num * S`. -/
def cheaterScaledPayoff (a : VrfAuditReceipt) : Int :=
  ((a.pDen : Int) - (a.pNum : Int)) * (a.reward : Int) - (a.pNum : Int) * (a.slashStake : Int)

/-- Rational VRF spot-check deterrence inequality: `p_den * c <= p_num * (R + S)`. -/
def vrfDeterrenceOk (a : VrfAuditReceipt) : Bool :=
  Nat.ble 1 a.pNum &&
  Nat.ble a.pNum a.pDen &&
  Nat.ble 1 a.workCost &&
  Nat.ble a.workCost a.reward &&
  Nat.ble (a.pDen * a.workCost) (a.pNum * (a.reward + a.slashStake))

/-- Domain-separated commit-before-reveal VRF audit receipt admission gate. -/
def vrfAuditAdmit (a : VrfAuditReceipt) : Bool :=
  vrfDeterrenceOk a &&
  (Nat.beq a.domainTag tagReceipt || Nat.beq a.domainTag tagAudit) &&
  Nat.blt a.commitRound a.revealRound &&
  a.digestBound

theorem domain_tags_pairwise_distinct :
    tagTask ≠ tagReceipt ∧ tagTask ≠ tagAudit ∧ tagTask ≠ tagSlash ∧
    tagReceipt ≠ tagAudit ∧ tagReceipt ≠ tagSlash ∧ tagAudit ≠ tagSlash := by
  decide

theorem vrfDeterrence_dominates_lazy_cheater (a : VrfAuditReceipt)
    (h : vrfDeterrenceOk a = true) :
    cheaterScaledPayoff a ≤ honestScaledPayoff a := by
  unfold vrfDeterrenceOk at h
  have h1 := bool_and_elim h
  have hDet : a.pDen * a.workCost ≤ a.pNum * (a.reward + a.slashStake) :=
    Nat.le_of_ble_eq_true h1.2
  unfold cheaterScaledPayoff honestScaledPayoff
  have hInt : ((a.pDen * a.workCost : Nat) : Int) ≤ ((a.pNum * (a.reward + a.slashStake) : Nat) : Int) :=
    Int.ofNat_le.mpr hDet
  have hExpand1 : ((a.pDen * a.workCost : Nat) : Int) = (a.pDen : Int) * (a.workCost : Int) :=
    Int.natCast_mul a.pDen a.workCost
  have hExpand2 : ((a.pNum * (a.reward + a.slashStake) : Nat) : Int) =
      (a.pNum : Int) * (a.reward : Int) + (a.pNum : Int) * (a.slashStake : Int) := by
    rw [Int.natCast_mul, Int.natCast_add, Int.mul_add]
  rw [hExpand1, hExpand2] at hInt
  rw [Int.mul_sub, Int.sub_mul, Int.sub_sub]
  exact Int.sub_le_sub_left hInt ((a.pDen : Int) * (a.reward : Int))

theorem vrfDeterrence_honest_payoff_nonneg (a : VrfAuditReceipt)
    (h : vrfDeterrenceOk a = true) :
    0 ≤ honestScaledPayoff a := by
  unfold vrfDeterrenceOk at h
  have h1 := bool_and_elim h
  have h2 := bool_and_elim h1.1
  have hIR : a.workCost ≤ a.reward := Nat.le_of_ble_eq_true h2.2
  unfold honestScaledPayoff
  have hSub : 0 ≤ (a.reward : Int) - (a.workCost : Int) :=
    Int.sub_nonneg.mpr (Int.ofNat_le.mpr hIR)
  exact Int.mul_nonneg (Int.natCast_nonneg a.pDen) hSub

theorem vrfAuditAdmit_sound (a : VrfAuditReceipt) (h : vrfAuditAdmit a = true) :
    cheaterScaledPayoff a ≤ honestScaledPayoff a ∧
    0 ≤ honestScaledPayoff a ∧
    a.commitRound < a.revealRound ∧
    a.digestBound = true := by
  unfold vrfAuditAdmit at h
  have h1 := bool_and_elim h
  have h2 := bool_and_elim h1.1
  have h3 := bool_and_elim h2.1
  exact ⟨vrfDeterrence_dominates_lazy_cheater a h3.1,
         vrfDeterrence_honest_payoff_nonneg a h3.1,
         nat_lt_of_blt _ _ h2.2, h1.2⟩

theorem vrfAuditAdmit_rejects_precommit_reveal (a : VrfAuditReceipt)
    (hBad : a.revealRound ≤ a.commitRound) :
    vrfAuditAdmit a = false := by
  unfold vrfAuditAdmit
  rw [nat_blt_false_of_ge a.commitRound a.revealRound hBad, bool_and_false_right]
  rfl

theorem vrfAuditAdmit_rejects_unbound_digest (a : VrfAuditReceipt) (hb : a.digestBound = false) :
    vrfAuditAdmit a = false := by
  unfold vrfAuditAdmit
  rw [hb, bool_and_false_right]

/-! ### Section 3: Pillar 3 (Decentralized) Faster-Than-Solo, Credit Conservation, Sybil & Cache -/

/-- Cooperative proof-pool scheduling, credit ledger, Sybil fee, and federated cache state. -/
structure PoolSchedule where
  nEff : Nat
  tSerial : Nat
  tPar : Nat
  tOverhead : Nat
  work1 : Nat
  work2 : Nat
  earned1 : Nat
  earned2 : Nat
  stakeFee : Nat
  isoWork : Nat
  cacheHits : Nat
  taintedEntries : Nat
  deriving Repr, DecidableEq

/-- Exact integer-scaled solo runtime: `n_eff * (t_serial + t_par)`. -/
def soloScaled (p : PoolSchedule) : Nat :=
  p.nEff * (p.tSerial + p.tPar)

/-- Exact integer-scaled pooled runtime: `n_eff * t_serial + t_par + n_eff * t_overhead`. -/
def poolScaled (p : PoolSchedule) : Nat :=
  p.nEff * p.tSerial + p.tPar + p.nEff * p.tOverhead

/-- True iff delegating to the cooperative pool strictly beats solo execution. -/
def fasterThanSolo (p : PoolSchedule) : Bool :=
  Nat.ble 2 p.nEff &&
  Nat.blt (p.nEff * p.tOverhead) ((p.nEff - 1) * p.tPar)

/-- Credit conservation: total earned credits never exceed verified work delivered. -/
def creditConserved (p : PoolSchedule) : Bool :=
  Nat.ble (p.earned1 + p.earned2) (p.work1 + p.work2)

/-- Net payoff of a single pooled identity under registration stake fee. -/
def sybilNetSingle (p : PoolSchedule) : Int :=
  (p.work1 : Int) + (p.work2 : Int) - (p.stakeFee : Int)

/-- Net payoff of splitting identical work across two Sybil identities. -/
def sybilNetSplit (p : PoolSchedule) : Int :=
  ((p.work1 : Int) - (p.stakeFee : Int)) + ((p.work2 : Int) - (p.stakeFee : Int))

/-- Residual isomorphic work remaining after federated cache deduplication. -/
def fedWorkAfterCache (p : PoolSchedule) : Nat :=
  p.isoWork - p.cacheHits

/-- Quarantine-Sphincter federated cache admission gate (`cacheHits <= isoWork` and `0` taint). -/
def fedCacheAdmit (p : PoolSchedule) : Bool :=
  Nat.ble p.cacheHits p.isoWork &&
  Nat.beq p.taintedEntries 0

/-- Unified decentralized pool admission gate. -/
def decentralizedAdmit (p : PoolSchedule) : Bool :=
  fasterThanSolo p &&
  creditConserved p &&
  fedCacheAdmit p

private theorem solo_decomp (p : PoolSchedule) (hN : 2 ≤ p.nEff) :
    soloScaled p = p.nEff * p.tSerial + p.tPar + (p.nEff - 1) * p.tPar := by
  unfold soloScaled
  have h1 : 1 ≤ p.nEff := Nat.le_trans (by decide : 1 ≤ 2) hN
  have hEq : p.nEff = (p.nEff - 1) + 1 := (Nat.sub_add_cancel h1).symm
  have hSub : p.nEff * p.tPar = p.tPar + (p.nEff - 1) * p.tPar := by
    calc p.nEff * p.tPar = ((p.nEff - 1) + 1) * p.tPar := congrArg (· * p.tPar) hEq
      _ = (p.nEff - 1) * p.tPar + 1 * p.tPar := Nat.add_mul (p.nEff - 1) 1 p.tPar
      _ = (p.nEff - 1) * p.tPar + p.tPar := by rw [Nat.one_mul]
      _ = p.tPar + (p.nEff - 1) * p.tPar := Nat.add_comm _ _
  rw [Nat.mul_add, hSub, ← Nat.add_assoc]

theorem fasterThanSolo_implies_strict_speedup (p : PoolSchedule)
    (h : fasterThanSolo p = true) :
    poolScaled p < soloScaled p := by
  unfold fasterThanSolo at h
  have h1 := bool_and_elim h
  have hN : 2 ≤ p.nEff := Nat.le_of_ble_eq_true h1.1
  have hIne : p.nEff * p.tOverhead < (p.nEff - 1) * p.tPar := nat_lt_of_blt _ _ h1.2
  rw [solo_decomp p hN]
  unfold poolScaled
  exact Nat.add_lt_add_left hIne (p.nEff * p.tSerial + p.tPar)

theorem kill_regime_forces_solo_dominance (p : PoolSchedule)
    (hN : 2 ≤ p.nEff) (hKill : (p.nEff - 1) * p.tPar ≤ p.nEff * p.tOverhead) :
    soloScaled p ≤ poolScaled p ∧ fasterThanSolo p = false := by
  constructor
  · rw [solo_decomp p hN]
    unfold poolScaled
    exact Nat.add_le_add_left hKill (p.nEff * p.tSerial + p.tPar)
  · unfold fasterThanSolo
    rw [nat_blt_false_of_ge (p.nEff * p.tOverhead) ((p.nEff - 1) * p.tPar) hKill,
        bool_and_false_right]

theorem fasterThanSolo_iff_strict_speedup (p : PoolSchedule) (hN : 2 ≤ p.nEff) :
    fasterThanSolo p = true ↔ poolScaled p < soloScaled p := by
  constructor
  · exact fasterThanSolo_implies_strict_speedup p
  · intro hLt
    unfold fasterThanSolo
    rw [solo_decomp p hN] at hLt
    unfold poolScaled at hLt
    exact bool_and_intro (nat_ble_of_le 2 p.nEff hN)
      (nat_blt_of_lt _ _ (Nat.lt_of_add_lt_add_left hLt))

theorem creditConserved_sound (p : PoolSchedule) (h : creditConserved p = true) :
    p.earned1 + p.earned2 ≤ p.work1 + p.work2 :=
  Nat.le_of_ble_eq_true h

private theorem sybil_split_eq_single_sub (p : PoolSchedule) :
    sybilNetSplit p = sybilNetSingle p - (p.stakeFee : Int) := by
  unfold sybilNetSplit sybilNetSingle
  rw [Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.sub_eq_add_neg]
  calc (p.work1 : Int) + -(p.stakeFee : Int) + ((p.work2 : Int) + -(p.stakeFee : Int))
      = (p.work1 : Int) + (-(p.stakeFee : Int) + (p.work2 : Int)) + -(p.stakeFee : Int) := by
        rw [← Int.add_assoc, Int.add_assoc (p.work1 : Int)]
    _ = (p.work1 : Int) + ((p.work2 : Int) + -(p.stakeFee : Int)) + -(p.stakeFee : Int) := by
        rw [Int.add_comm (-(p.stakeFee : Int)) (p.work2 : Int)]
    _ = (p.work1 : Int) + (p.work2 : Int) + -(p.stakeFee : Int) + -(p.stakeFee : Int) := by
        rw [← Int.add_assoc]

theorem sybil_split_non_amplifying (p : PoolSchedule) :
    sybilNetSplit p ≤ sybilNetSingle p := by
  rw [sybil_split_eq_single_sub p]
  have hFee : (0 : Int) ≤ (p.stakeFee : Int) := Int.natCast_nonneg p.stakeFee
  have hSub := Int.sub_le_sub_left hFee (sybilNetSingle p)
  rw [Int.sub_zero] at hSub
  exact hSub

theorem sybil_split_strictly_penalized (p : PoolSchedule) (hFee : 0 < p.stakeFee) :
    sybilNetSplit p < sybilNetSingle p := by
  rw [sybil_split_eq_single_sub p]
  have hPos : (0 : Int) < (p.stakeFee : Int) := Int.ofNat_lt.mpr hFee
  have hSub := Int.sub_lt_sub_left hPos (sybilNetSingle p)
  rw [Int.sub_zero] at hSub
  exact hSub

theorem fedCacheAdmit_reduces_duplicate_work (p : PoolSchedule) (h : fedCacheAdmit p = true) :
    fedWorkAfterCache p ≤ p.isoWork ∧ p.taintedEntries = 0 := by
  unfold fedCacheAdmit at h
  have h1 := bool_and_elim h
  unfold fedWorkAfterCache
  exact ⟨Nat.sub_le p.isoWork p.cacheHits, Nat.eq_of_beq_eq_true h1.2⟩

theorem fedCacheAdmit_rejects_tainted (p : PoolSchedule) (ht : 0 < p.taintedEntries) :
    fedCacheAdmit p = false := by
  unfold fedCacheAdmit
  rw [nat_beq_false_of_pos p.taintedEntries ht, bool_and_false_right]

theorem decentralizedAdmit_sound (p : PoolSchedule) (h : decentralizedAdmit p = true) :
    poolScaled p < soloScaled p ∧
    p.earned1 + p.earned2 ≤ p.work1 + p.work2 ∧
    sybilNetSplit p ≤ sybilNetSingle p ∧
    fedWorkAfterCache p ≤ p.isoWork ∧
    p.taintedEntries = 0 := by
  unfold decentralizedAdmit at h
  have h1 := bool_and_elim h
  have h2 := bool_and_elim h1.1
  have ⟨hWork, hTaint⟩ := fedCacheAdmit_reduces_duplicate_work p h1.2
  exact ⟨fasterThanSolo_implies_strict_speedup p h2.1,
         creditConserved_sound p h2.2,
         sybil_split_non_amplifying p,
         hWork, hTaint⟩

/-! ### Section 4: Pillars 4 & 5 (Learning Handoff & Teaching Detritivore/Socratic) -/

/-- Capability partial-DAG handoff, Detritivore nutrient mass balance, and Socratic anti-peek state. -/
structure HandoffSocratic where
  verifiedBefore : Nat
  verifiedAfter : Nat
  capTier1 : Nat
  capTier2 : Nat
  routedCap : Nat
  isHardSubgoal : Bool
  deadFailures : Nat
  recycledCount : Nat
  leachedCount : Nat
  toxicAdmitted : Nat
  learnerCommitRound : Nat
  revealRound : Nat
  mutantCaught : Bool
  rawGain : Nat
  maxGain : Nat
  deriving Repr, DecidableEq

/-- Partial-DAG handoff monotonicity & stronger-tier routing for hard subgoals. -/
def handoffAdmit (h : HandoffSocratic) : Bool :=
  Nat.ble h.verifiedBefore h.verifiedAfter &&
  match h.isHardSubgoal with
  | true => Nat.blt h.capTier1 h.capTier2 && Nat.beq h.routedCap h.capTier2
  | false => Nat.ble h.capTier1 h.routedCap

/-- Detritivore mass balance (`recycled + leached == deadFailures`) & zero toxic intake. -/
def detritivoreAdmit (h : HandoffSocratic) : Bool :=
  Nat.beq (h.recycledCount + h.leachedCount) h.deadFailures &&
  Nat.beq h.toxicAdmitted 0

/-- Anti-peek bounded Socratic mastery gain (`0` on pre-commit peek, missing mutant, or taint). -/
def socraticMasteryGain (h : HandoffSocratic) : Nat :=
  match Nat.blt h.learnerCommitRound h.revealRound && h.mutantCaught && Nat.beq h.toxicAdmitted 0 with
  | true => natMin h.rawGain h.maxGain
  | false => 0

/-- Socratic anti-peek + mutant catch + Detritivore conservation gate. -/
def socraticAdmit (h : HandoffSocratic) : Bool :=
  Nat.blt h.learnerCommitRound h.revealRound &&
  h.mutantCaught &&
  detritivoreAdmit h

/-- Combined Learning + Teaching admission gate. -/
def learningTeachingAdmit (h : HandoffSocratic) : Bool :=
  handoffAdmit h && socraticAdmit h

theorem handoffAdmit_preserves_verified_lemmas (h : HandoffSocratic)
    (hok : handoffAdmit h = true) :
    h.verifiedBefore ≤ h.verifiedAfter := by
  unfold handoffAdmit at hok
  exact Nat.le_of_ble_eq_true (bool_and_elim hok).1

theorem handoffAdmit_hard_subgoal_routes_stronger (h : HandoffSocratic)
    (hok : handoffAdmit h = true) (hHard : h.isHardSubgoal = true) :
    h.capTier1 < h.routedCap := by
  unfold handoffAdmit at hok
  rw [hHard] at hok
  have h1 := bool_and_elim hok
  have h2 := bool_and_elim h1.2
  have hEq : h.routedCap = h.capTier2 := Nat.eq_of_beq_eq_true h2.2
  rw [hEq]
  exact nat_lt_of_blt _ _ h2.1

theorem detritivoreAdmit_mass_balance (h : HandoffSocratic) (hok : detritivoreAdmit h = true) :
    h.recycledCount + h.leachedCount = h.deadFailures ∧ h.toxicAdmitted = 0 := by
  unfold detritivoreAdmit at hok
  have h1 := bool_and_elim hok
  exact ⟨Nat.eq_of_beq_eq_true h1.1, Nat.eq_of_beq_eq_true h1.2⟩

theorem socraticMasteryGain_le_max (h : HandoffSocratic) :
    socraticMasteryGain h ≤ h.maxGain := by
  unfold socraticMasteryGain
  cases Nat.blt h.learnerCommitRound h.revealRound && h.mutantCaught && Nat.beq h.toxicAdmitted 0 with
  | true => exact natMin_le_right h.rawGain h.maxGain
  | false => exact Nat.zero_le h.maxGain

theorem socraticMasteryGain_zero_without_mutant (h : HandoffSocratic) (hm : h.mutantCaught = false) :
    socraticMasteryGain h = 0 := by
  unfold socraticMasteryGain
  rw [hm, bool_and_false_right]
  rfl

theorem socraticMasteryGain_zero_on_precommit_peek (h : HandoffSocratic)
    (hPeek : h.revealRound ≤ h.learnerCommitRound) :
    socraticMasteryGain h = 0 := by
  unfold socraticMasteryGain
  rw [nat_blt_false_of_ge h.learnerCommitRound h.revealRound hPeek]
  rfl

theorem socraticMasteryGain_zero_on_toxic (h : HandoffSocratic) (ht : 0 < h.toxicAdmitted) :
    socraticMasteryGain h = 0 := by
  unfold socraticMasteryGain
  rw [nat_beq_false_of_pos h.toxicAdmitted ht, bool_and_false_right]

/-! ### Section 5: Pillar 6 (Open Source) Unified Six-Pillar Composition Theorem -/

/-- Unified six-pillar CoopProof round admission predicate. -/
def coopProofAdmit
    (s : SandboxEnvelope)
    (a : VrfAuditReceipt)
    (p : PoolSchedule)
    (h : HandoffSocratic) : Bool :=
  sandboxAdmit s && vrfAuditAdmit a && decentralizedAdmit p && learningTeachingAdmit h

/-- **Master Six-Pillar CoopProof Composition Theorem**: any admitted cooperative proof round
    simultaneously enforces zero host writes, VRF rational cheater deterrence, strict pooled
    speedup over solo execution, exact credit conservation, monotone verified-lemma handoff,
    and bounded anti-peek Socratic mastery gain. -/
theorem coopProofAdmit_sound
    (s : SandboxEnvelope) (a : VrfAuditReceipt) (p : PoolSchedule) (h : HandoffSocratic)
    (hAll : coopProofAdmit s a p h = true) :
    s.hostWrites = 0 ∧
    cheaterScaledPayoff a ≤ honestScaledPayoff a ∧
    poolScaled p < soloScaled p ∧
    p.earned1 + p.earned2 ≤ p.work1 + p.work2 ∧
    h.verifiedBefore ≤ h.verifiedAfter ∧
    socraticMasteryGain h ≤ h.maxGain := by
  unfold coopProofAdmit at hAll
  have h1 := bool_and_elim hAll
  have h2 := bool_and_elim h1.1
  have h3 := bool_and_elim h2.1
  have hSnd := sandboxAdmit_sound s h3.1
  have hAud := vrfAuditAdmit_sound a h3.2
  have hDec := decentralizedAdmit_sound p h2.2
  have hLT := bool_and_elim h1.2
  exact ⟨hSnd.2.2.2.2.2.2.2.2,
         hAud.1,
         hDec.1,
         hDec.2.1,
         handoffAdmit_preserves_verified_lemmas h hLT.1,
         socraticMasteryGain_le_max h⟩

/-! ### Section 6: 8 Cross-Pillar BugInjection Disproof Witnesses (M01..M08) & Concrete Witness -/

theorem disproof_m01_c11_skip_rlimit_cpu :
    ∃ s : SandboxEnvelope,
      s.cpuInnerSec = 0 ∧ s.nnpEnabled = true ∧ s.landlockRo = true ∧
      s.seccompBlockSocket = true ∧ s.seccompBlockPtraceMount = true ∧
      s.hostWrites = 0 ∧ sandboxAdmit s = false := by
  refine ⟨{ memOuterMiB := 4096, memInnerMiB := 1024, cpuOuterSec := 60, cpuInnerSec := 0,
            landlockRo := true, nnpEnabled := true, seccompBlockSocket := true,
            seccompBlockPtraceMount := true, hostWrites := 0 }, ?_⟩
  decide

theorem disproof_m02_c11_allow_socket_exfil :
    ∃ s : SandboxEnvelope,
      s.seccompBlockSocket = false ∧ s.nnpEnabled = true ∧ s.landlockRo = true ∧
      0 < s.cpuInnerSec ∧ s.hostWrites = 0 ∧ sandboxAdmit s = false := by
  refine ⟨{ memOuterMiB := 4096, memInnerMiB := 1024, cpuOuterSec := 60, cpuInnerSec := 30,
            landlockRo := true, nnpEnabled := true, seccompBlockSocket := false,
            seccompBlockPtraceMount := true, hostWrites := 0 }, ?_⟩
  decide

theorem disproof_m03_under_audit_deterrence :
    ∃ a : VrfAuditReceipt,
      1 ≤ a.pNum ∧ a.pNum ≤ a.pDen ∧ a.commitRound < a.revealRound ∧ a.digestBound = true ∧
      honestScaledPayoff a < cheaterScaledPayoff a ∧ vrfAuditAdmit a = false := by
  refine ⟨{ pNum := 1, pDen := 20, reward := 10, workCost := 6, slashStake := 54,
            domainTag := tagReceipt, commitRound := 2, revealRound := 5, digestBound := true }, ?_⟩
  decide

theorem disproof_m04_audit_precommit_bias :
    ∃ a : VrfAuditReceipt,
      vrfDeterrenceOk a = true ∧ a.revealRound ≤ a.commitRound ∧ a.digestBound = true ∧
      vrfAuditAdmit a = false := by
  refine ⟨{ pNum := 1, pDen := 8, reward := 10, workCost := 6, slashStake := 54,
            domainTag := tagReceipt, commitRound := 5, revealRound := 5, digestBound := true }, ?_⟩
  decide

theorem disproof_m05_sybil_credit_inflate :
    ∃ p : PoolSchedule,
      fasterThanSolo p = true ∧ fedCacheAdmit p = true ∧
      p.work1 + p.work2 < p.earned1 + p.earned2 ∧ decentralizedAdmit p = false := by
  refine ⟨{ nEff := 25, tSerial := 3000, tPar := 600000, tOverhead := 15000,
            work1 := 500, work2 := 500, earned1 := 600, earned2 := 600, stakeFee := 5,
            isoWork := 1000, cacheHits := 200, taintedEntries := 0 }, ?_⟩
  decide

theorem disproof_m06_delegate_kill_regime :
    ∃ p : PoolSchedule,
      2 ≤ p.nEff ∧ soloScaled p ≤ poolScaled p ∧ creditConserved p = true ∧
      fedCacheAdmit p = true ∧ decentralizedAdmit p = false := by
  refine ⟨{ nEff := 10, tSerial := 200, tPar := 2000, tOverhead := 6500,
            work1 := 500, work2 := 500, earned1 := 500, earned2 := 500, stakeFee := 5,
            isoWork := 1000, cacheHits := 100, taintedEntries := 0 }, ?_⟩
  decide

theorem disproof_m07_handoff_drop_lemmas :
    ∃ h : HandoffSocratic,
      h.verifiedAfter < h.verifiedBefore ∧ socraticAdmit h = true ∧
      learningTeachingAdmit h = false := by
  refine ⟨{ verifiedBefore := 12, verifiedAfter := 9, capTier1 := 10, capTier2 := 30,
            routedCap := 30, isHardSubgoal := true, deadFailures := 5, recycledCount := 4,
            leachedCount := 1, toxicAdmitted := 0, learnerCommitRound := 1, revealRound := 3,
            mutantCaught := true, rawGain := 5, maxGain := 10 }, ?_⟩
  decide

theorem disproof_m08_socratic_peek_or_taint :
    ∃ h : HandoffSocratic,
      handoffAdmit h = true ∧ h.revealRound ≤ h.learnerCommitRound ∧
      socraticMasteryGain h = 0 ∧ learningTeachingAdmit h = false := by
  refine ⟨{ verifiedBefore := 12, verifiedAfter := 15, capTier1 := 10, capTier2 := 30,
            routedCap := 30, isHardSubgoal := true, deadFailures := 5, recycledCount := 4,
            leachedCount := 1, toxicAdmitted := 0, learnerCommitRound := 4, revealRound := 3,
            mutantCaught := true, rawGain := 8, maxGain := 10 }, ?_⟩
  decide

/-- Concrete zero-axiom witness certifying an admitted six-pillar CoopProof round,
    monotone stacked envelope admission, and deterministic rejection across M01..M08. -/
theorem coopProof_concrete_witness :
    let baseOs : SandboxEnvelope :=
      { memOuterMiB := 4096, memInnerMiB := 2048, cpuOuterSec := 120, cpuInnerSec := 60,
        landlockRo := true, nnpEnabled := true, seccompBlockSocket := true,
        seccompBlockPtraceMount := true, hostWrites := 0 }
    let baseVrf : VrfAuditReceipt :=
      { pNum := 1, pDen := 8, reward := 10, workCost := 6, slashStake := 54,
        domainTag := tagReceipt, commitRound := 2, revealRound := 5, digestBound := true }
    let basePool : PoolSchedule :=
      { nEff := 25, tSerial := 3000, tPar := 600000, tOverhead := 15000,
        work1 := 600, work2 := 400, earned1 := 600, earned2 := 400, stakeFee := 5,
        isoWork := 1000, cacheHits := 250, taintedEntries := 0 }
    let baseLearn : HandoffSocratic :=
      { verifiedBefore := 10, verifiedAfter := 14, capTier1 := 10, capTier2 := 25,
        routedCap := 25, isHardSubgoal := true, deadFailures := 8, recycledCount := 7,
        leachedCount := 1, toxicAdmitted := 0, learnerCommitRound := 1, revealRound := 4,
        mutantCaught := true, rawGain := 6, maxGain := 10 }
    coopProofAdmit baseOs baseVrf basePool baseLearn = true ∧
    coopProofAdmit (stackEnvelope baseOs 1024 30) { baseVrf with domainTag := tagAudit } basePool baseLearn = true ∧
    coopProofAdmit { baseOs with cpuInnerSec := 0 } baseVrf basePool baseLearn = false ∧
    coopProofAdmit { baseOs with seccompBlockSocket := false } baseVrf basePool baseLearn = false ∧
    coopProofAdmit baseOs { baseVrf with pNum := 1, pDen := 20 } basePool baseLearn = false ∧
    coopProofAdmit baseOs { baseVrf with commitRound := 5, revealRound := 5 } basePool baseLearn = false ∧
    coopProofAdmit baseOs baseVrf { basePool with earned1 := 601 } baseLearn = false ∧
    coopProofAdmit baseOs baseVrf { basePool with nEff := 10, tSerial := 200, tPar := 2000, tOverhead := 6500 } baseLearn = false ∧
    coopProofAdmit baseOs baseVrf basePool { baseLearn with verifiedAfter := 9 } = false ∧
    coopProofAdmit baseOs baseVrf basePool { baseLearn with learnerCommitRound := 4, revealRound := 4 } = false := by
  decide

end ConstellationCore.CoopProof
