/-
  ConstellationCore.PeerLeadV2 — Pillar 29 (v2.11.0 Dynamic Peer Leadership Six-Pillar Canon)
  Pure-Init Lean 4.37.0 · Zero Mathlib · Zero Classical.choice · Zero Quot.sound · Zero sorryAx
  Unifies Dynamic Peer Leadership across OS, Cryptography, Decentralized Technologies,
  Learning, Teaching, and Open Source (34 public theorems, strictly <= {propext}).
-/
namespace ConstellationCore.PeerLeadV2

private theorem bool_and_elim {a b : Bool} (h : (a && b) = true) : a = true ∧ b = true := by
  cases a with
  | false => cases h
  | true =>
    cases b with
    | false => cases h
    | true => exact ⟨rfl, rfl⟩

private theorem bool_or_elim {a b : Bool} (h : (a || b) = true) : a = true ∨ b = true := by
  cases a with
  | true => exact Or.inl rfl
  | false =>
    cases b with
    | true => exact Or.inr rfl
    | false => cases h

private theorem bool_not_true_elim {a : Bool} (h : (!a) = true) : a = false := by
  cases a with
  | false => rfl
  | true => cases h

private theorem nat_eq_of_beq_true {a b : Nat} (h : (a == b) = true) : a = b :=
  Nat.eq_of_beq_eq_true h

private theorem of_decide_true {p : Prop} [d : Decidable p] (h : decide p = true) : p := by
  cases d with
  | isTrue hp => exact hp
  | isFalse _ => cases h

private theorem int_mul_two (x : Int) : 2 * x = x + x := by
  have h : (2 : Int) = 1 + 1 := rfl
  rw [h, Int.add_mul, Int.one_mul]

private theorem int_mul_three (x : Int) : 3 * x = x + x + x := by
  have h : (3 : Int) = 2 + 1 := rfl
  rw [h, Int.add_mul, int_mul_two, Int.one_mul]

private theorem int_sub_self_zero (x : Int) : x - x = 0 := by
  rw [Int.sub_eq_add_neg, Int.add_right_neg]

/- =========================================================================
   Pillar 1: OS — Multi-Hop A->B->C Acyclicity, TTL Contraction & Handoff
   ========================================================================= -/

structure DynamicHandoffChain where
  rankA : Nat
  rankB : Nat
  rankC : Nat
  expiryA : Nat
  expiryB : Nat
  expiryC : Nat
  capCSubsetB : Bool
  capBSubsetA : Bool
  oldTombstoneEpoch : Nat
  newActiveEpoch : Nat
  activeLeaders : Nat
  nnpEnabled : Bool
  seccompArchOk : Bool
  hostWrites : Nat
  deriving DecidableEq, Repr

def peerV2OsAdmit (h : DynamicHandoffChain) : Bool :=
  (h.rankC < h.rankB) &&
  (h.rankB < h.rankA) &&
  (h.expiryC <= h.expiryB) &&
  (h.expiryB <= h.expiryA) &&
  h.capCSubsetB &&
  h.capBSubsetA &&
  (h.oldTombstoneEpoch < h.newActiveEpoch) &&
  (h.activeLeaders <= 1) &&
  h.nnpEnabled &&
  h.seccompArchOk &&
  (h.hostWrites == 0)

theorem peerV2OsAdmit_sound (h : DynamicHandoffChain) (ha : peerV2OsAdmit h = true) :
    h.rankC < h.rankA ∧
    h.expiryC ≤ h.expiryA ∧
    h.oldTombstoneEpoch < h.newActiveEpoch ∧
    h.activeLeaders ≤ 1 ∧
    h.nnpEnabled = true ∧
    h.seccompArchOk = true ∧
    h.hostWrites = 0 := by
  unfold peerV2OsAdmit at ha
  have h1 := bool_and_elim ha
  have h2 := bool_and_elim h1.1
  have h3 := bool_and_elim h2.1
  have h4 := bool_and_elim h3.1
  have h5 := bool_and_elim h4.1
  have h6 := bool_and_elim h5.1
  have h7 := bool_and_elim h6.1
  have h8 := bool_and_elim h7.1
  have h9 := bool_and_elim h8.1
  have h10 := bool_and_elim h9.1
  exact ⟨Nat.lt_trans (of_decide_true h10.1) (of_decide_true h10.2),
         Nat.le_trans (of_decide_true h9.2) (of_decide_true h8.2),
         of_decide_true h5.2, of_decide_true h4.2, h3.2, h2.2, nat_eq_of_beq_true h1.2⟩

theorem peerV2OsAdmit_rejects_rank_cycle (h : DynamicHandoffChain)
    (hcyc : h.rankC ≥ h.rankA) : peerV2OsAdmit h = false := by
  cases ha : peerV2OsAdmit h with
  | false => rfl
  | true => exact False.elim (Nat.not_lt.mpr hcyc (peerV2OsAdmit_sound h ha).1)

theorem peerV2OsAdmit_rejects_ttl_extension (h : DynamicHandoffChain)
    (hext : h.expiryC > h.expiryA) : peerV2OsAdmit h = false := by
  cases ha : peerV2OsAdmit h with
  | false => rfl
  | true => exact False.elim (Nat.not_le.mpr hext (peerV2OsAdmit_sound h ha).2.1)

theorem peerV2OsAdmit_rejects_toctou_overlap (h : DynamicHandoffChain)
    (hov : h.oldTombstoneEpoch ≥ h.newActiveEpoch) : peerV2OsAdmit h = false := by
  cases ha : peerV2OsAdmit h with
  | false => rfl
  | true => exact False.elim (Nat.not_lt.mpr hov (peerV2OsAdmit_sound h ha).2.2.1)

theorem peerV2OsAdmit_rejects_dual_leader (h : DynamicHandoffChain)
    (hdup : h.activeLeaders > 1) : peerV2OsAdmit h = false := by
  cases ha : peerV2OsAdmit h with
  | false => rfl
  | true => exact False.elim (Nat.not_le.mpr hdup (peerV2OsAdmit_sound h ha).2.2.2.1)

/- =========================================================================
   Pillar 2: Cryptography — DPSS (t1,n1)->(t2,n2) Resharing & Erasure
   ========================================================================= -/

structure DpssReshare where
  dealerPresent : Bool
  t1 : Nat
  t2 : Nat
  qualOld : Nat
  honestNew : Nat
  n2 : Nat
  validD0Bindings : Nat
  honestBlamed : Nat
  oldSharesErased : Bool
  oldSecret : Nat
  reshareSum : Nat
  newSecret : Nat
  qMod : Nat
  deriving DecidableEq, Repr

def peerV2DpssAdmit (d : DpssReshare) : Bool :=
  (!d.dealerPresent) &&
  (d.t1 >= 2) &&
  (d.t2 >= 2) &&
  (d.qualOld >= d.t1) &&
  (d.honestNew >= d.t2) &&
  (d.n2 >= d.honestNew) &&
  (d.n2 < d.honestNew + d.t2) &&
  (d.validD0Bindings == d.qualOld) &&
  (d.honestBlamed == 0) &&
  d.oldSharesErased &&
  (d.qMod >= 2) &&
  (d.reshareSum == d.oldSecret) &&
  (d.newSecret == d.reshareSum % d.qMod) &&
  (d.newSecret == d.oldSecret % d.qMod)

theorem peerV2DpssAdmit_sound (d : DpssReshare) (h : peerV2DpssAdmit d = true) :
    d.dealerPresent = false ∧
    d.t1 ≥ 2 ∧
    d.t2 ≥ 2 ∧
    d.qualOld ≥ d.t1 ∧
    d.honestNew ≥ d.t2 ∧
    d.n2 - d.honestNew < d.t2 ∧
    d.validD0Bindings = d.qualOld ∧
    d.honestBlamed = 0 ∧
    d.oldSharesErased = true ∧
    d.newSecret = d.oldSecret % d.qMod := by
  unfold peerV2DpssAdmit at h
  have h1 := bool_and_elim h
  have h2 := bool_and_elim h1.1
  have h3 := bool_and_elim h2.1
  have h4 := bool_and_elim h3.1
  have h5 := bool_and_elim h4.1
  have h6 := bool_and_elim h5.1
  have h7 := bool_and_elim h6.1
  have h8 := bool_and_elim h7.1
  have h9 := bool_and_elim h8.1
  have h10 := bool_and_elim h9.1
  have h11 := bool_and_elim h10.1
  have h12 := bool_and_elim h11.1
  have h13 := bool_and_elim h12.1
  exact ⟨bool_not_true_elim h13.1, of_decide_true h13.2, of_decide_true h12.2,
         of_decide_true h11.2, of_decide_true h10.2,
         Nat.sub_lt_left_of_lt_add (of_decide_true h9.2) (of_decide_true h8.2),
         nat_eq_of_beq_true h7.2, nat_eq_of_beq_true h6.2, h5.2, nat_eq_of_beq_true h1.2⟩

theorem peerV2DpssAdmit_rejects_dealer (d : DpssReshare)
    (hd : d.dealerPresent = true) : peerV2DpssAdmit d = false := by
  cases h : peerV2DpssAdmit d with
  | false => rfl
  | true =>
    have hf := (peerV2DpssAdmit_sound d h).1
    rw [hd] at hf
    cases hf

theorem peerV2DpssAdmit_rejects_d0_mismatch (d : DpssReshare)
    (hbad : d.validD0Bindings < d.qualOld) : peerV2DpssAdmit d = false := by
  cases h : peerV2DpssAdmit d with
  | false => rfl
  | true =>
    have heq := (peerV2DpssAdmit_sound d h).2.2.2.2.2.2.1
    rw [heq] at hbad
    exact False.elim (Nat.lt_irrefl d.qualOld hbad)

theorem peerV2DpssAdmit_rejects_unerased (d : DpssReshare)
    (hno : d.oldSharesErased = false) : peerV2DpssAdmit d = false := by
  cases h : peerV2DpssAdmit d with
  | false => rfl
  | true =>
    have her := (peerV2DpssAdmit_sound d h).2.2.2.2.2.2.2.2.1
    rw [hno] at her
    cases her

theorem peerV2DpssAdmit_rejects_false_blame (d : DpssReshare)
    (hb : d.honestBlamed > 0) : peerV2DpssAdmit d = false := by
  cases h : peerV2DpssAdmit d with
  | false => rfl
  | true =>
    have heq := (peerV2DpssAdmit_sound d h).2.2.2.2.2.2.2.1
    rw [heq] at hb
    exact False.elim (Nat.lt_irrefl 0 hb)

/- =========================================================================
   Pillar 3: Decentralized — Kleppmann I-Confluence + Resilient Liquid Democracy
   ========================================================================= -/

structure LiquidIConfluenceState where
  isIConfluent : Bool
  mergeSemilatticeOk : Bool
  nPeers : Nat
  byzFaults : Nat
  quorumAcks : Nat
  delegateRank : Nat
  voterRank : Nat
  effectiveWeight : Nat
  totalPeers : Nat
  directActed : Bool
  proxyWeight : Nat
  deriving DecidableEq, Repr

def peerV2DecenAdmit (s : LiquidIConfluenceState) : Bool :=
  (if s.isIConfluent then
    s.mergeSemilatticeOk
  else
    (s.byzFaults >= 1) &&
    (s.nPeers == 3 * s.byzFaults + 1) &&
    (s.quorumAcks >= 2 * s.byzFaults + 1)) &&
  (s.delegateRank < s.voterRank) &&
  (s.totalPeers >= 3) &&
  (2 * s.effectiveWeight < s.totalPeers) &&
  ((!s.directActed) || (s.proxyWeight == 0))

theorem peerV2DecenAdmit_sound (s : LiquidIConfluenceState) (h : peerV2DecenAdmit s = true) :
    s.delegateRank < s.voterRank ∧
    s.totalPeers ≥ 3 ∧
    2 * s.effectiveWeight < s.totalPeers ∧
    (s.directActed = true → s.proxyWeight = 0) := by
  unfold peerV2DecenAdmit at h
  have h1 := bool_and_elim h
  have h2 := bool_and_elim h1.1
  have h3 := bool_and_elim h2.1
  have h4 := bool_and_elim h3.1
  have hor := bool_or_elim h1.2
  refine ⟨of_decide_true h4.2, of_decide_true h3.2, of_decide_true h2.2, ?_⟩
  intro hd
  cases hor with
  | inl hf => rw [hd] at hf; cases hf
  | inr hz => exact nat_eq_of_beq_true hz

theorem peerV2DecenAdmit_nonic_quorum (s : LiquidIConfluenceState)
    (hnon : s.isIConfluent = false) (h : peerV2DecenAdmit s = true) :
    s.byzFaults ≥ 1 ∧
    s.nPeers = 3 * s.byzFaults + 1 ∧
    s.quorumAcks ≥ 2 * s.byzFaults + 1 := by
  unfold peerV2DecenAdmit at h
  rw [hnon] at h
  have h1 := bool_and_elim h
  have h2 := bool_and_elim h1.1
  have h3 := bool_and_elim h2.1
  have h4 := bool_and_elim h3.1
  have q1 := bool_and_elim h4.1
  have q2 := bool_and_elim q1.1
  exact ⟨of_decide_true q2.1, nat_eq_of_beq_true q2.2, of_decide_true q1.2⟩

theorem peerV2DecenAdmit_rejects_superdelegate (s : LiquidIConfluenceState)
    (hsup : 2 * s.effectiveWeight ≥ s.totalPeers) : peerV2DecenAdmit s = false := by
  cases h : peerV2DecenAdmit s with
  | false => rfl
  | true => exact False.elim (Nat.not_lt.mpr hsup (peerV2DecenAdmit_sound s h).2.2.1)

theorem peerV2DecenAdmit_rejects_double_vote (s : LiquidIConfluenceState)
    (hd : s.directActed = true) (hp : s.proxyWeight > 0) : peerV2DecenAdmit s = false := by
  cases h : peerV2DecenAdmit s with
  | false => rfl
  | true =>
    have hz := (peerV2DecenAdmit_sound s h).2.2.2 hd
    rw [hz] at hp
    exact False.elim (Nat.lt_irrefl 0 hp)

theorem peerV2DecenAdmit_rejects_cycle (s : LiquidIConfluenceState)
    (hcyc : s.delegateRank ≥ s.voterRank) : peerV2DecenAdmit s = false := by
  cases h : peerV2DecenAdmit s with
  | false => rfl
  | true => exact False.elim (Nat.not_lt.mpr hcyc (peerV2DecenAdmit_sound s h).1)

/- =========================================================================
   Pillar 4: Learning — 3-Class CA_3 Anti-Echo & Effort-Cost Review IC
   ========================================================================= -/

def ca3Surplus (c00 c01 c02 c10 c11 c12 c20 c21 c22 : Int) : Int :=
  let m := c00 + c01 + c02 + c10 + c11 + c12 + c20 + c21 + c22
  let r0 := c00 + c01 + c02
  let r1 := c10 + c11 + c12
  let r2 := c20 + c21 + c22
  let k0 := c00 + c10 + c20
  let k1 := c01 + c11 + c21
  let k2 := c02 + c12 + c22
  m * (c00 + c11 + c22) - (r0 * k0 + r1 * k1 + r2 * k2)

def ca3SymFactored (a e : Int) : Int :=
  6 * (a + 2 * e) * (a - e)

structure PeerV2LearnRound where
  c00 : Int
  c01 : Int
  c02 : Int
  c10 : Int
  c11 : Int
  c12 : Int
  c20 : Int
  c21 : Int
  c22 : Int
  truthfulReward : Int
  reviewCost : Int
  lazyReward : Int
  deriving DecidableEq, Repr

def peerV2LearnAdmit (r : PeerV2LearnRound) : Bool :=
  (r.c00 >= 0) && (r.c01 >= 0) && (r.c02 >= 0) &&
  (r.c10 >= 0) && (r.c11 >= 0) && (r.c12 >= 0) &&
  (r.c20 >= 0) && (r.c21 >= 0) && (r.c22 >= 0) &&
  (ca3Surplus r.c00 r.c01 r.c02 r.c10 r.c11 r.c12 r.c20 r.c21 r.c22 > 0) &&
  (r.truthfulReward - r.reviewCost > r.lazyReward)

theorem ca3Surplus_const_row0_zero (c00 c01 c02 : Int) :
    ca3Surplus c00 c01 c02 0 0 0 0 0 0 = 0 := by
  unfold ca3Surplus
  dsimp only
  simp only [Int.add_zero, Int.zero_mul]
  exact int_sub_self_zero ((c00 + c01 + c02) * c00)

theorem ca3Surplus_const_row1_zero (c10 c11 c12 : Int) :
    ca3Surplus 0 0 0 c10 c11 c12 0 0 0 = 0 := by
  unfold ca3Surplus
  dsimp only
  simp only [Int.add_zero, Int.zero_add, Int.zero_mul]
  exact int_sub_self_zero ((c10 + c11 + c12) * c11)

theorem ca3Surplus_const_row2_zero (c20 c21 c22 : Int) :
    ca3Surplus 0 0 0 0 0 0 c20 c21 c22 = 0 := by
  unfold ca3Surplus
  dsimp only
  simp only [Int.add_zero, Int.zero_add, Int.zero_mul]
  exact int_sub_self_zero ((c20 + c21 + c22) * c22)

theorem ca3Surplus_sym_eq_factored (a e : Int) :
    ca3Surplus a e e e a e e e a = ca3SymFactored a e := by
  unfold ca3Surplus ca3SymFactored
  dsimp only
  have hr : a + e + e = a + 2 * e := by rw [int_mul_two, Int.add_assoc]
  have hr1 : e + a + e = a + 2 * e := by rw [int_mul_two, Int.add_comm e a, Int.add_assoc]
  have hr2 : e + e + a = a + 2 * e := by rw [int_mul_two, Int.add_comm (e + e) a]
  have hd : a + a + a = 3 * a := by rw [int_mul_three]
  have hm : a + e + e + e + a + e + e + e + a = 3 * (a + 2 * e) := by
    rw [int_mul_three, int_mul_two]
    simp only [Int.add_comm, Int.add_left_comm]
  rw [hm, hr, hr1, hr2, hd]
  have hsq : (a + 2 * e) * (a + 2 * e) + (a + 2 * e) * (a + 2 * e) + (a + 2 * e) * (a + 2 * e) =
      3 * ((a + 2 * e) * (a + 2 * e)) := by rw [int_mul_three]
  rw [hsq]
  have hL : 3 * (a + 2 * e) * (3 * a) = 3 * ((a + 2 * e) * (3 * a)) := Int.mul_assoc 3 (a + 2 * e) (3 * a)
  rw [hL, ← Int.mul_sub, ← Int.mul_sub]
  have hdiff : 3 * a - (a + 2 * e) = 2 * (a - e) := by
    rw [int_mul_three, int_mul_two, Int.mul_sub, int_mul_two]
    rw [Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.neg_add, Int.neg_add]
    have hre : a + a + a + (-a + (-e + -e)) = (a + -a) + ((a + a) + (-e + -e)) := by
      simp only [Int.add_assoc, Int.add_comm, Int.add_left_comm]
    rw [hre, Int.add_right_neg, Int.zero_add, int_mul_two, Int.neg_add]
  rw [hdiff, ← Int.mul_assoc (a + 2 * e) 2 (a - e), Int.mul_comm (a + 2 * e) 2,
      Int.mul_assoc 2 (a + 2 * e) (a - e), ← Int.mul_assoc 3 2, ← Int.mul_assoc (3 * 2)]
  rfl

theorem ca3Surplus_sym_pos (a e : Int) (hgt : a > e) (he : e ≥ 0) :
    ca3Surplus a e e e a e e e a > 0 := by
  rw [ca3Surplus_sym_eq_factored]
  unfold ca3SymFactored
  have hdiff : 0 < a - e := Int.sub_pos.mpr hgt
  have ha_pos : 0 < a := Int.lt_of_le_of_lt he hgt
  have h2e : 0 ≤ 2 * e := by
    rw [int_mul_two]
    have hsum := Int.add_le_add he he
    rw [Int.add_zero] at hsum
    exact hsum
  have ha2e : 0 < a + 2 * e := by
    have h1 := Int.add_lt_add_of_lt_of_le ha_pos h2e
    rw [Int.add_zero] at h1
    exact h1
  have h6 : (0 : Int) < 6 := by decide
  exact Int.mul_pos (Int.mul_pos h6 ha2e) hdiff

theorem peerV2LearnAdmit_sound (r : PeerV2LearnRound) (h : peerV2LearnAdmit r = true) :
    ca3Surplus r.c00 r.c01 r.c02 r.c10 r.c11 r.c12 r.c20 r.c21 r.c22 > 0 ∧
    r.truthfulReward - r.reviewCost > r.lazyReward := by
  unfold peerV2LearnAdmit at h
  have h1 := bool_and_elim h
  have h2 := bool_and_elim h1.1
  exact ⟨of_decide_true h2.2, of_decide_true h1.2⟩

/- =========================================================================
   Pillar 5: Teaching — CCLT Collective Memory Advantage & Expertise Fade
   ========================================================================= -/

structure CcltTeachSession where
  lIntrinsic : Nat
  wSolo : Nat
  tComm : Nat
  wCollective : Nat
  mastery : Nat
  masteryHigh : Nat
  scaffoldLevel : Nat
  mutantsVerified : Nat
  minGradMutants : Nat
  deriving DecidableEq, Repr

def peerV2TeachAdmit (t : CcltTeachSession) : Bool :=
  (t.lIntrinsic > t.wSolo) &&
  (t.lIntrinsic + t.tComm <= t.wCollective) &&
  ((t.mastery < t.masteryHigh) || (t.scaffoldLevel == 0)) &&
  (t.minGradMutants >= 1) &&
  (t.mutantsVerified >= t.minGradMutants)

theorem peerV2TeachAdmit_sound (t : CcltTeachSession) (h : peerV2TeachAdmit t = true) :
    t.lIntrinsic > t.wSolo ∧
    t.lIntrinsic + t.tComm ≤ t.wCollective ∧
    t.tComm < t.wCollective - t.wSolo ∧
    (t.mastery ≥ t.masteryHigh → t.scaffoldLevel = 0) ∧
    t.mutantsVerified ≥ 1 := by
  unfold peerV2TeachAdmit at h
  have h1 := bool_and_elim h
  have h2 := bool_and_elim h1.1
  have h3 := bool_and_elim h2.1
  have h4 := bool_and_elim h3.1
  have hls : t.wSolo < t.lIntrinsic := of_decide_true h4.1
  have hlc : t.lIntrinsic + t.tComm ≤ t.wCollective := of_decide_true h4.2
  have hmg : 1 ≤ t.minGradMutants := of_decide_true h2.2
  have hmv : t.minGradMutants ≤ t.mutantsVerified := of_decide_true h1.2
  have hwt : t.wSolo + t.tComm < t.wCollective :=
    Nat.lt_of_lt_of_le (Nat.add_lt_add_right hls t.tComm) hlc
  have htcomm : t.tComm < t.wCollective - t.wSolo := by
    rw [Nat.add_comm] at hwt
    exact Nat.lt_sub_of_add_lt hwt
  have hfade : t.mastery ≥ t.masteryHigh → t.scaffoldLevel = 0 := by
    intro hm
    cases bool_or_elim h3.2 with
    | inl hlt => exact False.elim (Nat.not_lt.mpr hm (of_decide_true hlt))
    | inr hz => exact nat_eq_of_beq_true hz
  exact ⟨hls, hlc, htcomm, hfade, Nat.le_trans hmg hmv⟩

theorem peerV2TeachAdmit_rejects_low_complexity (t : CcltTeachSession)
    (hlow : t.lIntrinsic ≤ t.wSolo) : peerV2TeachAdmit t = false := by
  cases h : peerV2TeachAdmit t with
  | false => rfl
  | true => exact False.elim (Nat.not_lt.mpr hlow (peerV2TeachAdmit_sound t h).1)

theorem peerV2TeachAdmit_rejects_expertise_reversal (t : CcltTeachSession)
    (hm : t.mastery ≥ t.masteryHigh) (hsc : t.scaffoldLevel > 0) : peerV2TeachAdmit t = false := by
  cases h : peerV2TeachAdmit t with
  | false => rfl
  | true =>
    have hz := (peerV2TeachAdmit_sound t h).2.2.2.1 hm
    rw [hz] at hsc
    exact False.elim (Nat.lt_irrefl 0 hsc)

theorem peerV2TeachAdmit_rejects_zero_mutants (t : CcltTeachSession)
    (hz : t.mutantsVerified = 0) : peerV2TeachAdmit t = false := by
  cases h : peerV2TeachAdmit t with
  | false => rfl
  | true =>
    have hge := (peerV2TeachAdmit_sound t h).2.2.2.2
    rw [hz] at hge
    cases hge

/- =========================================================================
   Pillar 6: Open Source — PeerSteward v2 Dynamic Maintainer Transitions
   ========================================================================= -/

structure DynamicStewardTransition where
  m1 : Nat
  approvalsOld : Nat
  candidateInApprovers : Bool
  m2 : Nat
  n2 : Nat
  maxEffectiveWeight : Nat
  epochRootLinked : Bool
  rebuildersK : Nat
  matchingDigests : Bool
  deriving DecidableEq, Repr

def peerV2OssAdmit (p : DynamicStewardTransition) : Bool :=
  (p.approvalsOld >= p.m1) &&
  (!p.candidateInApprovers) &&
  (p.m2 >= 2) &&
  (p.n2 >= p.m2) &&
  (p.maxEffectiveWeight < p.m2) &&
  p.epochRootLinked &&
  (p.rebuildersK >= 2) &&
  p.matchingDigests

theorem peerV2OssAdmit_sound (p : DynamicStewardTransition) (h : peerV2OssAdmit p = true) :
    p.approvalsOld ≥ p.m1 ∧
    p.candidateInApprovers = false ∧
    p.m2 ≥ 2 ∧
    p.n2 ≥ p.m2 ∧
    p.maxEffectiveWeight < p.m2 ∧
    p.epochRootLinked = true ∧
    p.rebuildersK ≥ 2 ∧
    p.matchingDigests = true := by
  unfold peerV2OssAdmit at h
  have h1 := bool_and_elim h
  have h2 := bool_and_elim h1.1
  have h3 := bool_and_elim h2.1
  have h4 := bool_and_elim h3.1
  have h5 := bool_and_elim h4.1
  have h6 := bool_and_elim h5.1
  have h7 := bool_and_elim h6.1
  exact ⟨of_decide_true h7.1, bool_not_true_elim h7.2, of_decide_true h6.2,
         of_decide_true h5.2, of_decide_true h4.2, h3.2, of_decide_true h2.2, h1.2⟩

theorem peerV2OssAdmit_rejects_shadow_bdfl (p : DynamicStewardTransition)
    (hsb : p.maxEffectiveWeight ≥ p.m2) : peerV2OssAdmit p = false := by
  cases h : peerV2OssAdmit p with
  | false => rfl
  | true => exact False.elim (Nat.not_lt.mpr hsb (peerV2OssAdmit_sound p h).2.2.2.2.1)

theorem peerV2OssAdmit_rejects_self_promote (p : DynamicStewardTransition)
    (hc : p.candidateInApprovers = true) : peerV2OssAdmit p = false := by
  cases h : peerV2OssAdmit p with
  | false => rfl
  | true =>
    have hf := (peerV2OssAdmit_sound p h).2.1
    rw [hc] at hf
    cases hf

/- =========================================================================
   End-to-End Composition & Concrete Golden-Vector Witnesses (29..34)
   ========================================================================= -/

structure PeerLeadV2State where
  osChain : DynamicHandoffChain
  dpss : DpssReshare
  decen : LiquidIConfluenceState
  learn : PeerV2LearnRound
  teach : CcltTeachSession
  oss : DynamicStewardTransition
  deriving DecidableEq, Repr

def peerLeadV2Admit (s : PeerLeadV2State) : Bool :=
  peerV2OsAdmit s.osChain &&
  peerV2DpssAdmit s.dpss &&
  peerV2DecenAdmit s.decen &&
  peerV2LearnAdmit s.learn &&
  peerV2TeachAdmit s.teach &&
  peerV2OssAdmit s.oss

theorem peerLeadV2_six_pillar_soundness (s : PeerLeadV2State) (h : peerLeadV2Admit s = true) :
    s.osChain.rankC < s.osChain.rankA ∧
    s.dpss.oldSharesErased = true ∧
    2 * s.decen.effectiveWeight < s.decen.totalPeers ∧
    ca3Surplus s.learn.c00 s.learn.c01 s.learn.c02 s.learn.c10 s.learn.c11 s.learn.c12
      s.learn.c20 s.learn.c21 s.learn.c22 > 0 ∧
    s.teach.tComm < s.teach.wCollective - s.teach.wSolo ∧
    s.oss.maxEffectiveWeight < s.oss.m2 := by
  unfold peerLeadV2Admit at h
  have h1 := bool_and_elim h
  have h2 := bool_and_elim h1.1
  have h3 := bool_and_elim h2.1
  have h4 := bool_and_elim h3.1
  have h5 := bool_and_elim h4.1
  exact ⟨(peerV2OsAdmit_sound s.osChain h5.1).1,
         (peerV2DpssAdmit_sound s.dpss h5.2).2.2.2.2.2.2.2.2.1,
         (peerV2DecenAdmit_sound s.decen h4.2).2.2.1,
         (peerV2LearnAdmit_sound s.learn h3.2).1,
         (peerV2TeachAdmit_sound s.teach h2.2).2.2.1,
         (peerV2OssAdmit_sound s.oss h1.2).2.2.2.2.1⟩

def canonOsChain : DynamicHandoffChain :=
  { rankA := 10, rankB := 6, rankC := 2, expiryA := 100, expiryB := 80, expiryC := 60,
    capCSubsetB := true, capBSubsetA := true, oldTombstoneEpoch := 4, newActiveEpoch := 5,
    activeLeaders := 1, nnpEnabled := true, seccompArchOk := true, hostWrites := 0 }

def canonDpss : DpssReshare :=
  { dealerPresent := false, t1 := 2, t2 := 3, qualOld := 2, honestNew := 4, n2 := 5,
    validD0Bindings := 2, honestBlamed := 0, oldSharesErased := true,
    oldSecret := 77, reshareSum := 77, newSecret := 77, qMod := 101 }

def canonDecen : LiquidIConfluenceState :=
  { isIConfluent := true, mergeSemilatticeOk := true, nPeers := 4, byzFaults := 1,
    quorumAcks := 1, delegateRank := 2, voterRank := 5, effectiveWeight := 3, totalPeers := 7,
    directActed := false, proxyWeight := 2 }

def canonLearn : PeerV2LearnRound :=
  { c00 := 6, c01 := 1, c02 := 1, c10 := 1, c11 := 6, c12 := 1, c20 := 1, c21 := 1, c22 := 6,
    truthfulReward := 20, reviewCost := 5, lazyReward := 10 }

def canonTeach : CcltTeachSession :=
  { lIntrinsic := 12, wSolo := 7, tComm := 3, wCollective := 16,
    mastery := 85, masteryHigh := 80, scaffoldLevel := 0, mutantsVerified := 2, minGradMutants := 1 }

def canonOss : DynamicStewardTransition :=
  { m1 := 2, approvalsOld := 2, candidateInApprovers := false, m2 := 3, n2 := 5,
    maxEffectiveWeight := 2, epochRootLinked := true, rebuildersK := 2, matchingDigests := true }

def canonPeerLeadState : PeerLeadV2State :=
  { osChain := canonOsChain, dpss := canonDpss, decen := canonDecen,
    learn := canonLearn, teach := canonTeach, oss := canonOss }

theorem peerLeadV2_canon_accept : peerLeadV2Admit canonPeerLeadState = true := by rfl
theorem peerLeadV2_reject_os_cycle : peerLeadV2Admit { canonPeerLeadState with osChain := { canonOsChain with rankC := 12 } } = false := by rfl
theorem peerLeadV2_reject_dpss_d0 : peerLeadV2Admit { canonPeerLeadState with dpss := { canonDpss with validD0Bindings := 1 } } = false := by rfl
theorem peerLeadV2_reject_superdelegate : peerLeadV2Admit { canonPeerLeadState with decen := { canonDecen with effectiveWeight := 4 } } = false := by rfl
theorem peerLeadV2_reject_ca3_echo : peerLeadV2Admit { canonPeerLeadState with learn := { canonLearn with c10 := 0, c11 := 0, c12 := 0, c20 := 0, c21 := 0, c22 := 0 } } = false := by rfl
theorem peerLeadV2_reject_shadow_bdfl : peerLeadV2Admit { canonPeerLeadState with oss := { canonOss with maxEffectiveWeight := 3 } } = false := by rfl

end ConstellationCore.PeerLeadV2
