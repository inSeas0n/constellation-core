/-
  ConstellationCore.PeerLeadFabric — Pillar 36: Peer-Led Capability Attenuation,
  Anti-Echo Co-Agreement Surplus, 3f+1 BFT Quorum Overlap & Secret-Refresh Canon (Wave 90/91)
  Pure-Init Lean 4.37.0 | 0 Mathlib | 0 Classical.choice | 0 Quot.sound | 0 sorryAx | <= {propext}
-/
namespace ConstellationCore.PeerLeadFabric

structure PeerCap where
  readSpec : Bool
  execVerify : Bool
  proposeClaim : Bool
  delegateCap : Bool
  writeHost : Bool
  privEsc : Bool
  deriving DecidableEq, Repr

def attenuateCap (p q : PeerCap) : PeerCap :=
  { readSpec := p.readSpec && q.readSpec
    execVerify := p.execVerify && q.execVerify
    proposeClaim := p.proposeClaim && q.proposeClaim
    delegateCap := p.delegateCap && q.delegateCap
    writeHost := p.writeHost && q.writeHost
    privEsc := p.privEsc && q.privEsc }

def safePeerPolicy : PeerCap :=
  { readSpec := true
    execVerify := true
    proposeClaim := true
    delegateCap := false
    writeHost := false
    privEsc := false }

def peerCapEq (p q : PeerCap) : Bool :=
  (p.readSpec == q.readSpec) &&
  (p.execVerify == q.execVerify) &&
  (p.proposeClaim == q.proposeClaim) &&
  (p.delegateCap == q.delegateCap) &&
  (p.writeHost == q.writeHost) &&
  (p.privEsc == q.privEsc)

def peerCapSafe (p : PeerCap) : Bool :=
  (!p.writeHost) && (!p.privEsc)

def caSurplusRaw (c00 c01 c10 c11 : Int) : Int :=
  let m := c00 + c01 + c10 + c11
  m * (c00 + c11) - ((c00 + c01) * (c00 + c10) + (c10 + c11) * (c01 + c11))

def caSurplusDet (c00 c01 c10 c11 : Int) : Int :=
  2 * (c00 * c11 - c01 * c10)

def intPosBool : Int → Bool
  | Int.ofNat 0 => false
  | Int.ofNat (_ + 1) => true
  | Int.negSucc _ => false

def honestQuorumOverlap (q1 q2 n f : Nat) : Nat :=
  (q1 + q2 - n) - f

def refreshSecretMod (oldSecret delta0 qMod : Nat) : Nat :=
  (oldSecret + delta0) % qMod

structure PeerLeadBundle where
  parentCap : PeerCap
  policyCap : PeerCap
  effectiveCap : PeerCap
  c00 : Int
  c01 : Int
  c10 : Int
  c11 : Int
  nNodes : Nat
  fByz : Nat
  q1 : Nat
  q2 : Nat
  oldSecret : Nat
  delta0 : Nat
  qMod : Nat
  deriving DecidableEq, Repr

def peerLeadFabricAdmit (b : PeerLeadBundle) : Bool :=
  peerCapEq b.effectiveCap (attenuateCap b.parentCap b.policyCap) &&
  peerCapSafe b.effectiveCap &&
  intPosBool (caSurplusRaw b.c00 b.c01 b.c10 b.c11) &&
  Nat.beq b.nNodes (3 * b.fByz + 1) &&
  Nat.ble (2 * b.fByz + 1) b.q1 &&
  Nat.ble (2 * b.fByz + 1) b.q2 &&
  Nat.blt 1 b.qMod &&
  Nat.blt 0 (b.delta0 % b.qMod)

private theorem bool_and_elim {a b : Bool} (h : (a && b) = true) : a = true ∧ b = true := by
  cases a with
  | false => cases h
  | true =>
    cases b with
    | false => cases h
    | true => exact ⟨rfl, rfl⟩

private theorem bool_not_elim {a : Bool} (h : (!a) = true) : a = false := by
  cases a with
  | false => rfl
  | true => cases h

private theorem bool_and_false_right : ∀ (a : Bool), (a && false) = false
  | true => rfl
  | false => rfl

private theorem bool_eq_of_beq : ∀ (a b : Bool), (a == b) = true → a = b
  | true, true, _ => rfl
  | false, false, _ => rfl
  | true, false, h => by cases h
  | false, true, h => by cases h

private theorem nat_ble_false_of_gt (a b : Nat) (h : b < a) : Nat.ble a b = false := by
  cases hle : Nat.ble a b with
  | false => rfl
  | true => exact False.elim (Nat.not_lt_of_ge (Nat.le_of_ble_eq_true hle) h)

private theorem int_add_sub_add_left (a b c : Int) : (a + b) - (a + c) = b - c := by
  rw [Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.neg_add, Int.add_assoc,
      ← Int.add_assoc b (-a) (-c), Int.add_comm b (-a), Int.add_assoc (-a) b (-c),
      ← Int.add_assoc a (-a) (b + -c), Int.add_right_neg, Int.zero_add]

private theorem int_two_mul_eq_add (x : Int) : 2 * x = x + x := by
  have h : (2 : Int) = 1 + 1 := rfl
  rw [h, Int.add_mul, Int.one_mul]

private theorem nat_quorum_arith (f : Nat) :
    (3 * f + 1) + (f + 1) = (2 * f + 1) + (2 * f + 1) := by
  have h3 : 3 * f = 2 * f + f := by rw [Nat.succ_mul]
  have h2 : 2 * f = f + f := by rw [Nat.succ_mul, Nat.one_mul]
  rw [h3, h2]
  simp only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

theorem peerCapEq_sound (p q : PeerCap) (h : peerCapEq p q = true) : p = q := by
  cases p
  cases q
  unfold peerCapEq at h
  dsimp only at h
  obtain ⟨h12345, h6⟩ := bool_and_elim h
  obtain ⟨h1234, h5⟩ := bool_and_elim h12345
  obtain ⟨h123, h4⟩ := bool_and_elim h1234
  obtain ⟨h12, h3⟩ := bool_and_elim h123
  obtain ⟨h1, h2⟩ := bool_and_elim h12
  rw [bool_eq_of_beq _ _ h1, bool_eq_of_beq _ _ h2, bool_eq_of_beq _ _ h3,
      bool_eq_of_beq _ _ h4, bool_eq_of_beq _ _ h5, bool_eq_of_beq _ _ h6]

theorem intPosBool_sound : ∀ (z : Int), intPosBool z = true → (0 : Int) < z
  | Int.ofNat 0, h => by cases h
  | Int.ofNat (k + 1), _ =>
    Int.le.intro k (by change Int.ofNat (1 + k) = Int.ofNat (k + 1); rw [Nat.add_comm])
  | Int.negSucc _, h => by cases h

theorem attenuateCap_comm (p q : PeerCap) :
    attenuateCap p q = attenuateCap q p := by
  cases p; cases q
  simp [attenuateCap, Bool.and_comm]

theorem attenuateCap_assoc (p q r : PeerCap) :
    attenuateCap (attenuateCap p q) r = attenuateCap p (attenuateCap q r) := by
  cases p; cases q; cases r
  simp [attenuateCap, Bool.and_assoc]

theorem attenuateCap_idem (p : PeerCap) :
    attenuateCap p p = p := by
  cases p
  simp [attenuateCap]

theorem attenuateCap_safe_of_right (p q : PeerCap) (hq : peerCapSafe q = true) :
    peerCapSafe (attenuateCap p q) = true := by
  unfold peerCapSafe at hq
  obtain ⟨hw, hp⟩ := bool_and_elim hq
  have hw' : q.writeHost = false := bool_not_elim hw
  have hp' : q.privEsc = false := bool_not_elim hp
  unfold peerCapSafe attenuateCap
  dsimp only
  rw [hw', hp', bool_and_false_right, bool_and_false_right]
  rfl

private theorem int_quad_left (r0 r1 a b : Int) :
    (r0 + r1) * (a + b) = (r0 * a + r1 * b) + (r1 * a + r0 * b) := by
  rw [Int.mul_add, Int.add_mul, Int.add_mul]
  simp only [Int.add_assoc, Int.add_comm, Int.add_left_comm]

theorem caSurplus_eq_two_det (c00 c01 c10 c11 : Int) :
    caSurplusRaw c00 c01 c10 c11 = caSurplusDet c00 c01 c10 c11 := by
  unfold caSurplusRaw caSurplusDet
  dsimp only
  have hm : c00 + c01 + c10 + c11 = (c00 + c01) + (c10 + c11) := Int.add_assoc (c00 + c01) c10 c11
  rw [hm]
  have hL := int_quad_left (c00 + c01) (c10 + c11) c00 c11
  have hR : (c00 + c01) * (c00 + c10) + (c10 + c11) * (c01 + c11) =
      ((c00 + c01) * c00 + (c10 + c11) * c11) + ((c00 + c01) * c10 + (c10 + c11) * c01) := by
    rw [Int.mul_add, Int.mul_add]
    simp only [Int.add_assoc, Int.add_comm, Int.add_left_comm]
  rw [hL, hR, int_add_sub_add_left]
  have hhalf1 : (c10 + c11) * c00 - (c00 + c01) * c10 = c00 * c11 - c01 * c10 := by
    rw [Int.add_mul, Int.add_mul, Int.mul_comm c10 c00, Int.mul_comm c11 c00]
    exact int_add_sub_add_left (c00 * c10) (c00 * c11) (c01 * c10)
  have hhalf2 : (c00 + c01) * c11 - (c10 + c11) * c01 = c00 * c11 - c01 * c10 := by
    rw [Int.add_mul, Int.add_mul, Int.add_comm (c00 * c11) (c01 * c11),
        Int.add_comm (c10 * c01) (c11 * c01), Int.mul_comm c11 c01, Int.mul_comm c10 c01]
    exact int_add_sub_add_left (c01 * c11) (c00 * c11) (c01 * c10)
  have hsplit : ((c10 + c11) * c00 + (c00 + c01) * c11) - ((c00 + c01) * c10 + (c10 + c11) * c01) =
      ((c10 + c11) * c00 - (c00 + c01) * c10) + ((c00 + c01) * c11 - (c10 + c11) * c01) := by
    rw [Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.neg_add]
    simp only [Int.add_assoc, Int.add_comm, Int.add_left_comm]
  rw [hsplit, hhalf1, hhalf2, ← int_two_mul_eq_add]

theorem caSurplus_const_echo_zero (c10 c11 : Int) :
    caSurplusRaw 0 0 c10 c11 = 0 := by
  rw [caSurplus_eq_two_det]
  simp [caSurplusDet]

theorem honestQuorumOverlap_ge_one (q1 q2 n f : Nat)
    (hn : n = 3 * f + 1) (hq1 : q1 ≥ 2 * f + 1) (hq2 : q2 ≥ 2 * f + 1) :
    honestQuorumOverlap q1 q2 n f ≥ 1 := by
  unfold honestQuorumOverlap
  have hsum : (2 * f + 1) + (2 * f + 1) ≤ q1 + q2 := Nat.add_le_add hq1 hq2
  have hsum' : n + (f + 1) ≤ q1 + q2 := by
    rw [hn, nat_quorum_arith]
    exact hsum
  have hsub1 : f + 1 ≤ q1 + q2 - n := Nat.le_sub_of_add_le' hsum'
  exact Nat.le_sub_of_add_le' hsub1

theorem refreshSecretMod_zero_const (oldSecret qMod : Nat) :
    refreshSecretMod oldSecret 0 qMod = oldSecret % qMod := by
  simp [refreshSecretMod]

theorem peerLeadFabricAdmit_sound (b : PeerLeadBundle) (h : peerLeadFabricAdmit b = true) :
    b.effectiveCap = attenuateCap b.parentCap b.policyCap ∧
    b.effectiveCap.writeHost = false ∧
    b.effectiveCap.privEsc = false ∧
    (0 : Int) < caSurplusDet b.c00 b.c01 b.c10 b.c11 ∧
    1 ≤ honestQuorumOverlap b.q1 b.q2 b.nNodes b.fByz ∧
    1 < b.qMod ∧
    0 < b.delta0 % b.qMod := by
  unfold peerLeadFabricAdmit at h
  obtain ⟨h1234567, h8⟩ := bool_and_elim h
  obtain ⟨h123456, h7⟩ := bool_and_elim h1234567
  obtain ⟨h12345, h6⟩ := bool_and_elim h123456
  obtain ⟨h1234, h5⟩ := bool_and_elim h12345
  obtain ⟨h123, h4⟩ := bool_and_elim h1234
  obtain ⟨h12, h3⟩ := bool_and_elim h123
  obtain ⟨h1, h2⟩ := bool_and_elim h12
  have hCapEq : b.effectiveCap = attenuateCap b.parentCap b.policyCap :=
    peerCapEq_sound _ _ h1
  unfold peerCapSafe at h2
  obtain ⟨hw, hp⟩ := bool_and_elim h2
  have hSurplusRaw : (0 : Int) < caSurplusRaw b.c00 b.c01 b.c10 b.c11 :=
    intPosBool_sound _ h3
  have hSurplusDet : (0 : Int) < caSurplusDet b.c00 b.c01 b.c10 b.c11 := by
    rw [← caSurplus_eq_two_det]
    exact hSurplusRaw
  have hn : b.nNodes = 3 * b.fByz + 1 := Nat.eq_of_beq_eq_true h4
  have hq1 : 2 * b.fByz + 1 ≤ b.q1 := Nat.le_of_ble_eq_true h5
  have hq2 : 2 * b.fByz + 1 ≤ b.q2 := Nat.le_of_ble_eq_true h6
  have hOv : 1 ≤ honestQuorumOverlap b.q1 b.q2 b.nNodes b.fByz :=
    honestQuorumOverlap_ge_one b.q1 b.q2 b.nNodes b.fByz hn hq1 hq2
  exact ⟨hCapEq, bool_not_elim hw, bool_not_elim hp, hSurplusDet, hOv,
         Nat.le_of_ble_eq_true h7, Nat.le_of_ble_eq_true h8⟩

theorem peerLeadFabricAdmit_rejects_host_write (b : PeerLeadBundle)
    (h : b.effectiveCap.writeHost = true) :
    peerLeadFabricAdmit b = false := by
  unfold peerLeadFabricAdmit peerCapSafe
  rw [h]
  change (peerCapEq b.effectiveCap (attenuateCap b.parentCap b.policyCap) &&
          (false && !b.effectiveCap.privEsc) &&
          intPosBool (caSurplusRaw b.c00 b.c01 b.c10 b.c11) &&
          Nat.beq b.nNodes (3 * b.fByz + 1) &&
          Nat.ble (2 * b.fByz + 1) b.q1 &&
          Nat.ble (2 * b.fByz + 1) b.q2 &&
          Nat.blt 1 b.qMod &&
          Nat.blt 0 (b.delta0 % b.qMod)) = false
  rw [Bool.false_and, bool_and_false_right]
  rfl

theorem peerLeadFabricAdmit_rejects_priv_esc (b : PeerLeadBundle)
    (h : b.effectiveCap.privEsc = true) :
    peerLeadFabricAdmit b = false := by
  unfold peerLeadFabricAdmit peerCapSafe
  rw [h]
  change (peerCapEq b.effectiveCap (attenuateCap b.parentCap b.policyCap) &&
          (!b.effectiveCap.writeHost && false) &&
          intPosBool (caSurplusRaw b.c00 b.c01 b.c10 b.c11) &&
          Nat.beq b.nNodes (3 * b.fByz + 1) &&
          Nat.ble (2 * b.fByz + 1) b.q1 &&
          Nat.ble (2 * b.fByz + 1) b.q2 &&
          Nat.blt 1 b.qMod &&
          Nat.blt 0 (b.delta0 % b.qMod)) = false
  rw [bool_and_false_right, bool_and_false_right]
  rfl

theorem peerLeadFabricAdmit_rejects_const_echo (b : PeerLeadBundle)
    (hc00 : b.c00 = 0) (hc01 : b.c01 = 0) :
    peerLeadFabricAdmit b = false := by
  unfold peerLeadFabricAdmit
  rw [hc00, hc01, caSurplus_const_echo_zero]
  change (peerCapEq b.effectiveCap (attenuateCap b.parentCap b.policyCap) &&
          peerCapSafe b.effectiveCap &&
          false &&
          Nat.beq b.nNodes (3 * b.fByz + 1) &&
          Nat.ble (2 * b.fByz + 1) b.q1 &&
          Nat.ble (2 * b.fByz + 1) b.q2 &&
          Nat.blt 1 b.qMod &&
          Nat.blt 0 (b.delta0 % b.qMod)) = false
  rw [bool_and_false_right]
  rfl

theorem peerLeadFabricAdmit_rejects_underquorum (b : PeerLeadBundle)
    (hq : b.q1 < 2 * b.fByz + 1) :
    peerLeadFabricAdmit b = false := by
  unfold peerLeadFabricAdmit
  rw [nat_ble_false_of_gt (2 * b.fByz + 1) b.q1 hq, bool_and_false_right]
  rfl

theorem peerLeadFabricAdmit_rejects_zero_refresh (b : PeerLeadBundle)
    (h : b.delta0 % b.qMod = 0) :
    peerLeadFabricAdmit b = false := by
  unfold peerLeadFabricAdmit
  rw [h]
  exact bool_and_false_right _

theorem peerLeadFabric_concrete_witness :
    let parent : PeerCap :=
      { readSpec := true, execVerify := true, proposeClaim := true,
        delegateCap := true, writeHost := true, privEsc := false }
    let eff := attenuateCap parent safePeerPolicy
    let valid : PeerLeadBundle :=
      { parentCap := parent, policyCap := safePeerPolicy, effectiveCap := eff,
        c00 := 8, c01 := 2, c10 := 1, c11 := 9,
        nNodes := 7, fByz := 2, q1 := 5, q2 := 5,
        oldSecret := 42, delta0 := 19, qMod := 97 }
    peerLeadFabricAdmit valid = true ∧
    caSurplusRaw 8 2 1 9 = 140 ∧
    honestQuorumOverlap 5 5 7 2 = 1 ∧
    refreshSecretMod 42 19 97 = 61 ∧
    peerLeadFabricAdmit { valid with effectiveCap := { eff with writeHost := true } } = false ∧
    peerLeadFabricAdmit { valid with c00 := 0, c01 := 0 } = false ∧
    peerLeadFabricAdmit { valid with q1 := 4 } = false ∧
    peerLeadFabricAdmit { valid with delta0 := 97 } = false :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end ConstellationCore.PeerLeadFabric
