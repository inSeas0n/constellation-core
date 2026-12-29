/-
  ConstellationCore.VeriEpoch — Pillar 27: 2026 Six-Pillar "Beyond" Synthesis Canon
    1. OS: Hardware Confidential Computing Realm Attestation (ARM CCA / Intel TDX RIM/REM)
       + WASI Component Capability Attenuation (non-ambient authority)
    2. Cryptography: RFC 9420 PQ-MLS Left-Balanced Binary TreeKEM + FS/PCS Epoch Ratchet
    3. Decentralized: C2SP Witness-Cosigned Transparency Log (RFC 6962 0x00/0x01 + Quorum
       Intersection Pigeonhole) + EIP-7594 PeerDAS Erasure-Coded Column Sampling
    4. Open Source: SLSA v1.1 Build L3 Provenance + Palomar Kernel #6 `#trusted_closure` Gate
    5. Learning: Anytime-Valid `e`-Process RLVR Policy Promotion Gate & Anti-Reward-Hacking Veto
    6. Teaching: Q-Matrix Prerequisite-DAG Soundness + Rasch-Monotone ZPD Diagnostic Repair
  Pure-Init Lean 4.37.0 | 0 Mathlib | 0 Classical.choice | 0 Quot.sound | 0 sorryAx | <= {propext}

  Note on bitwise operators: Lean 4.37.0's built-in `Nat.bitwise` / `Nat.land` (`&&&`) depends on
  `Classical.choice`. `andBits 16` and `andNotBits 16` implement bit-exact 16-bit bitwise AND and
  AND-NOT via structural recursion with ZERO `Classical.choice` and ZERO `Quot.sound`.
-/
import ConstellationCore.TrustedClosure

namespace ConstellationCore.VeriEpoch

/-! ### Constructive Structural Bitwise Operations & Exact Integer Powers (`0 Classical.choice`) -/

/-- Structural-recursion `d`-bit bitwise AND (`a &&& b` on low `d` bits). -/
def andBits : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | d + 1, a, b => ((a % 2) * (b % 2)) + 2 * andBits d (a / 2) (b / 2)

/-- Structural-recursion `d`-bit bitwise AND-NOT (`a &&& ~~~b` on low `d` bits). -/
def andNotBits : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | d + 1, a, b => ((a % 2) * (1 - b % 2)) + 2 * andNotBits d (a / 2) (b / 2)

/-- Exact natural-number power of two (`2^n`), used for EIP-7594 PeerDAS sampling bounds. -/
def pow2Nat : Nat → Nat
  | 0 => 1
  | n + 1 => 2 * pow2Nat n

/-! ### 1. OS Pillar — Confidential Realm Attestation + WASI Capability Attenuation -/

/-- 16-bit WASI component capability attenuation (`parent &&& requested`). -/
def wasiCapAttenuate (capParent capMask : Nat) : Nat :=
  andBits 16 capParent capMask

/-- 16-bit capability subset check (`(child &&& parent) == child`). -/
def wasiCapSubset (child parent : Nat) : Bool :=
  Nat.beq (andBits 16 child parent) child

/-- Confidential Realm (ARM CCA / Intel TDX) + WASI capability linking witness. -/
structure RealmWasiState where
  rimMatches : Bool
  remChainValid : Bool
  debugDisabled : Bool
  hostAliasCount : Nat
  wasiParent : Nat
  wasiRequested : Nat
  wasiGranted : Nat
  ambientFdCount : Nat
  deriving DecidableEq, Repr

/-- Fail-closed OS Pillar admission gate. -/
def realmWasiAdmit (r : RealmWasiState) : Bool :=
  r.rimMatches &&
  r.remChainValid &&
  r.debugDisabled &&
  Nat.beq r.hostAliasCount 0 &&
  Nat.beq r.wasiGranted (wasiCapAttenuate r.wasiParent r.wasiRequested) &&
  wasiCapSubset r.wasiGranted r.wasiParent &&
  Nat.beq r.ambientFdCount 0

/-! ### 2. Cryptography Pillar — RFC 9420 PQ-MLS TreeKEM + FS/PCS Epoch Ratchet -/

/-- RFC 9420 PQ-MLS group epoch transition & PCS healing witness. -/
structure MlsEpochState where
  groupLeaves : Nat
  senderLeaf : Nat
  prevEpoch : Nat
  nextEpoch : Nat
  msgEpoch : Nat
  treeHashBound : Bool
  pqHybridKdf : Bool
  oldKeysZeroized : Bool
  compromisedBefore : Nat
  healedLeaves : Nat
  compromisedAfter : Nat
  rootSecretRotated : Bool
  deriving DecidableEq, Repr

/-- Remaining compromised leaf bitmask after applying `healedLeaves`. -/
def mlsRemainingCompromised (before healed : Nat) : Nat :=
  andNotBits 16 before healed

/-- Fail-closed Cryptography Pillar admission gate (RFC 9420 FS + PCS). -/
def mlsEpochAdmit (m : MlsEpochState) : Bool :=
  Nat.ble 2 m.groupLeaves &&
  Nat.blt m.senderLeaf m.groupLeaves &&
  Nat.blt m.prevEpoch m.nextEpoch &&
  Nat.ble m.nextEpoch m.msgEpoch &&
  m.treeHashBound &&
  m.pqHybridKdf &&
  m.oldKeysZeroized &&
  Nat.beq m.compromisedAfter (mlsRemainingCompromised m.compromisedBefore m.healedLeaves) &&
  (Nat.beq m.compromisedBefore 0 || (m.rootSecretRotated && Nat.beq m.compromisedAfter 0))

/-! ### 3. Decentralized Pillar — C2SP Witness-Cosigned Transparency Log + EIP-7594 PeerDAS -/

/-- C2SP witness-cosigned RFC 6962 transparency log + EIP-7594 PeerDAS state. -/
structure C2spPeerDasState where
  witnessCount : Nat
  byzantineBound : Nat
  quorumThreshold : Nat
  cosigCount : Nat
  leafPrefix : Nat
  nodePrefix : Nat
  prevTreeSize : Nat
  nextTreeSize : Nat
  consistencyValid : Bool
  dasDataCols : Nat
  dasWithheldCols : Nat
  dasSamples : Nat
  dasMinSamples : Nat
  deriving DecidableEq, Repr

/-- Exact inclusion-exclusion witness overlap size (`w1 + w2 - unionSize`). -/
def quorumOverlap (w1 w2 unionSize : Nat) : Nat :=
  w1 + w2 - unionSize

/-- Exact PeerDAS escape-probability denominator check (`num * 2^s <= den`). -/
def peerDasEscapeBounded (escapeNum escapeDen samples : Nat) : Bool :=
  Nat.ble (escapeNum * pow2Nat samples) escapeDen

/-- Fail-closed Decentralized Pillar admission gate. -/
def c2spPeerDasAdmit (d : C2spPeerDasState) : Bool :=
  Nat.ble 4 d.witnessCount &&
  Nat.ble d.quorumThreshold d.witnessCount &&
  Nat.blt (d.witnessCount + d.byzantineBound) (2 * d.quorumThreshold) &&
  Nat.ble d.quorumThreshold d.cosigCount &&
  Nat.ble d.cosigCount d.witnessCount &&
  Nat.beq d.leafPrefix 0 &&
  Nat.beq d.nodePrefix 1 &&
  Nat.ble d.prevTreeSize d.nextTreeSize &&
  d.consistencyValid &&
  Nat.ble 1 d.dasDataCols &&
  Nat.ble d.dasWithheldCols d.dasDataCols &&
  Nat.ble 16 d.dasMinSamples &&
  Nat.ble d.dasMinSamples d.dasSamples

/-! ### 4. Open Source Pillar — SLSA v1.1 Build L3 + Palomar Kernel #6 `#trusted_closure` -/

/-- Supply-chain provenance + Kernel #6 trusted-closure release witness. -/
structure SlsaKernel6State where
  commitPinned : Bool
  isolatedBuilder : Bool
  tlogIncluded : Bool
  incompleteCount : Nat
  forbiddenAxiomCount : Nat
  smuggledOutsideTier1 : Nat
  tier1Loc : Nat
  projectTotalLoc : Nat
  deriving DecidableEq, Repr

/-- Fail-closed Open Source Pillar admission gate (`<= 5%` Dual-TCB + `0` smuggled). -/
def slsaKernel6Admit (o : SlsaKernel6State) : Bool :=
  o.commitPinned &&
  o.isolatedBuilder &&
  o.tlogIncluded &&
  Nat.beq o.incompleteCount 0 &&
  Nat.beq o.forbiddenAxiomCount 0 &&
  Nat.beq o.smuggledOutsideTier1 0 &&
  Nat.ble 1 o.projectTotalLoc &&
  Nat.ble (o.tier1Loc * 20) o.projectTotalLoc

/-- Construct an Open Source Pillar `SlsaKernel6State` directly from a Pillar 24
    `TrustedClosure.QedLeafInputs` witness paired with SLSA v1.1 provenance flags. -/
def slsaStateOfQedLeaf (commitPinned isolatedBuilder tlogIncluded : Bool)
    (q : TrustedClosure.QedLeafInputs) : SlsaKernel6State :=
  { commitPinned := commitPinned
    isolatedBuilder := isolatedBuilder
    tlogIncluded := tlogIncluded
    incompleteCount := q.incompleteCount
    forbiddenAxiomCount := q.forbiddenAxioms
    smuggledOutsideTier1 := q.smuggledCount
    tier1Loc := q.betaKernelNum
    projectTotalLoc := q.betaKernelDen }

/-! ### 5. Learning Pillar — Anytime-Valid `e`-Process RLVR Policy Promotion Gate -/

/-- Exact fixed-point integer `e`-process RLVR checkpoint promotion state. -/
structure RlvrEProcessState where
  verifierBacked : Bool
  mutantKilled : Bool
  kernel6Clean : Bool
  scale : Nat
  invAlpha : Nat
  wealthPrev : Nat
  rawEValue : Nat
  deriving DecidableEq, Repr

/-- Anti-reward-hacking `e`-value gate: unverified/unkilled/smuggled rewards clamp to `0`. -/
def effectiveEValue (l : RlvrEProcessState) : Nat :=
  if l.verifierBacked && l.mutantKilled && l.kernel6Clean then l.rawEValue else 0

/-- Exact integer floor wealth update (`(wealthPrev * effectiveEValue) / scale`). -/
def rlvrWealthNext (l : RlvrEProcessState) : Nat :=
  (l.wealthPrev * effectiveEValue l) / l.scale

/-- Fail-closed Learning Pillar admission gate (Ville optional-stopping threshold `1 / alpha`). -/
def rlvrEProcessAdmit (l : RlvrEProcessState) : Bool :=
  l.verifierBacked &&
  l.mutantKilled &&
  l.kernel6Clean &&
  Nat.ble 1 l.scale &&
  Nat.ble 20 l.invAlpha &&
  Nat.ble (l.scale * l.invAlpha) (rlvrWealthNext l)

/-! ### 6. Teaching Pillar — Q-Matrix Prerequisite-DAG + Rasch-Monotone ZPD Diagnostic Repair -/

/-- Q-Matrix prerequisite DAG + Rasch/IRT ZPD diagnostic mastery witness. -/
structure TeachingZpdState where
  dagAcyclic : Bool
  prereqMask : Nat
  masteredMask : Nat
  learnerTheta : Nat
  itemDifficulty : Nat
  zpdHalfWidth : Nat
  mutantRepaired : Bool
  answerNotLeaked : Bool
  deriving DecidableEq, Repr

/-- Diagnostic blame bitmask: exact set of missing prerequisite skills (`prereq &&& ~~~mastered`). -/
def missingPrereqMask (t : TeachingZpdState) : Nat :=
  andNotBits 16 t.prereqMask t.masteredMask

/-- Fail-closed Teaching Pillar admission gate. -/
def teachingZpdAdmit (t : TeachingZpdState) : Bool :=
  t.dagAcyclic &&
  Nat.beq (missingPrereqMask t) 0 &&
  Nat.ble t.learnerTheta (t.itemDifficulty + t.zpdHalfWidth) &&
  Nat.ble t.itemDifficulty (t.learnerTheta + t.zpdHalfWidth) &&
  t.mutantRepaired &&
  t.answerNotLeaked

/-! ### Unified Six-Pillar `VeriEpoch` Composition Bundle -/

/-- Complete six-pillar `VeriEpoch` verification bundle. -/
structure VeriEpochBundle where
  os : RealmWasiState
  crypto : MlsEpochState
  decentralized : C2spPeerDasState
  openSource : SlsaKernel6State
  learning : RlvrEProcessState
  teaching : TeachingZpdState
  deriving DecidableEq, Repr

/-- Fail-closed end-to-end six-pillar `VeriEpoch` admission gate. -/
def veriEpochAdmit (b : VeriEpochBundle) : Bool :=
  realmWasiAdmit b.os &&
  mlsEpochAdmit b.crypto &&
  c2spPeerDasAdmit b.decentralized &&
  slsaKernel6Admit b.openSource &&
  rlvrEProcessAdmit b.learning &&
  teachingZpdAdmit b.teaching

/-! ### Private Constructive Zero-Axiom Helpers -/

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

private theorem bool_and_false_right : ∀ (a : Bool), (a && false) = false
  | true => rfl
  | false => rfl

private theorem nat_beq_false_of_pos : ∀ (n : Nat), 0 < n → Nat.beq n 0 = false
  | 0, h => nomatch h
  | _ + 1, _ => rfl

private theorem nat_beq_self : ∀ (n : Nat), Nat.beq n n = true
  | 0 => rfl
  | n + 1 => nat_beq_self n

private theorem nat_le_of_ble {a b : Nat} (h : Nat.ble a b = true) : a ≤ b := by
  match a, b, h with
  | 0, _, _ => exact Nat.zero_le _
  | _ + 1, 0, h => cases h
  | a' + 1, b' + 1, h => exact Nat.succ_le_succ (nat_le_of_ble (a := a') (b := b') h)

private theorem nat_eq_of_beq {a b : Nat} (h : Nat.beq a b = true) : a = b := by
  match a, b, h with
  | 0, 0, _ => rfl
  | 0, _ + 1, h => cases h
  | _ + 1, 0, h => cases h
  | a' + 1, b' + 1, h => exact congrArg Nat.succ (nat_eq_of_beq (a := a') (b := b') h)

private theorem nat_ble_eq_true_of_le {a b : Nat} (h : a ≤ b) : Nat.ble a b = true := by
  match a, b, h with
  | 0, _, _ => rfl
  | _ + 1, 0, h => exact nomatch h
  | a' + 1, b' + 1, h => exact nat_ble_eq_true_of_le (a := a') (b := b') (Nat.le_of_succ_le_succ h)

private theorem nat_ble_false_of_gt (a b : Nat) (h : b < a) : Nat.ble a b = false := by
  cases hle : Nat.ble a b with
  | false => rfl
  | true =>
    exfalso
    exact Nat.not_lt_of_ge (nat_le_of_ble hle) h

private theorem nat_blt_false_of_ge (a b : Nat) (h : b ≤ a) : Nat.blt a b = false := by
  cases hlt : Nat.blt a b with
  | false => rfl
  | true =>
    exfalso
    exact Nat.not_lt_of_ge h (nat_le_of_ble hlt)

private theorem mod2_cases (n : Nat) : n % 2 = 0 ∨ n % 2 = 1 := by
  have hlt : n % 2 < 2 := Nat.mod_lt n Nat.zero_lt_two
  cases h : n % 2 with
  | zero => exact Or.inl rfl
  | succ k =>
    cases k with
    | zero => exact Or.inr rfl
    | succ m =>
      rw [h] at hlt
      exact False.elim (Nat.not_lt_of_ge (Nat.le_add_left 2 m) hlt)

private theorem bit_mul_lt_two (a b : Nat) : (a % 2) * (b % 2) < 2 := by
  cases mod2_cases a with
  | inl ha => rw [ha, Nat.zero_mul]; exact Nat.zero_lt_two
  | inr ha =>
    cases mod2_cases b with
    | inl hb => rw [hb, Nat.mul_zero]; exact Nat.zero_lt_two
    | inr hb => rw [ha, hb]; exact Nat.lt_succ_self 1

private theorem bit_mul_sq (a : Nat) : (a % 2) * (a % 2) = a % 2 := by
  cases mod2_cases a with
  | inl ha => rw [ha]
  | inr ha => rw [ha]

private theorem andBits_mod2 (d a b : Nat) :
    andBits (d + 1) a b % 2 = (a % 2) * (b % 2) := by
  change ((a % 2) * (b % 2) + 2 * andBits d (a / 2) (b / 2)) % 2 = (a % 2) * (b % 2)
  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (bit_mul_lt_two a b)]

private theorem andBits_div2 (d a b : Nat) :
    andBits (d + 1) a b / 2 = andBits d (a / 2) (b / 2) := by
  change ((a % 2) * (b % 2) + 2 * andBits d (a / 2) (b / 2)) / 2 = andBits d (a / 2) (b / 2)
  rw [Nat.add_mul_div_left _ _ Nat.zero_lt_two, Nat.div_eq_of_lt (bit_mul_lt_two a b), Nat.zero_add]

/-! ### 0. Bitwise & Exact Integer Power Foundations (Theorems 1–7) -/

/-- Theorem 1: Constructive bitwise AND is commutative. -/
theorem andBits_comm : ∀ (d a b : Nat), andBits d a b = andBits d b a
  | 0, _, _ => rfl
  | d + 1, a, b => by
    change ((a % 2) * (b % 2)) + 2 * andBits d (a / 2) (b / 2) =
           ((b % 2) * (a % 2)) + 2 * andBits d (b / 2) (a / 2)
    rw [Nat.mul_comm (a % 2) (b % 2), andBits_comm d (a / 2) (b / 2)]

/-- Theorem 2: Constructive bitwise AND is associative. -/
theorem andBits_assoc : ∀ (d a b c : Nat),
    andBits d (andBits d a b) c = andBits d a (andBits d b c)
  | 0, _, _, _ => rfl
  | d + 1, a, b, c => by
    change ((andBits (d + 1) a b % 2) * (c % 2)) + 2 * andBits d (andBits (d + 1) a b / 2) (c / 2) =
           ((a % 2) * (andBits (d + 1) b c % 2)) + 2 * andBits d (a / 2) (andBits (d + 1) b c / 2)
    rw [andBits_mod2, andBits_div2, andBits_mod2, andBits_div2, Nat.mul_assoc,
        andBits_assoc d (a / 2) (b / 2) (c / 2)]

/-- Theorem 3: Constructive bitwise AND is idempotent. -/
theorem andBits_self : ∀ (d a : Nat), andBits d (andBits d a a) a = andBits d a a
  | 0, _ => rfl
  | d + 1, a => by
    change ((andBits (d + 1) a a % 2) * (a % 2)) + 2 * andBits d (andBits (d + 1) a a / 2) (a / 2) =
           ((a % 2) * (a % 2)) + 2 * andBits d (a / 2) (a / 2)
    rw [andBits_mod2, andBits_div2, bit_mul_sq, bit_mul_sq, andBits_self d (a / 2)]

/-- Theorem 4: Attenuated child bits are absorbed by parent bits (`(a &&& b) &&& a = a &&& b`). -/
theorem andBits_absorb_left : ∀ (d a b : Nat),
    andBits d (andBits d a b) a = andBits d a b
  | 0, _, _ => rfl
  | d + 1, a, b => by
    change ((andBits (d + 1) a b % 2) * (a % 2)) + 2 * andBits d (andBits (d + 1) a b / 2) (a / 2) =
           ((a % 2) * (b % 2)) + 2 * andBits d (a / 2) (b / 2)
    rw [andBits_mod2, andBits_div2, andBits_absorb_left d (a / 2) (b / 2)]
    cases mod2_cases a with
    | inl ha => rw [ha, Nat.zero_mul, Nat.mul_zero]
    | inr ha => rw [ha, Nat.one_mul, Nat.mul_one]

/-- Theorem 5: Attenuating `a` by `b` never introduces any bit outside `a` (`andNotBits d (a &&& b) a = 0`). -/
theorem andNotBits_of_andBits_zero : ∀ (d a b : Nat),
    andNotBits d (andBits d a b) a = 0
  | 0, _, _ => rfl
  | d + 1, a, b => by
    change ((andBits (d + 1) a b % 2) * (1 - a % 2)) + 2 * andNotBits d (andBits (d + 1) a b / 2) (a / 2) = 0
    rw [andBits_mod2, andBits_div2, andNotBits_of_andBits_zero d (a / 2) (b / 2)]
    cases mod2_cases a with
    | inl ha => rw [ha, Nat.zero_mul, Nat.zero_mul]
    | inr ha => rw [ha, Nat.sub_self, Nat.mul_zero]

/-- Theorem 6: `pow2Nat n` is strictly positive for all `n`. -/
theorem pow2Nat_pos : ∀ (n : Nat), 0 < pow2Nat n
  | 0 => Nat.zero_lt_one
  | n + 1 => by
    have ih := pow2Nat_pos n
    change 0 < 2 * pow2Nat n
    rw [Nat.two_mul]
    exact Nat.add_pos_left ih (pow2Nat n)

/-- Theorem 7: `pow2Nat` is monotonically non-decreasing (`m <= n -> 2^m <= 2^n`). -/
theorem pow2Nat_mono {m n : Nat} (h : m ≤ n) : pow2Nat m ≤ pow2Nat n := by
  induction h with
  | refl => exact Nat.le_refl _
  | @step k _ ih =>
    change pow2Nat m ≤ 2 * pow2Nat k
    rw [Nat.two_mul]
    exact Nat.le_trans ih (Nat.le_add_right (pow2Nat k) (pow2Nat k))

/-! ### 1. OS Pillar — Confidential Realm Attestation & WASI Attenuation (Theorems 8–12) -/

/-- Theorem 8: WASI capability attenuation always produces a subset of the parent capabilities. -/
theorem wasiCapAttenuate_subset_parent (capParent capMask : Nat) :
    wasiCapSubset (wasiCapAttenuate capParent capMask) capParent = true := by
  unfold wasiCapSubset wasiCapAttenuate
  rw [andBits_absorb_left 16 capParent capMask]
  exact nat_beq_self _

/-- Theorem 9: Transitive two-hop WASI component linking remains a subset of the root parent. -/
theorem wasiCapAttenuate_transitive_subset (capParent capMask1 capMask2 : Nat) :
    wasiCapSubset (wasiCapAttenuate (wasiCapAttenuate capParent capMask1) capMask2) capParent = true := by
  unfold wasiCapSubset wasiCapAttenuate
  rw [andBits_assoc 16 capParent capMask1 capMask2]
  rw [andBits_absorb_left 16 capParent (andBits 16 capMask1 capMask2)]
  exact nat_beq_self _

/-- Theorem 10: Passing `realmWasiAdmit` guarantees RIM/REM validity, debug-off, zero host aliases,
    exact WASI capability attenuation, and zero ambient descriptors. -/
theorem realmWasi_admit_implies_isolation (r : RealmWasiState)
    (h : realmWasiAdmit r = true) :
    r.rimMatches = true ∧
    r.remChainValid = true ∧
    r.debugDisabled = true ∧
    r.hostAliasCount = 0 ∧
    r.wasiGranted = wasiCapAttenuate r.wasiParent r.wasiRequested ∧
    r.ambientFdCount = 0 := by
  unfold realmWasiAdmit at h
  have ⟨h1, hAmb⟩ := bool_and_elim h
  have ⟨h2, _⟩ := bool_and_elim h1
  have ⟨h3, hGrant⟩ := bool_and_elim h2
  have ⟨h4, hAlias⟩ := bool_and_elim h3
  have ⟨h5, hDbg⟩ := bool_and_elim h4
  have ⟨hRim, hRem⟩ := bool_and_elim h5
  exact ⟨hRim, hRem, hDbg, nat_eq_of_beq hAlias, nat_eq_of_beq hGrant, nat_eq_of_beq hAmb⟩

/-- Theorem 11: Any Realm with hardware debug enabled (`debugDisabled = false`) is unconditionally rejected. -/
theorem realmWasi_rejects_debug_enabled (r : RealmWasiState)
    (h : r.debugDisabled = false) : realmWasiAdmit r = false := by
  unfold realmWasiAdmit
  rw [h, bool_and_false_right]
  rfl

/-- Theorem 12: Any Realm exposing untrusted host page aliases (`hostAliasCount > 0`) is rejected. -/
theorem realmWasi_rejects_host_alias (r : RealmWasiState)
    (h : 0 < r.hostAliasCount) : realmWasiAdmit r = false := by
  unfold realmWasiAdmit
  rw [nat_beq_false_of_pos r.hostAliasCount h, bool_and_false_right]
  rfl

/-! ### 2. Cryptography Pillar — RFC 9420 PQ-MLS TreeKEM + FS/PCS (Theorems 13–18) -/

/-- Theorem 13: Passing `mlsEpochAdmit` guarantees group size >= 2, valid sender leaf,
    strictly advancing epoch, non-stale message epoch, bound TreeHash, PQ hybrid KDF, and zeroized old keys. -/
theorem mls_admit_implies_epoch_monotonic_and_fs (m : MlsEpochState)
    (h : mlsEpochAdmit m = true) :
    2 ≤ m.groupLeaves ∧
    m.senderLeaf < m.groupLeaves ∧
    m.prevEpoch < m.nextEpoch ∧
    m.nextEpoch ≤ m.msgEpoch ∧
    m.treeHashBound = true ∧
    m.pqHybridKdf = true ∧
    m.oldKeysZeroized = true := by
  unfold mlsEpochAdmit at h
  have ⟨h1, _⟩ := bool_and_elim h
  have ⟨h2, _⟩ := bool_and_elim h1
  have ⟨h3, hZero⟩ := bool_and_elim h2
  have ⟨h4, hPq⟩ := bool_and_elim h3
  have ⟨h5, hTree⟩ := bool_and_elim h4
  have ⟨h6, hMsg⟩ := bool_and_elim h5
  have ⟨h7, hNext⟩ := bool_and_elim h6
  have ⟨hGrp, hLeaf⟩ := bool_and_elim h7
  exact ⟨nat_le_of_ble hGrp, nat_le_of_ble hLeaf,
         nat_le_of_ble hNext, nat_le_of_ble hMsg,
         hTree, hPq, hZero⟩

/-- Theorem 14: Admitted MLS messages strictly post-date `prevEpoch` (anti-replay guarantee). -/
theorem mls_admit_blocks_prev_epoch_replay (m : MlsEpochState)
    (h : mlsEpochAdmit m = true) : m.prevEpoch < m.msgEpoch := by
  have ⟨_, _, hAdv, hMsg, _, _, _⟩ := mls_admit_implies_epoch_monotonic_and_fs m h
  exact Nat.lt_of_lt_of_le hAdv hMsg

/-- Theorem 15: Under prior leaf compromise (`compromisedBefore > 0`), `mlsEpochAdmit` forces
    root secret rotation AND complete clearance (`compromisedAfter = 0`) for Post-Compromise Security. -/
theorem mls_admit_pcs_clears_compromise (m : MlsEpochState)
    (h : mlsEpochAdmit m = true) (hComp : 0 < m.compromisedBefore) :
    m.rootSecretRotated = true ∧ m.compromisedAfter = 0 := by
  unfold mlsEpochAdmit at h
  have ⟨_, hPcs⟩ := bool_and_elim h
  cases bool_or_elim hPcs with
  | inl hZero =>
    have heq := nat_eq_of_beq hZero
    rw [heq] at hComp
    exact nomatch hComp
  | inr hHeal =>
    have ⟨hRot, hClr⟩ := bool_and_elim hHeal
    exact ⟨hRot, nat_eq_of_beq hClr⟩

/-- Theorem 16: Any stale-epoch message (`msgEpoch < nextEpoch`) is unconditionally rejected. -/
theorem mls_rejects_stale_epoch_msg (m : MlsEpochState)
    (h : m.msgEpoch < m.nextEpoch) : mlsEpochAdmit m = false := by
  unfold mlsEpochAdmit
  rw [nat_ble_false_of_gt m.nextEpoch m.msgEpoch h, bool_and_false_right]
  rfl

/-- Theorem 17: Prior compromise without root secret rotation is rejected (PCS enforcement). -/
theorem mls_rejects_unrotated_compromise (m : MlsEpochState)
    (hComp : 0 < m.compromisedBefore) (hNoRot : m.rootSecretRotated = false) :
    mlsEpochAdmit m = false := by
  unfold mlsEpochAdmit
  rw [nat_beq_false_of_pos m.compromisedBefore hComp, hNoRot]
  exact bool_and_false_right _

/-- Theorem 18: Failure to zeroize prior epoch keys is rejected (Forward Secrecy enforcement). -/
theorem mls_rejects_unzeroized_old_keys (m : MlsEpochState)
    (h : m.oldKeysZeroized = false) : mlsEpochAdmit m = false := by
  unfold mlsEpochAdmit
  rw [h, bool_and_false_right]
  rfl

/-! ### 3. Decentralized Pillar — C2SP Witness Quorum & EIP-7594 PeerDAS (Theorems 19–25) -/

/-- Theorem 19 (Anti-Split-View Pigeonhole Theorem): If `n + f < 2 * t`, then any two witness
    quorums `w1 >= t` and `w2 >= t` drawn from a pool of `<= n` witnesses overlap in strictly
    more than `f` witnesses (`f < quorumOverlap w1 w2 u`), forcing at least one honest witness
    to observe both checkpoints and blocking split-view equivocation. -/
theorem c2sp_quorum_intersection_honest_witness (n f t w1 w2 u : Nat)
    (hQuorum : n + f < 2 * t) (hw1 : t ≤ w1) (hw2 : t ≤ w2) (hu : u ≤ n) :
    f < quorumOverlap w1 w2 u := by
  unfold quorumOverlap
  have hSum : 2 * t ≤ w1 + w2 := by
    rw [Nat.two_mul]
    exact Nat.add_le_add hw1 hw2
  have hUF : u + f < w1 + w2 :=
    Nat.lt_of_le_of_lt (Nat.add_le_add_right hu f) (Nat.lt_of_lt_of_le hQuorum hSum)
  have hUF1 : u + (f + 1) ≤ w1 + w2 := by
    rw [← Nat.add_assoc]
    exact hUF
  have hSub : f + 1 ≤ w1 + w2 - u := by
    have h1 := Nat.sub_le_sub_right hUF1 u
    rw [Nat.add_comm u (f + 1), Nat.add_sub_cancel] at h1
    exact h1
  exact hSub

/-- Theorem 20: Passing `c2spPeerDasAdmit` guarantees witness quorum safety, RFC 6962 distinct
    `0x00`/`0x01` domain prefixes, append-only tree growth, consistency validity, and PeerDAS bounds. -/
theorem c2sp_admit_implies_anti_split_view_and_das (d : C2spPeerDasState)
    (h : c2spPeerDasAdmit d = true) :
    4 ≤ d.witnessCount ∧
    d.witnessCount + d.byzantineBound < 2 * d.quorumThreshold ∧
    d.quorumThreshold ≤ d.cosigCount ∧
    d.leafPrefix = 0 ∧
    d.nodePrefix = 1 ∧
    d.prevTreeSize ≤ d.nextTreeSize ∧
    d.consistencyValid = true ∧
    d.dasWithheldCols ≤ d.dasDataCols ∧
    16 ≤ d.dasSamples := by
  unfold c2spPeerDasAdmit at h
  have ⟨h1, hSamp⟩ := bool_and_elim h
  have ⟨h2, hMinS⟩ := bool_and_elim h1
  have ⟨h3, hWith⟩ := bool_and_elim h2
  have ⟨h4, _⟩ := bool_and_elim h3
  have ⟨h5, hCons⟩ := bool_and_elim h4
  have ⟨h6, hGrow⟩ := bool_and_elim h5
  have ⟨h7, hNode⟩ := bool_and_elim h6
  have ⟨h8, hLeaf⟩ := bool_and_elim h7
  have ⟨h9, _⟩ := bool_and_elim h8
  have ⟨h10, hCosig⟩ := bool_and_elim h9
  have ⟨h11, hQ⟩ := bool_and_elim h10
  have ⟨hWit, _⟩ := bool_and_elim h11
  exact ⟨nat_le_of_ble hWit,
         nat_le_of_ble hQ,
         nat_le_of_ble hCosig,
         nat_eq_of_beq hLeaf,
         nat_eq_of_beq hNode,
         nat_le_of_ble hGrow,
         hCons,
         nat_le_of_ble hWith,
         Nat.le_trans (nat_le_of_ble hMinS) (nat_le_of_ble hSamp)⟩

/-- Theorem 21: Any admitted C2SP transparency log state guarantees strictly more than `f`
    overlapping witnesses between any two valid checkpoint quorums. -/
theorem c2sp_admit_quorum_overlap_honest (d : C2spPeerDasState) (w1 w2 u : Nat)
    (h : c2spPeerDasAdmit d = true)
    (hw1 : d.quorumThreshold ≤ w1) (hw2 : d.quorumThreshold ≤ w2) (hu : u ≤ d.witnessCount) :
    d.byzantineBound < quorumOverlap w1 w2 u := by
  have ⟨_, hQ, _, _, _, _, _, _, _⟩ := c2sp_admit_implies_anti_split_view_and_das d h
  exact c2sp_quorum_intersection_honest_witness d.witnessCount d.byzantineBound d.quorumThreshold w1 w2 u hQ hw1 hw2 hu

/-- Theorem 22: EIP-7594 PeerDAS sampling soundness is monotone in sample count (`s1 <= s2`). -/
theorem peerdas_soundness_monotone_in_samples (num den s1 s2 : Nat)
    (hLe : s1 ≤ s2) (hBnd : peerDasEscapeBounded num den s2 = true) :
    peerDasEscapeBounded num den s1 = true := by
  unfold peerDasEscapeBounded at hBnd ⊢
  have h1 : num * pow2Nat s2 ≤ den := nat_le_of_ble hBnd
  have h2 : num * pow2Nat s1 ≤ num * pow2Nat s2 := Nat.mul_le_mul_left num (pow2Nat_mono hLe)
  exact nat_ble_eq_true_of_le (Nat.le_trans h2 h1)

/-- Theorem 23: At least `16` distinct PeerDAS column samples enforces exact `<= 1/65536` escape bound. -/
theorem peerdas_sixteen_samples_bound (num den s : Nat)
    (h16 : 16 ≤ s) (hBnd : peerDasEscapeBounded num den s = true) :
    num * 65536 ≤ den := by
  have h16Bnd := peerdas_soundness_monotone_in_samples num den 16 s h16 hBnd
  unfold peerDasEscapeBounded at h16Bnd
  exact nat_le_of_ble h16Bnd

/-- Theorem 24: Dropping RFC 6962 `0x00`/`0x01` domain separation (`leafPrefix = nodePrefix`) is rejected. -/
theorem c2sp_rejects_domain_prefix_collision (d : C2spPeerDasState)
    (h : d.leafPrefix = d.nodePrefix) : c2spPeerDasAdmit d = false := by
  cases hc : c2spPeerDasAdmit d with
  | false => rfl
  | true =>
    exfalso
    have ⟨_, _, _, hL, hN, _, _, _, _⟩ := c2sp_admit_implies_anti_split_view_and_das d hc
    rw [hL, hN] at h
    exact Nat.noConfusion h

/-- Theorem 25: Under-quorum witness threshold (`2 * t <= n + f`) is unconditionally rejected. -/
theorem c2sp_rejects_underquorum (d : C2spPeerDasState)
    (h : 2 * d.quorumThreshold ≤ d.witnessCount + d.byzantineBound) :
    c2spPeerDasAdmit d = false := by
  unfold c2spPeerDasAdmit
  rw [nat_blt_false_of_ge (d.witnessCount + d.byzantineBound) (2 * d.quorumThreshold) h,
      bool_and_false_right]
  rfl

/-! ### 4. Open Source Pillar — SLSA v1.1 + Palomar Kernel #6 `#trusted_closure` (Theorems 26–30) -/

/-- Theorem 26: Passing `slsaKernel6Admit` enforces pinned source, isolated builder, tlog inclusion,
    zero incomplete/forbidden/smuggled defs, and `<= 5%` Dual-TCB (`tier1Loc * 20 <= projectTotalLoc`). -/
theorem slsaKernel6_admit_implies_supply_chain_and_tcb (o : SlsaKernel6State)
    (h : slsaKernel6Admit o = true) :
    o.commitPinned = true ∧
    o.isolatedBuilder = true ∧
    o.tlogIncluded = true ∧
    o.incompleteCount = 0 ∧
    o.forbiddenAxiomCount = 0 ∧
    o.smuggledOutsideTier1 = 0 ∧
    1 ≤ o.projectTotalLoc ∧
    o.tier1Loc * 20 ≤ o.projectTotalLoc := by
  unfold slsaKernel6Admit at h
  have ⟨h1, hTcb⟩ := bool_and_elim h
  have ⟨h2, hPos⟩ := bool_and_elim h1
  have ⟨h3, hSmug⟩ := bool_and_elim h2
  have ⟨h4, hForb⟩ := bool_and_elim h3
  have ⟨h5, hInc⟩ := bool_and_elim h4
  have ⟨h6, hTlog⟩ := bool_and_elim h5
  have ⟨hPin, hBld⟩ := bool_and_elim h6
  exact ⟨hPin, hBld, hTlog,
         nat_eq_of_beq hInc,
         nat_eq_of_beq hForb,
         nat_eq_of_beq hSmug,
         nat_le_of_ble hPos,
         nat_le_of_ble hTcb⟩

/-- Theorem 27: Any Kernel #6 statement-closure smuggle (`smuggledOutsideTier1 > 0`) is rejected. -/
theorem slsaKernel6_rejects_smuggled_defs (o : SlsaKernel6State)
    (h : 0 < o.smuggledOutsideTier1) : slsaKernel6Admit o = false := by
  unfold slsaKernel6Admit
  rw [nat_beq_false_of_pos o.smuggledOutsideTier1 h, bool_and_false_right]
  rfl

/-- Theorem 28: Any release missing C2SP transparency-log inclusion (`tlogIncluded = false`) is rejected. -/
theorem slsaKernel6_rejects_missing_tlog (o : SlsaKernel6State)
    (h : o.tlogIncluded = false) : slsaKernel6Admit o = false := by
  unfold slsaKernel6Admit
  rw [h, bool_and_false_right]
  rfl

/-- Theorem 29: Exceeding the `5%` Tier-1 Dual-TCB ceiling (`projectTotalLoc < tier1Loc * 20`) is rejected. -/
theorem slsaKernel6_rejects_tcb_over_5pct (o : SlsaKernel6State)
    (h : o.projectTotalLoc < o.tier1Loc * 20) : slsaKernel6Admit o = false := by
  unfold slsaKernel6Admit
  rw [nat_ble_false_of_gt (o.tier1Loc * 20) o.projectTotalLoc h, bool_and_false_right]

/-- Theorem 30 (Pillar 24 `TrustedClosure` Bridge): Any passing Palomar Kernel #6 `evalQedLeafGate`
    witness under a `5%` Dual-TCB cap (`betaCapNum = 1, betaCapDen = 20`) paired with SLSA v1.1
    pinned-commit, isolated-builder, and transparency-log flags passes `slsaKernel6Admit`. -/
theorem slsaKernel6_of_trustedClosure_qedLeaf (q : TrustedClosure.QedLeafInputs)
    (hGate : TrustedClosure.evalQedLeafGate q = true)
    (hCapNum : q.betaCapNum = 1) (hCapDen : q.betaCapDen = 20) :
    slsaKernel6Admit (slsaStateOfQedLeaf true true true q) = true := by
  have hS := TrustedClosure.evalQedLeafGate_sound q hGate
  have hInc : q.incompleteCount = 0 := hS.2.2.2.2.1
  have hForb : q.forbiddenAxioms = 0 := hS.2.2.2.2.2.1
  have hSmug : q.smuggledCount = 0 := hS.2.2.2.2.2.2.1
  have hDenPos : 1 ≤ q.betaKernelDen := hS.2.2.2.2.2.2.2.1
  have hRatio : q.betaKernelNum * q.betaCapDen ≤ q.betaCapNum * q.betaKernelDen :=
    hS.2.2.2.2.2.2.2.2.2
  rw [hCapNum, hCapDen, Nat.one_mul] at hRatio
  unfold slsaKernel6Admit slsaStateOfQedLeaf
  rw [hInc, hForb, hSmug, nat_ble_eq_true_of_le hDenPos, nat_ble_eq_true_of_le hRatio]
  rfl

/-! ### 5. Learning Pillar — Anytime-Valid `e`-Process RLVR Policy Gate (Theorems 31–35) -/

/-- Theorem 31 (Anti-Reward-Hacking Veto): An unkilled BugInjection mutant (`mutantKilled = false`)
    clamps effective `e`-value to `0`, wipes wealth to `0`, and unconditionally blocks promotion. -/
theorem rlvr_unkilled_mutant_forces_zero_wealth (l : RlvrEProcessState)
    (h : l.mutantKilled = false) :
    effectiveEValue l = 0 ∧ rlvrWealthNext l = 0 ∧ rlvrEProcessAdmit l = false := by
  have heff : effectiveEValue l = 0 := by
    unfold effectiveEValue
    rw [h, bool_and_false_right]
    rfl
  have hwn : rlvrWealthNext l = 0 := by
    unfold rlvrWealthNext
    rw [heff, Nat.mul_zero, Nat.zero_div]
  have hadm : rlvrEProcessAdmit l = false := by
    unfold rlvrEProcessAdmit
    rw [h, bool_and_false_right]
    rfl
  exact ⟨heff, hwn, hadm⟩

/-- Theorem 32: Compromised Kernel #6 integrity (`kernel6Clean = false`) clamps `e`-value and wealth to `0`. -/
theorem rlvr_unclean_kernel6_forces_zero_wealth (l : RlvrEProcessState)
    (h : l.kernel6Clean = false) :
    effectiveEValue l = 0 ∧ rlvrWealthNext l = 0 ∧ rlvrEProcessAdmit l = false := by
  have heff : effectiveEValue l = 0 := by
    unfold effectiveEValue
    rw [h, bool_and_false_right]
    rfl
  have hwn : rlvrWealthNext l = 0 := by
    unfold rlvrWealthNext
    rw [heff, Nat.mul_zero, Nat.zero_div]
  have hadm : rlvrEProcessAdmit l = false := by
    unfold rlvrEProcessAdmit
    rw [h, bool_and_false_right]
    rfl
  exact ⟨heff, hwn, hadm⟩

/-- Theorem 33: Under any null/regressing RLVR step (`wealthPrev <= scale`, `rawEValue <= scale`),
    exact integer floor wealth stays bounded by `<= scale` (non-increasing supermartingale). -/
theorem rlvr_null_supermartingale_bounded_by_scale (l : RlvrEProcessState)
    (hScale : 0 < l.scale) (hW : l.wealthPrev ≤ l.scale) (hE : l.rawEValue ≤ l.scale) :
    rlvrWealthNext l ≤ l.scale := by
  unfold rlvrWealthNext
  have hEffLe : effectiveEValue l ≤ l.scale := by
    unfold effectiveEValue
    cases (l.verifierBacked && l.mutantKilled && l.kernel6Clean) with
    | false => exact Nat.zero_le l.scale
    | true => exact hE
  have hProd : l.wealthPrev * effectiveEValue l ≤ l.scale * l.scale :=
    Nat.mul_le_mul hW hEffLe
  have hDiv : (l.wealthPrev * effectiveEValue l) / l.scale ≤ (l.scale * l.scale) / l.scale :=
    Nat.div_le_div_right hProd
  rw [Nat.mul_div_cancel l.scale hScale] at hDiv
  exact hDiv

/-- Theorem 34 (Ville Optional-Stopping Immunity): A null/regressing RLVR checkpoint
    (`wealthPrev <= scale`, `rawEValue <= scale`) can NEVER cross the promotion threshold
    `scale * invAlpha` (`invAlpha >= 20`) at any stopping time. -/
theorem rlvr_null_supermartingale_never_promotes (l : RlvrEProcessState)
    (hW : l.wealthPrev ≤ l.scale) (hE : l.rawEValue ≤ l.scale) :
    rlvrEProcessAdmit l = false := by
  cases hadm : rlvrEProcessAdmit l with
  | false => rfl
  | true =>
    exfalso
    unfold rlvrEProcessAdmit at hadm
    have ⟨h1, hThresh⟩ := bool_and_elim hadm
    have ⟨h2, hInv⟩ := bool_and_elim h1
    have ⟨_, hScaleB⟩ := bool_and_elim h2
    have hScalePos : 0 < l.scale := nat_le_of_ble hScaleB
    have hInv20 : 20 ≤ l.invAlpha := nat_le_of_ble hInv
    have hGe : l.scale * l.invAlpha ≤ rlvrWealthNext l := nat_le_of_ble hThresh
    have hLe : rlvrWealthNext l ≤ l.scale :=
      rlvr_null_supermartingale_bounded_by_scale l hScalePos hW hE
    have h20S : l.scale * 20 ≤ l.scale * l.invAlpha := Nat.mul_le_mul_left l.scale hInv20
    have hContra : l.scale * 20 ≤ l.scale := Nat.le_trans h20S (Nat.le_trans hGe hLe)
    have hStrict : l.scale < l.scale * 20 := by
      have h1lt20 : 1 < 20 := Nat.lt_succ_of_le (nat_le_of_ble (a := 1) (b := 19) rfl)
      have hMul := Nat.mul_lt_mul_of_pos_left h1lt20 hScalePos
      rw [Nat.mul_one] at hMul
      exact hMul
    exact Nat.not_lt_of_ge hContra hStrict

/-- Theorem 35: Passing `rlvrEProcessAdmit` guarantees verifier-backed, mutant-killed, Kernel-#6-clean
    evidence exceeding the anytime-valid `scale * invAlpha` wealth threshold. -/
theorem rlvr_admit_implies_verified_threshold (l : RlvrEProcessState)
    (h : rlvrEProcessAdmit l = true) :
    l.verifierBacked = true ∧
    l.mutantKilled = true ∧
    l.kernel6Clean = true ∧
    1 ≤ l.scale ∧
    20 ≤ l.invAlpha ∧
    l.scale * l.invAlpha ≤ rlvrWealthNext l := by
  unfold rlvrEProcessAdmit at h
  have ⟨h1, hTh⟩ := bool_and_elim h
  have ⟨h2, hInv⟩ := bool_and_elim h1
  have ⟨h3, hSc⟩ := bool_and_elim h2
  have ⟨h4, hK6⟩ := bool_and_elim h3
  have ⟨hVer, hMut⟩ := bool_and_elim h4
  exact ⟨hVer, hMut, hK6, nat_le_of_ble hSc, nat_le_of_ble hInv, nat_le_of_ble hTh⟩

/-! ### 6. Teaching Pillar — Q-Matrix Prerequisite-DAG & Rasch-Monotone ZPD (Theorems 36–40) -/

/-- Theorem 36: Passing `teachingZpdAdmit` enforces acyclic Q-Matrix DAG, zero missing prerequisites,
    ZPD difficulty band `[theta - hw, theta + hw]`, live mutant repair, and zero answer leakage. -/
theorem teaching_admit_implies_prereq_and_zpd (t : TeachingZpdState)
    (h : teachingZpdAdmit t = true) :
    t.dagAcyclic = true ∧
    missingPrereqMask t = 0 ∧
    t.learnerTheta ≤ t.itemDifficulty + t.zpdHalfWidth ∧
    t.itemDifficulty ≤ t.learnerTheta + t.zpdHalfWidth ∧
    t.mutantRepaired = true ∧
    t.answerNotLeaked = true := by
  unfold teachingZpdAdmit at h
  have ⟨h1, hNoLeak⟩ := bool_and_elim h
  have ⟨h2, hRep⟩ := bool_and_elim h1
  have ⟨h3, hHi⟩ := bool_and_elim h2
  have ⟨h4, hLo⟩ := bool_and_elim h3
  have ⟨hDag, hMiss⟩ := bool_and_elim h4
  exact ⟨hDag, nat_eq_of_beq hMiss, nat_le_of_ble hLo,
         nat_le_of_ble hHi, hRep, hNoLeak⟩

/-- Theorem 37 (Diagnostic Blame Localization): Whenever any prerequisite skill is missing
    (`missingPrereqMask t > 0`), `teachingZpdAdmit` unconditionally rejects admission. -/
theorem teaching_diagnostic_blame_blocks_admit (t : TeachingZpdState)
    (h : 0 < missingPrereqMask t) : teachingZpdAdmit t = false := by
  unfold teachingZpdAdmit
  rw [nat_beq_false_of_pos (missingPrereqMask t) h, bool_and_false_right]
  rfl

/-- Theorem 38: Socratic anti-leak violation (`answerNotLeaked = false`) is unconditionally rejected. -/
theorem teaching_rejects_answer_leak (t : TeachingZpdState)
    (h : t.answerNotLeaked = false) : teachingZpdAdmit t = false := by
  unfold teachingZpdAdmit
  rw [h, bool_and_false_right]

/-- Theorem 39 (Rasch/IRT Logit Monotonicity): Higher learner ability (`theta1 <= theta2`) and
    lower item difficulty (`d2 <= d1`) monotonically increase the exact Rasch success margin. -/
theorem teaching_rasch_margin_monotone (theta1 theta2 d1 d2 : Nat)
    (hTheta : theta1 ≤ theta2) (hDiff : d2 ≤ d1) :
    theta1 + d2 ≤ theta2 + d1 :=
  Nat.add_le_add hTheta hDiff

/-- Theorem 40: Items strictly harder than the learner's upper ZPD band (`theta + hw < diff`) are rejected. -/
theorem teaching_rejects_out_of_zpd_hard (t : TeachingZpdState)
    (h : t.learnerTheta + t.zpdHalfWidth < t.itemDifficulty) : teachingZpdAdmit t = false := by
  unfold teachingZpdAdmit
  rw [nat_ble_false_of_gt t.itemDifficulty (t.learnerTheta + t.zpdHalfWidth) h, bool_and_false_right]
  rfl

/-! ### 7. End-to-End Master Six-Pillar Composition & Concrete Witness (Theorems 41–42) -/

/-- Theorem 41 (Master Six-Pillar `VeriEpoch` Composition Soundness):
    Passing `veriEpochAdmit b` simultaneously guarantees all six Core Mission Pillar invariants:
    (1) OS Realm debug-off + zero host aliases + attenuated WASI capabilities,
    (2) Crypto RFC 9420 PQ-MLS strict epoch advance & replay immunity,
    (3) Decentralized C2SP anti-split-view quorum (`n + f < 2t`) + RFC 6962 `0x00`/`0x01` + PeerDAS `s >= 16`,
    (4) Open Source SLSA v1.1 tlog provenance + `0` Kernel #6 smuggled defs + `<= 5%` Dual-TCB,
    (5) Learning anytime-valid `e`-process RLVR threshold with mutant kill & Kernel #6 cleanliness, and
    (6) Teaching Q-Matrix zero missing prerequisites + ZPD containment + Socratic anti-leak. -/
theorem veriEpoch_six_pillar_master_soundness (b : VeriEpochBundle)
    (h : veriEpochAdmit b = true) :
    (b.os.debugDisabled = true ∧ b.os.hostAliasCount = 0 ∧
     b.os.wasiGranted = wasiCapAttenuate b.os.wasiParent b.os.wasiRequested) ∧
    (b.crypto.prevEpoch < b.crypto.msgEpoch ∧ b.crypto.oldKeysZeroized = true) ∧
    (b.decentralized.witnessCount + b.decentralized.byzantineBound < 2 * b.decentralized.quorumThreshold ∧
     b.decentralized.leafPrefix = 0 ∧ b.decentralized.nodePrefix = 1 ∧ 16 ≤ b.decentralized.dasSamples) ∧
    (b.openSource.tlogIncluded = true ∧ b.openSource.smuggledOutsideTier1 = 0 ∧
     b.openSource.tier1Loc * 20 ≤ b.openSource.projectTotalLoc) ∧
    (b.learning.mutantKilled = true ∧ b.learning.scale * b.learning.invAlpha ≤ rlvrWealthNext b.learning) ∧
    (missingPrereqMask b.teaching = 0 ∧ b.teaching.mutantRepaired = true ∧ b.teaching.answerNotLeaked = true) := by
  unfold veriEpochAdmit at h
  have ⟨h1, hTeach⟩ := bool_and_elim h
  have ⟨h2, hLearn⟩ := bool_and_elim h1
  have ⟨h3, hOss⟩ := bool_and_elim h2
  have ⟨h4, hDec⟩ := bool_and_elim h3
  have ⟨hOs, hCry⟩ := bool_and_elim h4
  have ⟨_, _, hDbg, hAlias, hGrant, _⟩ := realmWasi_admit_implies_isolation b.os hOs
  have hReplay := mls_admit_blocks_prev_epoch_replay b.crypto hCry
  have ⟨_, _, _, _, _, _, hZero⟩ := mls_admit_implies_epoch_monotonic_and_fs b.crypto hCry
  have ⟨_, hQ, _, hL, hN, _, _, _, hSamp⟩ := c2sp_admit_implies_anti_split_view_and_das b.decentralized hDec
  have ⟨_, _, hTlog, _, _, hSmug, _, hTcb⟩ := slsaKernel6_admit_implies_supply_chain_and_tcb b.openSource hOss
  have ⟨_, hMut, _, _, _, hWealth⟩ := rlvr_admit_implies_verified_threshold b.learning hLearn
  have ⟨_, hMiss, _, _, hRep, hNoLeak⟩ := teaching_admit_implies_prereq_and_zpd b.teaching hTeach
  exact ⟨⟨hDbg, hAlias, hGrant⟩, ⟨hReplay, hZero⟩, ⟨hQ, hL, hN, hSamp⟩,
         ⟨hTlog, hSmug, hTcb⟩, ⟨hMut, hWealth⟩, ⟨hMiss, hRep, hNoLeak⟩⟩

/-- Theorem 42: Concrete zero-axiom witness certifying a nominal six-pillar bundle, a PCS-healed
    PeerDAS-32 bundle bridged via `TrustedClosure.QedLeafInputs`, PeerDAS `<= 1/65536` escape bound,
    and deterministic fail-closed rejection of adversarial violations across all six pillars. -/
theorem veriEpoch_concrete_witness :
    let validOs : RealmWasiState :=
      { rimMatches := true
        remChainValid := true
        debugDisabled := true
        hostAliasCount := 0
        wasiParent := 0x00FF
        wasiRequested := 0x000F
        wasiGranted := 0x000F
        ambientFdCount := 0 }
    let validCrypto : MlsEpochState :=
      { groupLeaves := 8
        senderLeaf := 1
        prevEpoch := 4
        nextEpoch := 5
        msgEpoch := 5
        treeHashBound := true
        pqHybridKdf := true
        oldKeysZeroized := true
        compromisedBefore := 0
        healedLeaves := 0
        compromisedAfter := 0
        rootSecretRotated := true }
    let healedCrypto : MlsEpochState :=
      { validCrypto with
        compromisedBefore := 6
        healedLeaves := 6
        compromisedAfter := 0
        rootSecretRotated := true }
    let validDec : C2spPeerDasState :=
      { witnessCount := 7
        byzantineBound := 2
        quorumThreshold := 5
        cosigCount := 5
        leafPrefix := 0
        nodePrefix := 1
        prevTreeSize := 10
        nextTreeSize := 12
        consistencyValid := true
        dasDataCols := 64
        dasWithheldCols := 16
        dasSamples := 16
        dasMinSamples := 16 }
    let validK6 : TrustedClosure.QedLeafInputs :=
      ⟨52, 52, 0, 0, 0, 0, 0, 120, 4000, 1, 20⟩
    let validOss : SlsaKernel6State :=
      slsaStateOfQedLeaf true true true validK6
    let validLearn : RlvrEProcessState :=
      { verifierBacked := true
        mutantKilled := true
        kernel6Clean := true
        scale := 1000000
        invAlpha := 20
        wealthPrev := 10000000
        rawEValue := 5000000 }
    let validTeach : TeachingZpdState :=
      { dagAcyclic := true
        prereqMask := 7
        masteredMask := 7
        learnerTheta := 500
        itemDifficulty := 510
        zpdHalfWidth := 50
        mutantRepaired := true
        answerNotLeaked := true }
    let bundle : VeriEpochBundle :=
      { os := validOs
        crypto := validCrypto
        decentralized := validDec
        openSource := validOss
        learning := validLearn
        teaching := validTeach }
    veriEpochAdmit bundle = true ∧
    veriEpochAdmit { bundle with crypto := healedCrypto, decentralized := { validDec with dasSamples := 32 } } = true ∧
    TrustedClosure.evalQedLeafGate validK6 = true ∧
    peerDasEscapeBounded 1 65536 16 = true ∧
    veriEpochAdmit { bundle with os := { validOs with debugDisabled := false } } = false ∧
    veriEpochAdmit { bundle with os := { validOs with wasiGranted := 0x00FF } } = false ∧
    veriEpochAdmit { bundle with crypto := { validCrypto with msgEpoch := 4 } } = false ∧
    veriEpochAdmit { bundle with crypto := { healedCrypto with rootSecretRotated := false } } = false ∧
    veriEpochAdmit { bundle with decentralized := { validDec with nodePrefix := 0 } } = false ∧
    veriEpochAdmit { bundle with decentralized := { validDec with witnessCount := 4, byzantineBound := 1, quorumThreshold := 2, cosigCount := 2 } } = false ∧
    veriEpochAdmit { bundle with openSource := { validOss with smuggledOutsideTier1 := 1 } } = false ∧
    veriEpochAdmit { bundle with learning := { validLearn with mutantKilled := false } } = false ∧
    veriEpochAdmit { bundle with learning := { validLearn with wealthPrev := 1000000, rawEValue := 1000000 } } = false ∧
    veriEpochAdmit { bundle with teaching := { validTeach with masteredMask := 3 } } = false := by
  decide

/-! ### 8. Constructive BugInjection Non-Vacuity Disproofs (`M01`–`M10`, Theorems 43–52) -/

/-- Theorem 43 (`M01` C11): Realm with `debugDisabled = false` MUST be rejected (`false`). -/
theorem disproof_m01_c11_realm_allow_debug :
    realmWasiAdmit
      { rimMatches := true
        remChainValid := true
        debugDisabled := false
        hostAliasCount := 0
        wasiParent := 0x00FF
        wasiRequested := 0x000F
        wasiGranted := 0x000F
        ambientFdCount := 0 } = false := rfl

/-- Theorem 44 (`M02` C11): WASI capability amplification beyond `wasiParent &&& wasiRequested` MUST be rejected. -/
theorem disproof_m02_c11_wasi_cap_amplify :
    realmWasiAdmit
      { rimMatches := true
        remChainValid := true
        debugDisabled := true
        hostAliasCount := 0
        wasiParent := 0x000F
        wasiRequested := 0x0003
        wasiGranted := 0x000F
        ambientFdCount := 0 } = false := rfl

/-- Theorem 45 (`M03` C11): RLVR `e`-process reward without live mutant kill (`mutantKilled = false`) MUST be rejected. -/
theorem disproof_m03_c11_eproc_skip_mutant_veto :
    rlvrEProcessAdmit
      { verifierBacked := true
        mutantKilled := false
        kernel6Clean := true
        scale := 1000000
        invAlpha := 20
        wealthPrev := 10000000
        rawEValue := 5000000 } = false := rfl

/-- Theorem 46 (`M04` Rust): RFC 9420 PQ-MLS stale-epoch replay (`msgEpoch < nextEpoch`) MUST be rejected. -/
theorem disproof_m04_rust_mls_accept_stale_epoch :
    mlsEpochAdmit
      { groupLeaves := 8
        senderLeaf := 1
        prevEpoch := 4
        nextEpoch := 5
        msgEpoch := 4
        treeHashBound := true
        pqHybridKdf := true
        oldKeysZeroized := true
        compromisedBefore := 0
        healedLeaves := 0
        compromisedAfter := 0
        rootSecretRotated := true } = false := rfl

/-- Theorem 47 (`M05` Rust): RFC 9420 PQ-MLS compromised leaf without PCS root rotation MUST be rejected. -/
theorem disproof_m05_rust_mls_skip_pcs_heal :
    mlsEpochAdmit
      { groupLeaves := 8
        senderLeaf := 2
        prevEpoch := 7
        nextEpoch := 8
        msgEpoch := 8
        treeHashBound := true
        pqHybridKdf := true
        oldKeysZeroized := true
        compromisedBefore := 4
        healedLeaves := 4
        compromisedAfter := 0
        rootSecretRotated := false } = false := rfl

/-- Theorem 48 (`M06` Rust): RFC 6962 Merkle domain-prefix drop (`leafPrefix == nodePrefix == 0`) MUST be rejected. -/
theorem disproof_m06_rust_tlog_drop_domain_prefix :
    c2spPeerDasAdmit
      { witnessCount := 7
        byzantineBound := 2
        quorumThreshold := 5
        cosigCount := 5
        leafPrefix := 0
        nodePrefix := 0
        prevTreeSize := 10
        nextTreeSize := 12
        consistencyValid := true
        dasDataCols := 64
        dasWithheldCols := 16
        dasSamples := 16
        dasMinSamples := 16 } = false := rfl

/-- Theorem 49 (`M07` Rust): C2SP under-quorum threshold (`2t <= n + f`, enabling split-view) MUST be rejected. -/
theorem disproof_m07_rust_c2sp_underquorum_splitview :
    c2spPeerDasAdmit
      { witnessCount := 4
        byzantineBound := 1
        quorumThreshold := 2
        cosigCount := 2
        leafPrefix := 0
        nodePrefix := 1
        prevTreeSize := 10
        nextTreeSize := 12
        consistencyValid := true
        dasDataCols := 64
        dasWithheldCols := 16
        dasSamples := 16
        dasMinSamples := 16 } = false := rfl

/-- Theorem 50 (`M08` Rust): EIP-7594 PeerDAS undersampled light-client (`dasSamples = 8 < 16`) MUST be rejected. -/
theorem disproof_m08_rust_peerdas_undersample_admit :
    c2spPeerDasAdmit
      { witnessCount := 7
        byzantineBound := 2
        quorumThreshold := 5
        cosigCount := 5
        leafPrefix := 0
        nodePrefix := 1
        prevTreeSize := 10
        nextTreeSize := 12
        consistencyValid := true
        dasDataCols := 64
        dasWithheldCols := 16
        dasSamples := 8
        dasMinSamples := 16 } = false := rfl

/-- Theorem 51 (`M09` Rust): SLSA v1.1 + Kernel #6 gate with `smuggledOutsideTier1 = 1` MUST be rejected. -/
theorem disproof_m09_rust_slsa_admit_smuggled_k6 :
    slsaKernel6Admit
      { commitPinned := true
        isolatedBuilder := true
        tlogIncluded := true
        incompleteCount := 0
        forbiddenAxiomCount := 0
        smuggledOutsideTier1 := 1
        tier1Loc := 100
        projectTotalLoc := 4000 } = false := rfl

/-- Theorem 52 (`M10` Rust): Teaching ZPD gate bypassing missing prerequisite skill MUST be rejected. -/
theorem disproof_m10_rust_zpd_bypass_prereq_dag :
    teachingZpdAdmit
      { dagAcyclic := true
        prereqMask := 7
        masteredMask := 3
        learnerTheta := 500
        itemDifficulty := 510
        zpdHalfWidth := 50
        mutantRepaired := true
        answerNotLeaked := true } = false := rfl

end ConstellationCore.VeriEpoch
