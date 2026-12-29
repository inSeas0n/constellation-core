/-
  ConstellationCore.VeriRefine — Pillar 36: Wave 91 Six-Pillar "VeriRefine" Synthesis Canon
  1. OS: Alive2 LLVM `add nsw` Poison/UB Refinement + CHERI Monotonic Tagged Capabilities
  2. Cryptography: NIST FIPS 204 ML-DSA Zero-Leakage Rejection Sampling + FIPS 205 SLH-DSA ADRS Domain Separation
  3. Decentralized: HotStuff-2 Responsive 2-Chain Locking + Berkeley ABC IC3/PDR Inductive Frames
  4. Open Source: `#![forbid(unsafe_code)]`, 0 External Crates, 0 CR Bytes & Canonical Manifest
  5. Learning: Reward-Oracle MCTS (arXiv:2608.28639) + LeanContext (arXiv:2611.08277) Zero-Bloat Kernel Audit
  6. Teaching: Counterexample-Driven Anti-Peek Mastery + Palomar Kernel #6 Composition
  Pure-Init Lean 4.37.0 | 0 Mathlib | 0 Classical.choice | 0 Quot.sound | 0 holeCount | <= {propext}
-/
import ConstellationCore.TrustedClosure

namespace ConstellationCore.VeriRefine

/-! ### Constructive Zero-Axiom Boolean, Nat, Int & Bitwise Helpers -/

private theorem bool_and_elim {a b : Bool} (h : (a && b) = true) : a = true ∧ b = true := by
  cases a with
  | false => cases h
  | true =>
    cases b with
    | false => cases h
    | true => exact ⟨rfl, rfl⟩

private theorem bool_and_false_right : ∀ (a : Bool), (a && false) = false
  | true => rfl
  | false => rfl

private theorem bool_and_false_left (b : Bool) : (false && b) = false := rfl

private theorem nat_beq_false_of_pos : ∀ (n : Nat), 0 < n → Nat.beq n 0 = false
  | 0, h => nomatch h
  | _ + 1, _ => rfl

private theorem nat_beq_false_of_ne (a b : Nat) (h : a ≠ b) : Nat.beq a b = false := by
  cases heq : Nat.beq a b with
  | false => rfl
  | true =>
    exfalso
    exact h (Nat.eq_of_beq_eq_true heq)

private theorem nat_lt_of_blt (a b : Nat) (h : Nat.blt a b = true) : a < b :=
  Nat.le_of_ble_eq_true h

private theorem nat_ble_false_of_gt (a b : Nat) (h : b < a) : Nat.ble a b = false := by
  cases hle : Nat.ble a b with
  | false => rfl
  | true =>
    exfalso
    exact Nat.not_lt_of_ge (Nat.le_of_ble_eq_true hle) h

private theorem nat_blt_false_of_ge (a b : Nat) (h : b ≤ a) : Nat.blt a b = false := by
  cases hlt : Nat.blt a b with
  | false => rfl
  | true =>
    exfalso
    exact Nat.not_lt_of_ge h (Nat.le_of_ble_eq_true hlt)

/-- Constructive zero-axiom integer equality check (4 explicit arms). -/
def intEq : Int → Int → Bool
  | Int.ofNat a, Int.ofNat b => Nat.beq a b
  | Int.negSucc a, Int.negSucc b => Nat.beq a b
  | Int.ofNat _, Int.negSucc _ => false
  | Int.negSucc _, Int.ofNat _ => false

/-- Constructive zero-axiom integer less-or-equal check. -/
def intLe : Int → Int → Bool
  | Int.ofNat a, Int.ofNat b => Nat.ble a b
  | Int.negSucc _, Int.ofNat _ => true
  | Int.ofNat _, Int.negSucc _ => false
  | Int.negSucc a, Int.negSucc b => Nat.ble b a

/-- Constructive zero-axiom integer strict less-than check. -/
def intLt (a b : Int) : Bool :=
  intLe (a + 1) b

private theorem intEq_sound : ∀ (a b : Int), intEq a b = true → a = b
  | Int.ofNat a, Int.ofNat b, h => congrArg Int.ofNat (Nat.eq_of_beq_eq_true h)
  | Int.negSucc a, Int.negSucc b, h => congrArg Int.negSucc (Nat.eq_of_beq_eq_true h)
  | Int.ofNat _, Int.negSucc _, h => by cases h
  | Int.negSucc _, Int.ofNat _, h => by cases h

private theorem int_negSucc_add_eq (b : Nat) :
    ∀ (d : Nat), Int.negSucc (b + d) + (d : Int) = Int.negSucc b
  | 0 => rfl
  | d + 1 => by
    change Int.negSucc (b + d + 1) + ((d : Int) + 1) = Int.negSucc b
    rw [← Int.add_assoc, Int.add_right_comm]
    have hstep : Int.negSucc (b + d + 1) + 1 = Int.negSucc (b + d) := rfl
    rw [hstep]
    exact int_negSucc_add_eq b d

private theorem int_negSucc_le_negSucc (a b : Nat) (h : b ≤ a) :
    Int.negSucc a ≤ Int.negSucc b := by
  have hsub : b + (a - b) = a := Nat.add_sub_cancel' h
  rw [← hsub]
  exact Int.le.intro (a - b) (int_negSucc_add_eq b (a - b))

private theorem intLe_sound : ∀ (a b : Int), intLe a b = true → a ≤ b
  | Int.ofNat a, Int.ofNat b, h => Int.ofNat_le.mpr (Nat.le_of_ble_eq_true h)
  | Int.negSucc a, Int.ofNat b, _ =>
    Int.le_trans (Int.le_of_lt (Int.negSucc_lt_zero a)) (Int.natCast_nonneg b)
  | Int.ofNat _, Int.negSucc _, h => by cases h
  | Int.negSucc a, Int.negSucc b, h => int_negSucc_le_negSucc a b (Nat.le_of_ble_eq_true h)

private theorem intLt_sound (a b : Int) (h : intLt a b = true) : a < b :=
  intLe_sound (a + 1) b h

private theorem nat_ble_self : ∀ (n : Nat), Nat.ble n n = true
  | 0 => rfl
  | n + 1 => nat_ble_self n

private theorem intLe_refl : ∀ (x : Int), intLe x x = true
  | Int.ofNat n => nat_ble_self n
  | Int.negSucc n => nat_ble_self n

private theorem intLt_self_succ (x : Int) : intLt x (x + 1) = true :=
  intLe_refl (x + 1)

private theorem intLt_false_of_ge (a b : Int) (h : b ≤ a) : intLt a b = false := by
  cases hlt : intLt a b with
  | false => rfl
  | true =>
    exfalso
    exact Int.not_le.mpr (intLt_sound a b hlt) h

/-- Structural-recursion `w`-bit bitwise AND (`0` `Classical.choice`, `0` `Quot.sound`). -/
def andBits : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | w + 1, a, b => ((a % 2) * (b % 2)) + 2 * andBits w (a / 2) (b / 2)

/-- Structural-recursion `w`-bit bitwise NOT (`0` `Classical.choice`, `0` `Quot.sound`). -/
def notBits : Nat → Nat → Nat
  | 0, _ => 0
  | w + 1, a => (1 - a % 2) + 2 * notBits w (a / 2)

private theorem mod2_cases (n : Nat) : n % 2 = 0 ∨ n % 2 = 1 := by
  have hlt : n % 2 < 2 := Nat.mod_lt n Nat.zero_lt_two
  cases h : n % 2 with
  | zero => exact Or.inl rfl
  | succ k =>
    cases k with
    | zero => exact Or.inr rfl
    | succ k' =>
      rw [h] at hlt
      exact False.elim (Nat.not_lt_of_ge (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le k'))) hlt)

private theorem bit_add_two_mod2 (b k : Nat) (hb : b = 0 ∨ b = 1) : (b + 2 * k) % 2 = b := by
  have hmod : (b + 2 * k) % 2 = b % 2 := Nat.add_mul_mod_self_left b 2 k
  rw [hmod]
  cases hb with
  | inl h0 => rw [h0]
  | inr h1 => rw [h1]

private theorem bit_add_two_div2 (b k : Nat) (hb : b = 0 ∨ b = 1) : (b + 2 * k) / 2 = k := by
  have hdiv : (b + 2 * k) / 2 = b / 2 + k := Nat.add_mul_div_left b k Nat.zero_lt_two
  rw [hdiv]
  cases hb with
  | inl h0 => rw [h0, Nat.zero_add]
  | inr h1 => rw [h1, Nat.zero_add]

private theorem mul_bits_is_bit {a b : Nat} (ha : a = 0 ∨ a = 1) (hb : b = 0 ∨ b = 1) :
    a * b = 0 ∨ a * b = 1 := by
  cases ha with
  | inl h0 => rw [h0]; exact Or.inl (Nat.zero_mul b)
  | inr h1 =>
    rw [h1]
    cases hb with
    | inl hb0 => rw [hb0]; exact Or.inl rfl
    | inr hb1 => rw [hb1]; exact Or.inr rfl

private theorem sub1_bit_is_bit {a : Nat} (ha : a = 0 ∨ a = 1) :
    1 - a = 0 ∨ 1 - a = 1 := by
  cases ha with
  | inl h0 => rw [h0]; exact Or.inr rfl
  | inr h1 => rw [h1]; exact Or.inl rfl

/-! ### 1. OS Pillar — Alive2 LLVM `add nsw` Poison/UB Refinement + CHERI Monotonic Capabilities -/

/-- Signed 8-bit two's-complement maximum (`INT8_MAX = 127`). -/
def int8Max : Int := 127

/-- Signed 8-bit two's-complement minimum (`INT8_MIN = -128`). -/
def int8Min : Int := -128

/-- Signed 8-bit wrapping increment `x +_s8 1` (wraps `127 ↦ -128`). -/
def addS8Wrap (x : Int) : Int :=
  if intEq x int8Max then int8Min else x + 1

/-- Alive2 three-valued Boolean poison/UB semantics (`poison` refines to any target value). -/
inductive PoisonBool where
  | poison : PoisonBool
  | val : Bool → PoisonBool
  deriving DecidableEq, Repr

/-- Alive2 LLVM refinement relation `src ⊑ tgt`: source `poison` permits any target value. -/
def refinesBool (src tgt : PoisonBool) : Prop :=
  src = .poison ∨ src = tgt

/-- Source semantics of `(x +_nsw 1) >_s x` on 8-bit signed integers: `poison` at `INT8_MAX`. -/
def evalAddNswGtSrc (x : Int) : PoisonBool :=
  if intEq x int8Max then .poison else .val (intLt x (x + 1))

/-- Alive2 `add nsw` refinement audit state (matching Wave 91 Law W91-3). -/
structure Alive2NswState where
  x : Int
  sumVal : Int
  tgtNonPoison : Bool
  tgtVal : Bool
  deriving DecidableEq, Repr

/-- Fail-closed Alive2 `add nsw` refinement admission gate (`x ≠ INT8_MAX`, `sum = x + 1`). -/
def alive2NswAdmit (s : Alive2NswState) : Bool :=
  intLe int8Min s.x &&
  intLe s.x int8Max &&
  (!intEq s.x int8Max) &&
  intEq s.sumVal (addS8Wrap s.x) &&
  s.tgtNonPoison &&
  s.tgtVal

theorem alive2_nsw_add1_gt_sound (x : Int) (hne : x ≠ int8Max) :
    x < addS8Wrap x := by
  unfold addS8Wrap
  cases h : intEq x int8Max with
  | true => exact False.elim (hne (intEq_sound x int8Max h))
  | false => exact intLt_sound x (x + 1) (intLt_self_succ x)

theorem alive2_nsw_refines_true (x : Int) :
    refinesBool (evalAddNswGtSrc x) (.val true) := by
  unfold refinesBool evalAddNswGtSrc
  cases intEq x int8Max with
  | true => exact Or.inl rfl
  | false =>
    apply Or.inr
    exact congrArg PoisonBool.val (intLt_self_succ x)

theorem alive2_nsw_wrap_counterexample_int_max :
    addS8Wrap int8Max = int8Min ∧ ¬ (int8Max < addS8Wrap int8Max) := by
  refine ⟨rfl, ?_⟩
  intro hlt
  have hle : int8Min ≤ int8Max := Int.le_trans (Int.le_of_lt (Int.negSucc_lt_zero 127)) (Int.natCast_nonneg 127)
  exact Int.not_le.mpr hlt hle

theorem alive2_no_nsw_wrap_refinement_fails :
    ¬ refinesBool (.val (intLt int8Max (addS8Wrap int8Max))) (.val true) := by
  intro h
  cases h with
  | inl hp => cases hp
  | inr heq => cases heq

theorem alive2NswAdmit_sound (s : Alive2NswState) (h : alive2NswAdmit s = true) :
    int8Min ≤ s.x ∧ s.x ≤ int8Max ∧ s.x ≠ int8Max ∧
    s.sumVal = s.x + 1 ∧ s.x < s.sumVal ∧
    s.tgtNonPoison = true ∧ s.tgtVal = true := by
  unfold alive2NswAdmit at h
  have h1 := bool_and_elim h
  have h2 := bool_and_elim h1.1
  have h3 := bool_and_elim h2.1
  have h4 := bool_and_elim h3.1
  have h5 := bool_and_elim h4.1
  have hneBool : intEq s.x int8Max = false := by
    cases he : intEq s.x int8Max with
    | false => rfl
    | true => rw [he] at h4; cases h4.2
  have hne : s.x ≠ int8Max := by
    intro heq
    rw [heq] at hneBool
    cases hneBool
  have hwrap : addS8Wrap s.x = s.x + 1 := by
    unfold addS8Wrap
    rw [hneBool]
    rfl
  have hsum : s.sumVal = s.x + 1 := by
    have hs := intEq_sound s.sumVal (addS8Wrap s.x) h3.2
    rw [hwrap] at hs
    exact hs
  have hlt : s.x < s.sumVal := by
    rw [hsum]
    exact intLt_sound s.x (s.x + 1) (intLt_self_succ s.x)
  exact ⟨intLe_sound _ _ h5.1, intLe_sound _ _ h5.2, hne, hsum, hlt, h2.2, h1.2⟩

theorem alive2NswAdmit_rejects_int_max (s : Alive2NswState) (hx : s.x = int8Max) :
    alive2NswAdmit s = false := by
  unfold alive2NswAdmit
  rw [hx]
  have hnot : (!intEq int8Max int8Max) = false := rfl
  rw [hnot, bool_and_false_right]
  rfl

/-- CHERI hardware tagged capability (`tag = false` invalidates dereference/derivation). -/
structure CheriCap where
  tag : Bool
  base : Nat
  top : Nat
  perms : Nat
  permWidth : Nat
  deriving DecidableEq, Repr

/-- Monotonic CHERI capability derivation: any widening or untagged parent clears `tag`. -/
def deriveCap (p : CheriCap) (newBase newTop permMask : Nat) : CheriCap :=
  let valid := p.tag && Nat.ble p.base newBase && Nat.ble newTop p.top && Nat.ble newBase newTop
  { tag := valid
    base := newBase
    top := newTop
    perms := andBits p.permWidth p.perms permMask
    permWidth := p.permWidth }

/-- CHERI capability-delegation & memory-access audit state (matching Wave 91 Law W91-4). -/
structure CheriStepState where
  parent : CheriCap
  child : CheriCap
  addr : Nat
  deriving DecidableEq, Repr

/-- Fail-closed CHERI monotonic tagged-capability narrowing & permission-attenuation gate. -/
def cheriStepAdmit (s : CheriStepState) : Bool :=
  s.parent.tag &&
  s.child.tag &&
  Nat.beq s.child.permWidth s.parent.permWidth &&
  Nat.ble s.parent.base s.child.base &&
  Nat.ble s.child.top s.parent.top &&
  Nat.beq (andBits s.parent.permWidth s.child.perms (notBits s.parent.permWidth s.parent.perms)) 0 &&
  Nat.ble s.child.base s.addr &&
  Nat.blt s.addr s.child.top

theorem andBits_notBits_attenuate_zero :
    ∀ (w p m : Nat), andBits w (andBits w p m) (notBits w p) = 0
  | 0, _, _ => rfl
  | w + 1, p, m => by
    unfold andBits notBits
    have hp := mod2_cases p
    have hm := mod2_cases m
    have hbm := mul_bits_is_bit hp hm
    have hbn := sub1_bit_is_bit hp
    have hmodL := bit_add_two_mod2 ((p % 2) * (m % 2)) (andBits w (p / 2) (m / 2)) hbm
    have hdivL := bit_add_two_div2 ((p % 2) * (m % 2)) (andBits w (p / 2) (m / 2)) hbm
    have hmodR := bit_add_two_mod2 (1 - p % 2) (notBits w (p / 2)) hbn
    have hdivR := bit_add_two_div2 (1 - p % 2) (notBits w (p / 2)) hbn
    change ((((p % 2) * (m % 2) + 2 * andBits w (p / 2) (m / 2)) % 2) *
            (((1 - p % 2) + 2 * notBits w (p / 2)) % 2)) +
           2 * andBits w
             (((p % 2) * (m % 2) + 2 * andBits w (p / 2) (m / 2)) / 2)
             (((1 - p % 2) + 2 * notBits w (p / 2)) / 2) = 0
    rw [hmodL, hdivL, hmodR, hdivR]
    have hih := andBits_notBits_attenuate_zero w (p / 2) (m / 2)
    rw [hih]
    cases hp with
    | inl h0 => rw [h0]; simp only [Nat.zero_mul]
    | inr h1 => rw [h1]; simp only [Nat.sub_self, Nat.mul_zero, Nat.add_zero]

theorem deriveCap_clears_tag_on_base_widen (p : CheriCap) (b t m : Nat) (h : b < p.base) :
    (deriveCap p b t m).tag = false := by
  unfold deriveCap
  dsimp only
  rw [nat_ble_false_of_gt p.base b h, bool_and_false_right]
  rfl

theorem deriveCap_clears_tag_on_top_widen (p : CheriCap) (b t m : Nat) (h : p.top < t) :
    (deriveCap p b t m).tag = false := by
  unfold deriveCap
  dsimp only
  rw [nat_ble_false_of_gt t p.top h, bool_and_false_right]
  rfl

theorem deriveCap_clears_tag_if_parent_untagged (p : CheriCap) (b t m : Nat) (h : p.tag = false) :
    (deriveCap p b t m).tag = false := by
  unfold deriveCap
  dsimp only
  rw [h]
  rfl

theorem deriveCap_monotonic_bounds_and_perms (p : CheriCap) (b t m : Nat)
    (h : (deriveCap p b t m).tag = true) :
    p.tag = true ∧ p.base ≤ b ∧ t ≤ p.top ∧ b ≤ t ∧
    andBits p.permWidth (deriveCap p b t m).perms (notBits p.permWidth p.perms) = 0 := by
  unfold deriveCap at h
  dsimp only at h
  have h1 := bool_and_elim h
  have h2 := bool_and_elim h1.1
  have h3 := bool_and_elim h2.1
  exact ⟨h3.1, Nat.le_of_ble_eq_true h3.2, Nat.le_of_ble_eq_true h2.2,
    Nat.le_of_ble_eq_true h1.2, andBits_notBits_attenuate_zero p.permWidth p.perms m⟩

theorem cheriStepAdmit_sound (s : CheriStepState) (h : cheriStepAdmit s = true) :
    s.parent.tag = true ∧ s.child.tag = true ∧
    s.parent.base ≤ s.addr ∧ s.addr < s.parent.top ∧
    andBits s.parent.permWidth s.child.perms (notBits s.parent.permWidth s.parent.perms) = 0 := by
  unfold cheriStepAdmit at h
  have h1 := bool_and_elim h
  have h2 := bool_and_elim h1.1
  have h3 := bool_and_elim h2.1
  have h4 := bool_and_elim h3.1
  have h5 := bool_and_elim h4.1
  have h6 := bool_and_elim h5.1
  have h7 := bool_and_elim h6.1
  exact ⟨h7.1, h7.2,
    Nat.le_trans (Nat.le_of_ble_eq_true h5.2) (Nat.le_of_ble_eq_true h2.2),
    Nat.lt_of_lt_of_le (nat_lt_of_blt _ _ h1.2) (Nat.le_of_ble_eq_true h4.2),
    Nat.eq_of_beq_eq_true h3.2⟩

theorem cheriStepAdmit_rejects_untagged_parent (s : CheriStepState) (hp : s.parent.tag = false) :
    cheriStepAdmit s = false := by
  unfold cheriStepAdmit
  rw [hp]
  rfl

/-! ### 2. Cryptography Pillar — NIST FIPS 204 ML-DSA Rejection Sampling & FIPS 205 SLH-DSA ADRS -/

/-- NIST FIPS 204 ML-DSA rejection-sampling & hint-weight state (matching Wave 91 Law W91-5). -/
structure MlDsaRejectState where
  y : Int
  cs1 : Int
  z : Int
  gamma1 : Int
  beta : Int
  r0 : Int
  gamma2 : Int
  ct0 : Int
  hintWt : Nat
  omega : Nat
  deriving DecidableEq, Repr

/-- Fail-closed NIST FIPS 204 ML-DSA signing rejection-sampling & hint-weight gate. -/
def mldsaRejectAdmit (s : MlDsaRejectState) : Bool :=
  intEq s.z (s.y + s.cs1) &&
  intLt (-(s.gamma1 - s.beta)) s.z &&
  intLt s.z (s.gamma1 - s.beta) &&
  intLe (-s.beta) s.cs1 &&
  intLe s.cs1 s.beta &&
  intLt (-(s.gamma2 - s.beta)) s.r0 &&
  intLt s.r0 (s.gamma2 - s.beta) &&
  intLt (-s.gamma2) s.ct0 &&
  intLt s.ct0 s.gamma2 &&
  Nat.ble s.hintWt s.omega

private theorem int_lt_of_add_lt_sub {a b c d : Int}
    (h1 : a + b < c - d) (h2 : -d ≤ b) : a < c := by
  have hsum : (a + b) + (-d) < (c - d) + b := Int.add_lt_add_of_lt_of_le h1 h2
  have hL : (a + b) + (-d) = a + (b + (-d)) := Int.add_assoc a b (-d)
  have hR : (c - d) + b = c + (b + (-d)) := by
    rw [Int.sub_eq_add_neg, Int.add_assoc, Int.add_comm (-d) b]
  rw [hL, hR] at hsum
  exact Int.lt_of_add_lt_add_right hsum

private theorem int_neg_lt_of_neg_sub_lt_add {a b c d : Int}
    (h1 : -(c - d) < a + b) (h2 : b ≤ d) : -c < a := by
  have hneg : -(c - d) = -c + d := by
    rw [Int.sub_eq_add_neg, Int.neg_add, Int.neg_neg]
  rw [hneg] at h1
  have hsum : (-c + d) + b < (a + b) + d := Int.add_lt_add_of_lt_of_le h1 h2
  have hL : (-c + d) + b = (-c) + (b + d) := by
    rw [Int.add_assoc, Int.add_comm d b]
  have hR : (a + b) + d = a + (b + d) := Int.add_assoc a b d
  rw [hL, hR] at hsum
  exact Int.lt_of_add_lt_add_right hsum

/-- **FIPS 204 Zero-Leakage Rejection Theorem**: `z = y + cs1 ∧ |z| < γ1 - β ∧ |cs1| ≤ β → |y| < γ1`. -/
theorem mldsa_zero_leakage_y_bounds (y cs1 z gamma1 beta : Int)
    (hz : z = y + cs1)
    (hzLo : -(gamma1 - beta) < z) (hzHi : z < gamma1 - beta)
    (hcLo : -beta ≤ cs1) (hcHi : cs1 ≤ beta) :
    -gamma1 < y ∧ y < gamma1 := by
  rw [hz] at hzLo hzHi
  exact ⟨int_neg_lt_of_neg_sub_lt_add hzLo hcHi, int_lt_of_add_lt_sub hzHi hcLo⟩

theorem mldsaRejectAdmit_sound (s : MlDsaRejectState) (h : mldsaRejectAdmit s = true) :
    (-s.gamma1 < s.y ∧ s.y < s.gamma1) ∧
    (-(s.gamma2 - s.beta) < s.r0 ∧ s.r0 < s.gamma2 - s.beta) ∧
    (-s.gamma2 < s.ct0 ∧ s.ct0 < s.gamma2) ∧
    s.hintWt ≤ s.omega := by
  unfold mldsaRejectAdmit at h
  have h1 := bool_and_elim h
  have h2 := bool_and_elim h1.1
  have h3 := bool_and_elim h2.1
  have h4 := bool_and_elim h3.1
  have h5 := bool_and_elim h4.1
  have h6 := bool_and_elim h5.1
  have h7 := bool_and_elim h6.1
  have h8 := bool_and_elim h7.1
  have h9 := bool_and_elim h8.1
  have hy := mldsa_zero_leakage_y_bounds s.y s.cs1 s.z s.gamma1 s.beta
    (intEq_sound _ _ h9.1) (intLt_sound _ _ h9.2) (intLt_sound _ _ h8.2)
    (intLe_sound _ _ h7.2) (intLe_sound _ _ h6.2)
  exact ⟨hy, ⟨intLt_sound _ _ h5.2, intLt_sound _ _ h4.2⟩,
    ⟨intLt_sound _ _ h3.2, intLt_sound _ _ h2.2⟩, Nat.le_of_ble_eq_true h1.2⟩

theorem mldsaRejectAdmit_rejects_z_exceeds_bound (s : MlDsaRejectState)
    (h : s.gamma1 - s.beta ≤ s.z) :
    mldsaRejectAdmit s = false := by
  unfold mldsaRejectAdmit
  rw [intLt_false_of_ge s.z (s.gamma1 - s.beta) h, bool_and_false_right]
  rfl

theorem mldsaRejectAdmit_rejects_hint_overflow (s : MlDsaRejectState) (h : s.omega < s.hintWt) :
    mldsaRejectAdmit s = false := by
  unfold mldsaRejectAdmit
  rw [nat_ble_false_of_gt s.hintWt s.omega h, bool_and_false_right]

/-- NIST FIPS 205 SLH-DSA `WOTS_HASH` ADRS type code (`0`). -/
def adrsWotsHash : Nat := 0

/-- NIST FIPS 205 SLH-DSA `FORS_TREE` ADRS type code (`3`). -/
def adrsForsTree : Nat := 3

/-- Canonical injective packing of SLH-DSA ADRS `(layer, typeCode, kp)` (`typeCode < 16, kp < 256`). -/
def packAdrs (layer typeCode kp : Nat) : Nat :=
  (layer * 16 + typeCode) * 256 + kp

/-- NIST FIPS 205 SLH-DSA ADRS domain-separation audit pair (matching Wave 91 Law W91-6). -/
structure SlhAdrsPair where
  layer1 : Nat
  type1 : Nat
  kp1 : Nat
  layer2 : Nat
  type2 : Nat
  kp2 : Nat
  deriving DecidableEq, Repr

/-- Fail-closed NIST FIPS 205 SLH-DSA ADRS domain-separation gate (`WOTS_HASH = 0 ≠ FORS_TREE = 3`). -/
def slhAdrsAdmit (p : SlhAdrsPair) : Bool :=
  Nat.blt p.kp1 256 &&
  Nat.blt p.kp2 256 &&
  Nat.beq p.type1 adrsWotsHash &&
  Nat.beq p.type2 adrsForsTree

private theorem nat_mul_add_inj_lt (B q1 r1 q2 r2 : Nat)
    (hr1 : r1 < B) (hq : q1 < q2) (heq : q1 * B + r1 = q2 * B + r2) : False := by
  have hq1 : q1 + 1 ≤ q2 := hq
  have hmul : (q1 + 1) * B ≤ q2 * B := Nat.mul_le_mul_right B hq1
  have hstep : q1 * B + B ≤ q2 * B + r2 := by
    rw [Nat.succ_mul] at hmul
    exact Nat.le_trans hmul (Nat.le_add_right (q2 * B) r2)
  have hlt : q1 * B + r1 < q1 * B + B := Nat.add_lt_add_left hr1 (q1 * B)
  rw [heq] at hlt
  exact Nat.not_lt_of_ge hstep hlt

private theorem nat_mul_add_inj (B q1 r1 q2 r2 : Nat)
    (hr1 : r1 < B) (hr2 : r2 < B) (heq : q1 * B + r1 = q2 * B + r2) :
    q1 = q2 ∧ r1 = r2 := by
  cases Nat.lt_or_ge q1 q2 with
  | inl hlt => exact False.elim (nat_mul_add_inj_lt B q1 r1 q2 r2 hr1 hlt heq)
  | inr hge =>
    cases Nat.lt_or_ge q2 q1 with
    | inl hgt => exact False.elim (nat_mul_add_inj_lt B q2 r2 q1 r1 hr2 hgt heq.symm)
    | inr hle =>
      have hq : q1 = q2 := Nat.le_antisymm hle hge
      rw [hq] at heq
      exact ⟨hq, Nat.add_left_cancel heq⟩

theorem packAdrs_unpack_kp (layer typeCode kp : Nat) (hkp : kp < 256) :
    packAdrs layer typeCode kp % 256 = kp := by
  unfold packAdrs
  rw [Nat.mul_comm (layer * 16 + typeCode) 256, Nat.mul_add_mod]
  exact Nat.mod_eq_of_lt hkp

theorem packAdrs_unique_decomp (l1 t1 kp1 l2 t2 kp2 : Nat)
    (ht1 : t1 < 16) (ht2 : t2 < 16) (hkp1 : kp1 < 256) (hkp2 : kp2 < 256) :
    packAdrs l1 t1 kp1 = packAdrs l2 t2 kp2 ↔ l1 = l2 ∧ t1 = t2 ∧ kp1 = kp2 := by
  refine ⟨?_, ?_⟩
  · intro heq
    unfold packAdrs at heq
    have houter := nat_mul_add_inj 256 (l1 * 16 + t1) kp1 (l2 * 16 + t2) kp2 hkp1 hkp2 heq
    have hinner := nat_mul_add_inj 16 l1 t1 l2 t2 ht1 ht2 houter.1
    exact ⟨hinner.1, hinner.2, houter.2⟩
  · intro h
    rw [h.1, h.2.1, h.2.2]

theorem packAdrs_injective (l1 t1 kp1 l2 t2 kp2 : Nat)
    (ht1 : t1 < 16) (ht2 : t2 < 16) (hkp1 : kp1 < 256) (hkp2 : kp2 < 256)
    (heq : packAdrs l1 t1 kp1 = packAdrs l2 t2 kp2) :
    l1 = l2 ∧ t1 = t2 ∧ kp1 = kp2 :=
  (packAdrs_unique_decomp l1 t1 kp1 l2 t2 kp2 ht1 ht2 hkp1 hkp2).mp heq

theorem slh_adrs_wots_fors_domain_separated (l1 kp1 l2 kp2 : Nat)
    (hkp1 : kp1 < 256) (hkp2 : kp2 < 256) :
    packAdrs l1 adrsWotsHash kp1 ≠ packAdrs l2 adrsForsTree kp2 := by
  intro heq
  have h := packAdrs_injective l1 adrsWotsHash kp1 l2 adrsForsTree kp2
    (Nat.zero_lt_succ 15) (Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ 12))))
    hkp1 hkp2 heq
  cases h.2.1

theorem slhAdrsAdmit_sound (p : SlhAdrsPair) (h : slhAdrsAdmit p = true) :
    p.kp1 < 256 ∧ p.kp2 < 256 ∧ p.type1 = adrsWotsHash ∧ p.type2 = adrsForsTree ∧
    packAdrs p.layer1 p.type1 p.kp1 ≠ packAdrs p.layer2 p.type2 p.kp2 := by
  unfold slhAdrsAdmit at h
  have h1 := bool_and_elim h
  have h2 := bool_and_elim h1.1
  have h3 := bool_and_elim h2.1
  have hkp1 := nat_lt_of_blt _ _ h3.1
  have hkp2 := nat_lt_of_blt _ _ h3.2
  have ht1 := Nat.eq_of_beq_eq_true h2.2
  have ht2 := Nat.eq_of_beq_eq_true h1.2
  have hsep : packAdrs p.layer1 p.type1 p.kp1 ≠ packAdrs p.layer2 p.type2 p.kp2 := by
    rw [ht1, ht2]
    exact slh_adrs_wots_fors_domain_separated p.layer1 p.kp1 p.layer2 p.kp2 hkp1 hkp2
  exact ⟨hkp1, hkp2, ht1, ht2, hsep⟩

/-! ### 3. Decentralized Pillar — HotStuff-2 2-Chain Locking + Berkeley ABC IC3/PDR Frames -/

/-- HotStuff-2 2-chain locking quorum & IC3/PDR inductive frame state (matching Wave 91 Law W91-7). -/
structure HotStuffPdrState where
  f : Nat
  n : Nat
  byz : Nat
  q1 : Nat
  q2 : Nat
  overlap : Nat
  qcHighView : Nat
  lockView : Nat
  f0 : Nat
  f1 : Nat
  f2 : Nat
  safeProp : Nat
  deriving DecidableEq, Repr

/-- Fail-closed HotStuff-2 responsive 2-chain locking & IC3/PDR frame monotonicity gate. -/
def hotstuffPdrAdmit (s : HotStuffPdrState) : Bool :=
  Nat.beq s.n (3 * s.f + 1) &&
  Nat.ble s.byz s.f &&
  Nat.ble (2 * s.f + 1) s.q1 &&
  Nat.ble (2 * s.f + 1) s.q2 &&
  Nat.ble (s.q1 + s.q2) (s.n + s.overlap) &&
  Nat.ble s.lockView s.qcHighView &&
  Nat.ble s.f0 s.f1 &&
  Nat.ble s.f1 s.f2 &&
  Nat.ble s.f2 s.safeProp

private theorem nat_sub_pos_of_le_pred {a b : Nat} (h : b + 1 ≤ a) : 1 ≤ a - b := by
  have hlt : b < a := h
  have hsub : b + (a - b) = a := Nat.add_sub_cancel' (Nat.le_of_lt hlt)
  cases hd : a - b with
  | zero =>
    rw [hd, Nat.add_zero] at hsub
    rw [hsub] at hlt
    exact False.elim (Nat.lt_irrefl a hlt)
  | succ k => exact Nat.succ_le_succ (Nat.zero_le k)

theorem hotstuff2_quorum_honest_overlap (f n byz q1 q2 overlap : Nat)
    (hn : n = 3 * f + 1) (hbyz : byz ≤ f)
    (hq1 : 2 * f + 1 ≤ q1) (hq2 : 2 * f + 1 ≤ q2)
    (hov : q1 + q2 ≤ n + overlap) :
    1 ≤ overlap - byz := by
  have hsum : (2 * f + 1) + (2 * f + 1) ≤ q1 + q2 := Nat.add_le_add hq1 hq2
  have hchain : (2 * f + 1) + (2 * f + 1) ≤ (3 * f + 1) + overlap := by
    rw [← hn]
    exact Nat.le_trans hsum hov
  have hrew : (2 * f + 1) + (2 * f + 1) = (3 * f + 1) + (f + 1) := by
    have h2f : 2 * f = f + f := by
      change (1 + 1) * f = f + f
      rw [Nat.add_mul, Nat.one_mul]
    have h3f : 3 * f = f + f + f := by
      change (2 + 1) * f = f + f + f
      rw [Nat.add_mul, h2f, Nat.one_mul]
    rw [h2f, h3f]
    simp only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
  rw [hrew] at hchain
  have hf1 : f + 1 ≤ overlap := Nat.le_of_add_le_add_left hchain
  exact nat_sub_pos_of_le_pred (Nat.le_trans (Nat.add_le_add_right hbyz 1) hf1)

theorem pdr_frame_chain_safety (f0 f1 f2 safeProp : Nat)
    (h01 : f0 ≤ f1) (h12 : f1 ≤ f2) (h2s : f2 ≤ safeProp) :
    f0 ≤ safeProp :=
  Nat.le_trans h01 (Nat.le_trans h12 h2s)

theorem hotstuffPdrAdmit_sound (s : HotStuffPdrState) (h : hotstuffPdrAdmit s = true) :
    1 ≤ s.overlap - s.byz ∧ s.lockView ≤ s.qcHighView ∧ s.f0 ≤ s.safeProp := by
  unfold hotstuffPdrAdmit at h
  have h1 := bool_and_elim h
  have h2 := bool_and_elim h1.1
  have h3 := bool_and_elim h2.1
  have h4 := bool_and_elim h3.1
  have h5 := bool_and_elim h4.1
  have h6 := bool_and_elim h5.1
  have h7 := bool_and_elim h6.1
  have h8 := bool_and_elim h7.1
  exact ⟨hotstuff2_quorum_honest_overlap s.f s.n s.byz s.q1 s.q2 s.overlap
      (Nat.eq_of_beq_eq_true h8.1) (Nat.le_of_ble_eq_true h8.2)
      (Nat.le_of_ble_eq_true h7.2) (Nat.le_of_ble_eq_true h6.2)
      (Nat.le_of_ble_eq_true h5.2),
    Nat.le_of_ble_eq_true h4.2,
    pdr_frame_chain_safety s.f0 s.f1 s.f2 s.safeProp
      (Nat.le_of_ble_eq_true h3.2) (Nat.le_of_ble_eq_true h2.2) (Nat.le_of_ble_eq_true h1.2)⟩

theorem hotstuffPdrAdmit_rejects_lock_regression (s : HotStuffPdrState)
    (h : s.qcHighView < s.lockView) :
    hotstuffPdrAdmit s = false := by
  unfold hotstuffPdrAdmit
  rw [nat_ble_false_of_gt s.lockView s.qcHighView h, bool_and_false_right]
  rfl

theorem hotstuffPdrAdmit_rejects_pdr_breach (s : HotStuffPdrState) (h : s.safeProp < s.f2) :
    hotstuffPdrAdmit s = false := by
  unfold hotstuffPdrAdmit
  rw [nat_ble_false_of_gt s.f2 s.safeProp h, bool_and_false_right]

/-! ### 4. Open Source Pillar — `#![forbid(unsafe_code)]`, 0 External Crates & LF Manifest -/

/-- Zero-unsafe 0-dep Rust & canonical LF manifest audit state (matching Wave 91 Law W91-8). -/
structure OpenSourceManifestState where
  forbidUnsafe : Bool
  unsafeBlocks : Nat
  extCrates : Nat
  crBytes : Nat
  manifestVerified : Bool
  deriving DecidableEq, Repr

/-- Fail-closed Open Source supply-chain & LF manifest gate. -/
def openSourceAdmit (s : OpenSourceManifestState) : Bool :=
  s.forbidUnsafe &&
  Nat.beq s.unsafeBlocks 0 &&
  Nat.beq s.extCrates 0 &&
  Nat.beq s.crBytes 0 &&
  s.manifestVerified

theorem openSourceAdmit_sound (s : OpenSourceManifestState) (h : openSourceAdmit s = true) :
    s.forbidUnsafe = true ∧ s.unsafeBlocks = 0 ∧ s.extCrates = 0 ∧
    s.crBytes = 0 ∧ s.manifestVerified = true := by
  unfold openSourceAdmit at h
  have h1 := bool_and_elim h
  have h2 := bool_and_elim h1.1
  have h3 := bool_and_elim h2.1
  have h4 := bool_and_elim h3.1
  exact ⟨h4.1, Nat.eq_of_beq_eq_true h4.2, Nat.eq_of_beq_eq_true h3.2,
    Nat.eq_of_beq_eq_true h2.2, h1.2⟩

theorem openSourceAdmit_rejects_unsafe (s : OpenSourceManifestState) (h : 0 < s.unsafeBlocks) :
    openSourceAdmit s = false := by
  unfold openSourceAdmit
  rw [nat_beq_false_of_pos s.unsafeBlocks h, bool_and_false_right]
  rfl

theorem openSourceAdmit_rejects_cr_bytes (s : OpenSourceManifestState) (h : 0 < s.crBytes) :
    openSourceAdmit s = false := by
  unfold openSourceAdmit
  rw [nat_beq_false_of_pos s.crBytes h, bool_and_false_right]
  rfl

/-! ### 5. Learning Pillar — Reward-Oracle MCTS (`arXiv:2608.28639`) + `LeanContext` (`arXiv:2611.08277`) -/

/-- Zero-context-bloat Reward-Oracle MCTS & LeanContext premise-budget state (Law W91-9). -/
structure LearningOracleState where
  ctxBefore : Nat
  ctxAfter : Nat
  attempts : Nat
  pabCap : Nat
  kernelRc : Nat
  holeCount : Nat
  forbiddenAx : Nat
  localPrem : Nat
  globalPrem : Nat
  premBudget : Nat
  deriving DecidableEq, Repr

/-- Fail-closed Learning audit gate: zero context bloat, PAB budget, zero `holeCount`/forbidden axioms. -/
def learningOracleAdmit (s : LearningOracleState) : Bool :=
  Nat.beq s.ctxAfter s.ctxBefore &&
  Nat.ble s.attempts s.pabCap &&
  Nat.beq s.kernelRc 0 &&
  Nat.beq s.holeCount 0 &&
  Nat.beq s.forbiddenAx 0 &&
  Nat.ble (s.localPrem + s.globalPrem) s.premBudget

theorem learningOracleAdmit_sound (s : LearningOracleState) (h : learningOracleAdmit s = true) :
    s.ctxAfter = s.ctxBefore ∧ s.attempts ≤ s.pabCap ∧ s.kernelRc = 0 ∧
    s.holeCount = 0 ∧ s.forbiddenAx = 0 ∧ s.localPrem + s.globalPrem ≤ s.premBudget := by
  unfold learningOracleAdmit at h
  have h1 := bool_and_elim h
  have h2 := bool_and_elim h1.1
  have h3 := bool_and_elim h2.1
  have h4 := bool_and_elim h3.1
  have h5 := bool_and_elim h4.1
  exact ⟨Nat.eq_of_beq_eq_true h5.1, Nat.le_of_ble_eq_true h5.2,
    Nat.eq_of_beq_eq_true h4.2, Nat.eq_of_beq_eq_true h3.2,
    Nat.eq_of_beq_eq_true h2.2, Nat.le_of_ble_eq_true h1.2⟩

theorem learningOracleAdmit_rejects_hole (s : LearningOracleState) (h : 0 < s.holeCount) :
    learningOracleAdmit s = false := by
  unfold learningOracleAdmit
  rw [nat_beq_false_of_pos s.holeCount h, bool_and_false_right]
  rfl

theorem learningOracleAdmit_rejects_ctx_bloat (s : LearningOracleState)
    (h : s.ctxBefore < s.ctxAfter) :
    learningOracleAdmit s = false := by
  unfold learningOracleAdmit
  have hne : s.ctxAfter ≠ s.ctxBefore := fun heq => Nat.lt_irrefl s.ctxBefore (heq ▸ h)
  rw [nat_beq_false_of_ne s.ctxAfter s.ctxBefore hne, bool_and_false_left]
  rfl

theorem learningOracleAdmit_rejects_premise_overflow (s : LearningOracleState)
    (h : s.premBudget < s.localPrem + s.globalPrem) :
    learningOracleAdmit s = false := by
  unfold learningOracleAdmit
  rw [nat_ble_false_of_gt (s.localPrem + s.globalPrem) s.premBudget h, bool_and_false_right]

/-! ### 6. Teaching Pillar — Counterexample-Driven Anti-Peek Mastery + End-to-End Composition -/

/-- Counterexample-driven anti-peek mastery repair session (matching Wave 91 Law W91-10). -/
structure TeachingRepairState where
  commitRound : Nat
  revealRound : Nat
  mutantKilled : Bool
  rawGain : Nat
  maxGain : Nat
  deriving DecidableEq, Repr

/-- Clamped mastery credit (`0` unless `commitRound < revealRound` and `mutantKilled = true`). -/
def teachingMasteryGain (s : TeachingRepairState) : Nat :=
  match Nat.blt s.commitRound s.revealRound && s.mutantKilled with
  | true => Nat.min s.rawGain s.maxGain
  | false => 0

/-- Fail-closed Teaching anti-peek mastery gate (`0 < gain ≤ maxGain`). -/
def teachingRepairAdmit (s : TeachingRepairState) : Bool :=
  Nat.blt s.commitRound s.revealRound &&
  s.mutantKilled &&
  Nat.blt 0 (teachingMasteryGain s) &&
  Nat.ble (teachingMasteryGain s) s.maxGain

theorem teachingMasteryGain_zero_without_mutant (s : TeachingRepairState)
    (hm : s.mutantKilled = false) :
    teachingMasteryGain s = 0 := by
  unfold teachingMasteryGain
  rw [hm, bool_and_false_right]

theorem teachingMasteryGain_zero_on_peek (s : TeachingRepairState)
    (h : s.revealRound ≤ s.commitRound) :
    teachingMasteryGain s = 0 := by
  unfold teachingMasteryGain
  rw [nat_blt_false_of_ge s.commitRound s.revealRound h]
  rfl

theorem teachingMasteryGain_le_max (s : TeachingRepairState) :
    teachingMasteryGain s ≤ s.maxGain := by
  unfold teachingMasteryGain
  cases Nat.blt s.commitRound s.revealRound && s.mutantKilled with
  | false => exact Nat.zero_le s.maxGain
  | true => exact Nat.min_le_right s.rawGain s.maxGain

theorem teachingRepairAdmit_sound (s : TeachingRepairState) (h : teachingRepairAdmit s = true) :
    s.commitRound < s.revealRound ∧ s.mutantKilled = true ∧
    0 < teachingMasteryGain s ∧ teachingMasteryGain s ≤ s.maxGain := by
  unfold teachingRepairAdmit at h
  have h1 := bool_and_elim h
  have h2 := bool_and_elim h1.1
  have h3 := bool_and_elim h2.1
  exact ⟨nat_lt_of_blt _ _ h3.1, h3.2, nat_lt_of_blt _ _ h2.2, Nat.le_of_ble_eq_true h1.2⟩

/-- Unified Six-Pillar Wave 91 `VeriRefine` + Palomar Kernel #6 certification bundle. -/
structure VeriRefineBundle where
  alive2 : Alive2NswState
  cheri : CheriStepState
  mldsa : MlDsaRejectState
  slh : SlhAdrsPair
  hotstuff : HotStuffPdrState
  opensource : OpenSourceManifestState
  learning : LearningOracleState
  teaching : TeachingRepairState
  kernel6 : TrustedClosure.QedLeafInputs
  deriving DecidableEq, Repr

/-- Fail-closed Six-Pillar `VeriRefine` + Kernel #6 admission gate. -/
def verirefineAdmit (b : VeriRefineBundle) : Bool :=
  alive2NswAdmit b.alive2 &&
  cheriStepAdmit b.cheri &&
  mldsaRejectAdmit b.mldsa &&
  slhAdrsAdmit b.slh &&
  hotstuffPdrAdmit b.hotstuff &&
  openSourceAdmit b.opensource &&
  learningOracleAdmit b.learning &&
  teachingRepairAdmit b.teaching &&
  TrustedClosure.evalQedLeafGate b.kernel6

theorem verirefine_end_to_end_sound (b : VeriRefineBundle) (h : verirefineAdmit b = true) :
    (b.alive2.x ≠ int8Max ∧ b.alive2.x < b.alive2.sumVal) ∧
    (b.cheri.child.tag = true ∧ b.cheri.parent.base ≤ b.cheri.addr ∧
      b.cheri.addr < b.cheri.parent.top ∧
      andBits b.cheri.parent.permWidth b.cheri.child.perms
        (notBits b.cheri.parent.permWidth b.cheri.parent.perms) = 0) ∧
    (-b.mldsa.gamma1 < b.mldsa.y ∧ b.mldsa.y < b.mldsa.gamma1 ∧
      b.mldsa.hintWt ≤ b.mldsa.omega) ∧
    packAdrs b.slh.layer1 b.slh.type1 b.slh.kp1 ≠
      packAdrs b.slh.layer2 b.slh.type2 b.slh.kp2 ∧
    (1 ≤ b.hotstuff.overlap - b.hotstuff.byz ∧
      b.hotstuff.lockView ≤ b.hotstuff.qcHighView ∧
      b.hotstuff.f0 ≤ b.hotstuff.safeProp) ∧
    (b.opensource.forbidUnsafe = true ∧ b.opensource.unsafeBlocks = 0 ∧
      b.opensource.extCrates = 0 ∧ b.opensource.crBytes = 0) ∧
    (b.learning.ctxAfter = b.learning.ctxBefore ∧ b.learning.holeCount = 0 ∧
      b.learning.forbiddenAx = 0 ∧
      b.learning.localPrem + b.learning.globalPrem ≤ b.learning.premBudget) ∧
    (b.teaching.commitRound < b.teaching.revealRound ∧ b.teaching.mutantKilled = true ∧
      0 < teachingMasteryGain b.teaching ∧
      teachingMasteryGain b.teaching ≤ b.teaching.maxGain) ∧
    (b.kernel6.smuggledCount = 0 ∧ b.kernel6.forbiddenAxioms = 0) := by
  unfold verirefineAdmit at h
  have h1 := bool_and_elim h
  have h2 := bool_and_elim h1.1
  have h3 := bool_and_elim h2.1
  have h4 := bool_and_elim h3.1
  have h5 := bool_and_elim h4.1
  have h6 := bool_and_elim h5.1
  have h7 := bool_and_elim h6.1
  have h8 := bool_and_elim h7.1
  have hA := alive2NswAdmit_sound b.alive2 h8.1
  have hC := cheriStepAdmit_sound b.cheri h8.2
  have hM := mldsaRejectAdmit_sound b.mldsa h7.2
  have hS := slhAdrsAdmit_sound b.slh h6.2
  have hH := hotstuffPdrAdmit_sound b.hotstuff h5.2
  have hO := openSourceAdmit_sound b.opensource h4.2
  have hL := learningOracleAdmit_sound b.learning h3.2
  have hT := teachingRepairAdmit_sound b.teaching h2.2
  have hK := TrustedClosure.evalQedLeafGate_sound b.kernel6 h1.2
  exact ⟨⟨hA.2.2.1, hA.2.2.2.2.1⟩,
    ⟨hC.2.1, hC.2.2.1, hC.2.2.2.1, hC.2.2.2.2⟩,
    ⟨hM.1.1, hM.1.2, hM.2.2.2⟩,
    hS.2.2.2.2,
    hH,
    ⟨hO.1, hO.2.1, hO.2.2.1, hO.2.2.2.1⟩,
    ⟨hL.1, hL.2.2.2.1, hL.2.2.2.2.1, hL.2.2.2.2.2⟩,
    hT,
    ⟨hK.2.2.2.2.2.2.1, hK.2.2.2.2.2.1⟩⟩

/-- Zero-axiom concrete witness: valid 6-pillar bundle passes AND all 8 single-field mutants fail. -/
theorem verirefine_concrete_witness :
    let validAlive2 : Alive2NswState :=
      { x := 42, sumVal := 43, tgtNonPoison := true, tgtVal := true }
    let parentCap : CheriCap :=
      { tag := true, base := 1024, top := 4096, perms := 15, permWidth := 8 }
    let childCap : CheriCap := deriveCap parentCap 1536 3072 5
    let validCheri : CheriStepState :=
      { parent := parentCap, child := childCap, addr := 2048 }
    let validMldsa : MlDsaRejectState :=
      { y := 1000, cs1 := 50, z := 1050, gamma1 := 131072, beta := 78,
        r0 := 1200, gamma2 := 95232, ct0 := 4000, hintWt := 12, omega := 80 }
    let validSlh : SlhAdrsPair :=
      { layer1 := 2, type1 := adrsWotsHash, kp1 := 7,
        layer2 := 2, type2 := adrsForsTree, kp2 := 7 }
    let validHotstuff : HotStuffPdrState :=
      { f := 1, n := 4, byz := 1, q1 := 3, q2 := 3, overlap := 2,
        qcHighView := 9, lockView := 7, f0 := 1, f1 := 3, f2 := 5, safeProp := 10 }
    let validOs : OpenSourceManifestState :=
      { forbidUnsafe := true, unsafeBlocks := 0, extCrates := 0,
        crBytes := 0, manifestVerified := true }
    let validLearn : LearningOracleState :=
      { ctxBefore := 4096, ctxAfter := 4096, attempts := 12, pabCap := 64,
        kernelRc := 0, holeCount := 0, forbiddenAx := 0,
        localPrem := 8, globalPrem := 16, premBudget := 32 }
    let validTeach : TeachingRepairState :=
      { commitRound := 1, revealRound := 2, mutantKilled := true,
        rawGain := 18, maxGain := 25 }
    let validK6 : TrustedClosure.QedLeafInputs :=
      ⟨39, 39, 0, 0, 0, 0, 0, 12, 100, 1, 1⟩
    let bundle : VeriRefineBundle :=
      { alive2 := validAlive2, cheri := validCheri, mldsa := validMldsa,
        slh := validSlh, hotstuff := validHotstuff, opensource := validOs,
        learning := validLearn, teaching := validTeach, kernel6 := validK6 }
    verirefineAdmit bundle = true ∧
    verirefineAdmit { bundle with alive2 := { validAlive2 with x := 127, sumVal := -128 } } = false ∧
    verirefineAdmit { bundle with cheri := { validCheri with child := { childCap with perms := 31 } } } = false ∧
    verirefineAdmit { bundle with mldsa := { validMldsa with z := 130994 } } = false ∧
    verirefineAdmit { bundle with slh := { validSlh with type2 := adrsWotsHash } } = false ∧
    verirefineAdmit { bundle with hotstuff := { validHotstuff with qcHighView := 6 } } = false ∧
    verirefineAdmit { bundle with opensource := { validOs with unsafeBlocks := 1 } } = false ∧
    verirefineAdmit { bundle with learning := { validLearn with holeCount := 1 } } = false ∧
    verirefineAdmit { bundle with teaching := { validTeach with revealRound := 1 } } = false := by
  decide

end ConstellationCore.VeriRefine
