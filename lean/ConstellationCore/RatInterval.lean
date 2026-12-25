/-
  ConstellationCore.RatInterval — Pillar 13: Exact Outward Rational Interval Enclosures,
  Sound Interval Arithmetic (Add / Neg / Sub / Pad / Hull) & Decidable Containment Gates.
  Pure Init-only Lean 4.37.0 (zero Mathlib, zero Classical.choice, zero Quot.sound, zero sorryAx).
  Axiom ceiling: strictly <= {propext} (ZERO Classical.choice, ZERO Quot.sound).
-/
import ConstellationCore.RatQ
import ConstellationCore.CertComb

namespace ConstellationCore.RatInterval

open ConstellationCore
open ConstellationCore.RatQ
open ConstellationCore.CertComb

/-- Closed exact rational interval `[lo, hi]` with constructive validity `lo ≤ hi`. -/
structure QInterval where
  lo : RatQ
  hi : RatQ
  valid : RatQ.le lo hi

/-- Semantic membership `x ∈ [iv.lo, iv.hi]`. -/
def contains (iv : QInterval) (x : RatQ) : Prop :=
  RatQ.le iv.lo x ∧ RatQ.le x iv.hi

/-- Interval inclusion `[iv1.lo, iv1.hi] ⊆ [iv2.lo, iv2.hi]`. -/
def subset (iv1 iv2 : QInterval) : Prop :=
  RatQ.le iv2.lo iv1.lo ∧ RatQ.le iv1.hi iv2.hi

/-- Decidable Boolean membership gate for `x ∈ [iv.lo, iv.hi]`. -/
def checkContains (iv : QInterval) (x : RatQ) : Bool :=
  RatQ.bleRat iv.lo x && RatQ.bleRat x iv.hi

/-- Decidable Boolean inclusion gate for `iv1 ⊆ iv2`. -/
def checkSubset (iv1 iv2 : QInterval) : Bool :=
  RatQ.bleRat iv2.lo iv1.lo && RatQ.bleRat iv1.hi iv2.hi

/-- Degenerate exact point interval `[x, x]`. -/
def singleton (x : RatQ) : QInterval :=
  ⟨x, x, RatQ.le_refl x⟩

/-- Exact interval width `hi - lo`. -/
def width (iv : QInterval) : RatQ :=
  RatQ.sub iv.hi iv.lo

/-- Exact negated interval `[-hi, -lo]`. -/
def neg (iv : QInterval) : QInterval :=
  ⟨RatQ.neg iv.hi, RatQ.neg iv.lo, RatQ.neg_le_neg iv.valid⟩

/-- Exact Minkowski interval sum `[lo1 + lo2, hi1 + hi2]`. -/
def add (iv1 iv2 : QInterval) : QInterval :=
  ⟨RatQ.add iv1.lo iv2.lo, RatQ.add iv1.hi iv2.hi, RatQ.add_le_add iv1.valid iv2.valid⟩

/-- Exact interval difference `[lo1 - hi2, hi1 - lo2]`. -/
def sub (iv1 iv2 : QInterval) : QInterval :=
  add iv1 (neg iv2)

private theorem le_add_of_nonneg_right {a p : RatQ} (hp : RatQ.le RatQ.zero p) :
    RatQ.le a (RatQ.add a p) := by
  have hpnum : (0 : Int) ≤ p.num := (RatQ.zero_le_iff p).mp hp
  show a.num * ((a.den * p.den : Nat) : Int) ≤
       (a.num * (p.den : Int) + p.num * (a.den : Int)) * (a.den : Int)
  rw [Int.natCast_mul, Int.add_mul]
  have heq : a.num * ((a.den : Int) * (p.den : Int)) =
             a.num * (p.den : Int) * (a.den : Int) := by
    rw [Int.mul_comm (a.den : Int) (p.den : Int), ← Int.mul_assoc]
  rw [heq]
  have hterm : (0 : Int) ≤ p.num * (a.den : Int) * (a.den : Int) :=
    RatQ.int_mul_nonneg (RatQ.int_mul_nonneg hpnum (RatQ.den_int_nonneg a)) (RatQ.den_int_nonneg a)
  have hle := Int.add_le_add_left hterm (a.num * (p.den : Int) * (a.den : Int))
  rw [Int.add_zero] at hle
  exact hle

private theorem sub_le_of_nonneg_right {a p : RatQ} (hp : RatQ.le RatQ.zero p) :
    RatQ.le (RatQ.sub a p) a := by
  have hpnum : (0 : Int) ≤ p.num := (RatQ.zero_le_iff p).mp hp
  show (a.num * (p.den : Int) + (-p.num) * (a.den : Int)) * (a.den : Int) ≤
       a.num * ((a.den * p.den : Nat) : Int)
  rw [Int.natCast_mul, Int.add_mul]
  have heq : a.num * ((a.den : Int) * (p.den : Int)) =
             a.num * (p.den : Int) * (a.den : Int) := by
    rw [Int.mul_comm (a.den : Int) (p.den : Int), ← Int.mul_assoc]
  rw [heq]
  have hpos : (0 : Int) ≤ p.num * (a.den : Int) * (a.den : Int) :=
    RatQ.int_mul_nonneg (RatQ.int_mul_nonneg hpnum (RatQ.den_int_nonneg a)) (RatQ.den_int_nonneg a)
  have hneg : (-p.num) * (a.den : Int) * (a.den : Int) ≤ 0 := by
    rw [Int.neg_mul, Int.neg_mul]
    have h0 := Int.neg_le_neg hpos
    exact h0
  have hle := Int.add_le_add_left hneg (a.num * (p.den : Int) * (a.den : Int))
  rw [Int.add_zero] at hle
  exact hle

/-- Symmetric outward interval widening `[lo - pad, hi + pad]` for `0 ≤ pad`. -/
def widenPad (iv : QInterval) (pad : RatQ) (hpad : RatQ.le RatQ.zero pad) : QInterval :=
  ⟨RatQ.sub iv.lo pad, RatQ.add iv.hi pad,
    RatQ.le_trans (sub_le_of_nonneg_right hpad) (RatQ.le_trans iv.valid (le_add_of_nonneg_right hpad))⟩

/-- Convex interval hull `[min(lo1, lo2), max(hi1, hi2)]`. -/
def hull (iv1 iv2 : QInterval) : QInterval :=
  ⟨RatQ.minQ iv1.lo iv2.lo, RatQ.maxQ iv1.hi iv2.hi,
    RatQ.le_trans (RatQ.minQ_le_left iv1.lo iv2.lo)
      (RatQ.le_trans iv1.valid (RatQ.left_le_maxQ iv1.hi iv2.hi))⟩

/-! ### Soundness, Completeness & Enclosure Theorems -/

theorem contains_lo (iv : QInterval) : contains iv iv.lo :=
  ⟨RatQ.le_refl iv.lo, iv.valid⟩

theorem contains_hi (iv : QInterval) : contains iv iv.hi :=
  ⟨iv.valid, RatQ.le_refl iv.hi⟩

theorem singleton_contains (x : RatQ) : contains (singleton x) x :=
  ⟨RatQ.le_refl x, RatQ.le_refl x⟩

theorem singleton_contains_iff (x y : RatQ) : contains (singleton x) y ↔ RatQ.eqv x y := by
  constructor
  · intro ⟨hlo, hhi⟩
    exact RatQ.le_antisymm_eqv hlo hhi
  · intro heqv
    exact ⟨RatQ.le_of_eqv heqv, RatQ.le_of_eqv (RatQ.eqv_symm heqv)⟩

theorem checkContains_sound (iv : QInterval) (x : RatQ)
    (h : checkContains iv x = true) : contains iv x :=
  ⟨(RatQ.bleRat_iff iv.lo x).mp (bool_and_left h),
   (RatQ.bleRat_iff x iv.hi).mp (bool_and_right h)⟩

theorem checkContains_complete (iv : QInterval) (x : RatQ)
    (h : contains iv x) : checkContains iv x = true := by
  show (RatQ.bleRat iv.lo x && RatQ.bleRat x iv.hi) = true
  rw [(RatQ.bleRat_iff iv.lo x).mpr h.1, (RatQ.bleRat_iff x iv.hi).mpr h.2]
  rfl

theorem checkContains_iff (iv : QInterval) (x : RatQ) :
    checkContains iv x = true ↔ contains iv x :=
  ⟨checkContains_sound iv x, checkContains_complete iv x⟩

theorem checkSubset_sound (iv1 iv2 : QInterval)
    (h : checkSubset iv1 iv2 = true) : subset iv1 iv2 :=
  ⟨(RatQ.bleRat_iff iv2.lo iv1.lo).mp (bool_and_left h),
   (RatQ.bleRat_iff iv1.hi iv2.hi).mp (bool_and_right h)⟩

theorem checkSubset_complete (iv1 iv2 : QInterval)
    (h : subset iv1 iv2) : checkSubset iv1 iv2 = true := by
  show (RatQ.bleRat iv2.lo iv1.lo && RatQ.bleRat iv1.hi iv2.hi) = true
  rw [(RatQ.bleRat_iff iv2.lo iv1.lo).mpr h.1, (RatQ.bleRat_iff iv1.hi iv2.hi).mpr h.2]
  rfl

theorem checkSubset_iff (iv1 iv2 : QInterval) :
    checkSubset iv1 iv2 = true ↔ subset iv1 iv2 :=
  ⟨checkSubset_sound iv1 iv2, checkSubset_complete iv1 iv2⟩

theorem subset_refl (iv : QInterval) : subset iv iv :=
  ⟨RatQ.le_refl iv.lo, RatQ.le_refl iv.hi⟩

theorem subset_trans {a b c : QInterval} (hab : subset a b) (hbc : subset b c) :
    subset a c :=
  ⟨RatQ.le_trans hbc.1 hab.1, RatQ.le_trans hab.2 hbc.2⟩

theorem contains_of_subset {iv1 iv2 : QInterval} {x : RatQ}
    (hsub : subset iv1 iv2) (hx : contains iv1 x) : contains iv2 x :=
  ⟨RatQ.le_trans hsub.1 hx.1, RatQ.le_trans hx.2 hsub.2⟩

theorem widen_contains {iv : QInterval} {lo' hi' x : RatQ}
    (hlo : RatQ.le lo' iv.lo) (hhi : RatQ.le iv.hi hi') (hx : contains iv x) :
    RatQ.le lo' x ∧ RatQ.le x hi' :=
  ⟨RatQ.le_trans hlo hx.1, RatQ.le_trans hx.2 hhi⟩

theorem widenPad_subset (iv : QInterval) (pad : RatQ) (hpad : RatQ.le RatQ.zero pad) :
    subset iv (widenPad iv pad hpad) :=
  ⟨sub_le_of_nonneg_right hpad, le_add_of_nonneg_right hpad⟩

theorem widenPad_contains (iv : QInterval) (pad : RatQ) (hpad : RatQ.le RatQ.zero pad)
    {x : RatQ} (hx : contains iv x) : contains (widenPad iv pad hpad) x :=
  contains_of_subset (widenPad_subset iv pad hpad) hx

theorem neg_contains {iv : QInterval} {x : RatQ} (hx : contains iv x) :
    contains (neg iv) (RatQ.neg x) :=
  ⟨RatQ.neg_le_neg hx.2, RatQ.neg_le_neg hx.1⟩

theorem add_contains {iv1 iv2 : QInterval} {x y : RatQ}
    (hx : contains iv1 x) (hy : contains iv2 y) :
    contains (add iv1 iv2) (RatQ.add x y) :=
  ⟨RatQ.add_le_add hx.1 hy.1, RatQ.add_le_add hx.2 hy.2⟩

theorem sub_contains {iv1 iv2 : QInterval} {x y : RatQ}
    (hx : contains iv1 x) (hy : contains iv2 y) :
    contains (sub iv1 iv2) (RatQ.sub x y) :=
  add_contains hx (neg_contains hy)

theorem hull_subset_left (iv1 iv2 : QInterval) : subset iv1 (hull iv1 iv2) :=
  ⟨RatQ.minQ_le_left iv1.lo iv2.lo, RatQ.left_le_maxQ iv1.hi iv2.hi⟩

theorem hull_subset_right (iv1 iv2 : QInterval) : subset iv2 (hull iv1 iv2) :=
  ⟨RatQ.minQ_le_right iv1.lo iv2.lo, RatQ.right_le_maxQ iv1.hi iv2.hi⟩

theorem hull_contains_left {iv1 iv2 : QInterval} {x : RatQ} (hx : contains iv1 x) :
    contains (hull iv1 iv2) x :=
  contains_of_subset (hull_subset_left iv1 iv2) hx

theorem hull_contains_right {iv1 iv2 : QInterval} {x : RatQ} (hx : contains iv2 x) :
    contains (hull iv1 iv2) x :=
  contains_of_subset (hull_subset_right iv1 iv2) hx

theorem width_nonneg (iv : QInterval) : RatQ.le RatQ.zero (width iv) := by
  rw [RatQ.zero_le_iff]
  show (0 : Int) ≤ iv.hi.num * (iv.lo.den : Int) + (-iv.lo.num) * (iv.hi.den : Int)
  rw [Int.neg_mul, ← Int.sub_eq_add_neg]
  exact Int.sub_nonneg.mpr iv.valid

end ConstellationCore.RatInterval
