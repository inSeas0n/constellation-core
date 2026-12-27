/-
  ReplayBench 13 (Inline Baseline WITHOUT ConstellationCore.RatInterval):
  Re-proves ordered rational arithmetic, outward interval enclosures for addition,
  negation, subtraction, symmetric padding, convex hull, width non-negativity, and
  decidable containment checking from raw Lean 4.37.0 Init primitives.
-/

namespace ReplayBench.Baseline13

structure RatQ where
  num : Int
  den : Nat
  den_pos : 0 < den

def RatQ.zero : RatQ := ⟨0, 1, Nat.zero_lt_one⟩
def RatQ.neg (a : RatQ) : RatQ := ⟨-a.num, a.den, a.den_pos⟩
def RatQ.add (a b : RatQ) : RatQ :=
  ⟨a.num * (b.den : Int) + b.num * (a.den : Int), a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩
def RatQ.sub (a b : RatQ) : RatQ := RatQ.add a (RatQ.neg b)
def RatQ.le (a b : RatQ) : Prop := a.num * (b.den : Int) ≤ b.num * (a.den : Int)

instance instDecidableLe (a b : RatQ) : Decidable (RatQ.le a b) :=
  Int.decLe (a.num * (b.den : Int)) (b.num * (a.den : Int))

def RatQ.bleRat (a b : RatQ) : Bool := decide (RatQ.le a b)
def RatQ.minQ (a b : RatQ) : RatQ := if RatQ.bleRat a b then a else b
def RatQ.maxQ (a b : RatQ) : RatQ := if RatQ.bleRat a b then b else a

private theorem int_mul4 (a b c d : Int) : a * b * (c * d) = a * c * (b * d) := by
  rw [Int.mul_assoc, Int.mul_left_comm b c d, ← Int.mul_assoc]

private theorem den_int_pos (a : RatQ) : (0 : Int) < (a.den : Int) :=
  Int.ofNat_lt.mpr a.den_pos

private theorem den_int_nonneg (a : RatQ) : (0 : Int) ≤ (a.den : Int) :=
  Int.natCast_nonneg a.den

private theorem le_refl (a : RatQ) : RatQ.le a a := Int.le_refl _

private theorem le_trans {a b c : RatQ} (hab : RatQ.le a b) (hbc : RatQ.le b c) : RatQ.le a c := by
  have h1 : a.num * (b.den : Int) * (c.den : Int) ≤ b.num * (a.den : Int) * (c.den : Int) :=
    Int.mul_le_mul_of_nonneg_right hab (den_int_nonneg c)
  have h2 : b.num * (c.den : Int) * (a.den : Int) ≤ c.num * (b.den : Int) * (a.den : Int) :=
    Int.mul_le_mul_of_nonneg_right hbc (den_int_nonneg a)
  have hs1 : a.num * (c.den : Int) * (b.den : Int) = a.num * (b.den : Int) * (c.den : Int) := by
    rw [Int.mul_assoc, Int.mul_comm (c.den : Int) (b.den : Int), ← Int.mul_assoc]
  have hs2 : b.num * (a.den : Int) * (c.den : Int) = b.num * (c.den : Int) * (a.den : Int) := by
    rw [Int.mul_assoc, Int.mul_comm (a.den : Int) (c.den : Int), ← Int.mul_assoc]
  have hs3 : c.num * (b.den : Int) * (a.den : Int) = c.num * (a.den : Int) * (b.den : Int) := by
    rw [Int.mul_assoc, Int.mul_comm (b.den : Int) (a.den : Int), ← Int.mul_assoc]
  have hc : a.num * (c.den : Int) * (b.den : Int) ≤ c.num * (a.den : Int) * (b.den : Int) := by
    rw [hs1, ← hs3]
    exact Int.le_trans h1 (by rw [hs2]; exact h2)
  exact Int.le_of_mul_le_mul_right hc (den_int_pos b)

private theorem neg_le_neg {a b : RatQ} (h : RatQ.le a b) : RatQ.le (ReplayBench.Baseline13.RatQ.neg b) (RatQ.neg a) := by
  show (-b.num) * (a.den : Int) ≤ (-a.num) * (b.den : Int)
  rw [Int.neg_mul, Int.neg_mul]
  exact Int.neg_le_neg h

private theorem add_le_add {a b c d : RatQ} (hab : RatQ.le a b) (hcd : RatQ.le c d) :
    RatQ.le (ReplayBench.Baseline13.RatQ.add a c) (RatQ.add b d) := by
  show (a.num * (c.den : Int) + c.num * (a.den : Int)) * ((b.den * d.den : Nat) : Int) ≤
       (b.num * (d.den : Int) + d.num * (b.den : Int)) * ((a.den * c.den : Nat) : Int)
  rw [Int.natCast_mul, Int.natCast_mul, Int.add_mul, Int.add_mul]
  have h1 : a.num * (c.den : Int) * ((b.den : Int) * (d.den : Int)) ≤
            b.num * (d.den : Int) * ((a.den : Int) * (c.den : Int)) := by
    have hm := Int.mul_le_mul_of_nonneg_right hab (Int.mul_nonneg (den_int_nonneg c) (den_int_nonneg d))
    rw [int_mul4 a.num (c.den : Int) (b.den : Int) (d.den : Int),
        int_mul4 b.num (d.den : Int) (a.den : Int) (c.den : Int),
        Int.mul_comm (d.den : Int) (c.den : Int)]
    exact hm
  have h2 : c.num * (a.den : Int) * ((b.den : Int) * (d.den : Int)) ≤
            d.num * (b.den : Int) * ((a.den : Int) * (c.den : Int)) := by
    have hm := Int.mul_le_mul_of_nonneg_right hcd (Int.mul_nonneg (den_int_nonneg a) (den_int_nonneg b))
    rw [Int.mul_comm (b.den : Int) (d.den : Int),
        int_mul4 c.num (a.den : Int) (d.den : Int) (b.den : Int),
        Int.mul_comm (a.den : Int) (c.den : Int),
        int_mul4 d.num (b.den : Int) (c.den : Int) (a.den : Int),
        Int.mul_comm (b.den : Int) (a.den : Int)]
    exact hm
  exact Int.le_trans (Int.add_le_add_right h1 _) (Int.add_le_add_left h2 _)

private theorem zero_le_num {p : RatQ} (hp : RatQ.le ReplayBench.Baseline13.RatQ.zero p) : (0 : Int) ≤ p.num := by
  have h' : (0 : Int) * (p.den : Int) ≤ p.num * ((1 : Nat) : Int) := hp
  rw [Int.zero_mul, Int.natCast_one, Int.mul_one] at h'
  exact h'

private theorem le_add_nonneg {a p : RatQ} (hp : RatQ.le RatQ.zero p) : RatQ.le a (RatQ.add a p) := by
  show a.num * ((a.den * p.den : Nat) : Int) ≤
       (a.num * (p.den : Int) + p.num * (a.den : Int)) * (a.den : Int)
  rw [Int.natCast_mul, Int.add_mul]
  have heq : a.num * ((a.den : Int) * (p.den : Int)) = a.num * (p.den : Int) * (a.den : Int) := by
    rw [Int.mul_comm (a.den : Int) (p.den : Int), ← Int.mul_assoc]
  rw [heq]
  have hterm : (0 : Int) ≤ p.num * (a.den : Int) * (a.den : Int) :=
    Int.mul_nonneg (Int.mul_nonneg (zero_le_num hp) (den_int_nonneg a)) (den_int_nonneg a)
  have hle := Int.add_le_add_left hterm (a.num * (p.den : Int) * (a.den : Int))
  rw [Int.add_zero] at hle
  exact hle

private theorem sub_le_nonneg {a p : RatQ} (hp : RatQ.le RatQ.zero p) : RatQ.le (ReplayBench.Baseline13.RatQ.sub a p) a := by
  show (a.num * (p.den : Int) + (-p.num) * (a.den : Int)) * (a.den : Int) ≤
       a.num * ((a.den * p.den : Nat) : Int)
  rw [Int.natCast_mul, Int.add_mul]
  have heq : a.num * ((a.den : Int) * (p.den : Int)) = a.num * (p.den : Int) * (a.den : Int) := by
    rw [Int.mul_comm (a.den : Int) (p.den : Int), ← Int.mul_assoc]
  rw [heq]
  have hpos : (0 : Int) ≤ p.num * (a.den : Int) * (a.den : Int) :=
    Int.mul_nonneg (Int.mul_nonneg (zero_le_num hp) (den_int_nonneg a)) (den_int_nonneg a)
  have hneg : (-p.num) * (a.den : Int) * (a.den : Int) ≤ 0 := by
    rw [Int.neg_mul, Int.neg_mul]
    exact Int.neg_le_neg hpos
  have hle := Int.add_le_add_left hneg (a.num * (p.den : Int) * (a.den : Int))
  rw [Int.add_zero] at hle
  exact hle

private theorem bleRat_iff (a b : RatQ) : ReplayBench.Baseline13.RatQ.bleRat a b = true ↔ RatQ.le a b :=
  decide_eq_true_iff

private theorem minQ_le_left (a b : RatQ) : RatQ.le (ReplayBench.Baseline13.RatQ.minQ a b) a := by
  unfold RatQ.minQ
  cases h : RatQ.bleRat a b with
  | true => exact le_refl a
  | false =>
    have hnot : ¬ (a.num * (b.den : Int) ≤ b.num * (a.den : Int)) := by
      intro hle
      exact Bool.noConfusion (h.symm.trans ((bleRat_iff a b).mpr hle))
    exact Int.le_of_lt (Int.not_le.mp hnot)

private theorem minQ_le_right (a b : RatQ) : RatQ.le (RatQ.minQ a b) b := by
  unfold RatQ.minQ
  cases h : RatQ.bleRat a b with
  | true => exact (bleRat_iff a b).mp h
  | false => exact le_refl b

private theorem left_le_maxQ (a b : RatQ) : RatQ.le a (ReplayBench.Baseline13.RatQ.maxQ a b) := by
  unfold RatQ.maxQ
  cases h : RatQ.bleRat a b with
  | true => exact (bleRat_iff a b).mp h
  | false => exact le_refl a

private theorem right_le_maxQ (a b : RatQ) : RatQ.le b (RatQ.maxQ a b) := by
  unfold RatQ.maxQ
  cases h : RatQ.bleRat a b with
  | true => exact le_refl b
  | false =>
    have hnot : ¬ (a.num * (b.den : Int) ≤ b.num * (a.den : Int)) := by
      intro hle
      exact Bool.noConfusion (h.symm.trans ((bleRat_iff a b).mpr hle))
    exact Int.le_of_lt (Int.not_le.mp hnot)

structure QInterval where
  lo : RatQ
  hi : RatQ
  valid : RatQ.le lo hi

def contains (iv : QInterval) (x : RatQ) : Prop := RatQ.le iv.lo x ∧ RatQ.le x iv.hi
def checkContains (iv : QInterval) (x : RatQ) : Bool := RatQ.bleRat iv.lo x && RatQ.bleRat x iv.hi
def width (iv : QInterval) : RatQ := RatQ.sub iv.hi iv.lo
def negIv (iv : QInterval) : QInterval := ⟨RatQ.neg iv.hi, RatQ.neg iv.lo, neg_le_neg iv.valid⟩
def addIv (iv1 iv2 : QInterval) : QInterval := ⟨RatQ.add iv1.lo iv2.lo, RatQ.add iv1.hi iv2.hi, add_le_add iv1.valid iv2.valid⟩
def subIv (iv1 iv2 : QInterval) : QInterval := addIv iv1 (negIv iv2)
def widenPad (iv : QInterval) (pad : RatQ) (hpad : RatQ.le RatQ.zero pad) : QInterval :=
  ⟨RatQ.sub iv.lo pad, RatQ.add iv.hi pad, le_trans (sub_le_nonneg hpad) (le_trans iv.valid (le_add_nonneg hpad))⟩
def hull (iv1 iv2 : QInterval) : QInterval :=
  ⟨RatQ.minQ iv1.lo iv2.lo, RatQ.maxQ iv1.hi iv2.hi,
    le_trans (minQ_le_left iv1.lo iv2.lo) (le_trans iv1.valid (left_le_maxQ iv1.hi iv2.hi))⟩

private theorem bool_and_left {a b : Bool} (h : (a && b) = true) : a = true := by
  cases a with
  | true => rfl
  | false => exact Bool.noConfusion h

private theorem bool_and_right {a b : Bool} (h : (a && b) = true) : b = true := by
  cases a with
  | true => exact h
  | false => exact Bool.noConfusion h

theorem baseline_outward_interval_enclosure
    (iv1 iv2 : QInterval) (pad x y : RatQ)
    (hpad : RatQ.le RatQ.zero pad)
    (hx : checkContains iv1 x = true)
    (hy : checkContains iv2 y = true) :
    contains (widenPad (addIv iv1 iv2) pad hpad) (RatQ.add x y) ∧
    contains (subIv iv1 iv2) (RatQ.sub x y) ∧
    contains (hull iv1 iv2) x ∧
    contains (hull iv1 iv2) y ∧
    RatQ.le RatQ.zero (width (hull iv1 iv2)) := by
  have hx' : contains iv1 x :=
    ⟨(bleRat_iff iv1.lo x).mp (bool_and_left hx), (bleRat_iff x iv1.hi).mp (bool_and_right hx)⟩
  have hy' : contains iv2 y :=
    ⟨(bleRat_iff iv2.lo y).mp (bool_and_left hy), (bleRat_iff y iv2.hi).mp (bool_and_right hy)⟩
  have hadd : contains (addIv iv1 iv2) (RatQ.add x y) :=
    ⟨add_le_add hx'.1 hy'.1, add_le_add hx'.2 hy'.2⟩
  have hwiden : contains (widenPad (addIv iv1 iv2) pad hpad) (RatQ.add x y) :=
    ⟨le_trans (sub_le_nonneg hpad) hadd.1, le_trans hadd.2 (le_add_nonneg hpad)⟩
  have hsub : contains (subIv iv1 iv2) (RatQ.sub x y) :=
    ⟨add_le_add hx'.1 (neg_le_neg hy'.2), add_le_add hx'.2 (neg_le_neg hy'.1)⟩
  have hh1 : contains (hull iv1 iv2) x :=
    ⟨le_trans (minQ_le_left iv1.lo iv2.lo) hx'.1, le_trans hx'.2 (left_le_maxQ iv1.hi iv2.hi)⟩
  have hh2 : contains (hull iv1 iv2) y :=
    ⟨le_trans (minQ_le_right iv1.lo iv2.lo) hy'.1, le_trans hy'.2 (right_le_maxQ iv1.hi iv2.hi)⟩
  have hw : RatQ.le RatQ.zero (width (hull iv1 iv2)) := by
    show (0 : Int) * (((hull iv1 iv2).hi.den * (hull iv1 iv2).lo.den : Nat) : Int) ≤
         ((hull iv1 iv2).hi.num * ((hull iv1 iv2).lo.den : Int) +
          (-(hull iv1 iv2).lo.num) * ((hull iv1 iv2).hi.den : Int)) * ((1 : Nat) : Int)
    rw [Int.zero_mul, Int.natCast_one, Int.mul_one, Int.neg_mul, ← Int.sub_eq_add_neg]
    exact Int.sub_nonneg.mpr (hull iv1 iv2).valid
  exact ⟨hwiden, hsub, hh1, hh2, hw⟩

end ReplayBench.Baseline13
