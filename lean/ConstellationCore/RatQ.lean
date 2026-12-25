/-
  ConstellationCore.RatQ — Pillar 1: Division-Free Ordered Rationals & Int Inequalities
  Pure Init-only Lean 4.37.0 (zero Mathlib, zero Classical.choice, zero sorryAx).
  Axiom ceiling: strictly <= {propext, Quot.sound}.
-/

namespace ConstellationCore

/-- Division-free exact rational `num / den` with constructive positive denominator. -/
structure RatQ where
  num : Int
  den : Nat
  den_pos : 0 < den

namespace RatQ

/-! ### Constructive `Int` Algebra & Order Helpers (Zero `Classical.choice`) -/

theorem int_mul4 (a b c d : Int) : a * b * (c * d) = a * c * (b * d) := by
  rw [Int.mul_assoc, Int.mul_left_comm b c d, ← Int.mul_assoc]

theorem int_mul_mul_mul_comm (a b c d : Int) : a * b * c * d = a * c * b * d := by
  rw [Int.mul_assoc a b c, Int.mul_comm b c, ← Int.mul_assoc a c b]

theorem int_sq_nonneg (x : Int) : (0 : Int) ≤ x * x := by
  cases x with
  | ofNat n =>
    show (0 : Int) ≤ (n : Int) * (n : Int)
    rw [← Int.natCast_mul]
    exact Int.natCast_nonneg (n * n)
  | negSucc n =>
    have h : Int.negSucc n * Int.negSucc n = (((n + 1) * (n + 1) : Nat) : Int) := rfl
    rw [h]
    exact Int.natCast_nonneg ((n + 1) * (n + 1))

theorem int_add_le_add {a b c d : Int} (hab : a ≤ b) (hcd : c ≤ d) : a + c ≤ b + d :=
  Int.le_trans (Int.add_le_add_right hab c) (Int.add_le_add_left hcd b)

theorem int_mul_nonneg {a b : Int} (ha : (0 : Int) ≤ a) (hb : (0 : Int) ≤ b) :
    (0 : Int) ≤ a * b :=
  Int.mul_nonneg ha hb

theorem int_mul_le_mul_of_nonneg_left {a b c : Int} (h : a ≤ b) (hc : (0 : Int) ≤ c) :
    c * a ≤ c * b :=
  Int.mul_le_mul_of_nonneg_left h hc

theorem int_mul_le_mul_of_nonneg_right {a b c : Int} (h : a ≤ b) (hc : (0 : Int) ≤ c) :
    a * c ≤ b * c :=
  Int.mul_le_mul_of_nonneg_right h hc

theorem int_le_of_mul_le_mul_right {a b c : Int} (h : a * c ≤ b * c) (hc : (0 : Int) < c) :
    a ≤ b :=
  Int.le_of_mul_le_mul_right h hc

theorem int_lt_of_mul_lt_mul_right {a b c : Int} (h : a * c < b * c) (hc : (0 : Int) < c) :
    a < b :=
  Int.lt_of_mul_lt_mul_right h (Int.le_of_lt hc)

theorem int_sub_sq_expand (a b : Int) :
    (a - b) * (a - b) = a * a + b * b - 2 * a * b := by
  have h2 : (2 : Int) * a * b = a * b + a * b := by
    have h11 : (2 : Int) = 1 + 1 := rfl
    rw [h11, Int.add_mul, Int.one_mul, Int.add_mul]
  rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm b a]
  rw [Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.sub_eq_add_neg]
  rw [Int.neg_add, Int.neg_neg]
  rw [h2, Int.neg_add]
  rw [Int.add_assoc (a * a) (-(a * b)) (-(a * b) + b * b)]
  rw [Int.add_comm (-(a * b)) (b * b)]
  rw [Int.add_left_comm (-(a * b)) (b * b) (-(a * b))]
  rw [← Int.add_assoc (a * a) (b * b) (-(a * b) + -(a * b))]

theorem int_am_gm (a b : Int) : 2 * a * b ≤ a * a + b * b := by
  have hsq : (0 : Int) ≤ (a - b) * (a - b) := int_sq_nonneg (a - b)
  rw [int_sub_sq_expand] at hsq
  exact Int.sub_nonneg.mp hsq

theorem int_toNat_pos_of_pos {z : Int} (h : (0 : Int) < z) : 0 < z.toNat := by
  cases z with
  | ofNat n => exact Int.ofNat_lt.mp h
  | negSucc n =>
    exact False.elim (Int.not_lt.mpr (Int.le_of_lt (Int.negSucc_lt_zero n)) h)

theorem int_mul_pos {a b : Int} (ha : (0 : Int) < a) (hb : (0 : Int) < b) :
    (0 : Int) < a * b :=
  Int.mul_pos ha hb

/-! ### `RatQ` Constructors, Operations & Relations -/

def ofInt (n : Int) : RatQ := ⟨n, 1, Nat.zero_lt_one⟩

def zero : RatQ := ofInt 0

def one : RatQ := ofInt 1

def neg (a : RatQ) : RatQ := ⟨-a.num, a.den, a.den_pos⟩

def add (a b : RatQ) : RatQ :=
  ⟨a.num * (b.den : Int) + b.num * (a.den : Int), a.den * b.den,
    Nat.mul_pos a.den_pos b.den_pos⟩

def sub (a b : RatQ) : RatQ := add a (neg b)

def mul (a b : RatQ) : RatQ :=
  ⟨a.num * b.num, a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩

def sq (a : RatQ) : RatQ := mul a a

def abs (a : RatQ) : RatQ := ⟨(a.num.natAbs : Int), a.den, a.den_pos⟩

def eqv (a b : RatQ) : Prop := a.num * (b.den : Int) = b.num * (a.den : Int)

def le (a b : RatQ) : Prop := a.num * (b.den : Int) ≤ b.num * (a.den : Int)

def lt (a b : RatQ) : Prop := a.num * (b.den : Int) < b.num * (a.den : Int)

instance instDecidableEqv (a b : RatQ) : Decidable (eqv a b) :=
  Int.decEq (a.num * (b.den : Int)) (b.num * (a.den : Int))

instance instDecidableLe (a b : RatQ) : Decidable (le a b) :=
  Int.decLe (a.num * (b.den : Int)) (b.num * (a.den : Int))

instance instDecidableLt (a b : RatQ) : Decidable (lt a b) :=
  Int.decLt (a.num * (b.den : Int)) (b.num * (a.den : Int))

def beqRat (a b : RatQ) : Bool := decide (eqv a b)

def bleRat (a b : RatQ) : Bool := decide (le a b)

def bltRat (a b : RatQ) : Bool := decide (lt a b)

/-! ### `RatQ` Equivalence, Order & Ring Laws -/

theorem den_int_pos (a : RatQ) : (0 : Int) < (a.den : Int) :=
  Int.ofNat_lt.mpr a.den_pos

theorem den_int_nonneg (a : RatQ) : (0 : Int) ≤ (a.den : Int) :=
  Int.natCast_nonneg a.den

theorem pos_num_of_zero_lt {b : RatQ} (hb : lt zero b) : (0 : Int) < b.num := by
  have h : (0 : Int) * (b.den : Int) < b.num * ((1 : Nat) : Int) := hb
  rw [Int.zero_mul, Int.natCast_one, Int.mul_one] at h
  exact h

/-- Division by a strictly positive rational without any `Classical.choice`. -/
def divPos (a b : RatQ) (hb : lt zero b) : RatQ :=
  ⟨a.num * (b.den : Int), a.den * b.num.toNat,
    Nat.mul_pos a.den_pos (int_toNat_pos_of_pos (pos_num_of_zero_lt hb))⟩

theorem eqv_refl (a : RatQ) : eqv a a := rfl

theorem eqv_symm {a b : RatQ} (h : eqv a b) : eqv b a := h.symm

theorem eqv_trans {a b c : RatQ} (hab : eqv a b) (hbc : eqv b c) : eqv a c := by
  have h1 : a.num * (c.den : Int) * (b.den : Int) = c.num * (a.den : Int) * (b.den : Int) := by
    calc
      a.num * (c.den : Int) * (b.den : Int)
          = a.num * (b.den : Int) * (c.den : Int) := by
            rw [Int.mul_assoc, Int.mul_comm (c.den : Int) (b.den : Int), ← Int.mul_assoc]
      _ = b.num * (a.den : Int) * (c.den : Int) := by rw [hab]
      _ = b.num * (c.den : Int) * (a.den : Int) := by
            rw [Int.mul_assoc, Int.mul_comm (a.den : Int) (c.den : Int), ← Int.mul_assoc]
      _ = c.num * (b.den : Int) * (a.den : Int) := by rw [hbc]
      _ = c.num * (a.den : Int) * (b.den : Int) := by
            rw [Int.mul_assoc, Int.mul_comm (b.den : Int) (a.den : Int), ← Int.mul_assoc]
  have hbne : (b.den : Int) ≠ 0 := Int.ne_of_gt (den_int_pos b)
  exact Int.eq_of_mul_eq_mul_right hbne h1

theorem le_refl (a : RatQ) : le a a := Int.le_refl _

theorem le_of_eqv {a b : RatQ} (h : eqv a b) : le a b := by
  show a.num * (b.den : Int) ≤ b.num * (a.den : Int)
  rw [h]
  exact Int.le_refl _

theorem le_antisymm_eqv {a b : RatQ} (hab : le a b) (hba : le b a) : eqv a b :=
  Int.le_antisymm hab hba

theorem le_trans {a b c : RatQ} (hab : le a b) (hbc : le b c) : le a c := by
  have hcpos : (0 : Int) ≤ (c.den : Int) := den_int_nonneg c
  have hapos : (0 : Int) ≤ (a.den : Int) := den_int_nonneg a
  have h1 : a.num * (b.den : Int) * (c.den : Int) ≤ b.num * (a.den : Int) * (c.den : Int) :=
    int_mul_le_mul_of_nonneg_right hab hcpos
  have h2 : b.num * (c.den : Int) * (a.den : Int) ≤ c.num * (b.den : Int) * (a.den : Int) :=
    int_mul_le_mul_of_nonneg_right hbc hapos
  have hswap1 : a.num * (c.den : Int) * (b.den : Int) = a.num * (b.den : Int) * (c.den : Int) := by
    rw [Int.mul_assoc, Int.mul_comm (c.den : Int) (b.den : Int), ← Int.mul_assoc]
  have hswap2 : b.num * (a.den : Int) * (c.den : Int) = b.num * (c.den : Int) * (a.den : Int) := by
    rw [Int.mul_assoc, Int.mul_comm (a.den : Int) (c.den : Int), ← Int.mul_assoc]
  have hswap3 : c.num * (b.den : Int) * (a.den : Int) = c.num * (a.den : Int) * (b.den : Int) := by
    rw [Int.mul_assoc, Int.mul_comm (b.den : Int) (a.den : Int), ← Int.mul_assoc]
  have hcomb : a.num * (c.den : Int) * (b.den : Int) ≤ c.num * (a.den : Int) * (b.den : Int) := by
    rw [hswap1, ← hswap3]
    exact Int.le_trans h1 (by rw [hswap2]; exact h2)
  exact int_le_of_mul_le_mul_right hcomb (den_int_pos b)

theorem lt_of_lt_of_le {a b c : RatQ} (hab : lt a b) (hbc : le b c) : lt a c := by
  have hcpos : (0 : Int) < (c.den : Int) := den_int_pos c
  have hapos : (0 : Int) ≤ (a.den : Int) := den_int_nonneg a
  have h1 : a.num * (b.den : Int) * (c.den : Int) < b.num * (a.den : Int) * (c.den : Int) :=
    Int.mul_lt_mul_of_pos_right hab hcpos
  have h2 : b.num * (c.den : Int) * (a.den : Int) ≤ c.num * (b.den : Int) * (a.den : Int) :=
    int_mul_le_mul_of_nonneg_right hbc hapos
  have hswap1 : a.num * (c.den : Int) * (b.den : Int) = a.num * (b.den : Int) * (c.den : Int) := by
    rw [Int.mul_assoc, Int.mul_comm (c.den : Int) (b.den : Int), ← Int.mul_assoc]
  have hswap2 : b.num * (a.den : Int) * (c.den : Int) = b.num * (c.den : Int) * (a.den : Int) := by
    rw [Int.mul_assoc, Int.mul_comm (a.den : Int) (c.den : Int), ← Int.mul_assoc]
  have hswap3 : c.num * (b.den : Int) * (a.den : Int) = c.num * (a.den : Int) * (b.den : Int) := by
    rw [Int.mul_assoc, Int.mul_comm (b.den : Int) (a.den : Int), ← Int.mul_assoc]
  have hcomb : a.num * (c.den : Int) * (b.den : Int) < c.num * (a.den : Int) * (b.den : Int) := by
    rw [hswap1, ← hswap3]
    exact Int.lt_of_lt_of_le h1 (by rw [hswap2]; exact h2)
  exact int_lt_of_mul_lt_mul_right hcomb (den_int_pos b)

theorem lt_of_le_of_lt {a b c : RatQ} (hab : le a b) (hbc : lt b c) : lt a c := by
  have hcpos : (0 : Int) ≤ (c.den : Int) := den_int_nonneg c
  have hapos : (0 : Int) < (a.den : Int) := den_int_pos a
  have h1 : a.num * (b.den : Int) * (c.den : Int) ≤ b.num * (a.den : Int) * (c.den : Int) :=
    int_mul_le_mul_of_nonneg_right hab hcpos
  have h2 : b.num * (c.den : Int) * (a.den : Int) < c.num * (b.den : Int) * (a.den : Int) :=
    Int.mul_lt_mul_of_pos_right hbc hapos
  have hswap1 : a.num * (c.den : Int) * (b.den : Int) = a.num * (b.den : Int) * (c.den : Int) := by
    rw [Int.mul_assoc, Int.mul_comm (c.den : Int) (b.den : Int), ← Int.mul_assoc]
  have hswap2 : b.num * (a.den : Int) * (c.den : Int) = b.num * (c.den : Int) * (a.den : Int) := by
    rw [Int.mul_assoc, Int.mul_comm (a.den : Int) (c.den : Int), ← Int.mul_assoc]
  have hswap3 : c.num * (b.den : Int) * (a.den : Int) = c.num * (a.den : Int) * (b.den : Int) := by
    rw [Int.mul_assoc, Int.mul_comm (b.den : Int) (a.den : Int), ← Int.mul_assoc]
  have hcomb : a.num * (c.den : Int) * (b.den : Int) < c.num * (a.den : Int) * (b.den : Int) := by
    rw [hswap1, ← hswap3]
    exact Int.lt_of_le_of_lt h1 (by rw [hswap2]; exact h2)
  exact int_lt_of_mul_lt_mul_right hcomb (den_int_pos b)

theorem zero_le_iff (a : RatQ) : le zero a ↔ (0 : Int) ≤ a.num := by
  constructor
  · intro h
    have h' : (0 : Int) * (a.den : Int) ≤ a.num * ((1 : Nat) : Int) := h
    rw [Int.zero_mul, Int.natCast_one, Int.mul_one] at h'
    exact h'
  · intro h
    show (0 : Int) * (a.den : Int) ≤ a.num * ((1 : Nat) : Int)
    rw [Int.zero_mul, Int.natCast_one, Int.mul_one]
    exact h

theorem add_comm_eqv (a b : RatQ) : eqv (add a b) (add b a) := by
  show (a.num * (b.den : Int) + b.num * (a.den : Int)) * ((b.den * a.den : Nat) : Int) =
       (b.num * (a.den : Int) + a.num * (b.den : Int)) * ((a.den * b.den : Nat) : Int)
  rw [Int.add_comm (a.num * (b.den : Int)), Nat.mul_comm b.den a.den]

theorem mul_comm_eqv (a b : RatQ) : eqv (mul a b) (mul b a) := by
  show (a.num * b.num) * ((b.den * a.den : Nat) : Int) =
       (b.num * a.num) * ((a.den * b.den : Nat) : Int)
  rw [Int.mul_comm a.num b.num, Nat.mul_comm b.den a.den]

theorem add_le_add {a b c d : RatQ} (hab : le a b) (hcd : le c d) :
    le (add a c) (add b d) := by
  show (a.num * (c.den : Int) + c.num * (a.den : Int)) * ((b.den * d.den : Nat) : Int) ≤
       (b.num * (d.den : Int) + d.num * (b.den : Int)) * ((a.den * c.den : Nat) : Int)
  rw [Int.natCast_mul, Int.natCast_mul, Int.add_mul, Int.add_mul]
  have h1 : a.num * (c.den : Int) * ((b.den : Int) * (d.den : Int)) ≤
            b.num * (d.den : Int) * ((a.den : Int) * (c.den : Int)) := by
    have hcdpos : (0 : Int) ≤ (c.den : Int) * (d.den : Int) :=
      int_mul_nonneg (den_int_nonneg c) (den_int_nonneg d)
    have hm := int_mul_le_mul_of_nonneg_right hab hcdpos
    have hlhs : a.num * (c.den : Int) * ((b.den : Int) * (d.den : Int)) =
                a.num * (b.den : Int) * ((c.den : Int) * (d.den : Int)) :=
      int_mul4 a.num (c.den : Int) (b.den : Int) (d.den : Int)
    have hrhs : b.num * (d.den : Int) * ((a.den : Int) * (c.den : Int)) =
                b.num * (a.den : Int) * ((c.den : Int) * (d.den : Int)) := by
      rw [int_mul4 b.num (d.den : Int) (a.den : Int) (c.den : Int),
          Int.mul_comm (d.den : Int) (c.den : Int)]
    rw [hlhs, hrhs]
    exact hm
  have h2 : c.num * (a.den : Int) * ((b.den : Int) * (d.den : Int)) ≤
            d.num * (b.den : Int) * ((a.den : Int) * (c.den : Int)) := by
    have habpos : (0 : Int) ≤ (a.den : Int) * (b.den : Int) :=
      int_mul_nonneg (den_int_nonneg a) (den_int_nonneg b)
    have hm := int_mul_le_mul_of_nonneg_right hcd habpos
    have hlhs : c.num * (a.den : Int) * ((b.den : Int) * (d.den : Int)) =
                c.num * (d.den : Int) * ((a.den : Int) * (b.den : Int)) := by
      rw [Int.mul_comm (b.den : Int) (d.den : Int),
          int_mul4 c.num (a.den : Int) (d.den : Int) (b.den : Int)]
    have hrhs : d.num * (b.den : Int) * ((a.den : Int) * (c.den : Int)) =
                d.num * (c.den : Int) * ((a.den : Int) * (b.den : Int)) := by
      rw [Int.mul_comm (a.den : Int) (c.den : Int),
          int_mul4 d.num (b.den : Int) (c.den : Int) (a.den : Int),
          Int.mul_comm (b.den : Int) (a.den : Int)]
    rw [hlhs, hrhs]
    exact hm
  exact int_add_le_add h1 h2

theorem mul_nonneg {a b : RatQ} (ha : le zero a) (hb : le zero b) : le zero (mul a b) := by
  rw [zero_le_iff] at ha hb ⊢
  exact int_mul_nonneg ha hb

theorem mul_le_mul_of_nonneg_left {a b c : RatQ} (h : le a b) (hc : le zero c) :
    le (mul c a) (mul c b) := by
  have hcnum : (0 : Int) ≤ c.num := (zero_le_iff c).mp hc
  show (c.num * a.num) * ((c.den * b.den : Nat) : Int) ≤
       (c.num * b.num) * ((c.den * a.den : Nat) : Int)
  rw [Int.natCast_mul, Int.natCast_mul]
  have hcf : (0 : Int) ≤ c.num * (c.den : Int) := int_mul_nonneg hcnum (den_int_nonneg c)
  have hm := int_mul_le_mul_of_nonneg_left h hcf
  have hlhs : c.num * a.num * ((c.den : Int) * (b.den : Int)) =
              c.num * (c.den : Int) * (a.num * (b.den : Int)) :=
    int_mul4 c.num a.num (c.den : Int) (b.den : Int)
  have hrhs : c.num * b.num * ((c.den : Int) * (a.den : Int)) =
              c.num * (c.den : Int) * (b.num * (a.den : Int)) :=
    int_mul4 c.num b.num (c.den : Int) (a.den : Int)
  rw [hlhs, hrhs]
  exact hm

theorem mul_le_mul_of_nonneg_right {a b c : RatQ} (h : le a b) (hc : le zero c) :
    le (mul a c) (mul b c) := by
  have hleft := mul_le_mul_of_nonneg_left h hc
  exact le_trans (le_of_eqv (mul_comm_eqv a c))
    (le_trans hleft (le_of_eqv (mul_comm_eqv c b)))

theorem ratq_sq_nonneg (a : RatQ) : le zero (sq a) := by
  rw [zero_le_iff]
  exact int_sq_nonneg a.num

theorem abs_nonneg (a : RatQ) : le zero (abs a) := by
  rw [zero_le_iff]
  exact Int.natCast_nonneg a.num.natAbs

theorem ratq_am_gm (a b : RatQ) :
    le (mul (ofInt 2) (mul a b)) (add (sq a) (sq b)) := by
  show (2 * (a.num * b.num)) * ((a.den * a.den * (b.den * b.den) : Nat) : Int) ≤
       (a.num * a.num * ((b.den * b.den : Nat) : Int) +
        b.num * b.num * ((a.den * a.den : Nat) : Int)) * ((1 * (a.den * b.den) : Nat) : Int)
  have h1 : 2 * (a.num * (b.den : Int)) * (b.num * (a.den : Int)) ≤
            (a.num * (b.den : Int)) * (a.num * (b.den : Int)) +
            (b.num * (a.den : Int)) * (b.num * (a.den : Int)) :=
    int_am_gm (a.num * (b.den : Int)) (b.num * (a.den : Int))
  have hdenpos : (0 : Int) ≤ (a.den : Int) * (b.den : Int) :=
    int_mul_nonneg (den_int_nonneg a) (den_int_nonneg b)
  have h2 := int_mul_le_mul_of_nonneg_right h1 hdenpos
  have hlhs :
      (2 * (a.num * b.num)) * ((a.den * a.den * (b.den * b.den) : Nat) : Int) =
      2 * (a.num * (b.den : Int)) * (b.num * (a.den : Int)) * ((a.den : Int) * (b.den : Int)) := by
    rw [Int.natCast_mul, Int.natCast_mul, Int.natCast_mul]
    have haabb :
        ((a.den : Int) * (a.den : Int)) * ((b.den : Int) * (b.den : Int)) =
        ((b.den : Int) * (a.den : Int)) * ((a.den : Int) * (b.den : Int)) := by
      rw [int_mul4 (a.den : Int) (a.den : Int) (b.den : Int) (b.den : Int),
          Int.mul_comm (a.den : Int) (b.den : Int)]
    rw [haabb, ← Int.mul_assoc]
    have hinner :
        2 * (a.num * b.num) * ((b.den : Int) * (a.den : Int)) =
        2 * (a.num * (b.den : Int)) * (b.num * (a.den : Int)) := by
      rw [Int.mul_assoc 2, int_mul4 a.num b.num (b.den : Int) (a.den : Int), ← Int.mul_assoc 2]
    rw [hinner]
  have hrhs :
      (a.num * a.num * ((b.den * b.den : Nat) : Int) +
       b.num * b.num * ((a.den * a.den : Nat) : Int)) * ((1 * (a.den * b.den) : Nat) : Int) =
      ((a.num * (b.den : Int)) * (a.num * (b.den : Int)) +
       (b.num * (a.den : Int)) * (b.num * (a.den : Int))) * ((a.den : Int) * (b.den : Int)) := by
    rw [Nat.one_mul, Int.natCast_mul, Int.natCast_mul, Int.natCast_mul]
    rw [int_mul4 a.num a.num (b.den : Int) (b.den : Int),
        int_mul4 b.num b.num (a.den : Int) (a.den : Int)]
  rw [hlhs, hrhs]
  exact h2

theorem lt_add_of_pos_right (a gap : RatQ) (hpos : lt zero gap) : lt a (add a gap) := by
  have hgnum : (0 : Int) < gap.num := pos_num_of_zero_lt hpos
  show a.num * ((a.den * gap.den : Nat) : Int) <
       (a.num * (gap.den : Int) + gap.num * (a.den : Int)) * (a.den : Int)
  rw [Int.natCast_mul, Int.add_mul]
  have heq : a.num * ((a.den : Int) * (gap.den : Int)) =
             a.num * (gap.den : Int) * (a.den : Int) := by
    rw [Int.mul_comm (a.den : Int) (gap.den : Int), ← Int.mul_assoc]
  rw [heq]
  have hterm : (0 : Int) < gap.num * (a.den : Int) * (a.den : Int) :=
    int_mul_pos (int_mul_pos hgnum (den_int_pos a)) (den_int_pos a)
  have hlt := Int.add_lt_add_left hterm (a.num * (gap.den : Int) * (a.den : Int))
  rw [Int.add_zero] at hlt
  exact hlt

/-! ### Cross-Repo Constructors, Order Extremes & Boolean Reflection Bridges (`v1.7.0`) -/

private theorem negSucc_not_pos (k : Nat) (h : (0 : Int) < Int.negSucc k) : False :=
  Int.lt_asymm h (Int.negSucc_lt_zero k)

def ofNat (n : Nat) : RatQ := ⟨(n : Int), 1, Nat.zero_lt_one⟩

/-- Constructive bridge constructor for callers holding `d : Int` with `0 < d`. -/
def ofIntDen (n : Int) : (d : Int) → (0 < d) → RatQ
  | Int.ofNat 0, hd => False.elim (Int.lt_irrefl 0 hd)
  | Int.ofNat (k + 1), _ => ⟨n, k + 1, Nat.zero_lt_succ k⟩
  | Int.negSucc k, hd => False.elim (negSucc_not_pos k hd)

/-- Ergonomic positive-denominator rational constructor unifying cross-repo `mkQ` helpers. -/
def mkQ (n : Int) (d : Nat) (hd : 0 < d := by decide) : RatQ :=
  ⟨n, d, hd⟩

/-- Safe GCD-normalizing constructor (`d = 0` or `n = 0` maps deterministically to `zero`).
    Uses decidable divisibility & positivity guards so `mkNorm` stays strictly `<= {propext}`
    with zero `Classical.choice` and zero `Quot.sound`. -/
def mkNorm (n : Int) (d : Nat) : RatQ :=
  if h : 0 < d then
    if n = 0 then zero
    else
      let g := Nat.gcd n.natAbs d
      if hok : 0 < g ∧ n % (g : Int) = 0 ∧ d % g = 0 ∧ 0 < d / g then
        ⟨n / (g : Int), d / g, hok.2.2.2⟩
      else ⟨n, d, h⟩
  else zero

def minQ (a b : RatQ) : RatQ := if bleRat a b then a else b

def maxQ (a b : RatQ) : RatQ := if bleRat a b then b else a

theorem ofIntDen_den_eq (n : Int) : ∀ (d : Int) (hd : 0 < d), ((ofIntDen n d hd).den : Int) = d
  | Int.ofNat 0, hd => False.elim (Int.lt_irrefl 0 hd)
  | Int.ofNat (_ + 1), _ => rfl
  | Int.negSucc k, hd => False.elim (negSucc_not_pos k hd)

theorem mkQ_eqv_ofIntDen (n : Int) (d : Nat) (hd : 0 < d) :
    eqv (mkQ n d hd) (ofIntDen n (d : Int) (Int.ofNat_lt.mpr hd)) := by
  cases d with
  | zero => exact False.elim (Nat.lt_irrefl 0 hd)
  | succ k => rfl

theorem mkNorm_eqv (n : Int) (d : Nat) (hd : 0 < d) :
    eqv (mkNorm n d) ⟨n, d, hd⟩ := by
  unfold mkNorm
  split
  · split
    · rename_i _ hn0
      subst hn0
      show (0 : Int) * (d : Int) = (0 : Int) * ((1 : Nat) : Int)
      rw [Int.zero_mul, Int.zero_mul]
    · dsimp only
      split
      · rename_i _ _ hok
        have hremN : n % ((Nat.gcd n.natAbs d : Nat) : Int) = 0 := hok.2.1
        have hremD : d % Nat.gcd n.natAbs d = 0 := hok.2.2.1
        have hmulD : Nat.gcd n.natAbs d * (d / Nat.gcd n.natAbs d) = d := by
          have hdm := Nat.div_add_mod d (Nat.gcd n.natAbs d)
          rw [hremD, Nat.add_zero] at hdm
          exact hdm
        have hmulN :
            ((Nat.gcd n.natAbs d : Nat) : Int) * (n / ((Nat.gcd n.natAbs d : Nat) : Int)) = n := by
          have hdm := Int.mul_ediv_add_emod n ((Nat.gcd n.natAbs d : Nat) : Int)
          rw [hremN, Int.add_zero] at hdm
          exact hdm
        show (n / ((Nat.gcd n.natAbs d : Nat) : Int)) * (d : Int) =
             n * ((d / Nat.gcd n.natAbs d : Nat) : Int)
        calc
          (n / ((Nat.gcd n.natAbs d : Nat) : Int)) * (d : Int)
              = (n / ((Nat.gcd n.natAbs d : Nat) : Int)) *
                  ((Nat.gcd n.natAbs d * (d / Nat.gcd n.natAbs d) : Nat) : Int) := by
                rw [hmulD]
          _ = (n / ((Nat.gcd n.natAbs d : Nat) : Int)) *
                (((Nat.gcd n.natAbs d : Nat) : Int) * ((d / Nat.gcd n.natAbs d : Nat) : Int)) := by
                rw [Int.natCast_mul]
          _ = (((Nat.gcd n.natAbs d : Nat) : Int) * (n / ((Nat.gcd n.natAbs d : Nat) : Int))) *
                ((d / Nat.gcd n.natAbs d : Nat) : Int) := by
                rw [← Int.mul_assoc, Int.mul_comm (n / ((Nat.gcd n.natAbs d : Nat) : Int))
                  ((Nat.gcd n.natAbs d : Nat) : Int)]
          _ = n * ((d / Nat.gcd n.natAbs d : Nat) : Int) := by
                rw [hmulN]
      · exact eqv_refl ⟨n, d, hd⟩
  · rename_i hnd
    exact False.elim (hnd hd)

theorem le_of_lt {a b : RatQ} (h : lt a b) : le a b :=
  Int.le_of_lt h

theorem neg_le_neg {a b : RatQ} (h : le a b) : le (neg b) (neg a) := by
  show (-b.num) * (a.den : Int) ≤ (-a.num) * (b.den : Int)
  rw [Int.neg_mul, Int.neg_mul]
  exact Int.neg_le_neg h

theorem beqRat_iff (a b : RatQ) : beqRat a b = true ↔ eqv a b :=
  decide_eq_true_iff

theorem bleRat_iff (a b : RatQ) : bleRat a b = true ↔ le a b :=
  decide_eq_true_iff

theorem bltRat_iff (a b : RatQ) : bltRat a b = true ↔ lt a b :=
  decide_eq_true_iff

theorem minQ_le_left (a b : RatQ) : le (minQ a b) a := by
  unfold minQ
  cases h : bleRat a b with
  | true => exact le_refl a
  | false =>
    have hnot : ¬ (a.num * (b.den : Int) ≤ b.num * (a.den : Int)) := by
      intro hle
      have ht : bleRat a b = true := (bleRat_iff a b).mpr hle
      exact Bool.noConfusion (h.symm.trans ht)
    exact Int.le_of_lt (Int.not_le.mp hnot)

theorem minQ_le_right (a b : RatQ) : le (minQ a b) b := by
  unfold minQ
  cases h : bleRat a b with
  | true => exact (bleRat_iff a b).mp h
  | false => exact le_refl b

theorem left_le_maxQ (a b : RatQ) : le a (maxQ a b) := by
  unfold maxQ
  cases h : bleRat a b with
  | true => exact (bleRat_iff a b).mp h
  | false => exact le_refl a

theorem right_le_maxQ (a b : RatQ) : le b (maxQ a b) := by
  unfold maxQ
  cases h : bleRat a b with
  | true => exact le_refl b
  | false =>
    have hnot : ¬ (a.num * (b.den : Int) ≤ b.num * (a.den : Int)) := by
      intro hle
      have ht : bleRat a b = true := (bleRat_iff a b).mpr hle
      exact Bool.noConfusion (h.symm.trans ht)
    exact Int.le_of_lt (Int.not_le.mp hnot)

theorem minQ_le_maxQ (a b : RatQ) : le (minQ a b) (maxQ a b) :=
  le_trans (minQ_le_left a b) (left_le_maxQ a b)

end RatQ

end ConstellationCore
