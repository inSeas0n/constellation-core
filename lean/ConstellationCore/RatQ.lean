/-
  ConstellationCore.RatQ — Pillar 1: Division-Free Ordered Rationals & Int Inequalities
  Pure Init-only Lean 4.37.0 (zero Mathlib, zero Classical.choice, zero Quot.sound, zero sorryAx).
  Axiom ceiling: strictly <= {propext}.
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

/-! ### Constructive Reduction, Halving, Clipping, Division Order, `isqrtNat` & Sublinear Envelopes (`v1.8.0`) -/

/-- Ergonomic GCD-normalizing wrapper over `mkNorm` preventing iterative denominator blowup. -/
def reduce (a : RatQ) : RatQ := mkNorm a.num a.den

theorem reduce_eqv (a : RatQ) : eqv (reduce a) a :=
  mkNorm_eqv a.num a.den a.den_pos

/-- Exact halving `a / 2` without constructing a literal denominator. -/
def half (a : RatQ) : RatQ :=
  ⟨a.num, 2 * a.den, Nat.mul_pos (by decide) a.den_pos⟩

theorem half_nonneg {a : RatQ} (ha : le zero a) : le zero (half a) := by
  rw [zero_le_iff] at ha ⊢
  exact ha

theorem half_add_half_eqv (a : RatQ) : eqv (add (half a) (half a)) a := by
  show (a.num * ((2 * a.den : Nat) : Int) + a.num * ((2 * a.den : Nat) : Int)) * (a.den : Int) =
       a.num * (((2 * a.den) * (2 * a.den) : Nat) : Int)
  rw [Int.natCast_mul, Int.natCast_mul, Int.natCast_mul]
  have h2 : (2 : Int) * (a.den : Int) + (2 : Int) * (a.den : Int) =
      ((2 : Int) * (2 : Int)) * (a.den : Int) := by
    rw [← Int.add_mul]
    rfl
  calc
    (a.num * ((2 : Int) * (a.den : Int)) + a.num * ((2 : Int) * (a.den : Int))) * (a.den : Int)
        = (a.num * ((2 : Int) * (a.den : Int) + (2 : Int) * (a.den : Int))) * (a.den : Int) := by
          rw [← Int.mul_add]
    _ = (a.num * (((2 : Int) * (2 : Int)) * (a.den : Int))) * (a.den : Int) := by
          rw [h2]
    _ = a.num * (((2 : Int) * (2 : Int)) * ((a.den : Int) * (a.den : Int))) := by
          rw [Int.mul_assoc, Int.mul_assoc]
    _ = a.num * (((2 : Int) * (a.den : Int)) * ((2 : Int) * (a.den : Int))) := by
          rw [int_mul4 (2 : Int) (2 : Int) (a.den : Int) (a.den : Int)]

/-- Exact rational clamp `min(hi, max(lo, x))` for bounded scorecasters and action filters. -/
def clip (x lo hi : RatQ) : RatQ := minQ hi (maxQ lo x)

theorem clip_le_hi (x lo hi : RatQ) : le (clip x lo hi) hi :=
  minQ_le_left hi (maxQ lo x)

theorem le_clip_of_le (x : RatQ) {lo hi : RatQ} (hlohi : le lo hi) : le lo (clip x lo hi) := by
  unfold clip minQ
  cases h : bleRat hi (maxQ lo x) with
  | true => exact hlohi
  | false => exact left_le_maxQ lo x

theorem clip_eqv_self {x lo hi : RatQ} (hlo : le lo x) (hhi : le x hi) :
    eqv (clip x lo hi) x := by
  have hmax : maxQ lo x = x := by
    unfold maxQ
    have ht : bleRat lo x = true := (bleRat_iff lo x).mpr hlo
    rw [ht]
    rfl
  unfold clip
  rw [hmax]
  unfold minQ
  cases h : bleRat hi x with
  | true =>
    have hle : le hi x := (bleRat_iff hi x).mp h
    exact Int.le_antisymm hle hhi
  | false => exact eqv_refl x

theorem divPos_nonneg {a b : RatQ} (ha : le zero a) (hb : lt zero b) :
    le zero (divPos a b hb) := by
  rw [zero_le_iff] at ha ⊢
  exact int_mul_nonneg ha (den_int_nonneg b)

theorem divPos_le_iff (a b c : RatQ) (hb : lt zero b) :
    le (divPos a b hb) c ↔ le a (mul c b) := by
  have hbnum : (0 : Int) < b.num := pos_num_of_zero_lt hb
  have hto : (b.num.toNat : Int) = b.num := Int.toNat_of_nonneg (Int.le_of_lt hbnum)
  show (a.num * (b.den : Int)) * (c.den : Int) ≤ c.num * ((a.den * b.num.toNat : Nat) : Int) ↔
       a.num * ((c.den * b.den : Nat) : Int) ≤ (c.num * b.num) * (a.den : Int)
  rw [Int.natCast_mul, Int.natCast_mul, hto]
  have hl : (a.num * (b.den : Int)) * (c.den : Int) = a.num * ((c.den : Int) * (b.den : Int)) := by
    rw [Int.mul_assoc, Int.mul_comm (b.den : Int) (c.den : Int)]
  have hr : c.num * ((a.den : Int) * b.num) = (c.num * b.num) * (a.den : Int) := by
    rw [Int.mul_comm (a.den : Int) b.num, ← Int.mul_assoc]
  rw [hl, hr]

theorem le_divPos_iff (a b c : RatQ) (hb : lt zero b) :
    le c (divPos a b hb) ↔ le (mul c b) a := by
  have hbnum : (0 : Int) < b.num := pos_num_of_zero_lt hb
  have hto : (b.num.toNat : Int) = b.num := Int.toNat_of_nonneg (Int.le_of_lt hbnum)
  show c.num * ((a.den * b.num.toNat : Nat) : Int) ≤ (a.num * (b.den : Int)) * (c.den : Int) ↔
       (c.num * b.num) * (a.den : Int) ≤ a.num * ((c.den * b.den : Nat) : Int)
  rw [Int.natCast_mul, Int.natCast_mul, hto]
  have hl : (a.num * (b.den : Int)) * (c.den : Int) = a.num * ((c.den : Int) * (b.den : Int)) := by
    rw [Int.mul_assoc, Int.mul_comm (b.den : Int) (c.den : Int)]
  have hr : c.num * ((a.den : Int) * b.num) = (c.num * b.num) * (a.den : Int) := by
    rw [Int.mul_comm (a.den : Int) b.num, ← Int.mul_assoc]
  rw [hl, hr]

/-- Tail-recursive `O(√n)` structural-fuel integer square root loop avoiding `Nat.sqrt_le` `Classical.choice` and kernel zeta-expansion blowup. -/
def isqrtLoop : Nat → Nat → Nat → Nat
  | 0, r, _ => r
  | fuel + 1, r, n =>
    if (r + 1) * (r + 1) ≤ n then isqrtLoop fuel (r + 1) n else r

/-- Constructive structural-fuel integer square root starting from `0`. -/
def isqrtAux (fuel n : Nat) : Nat := isqrtLoop fuel 0 n

/-- Constructive zero-axiom floor integer square root `⌊√n⌋`. -/
def isqrtNat (n : Nat) : Nat := isqrtLoop n 0 n

theorem isqrtNat_zero : isqrtNat 0 = 0 := rfl

theorem isqrtNat_one : isqrtNat 1 = 1 := rfl

private theorem isqrtLoop_ge_r : ∀ (fuel r n : Nat), r ≤ isqrtLoop fuel r n
  | 0, r, _ => Nat.le_refl r
  | fuel + 1, r, n => by
    show r ≤ (if (r + 1) * (r + 1) ≤ n then isqrtLoop fuel (r + 1) n else r)
    cases Nat.decLe ((r + 1) * (r + 1)) n with
    | isTrue h =>
      rw [ite_eq_left h]
      exact Nat.le_trans (Nat.le_succ r) (isqrtLoop_ge_r fuel (r + 1) n)
    | isFalse h =>
      rw [ite_eq_right h]
      exact Nat.le_refl r

private theorem isqrtLoop_mono_fuel :
    ∀ (fuel r n : Nat), isqrtLoop fuel r n ≤ isqrtLoop (fuel + 1) r n
  | 0, r, n => isqrtLoop_ge_r 1 r n
  | fuel + 1, r, n => by
    show (if (r + 1) * (r + 1) ≤ n then isqrtLoop fuel (r + 1) n else r) ≤
         (if (r + 1) * (r + 1) ≤ n then isqrtLoop (fuel + 1) (r + 1) n else r)
    cases Nat.decLe ((r + 1) * (r + 1)) n with
    | isTrue h =>
      rw [ite_eq_left h, ite_eq_left h]
      exact isqrtLoop_mono_fuel fuel (r + 1) n
    | isFalse h =>
      rw [ite_eq_right h, ite_eq_right h]
      exact Nat.le_refl r

private theorem isqrtLoop_mono_n :
    ∀ (fuel r n : Nat), isqrtLoop fuel r n ≤ isqrtLoop fuel r (n + 1)
  | 0, r, _ => Nat.le_refl r
  | fuel + 1, r, n => by
    show (if (r + 1) * (r + 1) ≤ n then isqrtLoop fuel (r + 1) n else r) ≤
         (if (r + 1) * (r + 1) ≤ n + 1 then isqrtLoop fuel (r + 1) (n + 1) else r)
    cases Nat.decLe ((r + 1) * (r + 1)) n with
    | isTrue h =>
      have h2 : (r + 1) * (r + 1) ≤ n + 1 := Nat.le_trans h (Nat.le_succ n)
      rw [ite_eq_left h, ite_eq_left h2]
      exact isqrtLoop_mono_n fuel (r + 1) n
    | isFalse h =>
      rw [ite_eq_right h]
      cases Nat.decLe ((r + 1) * (r + 1)) (n + 1) with
      | isTrue h2 =>
        rw [ite_eq_left h2]
        exact Nat.le_trans (Nat.le_succ r) (isqrtLoop_ge_r fuel (r + 1) (n + 1))
      | isFalse h2 =>
        rw [ite_eq_right h2]
        exact Nat.le_refl r

private theorem isqrtLoop_sq_le :
    ∀ (fuel r n : Nat), r * r ≤ n → isqrtLoop fuel r n * isqrtLoop fuel r n ≤ n
  | 0, _, _, hr => hr
  | fuel + 1, r, n, hr => by
    show (if (r + 1) * (r + 1) ≤ n then isqrtLoop fuel (r + 1) n else r) *
         (if (r + 1) * (r + 1) ≤ n then isqrtLoop fuel (r + 1) n else r) ≤ n
    cases Nat.decLe ((r + 1) * (r + 1)) n with
    | isTrue h =>
      rw [ite_eq_left h]
      exact isqrtLoop_sq_le fuel (r + 1) n h
    | isFalse h =>
      rw [ite_eq_right h]
      exact hr

private theorem isqrtLoop_lt_succ_sq :
    ∀ (fuel r n : Nat), n < (r + fuel + 1) * (r + fuel + 1) →
      n < (isqrtLoop fuel r n + 1) * (isqrtLoop fuel r n + 1)
  | 0, _, _, h => h
  | fuel + 1, r, n, h => by
    show n < ((if (r + 1) * (r + 1) ≤ n then isqrtLoop fuel (r + 1) n else r) + 1) *
             ((if (r + 1) * (r + 1) ≤ n then isqrtLoop fuel (r + 1) n else r) + 1)
    cases Nat.decLe ((r + 1) * (r + 1)) n with
    | isTrue hle =>
      rw [ite_eq_left hle]
      have heq : r + 1 + fuel + 1 = r + (fuel + 1) + 1 := by
        rw [Nat.add_assoc r 1 fuel, Nat.add_comm 1 fuel, ← Nat.add_assoc]
      have h' : n < (r + 1 + fuel + 1) * (r + 1 + fuel + 1) := by
        rw [heq]
        exact h
      exact isqrtLoop_lt_succ_sq fuel (r + 1) n h'
    | isFalse hlt =>
      rw [ite_eq_right hlt]
      exact Nat.lt_of_not_le hlt

theorem isqrtAux_step_ge (fuel n : Nat) : isqrtAux fuel n ≤ isqrtAux (fuel + 1) n :=
  isqrtLoop_mono_fuel fuel 0 n

theorem isqrtAux_mono_n (fuel n : Nat) : isqrtAux fuel n ≤ isqrtAux fuel (n + 1) :=
  isqrtLoop_mono_n fuel 0 n

theorem isqrtNat_mono (t : Nat) : isqrtNat t ≤ isqrtNat (t + 1) :=
  Nat.le_trans (isqrtLoop_mono_n t 0 t) (isqrtLoop_mono_fuel t 0 (t + 1))

theorem isqrtAux_sq_le (fuel n : Nat) : isqrtAux fuel n * isqrtAux fuel n ≤ n :=
  isqrtLoop_sq_le fuel 0 n (Nat.zero_le n)

theorem isqrtNat_sq_le (n : Nat) : isqrtNat n * isqrtNat n ≤ n :=
  isqrtLoop_sq_le n 0 n (Nat.zero_le n)

theorem isqrtNat_lt_succ_sq (n : Nat) : n < (isqrtNat n + 1) * (isqrtNat n + 1) := by
  apply isqrtLoop_lt_succ_sq n 0 n
  rw [Nat.zero_add]
  have h1 : n < n + 1 := Nat.lt_succ_self n
  have h2 : n + 1 ≤ (n + 1) * (n + 1) := Nat.le_mul_of_pos_right (n + 1) (Nat.succ_pos n)
  exact Nat.lt_of_lt_of_le h1 h2

/-- Constructive ε-N sublinearity predicate `h(T) / T → 0` for online control & regret bounds. -/
def SublinearGrowth (h : Nat → RatQ) : Prop :=
  ∀ eps : RatQ, lt zero eps →
    ∃ N : Nat, 1 ≤ N ∧ ∀ T : Nat, N ≤ T → le (h T) (mul eps (ofNat T))

def hConst (b : RatQ) (_ : Nat) : RatQ := b

def hSqrtInt (t : Nat) : RatQ := ofNat (isqrtNat t + 1)

def hLog2Int (t : Nat) : RatQ := ofNat (Nat.log2 (t + 1) + 1)

private theorem ofNat_le_eps_mul_T {eps : RatQ} (heps : lt zero eps)
    {k T : Nat} (hkT : k * eps.den ≤ T) :
    le (ofNat k) (mul eps (ofNat T)) := by
  have hnumPos : (0 : Int) < eps.num := pos_num_of_zero_lt heps
  have h1le : (1 : Int) ≤ eps.num := Int.add_one_le_iff.mpr hnumPos
  show (k : Int) * ((eps.den * 1 : Nat) : Int) ≤ (eps.num * (T : Int)) * ((1 : Nat) : Int)
  rw [Nat.mul_one, Int.natCast_one, Int.mul_one]
  have hnat : (k : Int) * (eps.den : Int) ≤ (T : Int) := by
    rw [← Int.natCast_mul]
    exact Int.ofNat_le.mpr hkT
  have hTnn : (0 : Int) ≤ (T : Int) := Int.natCast_nonneg T
  have hmul := int_mul_le_mul_of_nonneg_right h1le hTnn
  rw [Int.one_mul] at hmul
  exact Int.le_trans hnat hmul

private theorem nat_sq_le_pow2_add2 : ∀ m : Nat, m * m ≤ 2 ^ (m + 2)
  | 0 => by decide
  | 1 => by decide
  | 2 => by decide
  | 3 => by decide
  | k + 4 => by
    have ih := nat_sq_le_pow2_add2 (k + 3)
    have h1 : (k + 4) * (k + 4) ≤ 2 * ((k + 3) * (k + 3)) := by
      have hexp : (k + 4) * (k + 4) = (k + 3) * (k + 3) + ((k + 3) + (k + 3) + 1) := by
        show ((k + 3) + 1) * ((k + 3) + 1) = (k + 3) * (k + 3) + ((k + 3) + (k + 3) + 1)
        rw [Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.one_mul]
        simp only [Nat.add_assoc]
      have h1le : 1 ≤ k + 3 := Nat.le_trans (by decide : 1 ≤ 3) (Nat.le_add_left 3 k)
      have h3le : 3 ≤ k + 3 := Nat.le_add_left 3 k
      have htail : (k + 3) + (k + 3) + 1 ≤ (k + 3) * (k + 3) := by
        have ha : (k + 3) + (k + 3) + 1 ≤ (k + 3) + (k + 3) + (k + 3) :=
          Nat.add_le_add_left h1le ((k + 3) + (k + 3))
        have hb : (k + 3) + (k + 3) + (k + 3) = (k + 3) * 3 := by
          rw [Nat.mul_succ, Nat.mul_succ, Nat.mul_one]
        have hc : (k + 3) * 3 ≤ (k + 3) * (k + 3) := Nat.mul_le_mul_left (k + 3) h3le
        exact Nat.le_trans ha (Nat.le_trans (Nat.le_of_eq hb) hc)
      rw [hexp, Nat.two_mul]
      exact Nat.add_le_add_left htail ((k + 3) * (k + 3))
    exact Nat.le_trans h1 (Nat.le_trans (Nat.mul_le_mul_left 2 ih) (by
      rw [Nat.pow_succ, Nat.mul_comm]; exact Nat.le_refl _))

theorem hConst_sublinear {b : RatQ} (hb : le zero b) : SublinearGrowth (hConst b) := by
  intro eps heps
  have hbnn : (0 : Int) ≤ b.num := (zero_le_iff b).mp hb
  let k := b.num.toNat + 1
  refine ⟨k * eps.den + 1, Nat.succ_le_succ (Nat.zero_le _), ?_⟩
  intro T hT
  have hbLeK : le b (ofNat k) := by
    show b.num * ((1 : Nat) : Int) ≤ (k : Int) * (b.den : Int)
    rw [Int.natCast_one, Int.mul_one]
    have hto : (b.num.toNat : Int) = b.num := Int.toNat_of_nonneg hbnn
    have hle1 : b.num ≤ (k : Int) := by
      rw [← hto]
      exact Int.ofNat_le.mpr (Nat.le_succ _)
    have hden1 : (1 : Int) ≤ (b.den : Int) := Int.ofNat_le.mpr b.den_pos
    have hknn : (0 : Int) ≤ (k : Int) := Int.natCast_nonneg k
    have hmul := int_mul_le_mul_of_nonneg_left hden1 hknn
    rw [Int.mul_one] at hmul
    exact Int.le_trans hle1 hmul
  have hkT : k * eps.den ≤ T := Nat.le_trans (Nat.le_succ _) hT
  exact le_trans hbLeK (ofNat_le_eps_mul_T heps hkT)

theorem hSqrtInt_sublinear : SublinearGrowth hSqrtInt := by
  intro eps heps
  let d := eps.den
  let M := 2 * d + 1
  refine ⟨M * M + 1, Nat.succ_le_succ (Nat.zero_le _), ?_⟩
  intro T hT
  unfold hSqrtInt
  apply ofNat_le_eps_mul_T heps
  cases Nat.decLe (isqrtNat T) (2 * d) with
  | isTrue hle =>
    have h1 : (isqrtNat T + 1) * d ≤ M * d := Nat.mul_le_mul_right d (Nat.add_le_add_right hle 1)
    have h2 : d ≤ M := Nat.le_trans (Nat.le_mul_of_pos_left d (by decide)) (Nat.le_succ _)
    have h3 : M * d ≤ M * M := Nat.mul_le_mul_left M h2
    exact Nat.le_trans h1 (Nat.le_trans h3 (Nat.le_trans (Nat.le_succ _) hT))
  | isFalse hnot =>
    have hgt : 2 * d + 1 ≤ isqrtNat T := Nat.lt_of_not_le hnot
    have h2dLe : 2 * d ≤ isqrtNat T := Nat.le_trans (Nat.le_succ _) hgt
    have h1Le : 1 ≤ isqrtNat T := Nat.le_trans (Nat.succ_le_succ (Nat.zero_le _)) hgt
    have hr1 : isqrtNat T + 1 ≤ 2 * isqrtNat T := by
      rw [Nat.two_mul]
      exact Nat.add_le_add_left h1Le (isqrtNat T)
    have hmul1 : (isqrtNat T + 1) * d ≤ (2 * isqrtNat T) * d := Nat.mul_le_mul_right d hr1
    have hmul2 : (2 * isqrtNat T) * d = isqrtNat T * (2 * d) := by
      rw [Nat.mul_comm 2 (isqrtNat T), Nat.mul_assoc]
    have hmul3 : isqrtNat T * (2 * d) ≤ isqrtNat T * isqrtNat T :=
      Nat.mul_le_mul_left (isqrtNat T) h2dLe
    rw [hmul2] at hmul1
    exact Nat.le_trans hmul1 (Nat.le_trans hmul3 (isqrtNat_sq_le T))

theorem hLog2Int_sublinear : SublinearGrowth hLog2Int := by
  intro eps heps
  let d := eps.den
  let M := 8 * d + 8
  refine ⟨M * M + 1, Nat.succ_le_succ (Nat.zero_le _), ?_⟩
  intro T hT
  unfold hLog2Int
  apply ofNat_le_eps_mul_T heps
  let m := Nat.log2 (T + 1)
  cases Nat.decLe m M with
  | isTrue hle =>
    have h1 : (m + 1) * d ≤ (M + 1) * d := Nat.mul_le_mul_right d (Nat.add_le_add_right hle 1)
    have h2 : (M + 1) * d ≤ M * M := by
      have hMd : M * d + d ≤ M * (8 * d) + M * 8 := by
        have ha : M * d ≤ M * (8 * d) :=
          Nat.mul_le_mul_left M (Nat.le_mul_of_pos_left d (by decide))
        have hb : d ≤ M * 8 := Nat.le_trans (Nat.le_mul_of_pos_left d (by decide))
          (Nat.le_trans (Nat.le_add_right (8 * d) 8) (Nat.le_mul_of_pos_right M (by decide)))
        exact Nat.add_le_add ha hb
      rw [Nat.add_mul, Nat.one_mul]
      rw [← Nat.mul_add] at hMd
      exact hMd
    exact Nat.le_trans h1 (Nat.le_trans h2 (Nat.le_trans (Nat.le_succ _) hT))
  | isFalse hnot =>
    have hMle : M ≤ m := Nat.le_trans (Nat.le_succ M) (Nat.lt_of_not_le hnot)
    have hTpos : 1 ≤ T := Nat.le_trans (Nat.succ_le_succ (Nat.zero_le _)) hT
    have hpow : 2 ^ m ≤ T + 1 := (Nat.le_log2 (Nat.succ_ne_zero T)).mp (Nat.le_refl m)
    have hsq : m * m ≤ 2 ^ (m + 2) := nat_sq_le_pow2_add2 m
    have h4pow : 2 ^ (m + 2) = 4 * 2 ^ m := by
      rw [Nat.pow_succ, Nat.pow_succ, Nat.mul_assoc, Nat.mul_comm (2 ^ m) 4]
    have h8T : 4 * (T + 1) ≤ 8 * T := by
      have h2T : T + 1 ≤ 2 * T := by rw [Nat.two_mul]; exact Nat.add_le_add_left hTpos T
      have hmul := Nat.mul_le_mul_left 4 h2T
      rw [← Nat.mul_assoc] at hmul
      exact hmul
    have hmsq : m * m ≤ 8 * T := by
      rw [h4pow] at hsq
      exact Nat.le_trans hsq (Nat.le_trans (Nat.mul_le_mul_left 4 hpow) h8T)
    have h8dLe : 8 * d ≤ 8 * m := by
      have hdM : d ≤ M := Nat.le_trans (Nat.le_mul_of_pos_left d (by decide)) (Nat.le_add_right _ 8)
      exact Nat.mul_le_mul_left 8 (Nat.le_trans hdM hMle)
    have hlhs : 8 * ((m + 1) * d) ≤ m * m := by
      have heq1 : 8 * ((m + 1) * d) = 8 * d * m + 8 * d := by
        rw [Nat.add_mul, Nat.one_mul, Nat.mul_add, Nat.mul_comm m d, ← Nat.mul_assoc]
      have hstep : 8 * d * m + 8 * d ≤ 8 * d * m + 8 * m := Nat.add_le_add_left h8dLe (8 * d * m)
      have heq2 : 8 * d * m + 8 * m = M * m := by
        rw [← Nat.add_mul]
      rw [heq1]
      exact Nat.le_trans hstep (Nat.le_trans (Nat.le_of_eq heq2) (Nat.mul_le_mul_right m hMle))
    have hcomb : 8 * ((m + 1) * d) ≤ 8 * T := Nat.le_trans hlhs hmsq
    exact Nat.le_of_mul_le_mul_left hcomb (by decide)

/-! ### Equivalence-Relation Ring-Hom Laws, Convex Averages & Discrete CBF Margins (`v1.9.0`) -/

/-- Canonical equivalence alias matching cross-repo `equiv` proof motifs. -/
def equiv (a b : RatQ) : Prop := eqv a b

instance instDecidableEquiv (a b : RatQ) : Decidable (equiv a b) :=
  instDecidableEqv a b

theorem equiv_iff_eqv (a b : RatQ) : equiv a b ↔ eqv a b := Iff.rfl

theorem add_zero_eqv (a : RatQ) : eqv (add a zero) a := by
  show (a.num * ((1 : Nat) : Int) + 0 * (a.den : Int)) * (a.den : Int) =
       a.num * ((a.den * 1 : Nat) : Int)
  rw [Int.natCast_one, Int.mul_one, Int.zero_mul, Int.add_zero, Nat.mul_one]

theorem zero_add_eqv (a : RatQ) : eqv (add zero a) a :=
  eqv_trans (add_comm_eqv zero a) (add_zero_eqv a)

theorem add_assoc_eqv (a b c : RatQ) : eqv (add (add a b) c) (add a (add b c)) := by
  show ((a.num * (b.den : Int) + b.num * (a.den : Int)) * (c.den : Int) +
        c.num * ((a.den * b.den : Nat) : Int)) * ((a.den * (b.den * c.den) : Nat) : Int) =
       (a.num * ((b.den * c.den : Nat) : Int) +
        (b.num * (c.den : Int) + c.num * (b.den : Int)) * (a.den : Int)) *
       (((a.den * b.den) * c.den : Nat) : Int)
  have hnum :
      (a.num * (b.den : Int) + b.num * (a.den : Int)) * (c.den : Int) +
        c.num * ((a.den * b.den : Nat) : Int) =
      a.num * ((b.den * c.den : Nat) : Int) +
        (b.num * (c.den : Int) + c.num * (b.den : Int)) * (a.den : Int) := by
    rw [Int.add_mul, Int.add_mul, Int.natCast_mul, Int.natCast_mul]
    have ht1 : a.num * (b.den : Int) * (c.den : Int) = a.num * ((b.den : Int) * (c.den : Int)) :=
      Int.mul_assoc a.num (b.den : Int) (c.den : Int)
    have ht2 : b.num * (a.den : Int) * (c.den : Int) = b.num * (c.den : Int) * (a.den : Int) := by
      rw [Int.mul_assoc, Int.mul_comm (a.den : Int) (c.den : Int), ← Int.mul_assoc]
    have ht3 : c.num * ((a.den : Int) * (b.den : Int)) = c.num * (b.den : Int) * (a.den : Int) := by
      rw [Int.mul_comm (a.den : Int) (b.den : Int), ← Int.mul_assoc]
    rw [ht1, ht2, ht3, Int.add_assoc]
  rw [hnum, Nat.mul_assoc a.den b.den c.den]

theorem add_eqv_congr {a b c d : RatQ} (hab : eqv a b) (hcd : eqv c d) :
    eqv (add a c) (add b d) :=
  le_antisymm_eqv
    (add_le_add (le_of_eqv hab) (le_of_eqv hcd))
    (add_le_add (le_of_eqv (eqv_symm hab)) (le_of_eqv (eqv_symm hcd)))

theorem add_eqv_add {a b c d : RatQ} (hab : eqv a b) (hcd : eqv c d) :
    eqv (add a c) (add b d) :=
  add_eqv_congr hab hcd

theorem le_congr {a b c d : RatQ} (hab : eqv a b) (hcd : eqv c d) (hac : le a c) :
    le b d :=
  le_trans (le_of_eqv (eqv_symm hab)) (le_trans hac (le_of_eqv hcd))

theorem mul_one_eqv (a : RatQ) : eqv (mul a one) a := by
  show (a.num * 1) * (a.den : Int) = a.num * ((a.den * 1 : Nat) : Int)
  rw [Int.mul_one, Nat.mul_one]

theorem one_mul_eqv (a : RatQ) : eqv (mul one a) a :=
  eqv_trans (mul_comm_eqv one a) (mul_one_eqv a)

theorem mul_assoc_eqv (a b c : RatQ) : eqv (mul (mul a b) c) (mul a (mul b c)) := by
  show (a.num * b.num * c.num) * ((a.den * (b.den * c.den) : Nat) : Int) =
       (a.num * (b.num * c.num)) * (((a.den * b.den) * c.den : Nat) : Int)
  rw [Int.mul_assoc a.num b.num c.num, Nat.mul_assoc a.den b.den c.den]

theorem mul_add_eqv (a b c : RatQ) : eqv (mul a (add b c)) (add (mul a b) (mul a c)) := by
  show (a.num * (b.num * (c.den : Int) + c.num * (b.den : Int))) *
         (((a.den * b.den) * (a.den * c.den) : Nat) : Int) =
       ((a.num * b.num) * ((a.den * c.den : Nat) : Int) +
        (a.num * c.num) * ((a.den * b.den : Nat) : Int)) *
         ((a.den * (b.den * c.den) : Nat) : Int)
  have hnum :
      (a.num * b.num) * ((a.den * c.den : Nat) : Int) +
        (a.num * c.num) * ((a.den * b.den : Nat) : Int) =
      (a.den : Int) * (a.num * (b.num * (c.den : Int) + c.num * (b.den : Int))) := by
    rw [Int.natCast_mul, Int.natCast_mul, Int.mul_add, Int.mul_add]
    have ht1 : (a.num * b.num) * ((a.den : Int) * (c.den : Int)) =
               (a.den : Int) * (a.num * (b.num * (c.den : Int))) := by
      rw [Int.mul_assoc a.num b.num ((a.den : Int) * (c.den : Int)),
          Int.mul_left_comm b.num (a.den : Int) (c.den : Int),
          Int.mul_left_comm a.num (a.den : Int) (b.num * (c.den : Int))]
    have ht2 : (a.num * c.num) * ((a.den : Int) * (b.den : Int)) =
               (a.den : Int) * (a.num * (c.num * (b.den : Int))) := by
      rw [Int.mul_assoc a.num c.num ((a.den : Int) * (b.den : Int)),
          Int.mul_left_comm c.num (a.den : Int) (b.den : Int),
          Int.mul_left_comm a.num (a.den : Int) (c.num * (b.den : Int))]
    rw [ht1, ht2]
  have hden : (a.den * b.den) * (a.den * c.den) = a.den * (a.den * (b.den * c.den)) := by
    rw [Nat.mul_assoc a.den b.den (a.den * c.den),
        Nat.mul_left_comm b.den a.den c.den,
        Nat.mul_left_comm a.den a.den (b.den * c.den)]
  rw [hnum, hden, Int.natCast_mul, Int.mul_left_comm, ← Int.mul_assoc]

theorem add_mul_eqv (a b c : RatQ) : eqv (mul (add a b) c) (add (mul a c) (mul b c)) :=
  eqv_trans (mul_comm_eqv (add a b) c)
    (eqv_trans (mul_add_eqv c a b)
      (add_eqv_congr (mul_comm_eqv c a) (mul_comm_eqv c b)))

theorem mul_eqv_congr {a b c d : RatQ} (hab : eqv a b) (hcd : eqv c d) :
    eqv (mul a c) (mul b d) := by
  show (a.num * c.num) * ((b.den * d.den : Nat) : Int) =
       (b.num * d.num) * ((a.den * c.den : Nat) : Int)
  rw [Int.natCast_mul, Int.natCast_mul]
  calc
    a.num * c.num * ((b.den : Int) * (d.den : Int))
        = (a.num * (b.den : Int)) * (c.num * (d.den : Int)) := by
          rw [Int.mul_assoc a.num c.num, Int.mul_left_comm c.num (b.den : Int), ← Int.mul_assoc]
    _ = (b.num * (a.den : Int)) * (d.num * (c.den : Int)) := by rw [hab, hcd]
    _ = b.num * d.num * ((a.den : Int) * (c.den : Int)) := by
          rw [Int.mul_assoc b.num (a.den : Int), Int.mul_left_comm (a.den : Int) d.num, ← Int.mul_assoc]

theorem half_le_half {a b : RatQ} (h : le a b) : le (half a) (half b) := by
  show a.num * ((2 * b.den : Nat) : Int) ≤ b.num * ((2 * a.den : Nat) : Int)
  rw [Int.natCast_mul, Int.natCast_mul, Int.mul_left_comm a.num, Int.mul_left_comm b.num]
  exact int_mul_le_mul_of_nonneg_left h (by decide : (0 : Int) ≤ (2 : Nat))

theorem half_add_self_eqv (a : RatQ) : eqv (half (add a a)) a := by
  show (a.num * (a.den : Int) + a.num * (a.den : Int)) * (a.den : Int) =
       a.num * ((2 * (a.den * a.den) : Nat) : Int)
  rw [Int.natCast_mul, Int.natCast_mul]
  have h2 : a.num * (a.den : Int) + a.num * (a.den : Int) =
      ((2 : Nat) : Int) * (a.num * (a.den : Int)) := by
    show a.num * (a.den : Int) + a.num * (a.den : Int) =
      (1 + 1 : Int) * (a.num * (a.den : Int))
    rw [Int.add_mul, Int.one_mul]
  rw [h2, Int.mul_assoc, Int.mul_assoc a.num (a.den : Int) (a.den : Int),
      Int.mul_left_comm ((2 : Nat) : Int) a.num]

/-- Convex average of two e-values bounded by `b` remains bounded by `b`. -/
theorem eValue_convex_avg_le {e1 e2 b : RatQ} (h1 : le e1 b) (h2 : le e2 b) :
    le (half (add e1 e2)) b :=
  le_trans (half_le_half (add_le_add h1 h2)) (le_of_eqv (half_add_self_eqv b))

/-- Discrete-time CBF forward-invariance step preserving nonnegativity of `h`. -/
theorem cbf_discrete_margin_preserve {hNext hCurr gamma : RatQ}
    (hgamma : le zero gamma) (hCurrNn : le zero hCurr)
    (hstep : le (mul gamma hCurr) hNext) : le zero hNext :=
  le_trans (mul_nonneg hgamma hCurrNn) hstep

/-! ### 8. Cross-Repo `v2.0.0` Multiplicative Congruence, Order Congruence & Positivity Bridges -/

/-- Canonical multiplicative congruence alias matching cross-repo `mul_eqv_mul` motifs. -/
theorem mul_eqv_mul {a b c d : RatQ} (hab : eqv a b) (hcd : eqv c d) :
    eqv (mul a c) (mul b d) :=
  mul_eqv_congr hab hcd

/-- Left order transport across rational equivalence matching cross-repo `le_of_eqv_left` motifs. -/
theorem le_of_eqv_left {a b c : RatQ} (hab : eqv a b) (hac : le a c) : le b c :=
  le_congr hab (eqv_refl c) hac

/-- Right order transport across rational equivalence matching cross-repo `le_of_eqv_right` motifs. -/
theorem le_of_eqv_right {a b c : RatQ} (hbc : eqv b c) (hab : le a b) : le a c :=
  le_congr (eqv_refl a) hbc hab

/-- Strict positivity of rational products matching cross-repo `mul_pos` motifs. -/
theorem mul_pos {a b : RatQ} (ha : lt zero a) (hb : lt zero b) : lt zero (mul a b) := by
  have ha' : (0 : Int) < a.num := pos_num_of_zero_lt ha
  have hb' : (0 : Int) < b.num := pos_num_of_zero_lt hb
  show (0 : Int) * ((a.den * b.den : Nat) : Int) < (a.num * b.num) * ((1 : Nat) : Int)
  rw [Int.zero_mul, Int.natCast_one, Int.mul_one]
  exact int_mul_pos ha' hb'

/-- Canonical square-nonnegativity alias matching cross-repo `sq_nonneg` motifs. -/
theorem sq_nonneg (a : RatQ) : le zero (sq a) :=
  ratq_sq_nonneg a

/-! ### 9. Cross-Repo `v2.2.0` Absorbing-Zero & Strict/Non-Strict Multiplicative Monotonicity -/

/-- Right zero annihilation under rational equivalence (`a * 0 ≈ 0`). -/
theorem mul_zero_eqv (a : RatQ) : eqv (mul a zero) zero := by
  show (a.num * 0) * ((1 : Nat) : Int) = (0 : Int) * ((a.den * 1 : Nat) : Int)
  rw [Int.mul_zero, Int.zero_mul, Int.zero_mul]

/-- Left zero annihilation under rational equivalence (`0 * a ≈ 0`). -/
theorem zero_mul_eqv (a : RatQ) : eqv (mul zero a) zero := by
  show (0 * a.num) * ((1 : Nat) : Int) = (0 : Int) * ((1 * a.den : Nat) : Int)
  rw [Int.zero_mul, Int.zero_mul, Int.zero_mul]

/-- Strict order transport across rational equivalence (`a ≈ b → c ≈ d → a < c → b < d`). -/
theorem lt_congr {a b c d : RatQ} (hab : eqv a b) (hcd : eqv c d) (hac : lt a c) : lt b d :=
  lt_of_le_of_lt (le_of_eqv (eqv_symm hab)) (lt_of_lt_of_le hac (le_of_eqv hcd))

/-- Strict right multiplication monotonicity for strictly positive multipliers (`a < b → 0 < c → a*c < b*c`). -/
theorem mul_lt_mul_of_pos_right {a b c : RatQ} (h : lt a b) (hc : lt zero c) :
    lt (mul a c) (mul b c) := by
  have hcnum : (0 : Int) < c.num := pos_num_of_zero_lt hc
  have hcf : (0 : Int) < c.num * (c.den : Int) := int_mul_pos hcnum (den_int_pos c)
  show (a.num * c.num) * ((b.den * c.den : Nat) : Int) <
       (b.num * c.num) * ((a.den * c.den : Nat) : Int)
  rw [Int.natCast_mul, Int.natCast_mul]
  rw [int_mul4 a.num c.num (b.den : Int) (c.den : Int),
      int_mul4 b.num c.num (a.den : Int) (c.den : Int)]
  exact Int.mul_lt_mul_of_pos_right h hcf

/-- Strict left multiplication monotonicity for strictly positive multipliers (`a < b → 0 < c → c*a < c*b`). -/
theorem mul_lt_mul_of_pos_left {a b c : RatQ} (h : lt a b) (hc : lt zero c) :
    lt (mul c a) (mul c b) := by
  have hcnum : (0 : Int) < c.num := pos_num_of_zero_lt hc
  have hcf : (0 : Int) < c.num * (c.den : Int) := int_mul_pos hcnum (den_int_pos c)
  show (c.num * a.num) * ((c.den * b.den : Nat) : Int) <
       (c.num * b.num) * ((c.den * a.den : Nat) : Int)
  rw [Int.natCast_mul, Int.natCast_mul]
  rw [int_mul4 c.num a.num (c.den : Int) (b.den : Int),
      int_mul4 c.num b.num (c.den : Int) (a.den : Int)]
  exact Int.mul_lt_mul_of_pos_left h hcf

/-- Non-strict right multiplication monotonicity companion for strictly positive multipliers. -/
theorem mul_le_mul_of_pos_right {a b c : RatQ} (h : le a b) (hc : lt zero c) :
    le (mul a c) (mul b c) :=
  mul_le_mul_of_nonneg_right h (le_of_lt hc)

/-- Non-strict left multiplication monotonicity companion for strictly positive multipliers. -/
theorem mul_le_mul_of_pos_left {a b c : RatQ} (h : le a b) (hc : lt zero c) :
    le (mul c a) (mul c b) :=
  mul_le_mul_of_nonneg_left h (le_of_lt hc)

/-- Two-sided non-strict product monotonicity companion (`a ≤ b → c ≤ d → 0 ≤ c → 0 ≤ b → a*c ≤ b*d`). -/
theorem mul_le_mul {a b c d : RatQ} (hab : le a b) (hcd : le c d)
    (hc : le zero c) (hb : le zero b) : le (mul a c) (mul b d) :=
  le_trans (mul_le_mul_of_nonneg_right hab hc) (mul_le_mul_of_nonneg_left hcd hb)

/-- Two-sided strict product monotonicity companion (`a < b → c < d → 0 < c → 0 < b → a*c < b*d`). -/
theorem mul_lt_mul_of_pos {a b c d : RatQ} (hab : lt a b) (hcd : lt c d)
    (hc : lt zero c) (hb : lt zero b) : lt (mul a c) (mul b d) :=
  lt_of_lt_of_le (mul_lt_mul_of_pos_right hab hc) (le_of_lt (mul_lt_mul_of_pos_left hcd hb))

/-- Non-strict right cancellation for strictly positive multipliers (`a*c ≤ b*c → 0 < c → a ≤ b`). -/
theorem le_of_mul_le_mul_of_pos_right {a b c : RatQ} (h : le (mul a c) (mul b c))
    (hc : lt zero c) : le a b := by
  have hcf : (0 : Int) < c.num * (c.den : Int) :=
    int_mul_pos (pos_num_of_zero_lt hc) (den_int_pos c)
  have h' : a.num * (b.den : Int) * (c.num * (c.den : Int)) ≤
            b.num * (a.den : Int) * (c.num * (c.den : Int)) := by
    have hm : (a.num * c.num) * ((b.den * c.den : Nat) : Int) ≤
              (b.num * c.num) * ((a.den * c.den : Nat) : Int) := h
    rw [Int.natCast_mul, Int.natCast_mul,
        int_mul4 a.num c.num (b.den : Int) (c.den : Int),
        int_mul4 b.num c.num (a.den : Int) (c.den : Int)] at hm
    exact hm
  exact int_le_of_mul_le_mul_right h' hcf

/-- Non-strict left cancellation for strictly positive multipliers (`c*a ≤ c*b → 0 < c → a ≤ b`). -/
theorem le_of_mul_le_mul_of_pos_left {a b c : RatQ} (h : le (mul c a) (mul c b))
    (hc : lt zero c) : le a b :=
  le_of_mul_le_mul_of_pos_right (le_congr (mul_comm_eqv c a) (mul_comm_eqv c b) h) hc

/-- Strict right cancellation for strictly positive multipliers (`a*c < b*c → 0 < c → a < b`). -/
theorem lt_of_mul_lt_mul_of_pos_right {a b c : RatQ} (h : lt (mul a c) (mul b c))
    (hc : lt zero c) : lt a b := by
  have hcf : (0 : Int) < c.num * (c.den : Int) :=
    int_mul_pos (pos_num_of_zero_lt hc) (den_int_pos c)
  have h' : a.num * (b.den : Int) * (c.num * (c.den : Int)) <
            b.num * (a.den : Int) * (c.num * (c.den : Int)) := by
    have hm : (a.num * c.num) * ((b.den * c.den : Nat) : Int) <
              (b.num * c.num) * ((a.den * c.den : Nat) : Int) := h
    rw [Int.natCast_mul, Int.natCast_mul,
        int_mul4 a.num c.num (b.den : Int) (c.den : Int),
        int_mul4 b.num c.num (a.den : Int) (c.den : Int)] at hm
    exact hm
  exact int_lt_of_mul_lt_mul_right h' hcf

/-- Strict left cancellation for strictly positive multipliers (`c*a < c*b → 0 < c → a < b`). -/
theorem lt_of_mul_lt_mul_of_pos_left {a b c : RatQ} (h : lt (mul c a) (mul c b))
    (hc : lt zero c) : lt a b :=
  lt_of_mul_lt_mul_of_pos_right (lt_congr (mul_comm_eqv c a) (mul_comm_eqv c b) h) hc

/-! ### 10. Cross-Repo `v2.3.0` Evergreen E8 Canon: `reduceRatQ`, `equiv_trans`, `ratq_le_of_eqv_right` & `not_le_of_lt` -/

/-- Canonical GCD-reduced rational normalization alias (`reduceRatQ`, collision-free with `_root_.reduceRat`). -/
def reduceRatQ (a : RatQ) : RatQ := reduce a

/-- Canonical equivalence preservation for `reduceRatQ` (`reduceRatQ a ≈ a`). -/
theorem reduceRatQ_eqv (a : RatQ) : eqv (reduceRatQ a) a :=
  reduce_eqv a

/-- Nonnegativity preservation under canonical `reduceRatQ` normalization. -/
theorem reduceRatQ_nonneg {a : RatQ} (ha : le zero a) : le zero (reduceRatQ a) :=
  le_of_eqv_right (eqv_symm (reduceRatQ_eqv a)) ha

/-- Transitivity under canonical `equiv` alias (Evergreen E8 `equiv_trans` motif). -/
theorem equiv_trans {a b c : RatQ} (hab : equiv a b) (hbc : equiv b c) : equiv a c :=
  eqv_trans hab hbc

/-- Right order transport matching 2-repo Evergreen E8 `ratq_le_of_eqv_right` argument order. -/
theorem ratq_le_of_eqv_right {a b c : RatQ} (hab : le a b) (hbc : eqv b c) : le a c :=
  le_of_eqv_right hbc hab

/-- Strict order refutes reverse non-strict inequality (`a < b → ¬ (b ≤ a)`), 5-repo canon. -/
theorem not_le_of_lt {a b : RatQ} (h : lt a b) : ¬ le b a :=
  fun hba => Int.lt_irrefl _ (Int.lt_of_lt_of_le h hba)

/-- Constructive converse (`¬ (b ≤ a) → a < b`) with zero `Classical.choice`. -/
theorem lt_of_not_le {a b : RatQ} (h : ¬ le b a) : lt a b :=
  Int.not_le.mp h

end RatQ

end ConstellationCore
