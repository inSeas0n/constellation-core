/-
  ReplayBench 01 Baseline (Inline Self-Contained Pure-Init, zero ConstellationCore import):
  Proves the identical exact rational AM-GM + additive margin theorem from scratch.
-/

namespace ReplayBench.Baseline01

structure RatQ where
  num : Int
  den : Nat
  den_pos : 0 < den

def RatQ.ofInt (n : Int) : RatQ := ⟨n, 1, Nat.zero_lt_one⟩
def RatQ.add (a b : RatQ) : RatQ :=
  ⟨a.num * (b.den : Int) + b.num * (a.den : Int), a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩
def RatQ.mul (a b : RatQ) : RatQ :=
  ⟨a.num * b.num, a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩
def RatQ.sq (a : RatQ) : RatQ := RatQ.mul a a
def RatQ.le (a b : RatQ) : Prop := a.num * (b.den : Int) ≤ b.num * (a.den : Int)

private theorem mul4 (a b c d : Int) : a * b * (c * d) = a * c * (b * d) := by
  rw [Int.mul_assoc, Int.mul_left_comm b c d, ← Int.mul_assoc]

private theorem sq_nonneg (x : Int) : (0 : Int) ≤ x * x := by
  cases x with
  | ofNat n =>
    show (0 : Int) ≤ (n : Int) * (n : Int)
    rw [← Int.natCast_mul]
    exact Int.natCast_nonneg (n * n)
  | negSucc n =>
    have h : Int.negSucc n * Int.negSucc n = (((n + 1) * (n + 1) : Nat) : Int) := rfl
    rw [h]
    exact Int.natCast_nonneg ((n + 1) * (n + 1))

private theorem am_gm_int (a b : Int) : 2 * a * b ≤ a * a + b * b := by
  have hsq : (0 : Int) ≤ (a - b) * (a - b) := sq_nonneg (a - b)
  have h2 : (2 : Int) * a * b = a * b + a * b := by
    have h11 : (2 : Int) = 1 + 1 := rfl
    rw [h11, Int.add_mul, Int.one_mul, Int.add_mul]
  have hexp : (a - b) * (a - b) = a * a + b * b - 2 * a * b := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm b a]
    rw [Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.sub_eq_add_neg]
    rw [Int.neg_add, Int.neg_neg, h2, Int.neg_add]
    rw [Int.add_assoc (a * a) (-(a * b)) (-(a * b) + b * b)]
    rw [Int.add_comm (-(a * b)) (b * b)]
    rw [Int.add_left_comm (-(a * b)) (b * b) (-(a * b))]
    rw [← Int.add_assoc (a * a) (b * b) (-(a * b) + -(a * b))]
  rw [hexp] at hsq
  exact Int.sub_nonneg.mp hsq

private theorem add_le_add_inline {a b c d : RatQ} (hab : RatQ.le a b) (hcd : RatQ.le c d) :
    RatQ.le (RatQ.add a c) (RatQ.add b d) := by
  show (a.num * (c.den : Int) + c.num * (a.den : Int)) * ((b.den * d.den : Nat) : Int) ≤
       (b.num * (d.den : Int) + d.num * (b.den : Int)) * ((a.den * c.den : Nat) : Int)
  rw [Int.natCast_mul, Int.natCast_mul, Int.add_mul, Int.add_mul]
  have h1 : a.num * (c.den : Int) * ((b.den : Int) * (d.den : Int)) ≤
            b.num * (d.den : Int) * ((a.den : Int) * (c.den : Int)) := by
    have hpos := Int.mul_nonneg (Int.natCast_nonneg c.den) (Int.natCast_nonneg d.den)
    have hm := Int.mul_le_mul_of_nonneg_right hab hpos
    rw [mul4 a.num (c.den : Int) (b.den : Int) (d.den : Int),
        mul4 b.num (d.den : Int) (a.den : Int) (c.den : Int),
        Int.mul_comm (d.den : Int) (c.den : Int)]
    exact hm
  have h2 : c.num * (a.den : Int) * ((b.den : Int) * (d.den : Int)) ≤
            d.num * (b.den : Int) * ((a.den : Int) * (c.den : Int)) := by
    have hpos := Int.mul_nonneg (Int.natCast_nonneg a.den) (Int.natCast_nonneg b.den)
    have hm := Int.mul_le_mul_of_nonneg_right hcd hpos
    rw [Int.mul_comm (b.den : Int) (d.den : Int),
        mul4 c.num (a.den : Int) (d.den : Int) (b.den : Int),
        Int.mul_comm (a.den : Int) (c.den : Int),
        mul4 d.num (b.den : Int) (c.den : Int) (a.den : Int),
        Int.mul_comm (b.den : Int) (a.den : Int)]
    exact hm
  exact Int.le_trans (Int.add_le_add_right h1 _) (Int.add_le_add_left h2 _)

private theorem am_gm_inline (a b : RatQ) :
    RatQ.le (ReplayBench.Baseline01.RatQ.mul (ReplayBench.Baseline01.RatQ.ofInt 2) (RatQ.mul a b))
      (ReplayBench.Baseline01.RatQ.add (ReplayBench.Baseline01.RatQ.sq a) (RatQ.sq b)) := by
  show (2 * (a.num * b.num)) * ((a.den * a.den * (b.den * b.den) : Nat) : Int) ≤
       (a.num * a.num * ((b.den * b.den : Nat) : Int) +
        b.num * b.num * ((a.den * a.den : Nat) : Int)) * ((1 * (a.den * b.den) : Nat) : Int)
  have h1 := am_gm_int (a.num * (b.den : Int)) (b.num * (a.den : Int))
  have hpos := Int.mul_nonneg (Int.natCast_nonneg a.den) (Int.natCast_nonneg b.den)
  have h2 := Int.mul_le_mul_of_nonneg_right h1 hpos
  rw [Nat.one_mul, Int.natCast_mul, Int.natCast_mul, Int.natCast_mul,
      Int.natCast_mul]
  rw [mul4 a.num a.num (b.den : Int) (b.den : Int),
      mul4 b.num b.num (a.den : Int) (a.den : Int)]
  have haabb :
      ((a.den : Int) * (a.den : Int)) * ((b.den : Int) * (b.den : Int)) =
      ((b.den : Int) * (a.den : Int)) * ((a.den : Int) * (b.den : Int)) := by
    rw [mul4 (a.den : Int) (a.den : Int) (b.den : Int) (b.den : Int),
        Int.mul_comm (a.den : Int) (b.den : Int)]
  rw [haabb, ← Int.mul_assoc, Int.mul_assoc 2, mul4 a.num b.num (b.den : Int) (a.den : Int),
      ← Int.mul_assoc 2]
  exact h2

theorem consumer_ratq_margin_bound (a b c d : RatQ)
    (hab : RatQ.le a b) (hcd : RatQ.le c d) :
    RatQ.le (RatQ.add a c) (RatQ.add b d) ∧
    RatQ.le (RatQ.mul (RatQ.ofInt 2) (RatQ.mul a b)) (RatQ.add (RatQ.sq a) (RatQ.sq b)) :=
  ⟨add_le_add_inline hab hcd, am_gm_inline a b⟩

end ReplayBench.Baseline01
