/-
  ReplayBench 03 Baseline (Inline Self-Contained Pure-Init, zero ConstellationCore import):
  Proves the identical witness non-zero and strict rational margin soundness theorem inline.
-/

namespace ReplayBench.Baseline03

structure RatQ where
  num : Int
  den : Nat
  den_pos : 0 < den

def RatQ.zero : RatQ := ⟨0, 1, Nat.zero_lt_one⟩
def RatQ.add (a b : RatQ) : RatQ :=
  ⟨a.num * (b.den : Int) + b.num * (a.den : Int), a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩
def RatQ.le (a b : RatQ) : Prop := a.num * (b.den : Int) ≤ b.num * (a.den : Int)
def RatQ.lt (a b : RatQ) : Prop := a.num * (b.den : Int) < b.num * (a.den : Int)

instance (a b : RatQ) : Decidable (RatQ.le a b) := Int.decLe _ _
instance (a b : RatQ) : Decidable (RatQ.lt a b) := Int.decLt _ _

def checkAll {α : Type} (p : α → Bool) : List α → Bool
  | [] => true
  | x :: xs => p x && checkAll p xs

private theorem and_l {a b : Bool} (h : (a && b) = true) : a = true := by
  cases a with | true => rfl | false => exact Bool.noConfusion h

private theorem and_r {a b : Bool} (h : (a && b) = true) : b = true := by
  cases a with | true => exact h | false => exact Bool.noConfusion h

private theorem checkAll_ok {α : Type} (p : α → Bool) (xs : List α)
    (h : checkAll p xs = true) : ∀ x, x ∈ xs → p x = true := by
  induction xs with
  | nil => intro x hx; cases hx
  | cons hd tl ih =>
    intro x hx
    cases hx with
    | head => exact and_l h
    | tail _ hm => exact ih (and_r h) x hm

private theorem lt_of_lt_le {a b c : RatQ} (hab : RatQ.lt a b) (hbc : RatQ.le b c) : RatQ.lt a c := by
  have hc : (0 : Int) < (c.den : Int) := Int.ofNat_lt.mpr c.den_pos
  have ha : (0 : Int) ≤ (a.den : Int) := Int.natCast_nonneg a.den
  have h1 := Int.mul_lt_mul_of_pos_right hab hc
  have h2 := Int.mul_le_mul_of_nonneg_right hbc ha
  have s1 : a.num * (c.den : Int) * (b.den : Int) = a.num * (b.den : Int) * (c.den : Int) := by
    rw [Int.mul_assoc, Int.mul_comm (c.den : Int) (b.den : Int), ← Int.mul_assoc]
  have s2 : b.num * (a.den : Int) * (c.den : Int) = b.num * (c.den : Int) * (a.den : Int) := by
    rw [Int.mul_assoc, Int.mul_comm (a.den : Int) (c.den : Int), ← Int.mul_assoc]
  have s3 : c.num * (b.den : Int) * (a.den : Int) = c.num * (a.den : Int) * (b.den : Int) := by
    rw [Int.mul_assoc, Int.mul_comm (b.den : Int) (a.den : Int), ← Int.mul_assoc]
  have hcomb : a.num * (c.den : Int) * (b.den : Int) < c.num * (a.den : Int) * (b.den : Int) := by
    rw [s1, ← s3]; exact Int.lt_of_lt_of_le h1 (by rw [s2]; exact h2)
  exact Int.lt_of_mul_lt_mul_right hcomb (Int.natCast_nonneg b.den)

private theorem lt_add_pos (a g : RatQ) (hg : RatQ.lt ReplayBench.Baseline03.RatQ.zero g) :
    RatQ.lt a (ReplayBench.Baseline03.RatQ.add a g) := by
  have hg' : (0 : Int) * (g.den : Int) < g.num * ((1 : Nat) : Int) := hg
  rw [Int.zero_mul, Int.natCast_one, Int.mul_one] at hg'
  show a.num * ((a.den * g.den : Nat) : Int) <
       (a.num * (g.den : Int) + g.num * (a.den : Int)) * (a.den : Int)
  rw [Int.natCast_mul, Int.add_mul]
  have heq : a.num * ((a.den : Int) * (g.den : Int)) = a.num * (g.den : Int) * (a.den : Int) := by
    rw [Int.mul_comm (a.den : Int) (g.den : Int), ← Int.mul_assoc]
  rw [heq]
  have hp : (0 : Int) < g.num * (a.den : Int) * (a.den : Int) :=
    Int.mul_pos (Int.mul_pos hg' (Int.ofNat_lt.mpr a.den_pos)) (Int.ofNat_lt.mpr a.den_pos)
  have hlt := Int.add_lt_add_left hp (a.num * (g.den : Int) * (a.den : Int))
  rw [Int.add_zero] at hlt
  exact hlt

def witnessTable : List Int := [5, -3, 17, -11, 29]
def gapEps : RatQ := ⟨1, 8, by decide⟩
def marginTable : List (RatQ × RatQ) :=
  [(⟨1, 3, by decide⟩, ⟨1, 2, by decide⟩), (⟨2, 5, by decide⟩, ⟨3, 4, by decide⟩)]

theorem consumer_cert_table_sound :
    (∀ x, x ∈ witnessTable → x ≠ 0) ∧
    (∀ pr, pr ∈ marginTable → RatQ.lt pr.1 pr.2) := by
  constructor
  · intro x hx
    exact of_decide_eq_true (checkAll_ok (fun z : Int => decide (z ≠ 0)) witnessTable rfl x hx)
  · intro pr hmem
    have hm : RatQ.le (RatQ.add pr.1 gapEps) pr.2 :=
      of_decide_eq_true (checkAll_ok (fun (p : RatQ × RatQ) => decide (RatQ.le (RatQ.add p.1 gapEps) p.2))
        marginTable rfl pr hmem)
    exact lt_of_lt_le (lt_add_pos pr.1 gapEps (by decide : RatQ.lt RatQ.zero gapEps)) hm

end ReplayBench.Baseline03
