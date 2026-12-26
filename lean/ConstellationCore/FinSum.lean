/-
  ConstellationCore.FinSum — Pillar 14: Zero-Choice Finite Index, Range & List Sums
  Pure Init-only Lean 4.37.0 (zero Mathlib, zero Classical.choice, zero Quot.sound, zero sorryAx).
  Axiom ceiling: strictly <= {propext}.

  Distills cross-repo `finSum`, `sumRange`, `listSum`, and pointwise/scaled order-preservation
  lemmas across Grassmannian, complex-projective, conformal, and control frontier repositories.
-/
import ConstellationCore.LinAlg

namespace ConstellationCore.FinSum

open ConstellationCore
open ConstellationCore.LinAlg

/-! ### 1. Canonical Finite Index, Range & List Summation Definitions -/

/-- Explicit-cardinality finite sum over `Fin n`, unifying cross-repo `finSum` motifs. -/
def finSum (n : Nat) (f : Fin n → Int) : Int :=
  LinAlg.sumFin f

/-- Finite prefix sum `∑_{i=0}^{n-1} f i` over natural indices. -/
def sumRange : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | n + 1, f => sumRange n f + f n

/-- Canonical list sum unifying cross-repo `listSum` motifs with `LinAlg.sumInt`. -/
def listSum (xs : List Int) : Int :=
  LinAlg.sumInt xs

/-- Exhaustive 4-constructor pointwise list inequality (zero wildcards => zero `Classical.choice`). -/
def listLe : List Int → List Int → Prop
  | [], [] => True
  | [], _ :: _ => False
  | _ :: _, [] => False
  | x :: xs, y :: ys => x ≤ y ∧ listLe xs ys

/-! ### 2. `finSum` Algebraic & Order Laws -/

theorem finSum_zero (f : Fin 0 → Int) : finSum 0 f = 0 := rfl

theorem finSum_succ (n : Nat) (f : Fin (n + 1) → Int) :
    finSum (n + 1) f =
      finSum n (fun i : Fin n => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) +
        f ⟨n, Nat.lt_succ_self n⟩ := rfl

theorem finSum_congr {n : Nat} {f g : Fin n → Int} (h : ∀ i, f i = g i) :
    finSum n f = finSum n g :=
  LinAlg.sumFin_congr h

theorem finSum_add {n : Nat} (f g : Fin n → Int) :
    finSum n (fun i => f i + g i) = finSum n f + finSum n g :=
  LinAlg.sumFin_add f g

theorem finSum_sub {n : Nat} (f g : Fin n → Int) :
    finSum n (fun i => f i - g i) = finSum n f - finSum n g :=
  LinAlg.sumFin_sub f g

theorem finSum_scale {n : Nat} (c : Int) (f : Fin n → Int) :
    finSum n (fun i => c * f i) = c * finSum n f :=
  LinAlg.sumFin_mul_left c f

theorem finSum_nonneg {n : Nat} {f : Fin n → Int} (h : ∀ i, (0 : Int) ≤ f i) :
    (0 : Int) ≤ finSum n f :=
  LinAlg.sumFin_nonneg h

theorem finSum_le_of_pointwise {n : Nat} {f g : Fin n → Int} (h : ∀ i, f i ≤ g i) :
    finSum n f ≤ finSum n g :=
  LinAlg.sumFin_le_sum h

theorem finSum_le_mul_card {n : Nat} {f : Fin n → Int} {bound : Int}
    (h : ∀ i, f i ≤ bound) :
    finSum n f ≤ bound * (n : Int) := by
  induction n with
  | zero =>
    show (0 : Int) ≤ bound * ((0 : Nat) : Int)
    rw [Int.natCast_zero, Int.mul_zero]
    exact Int.le_refl 0
  | succ n ih =>
    rw [finSum_succ]
    have hprev := ih (fun i => h ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
    have hlast := h ⟨n, Nat.lt_succ_self n⟩
    have hstep : finSum n (fun i : Fin n => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) +
        f ⟨n, Nat.lt_succ_self n⟩ ≤ bound * (n : Int) + bound :=
      Int.add_le_add hprev hlast
    have hrhs : bound * ((n + 1 : Nat) : Int) = bound * (n : Int) + bound := by
      rw [Int.natCast_succ, Int.mul_add, Int.mul_one]
    rw [hrhs]
    exact hstep

/-! ### 3. `sumRange` Algebraic & Order Laws -/

theorem sumRange_zero (f : Nat → Int) : sumRange 0 f = 0 := rfl

theorem sumRange_succ (n : Nat) (f : Nat → Int) :
    sumRange (n + 1) f = sumRange n f + f n := rfl

theorem sumRange_congr {n : Nat} {f g : Nat → Int} (h : ∀ i, i < n → f i = g i) :
    sumRange n f = sumRange n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [sumRange_succ, sumRange_succ,
        ih (fun i hi => h i (Nat.lt_succ_of_lt hi)),
        h n (Nat.lt_succ_self n)]

theorem sumRange_add (n : Nat) (f g : Nat → Int) :
    sumRange n (fun i => f i + g i) = sumRange n f + sumRange n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [sumRange_succ, sumRange_succ, sumRange_succ, ih]
    rw [Int.add_assoc, Int.add_left_comm (sumRange n g), ← Int.add_assoc, ← Int.add_assoc]

theorem sumRange_scale (n : Nat) (c : Int) (f : Nat → Int) :
    sumRange n (fun i => c * f i) = c * sumRange n f := by
  induction n with
  | zero =>
    show (0 : Int) = c * 0
    rw [Int.mul_zero]
  | succ n ih =>
    rw [sumRange_succ, sumRange_succ, ih, Int.mul_add]

theorem sumRange_nonneg {n : Nat} {f : Nat → Int} (h : ∀ i, i < n → (0 : Int) ≤ f i) :
    (0 : Int) ≤ sumRange n f := by
  induction n with
  | zero => exact Int.le_refl 0
  | succ n ih =>
    rw [sumRange_succ]
    have hsum := Int.add_le_add (ih (fun i hi => h i (Nat.lt_succ_of_lt hi)))
      (h n (Nat.lt_succ_self n))
    rw [Int.add_zero] at hsum
    exact hsum

theorem sumRange_le_of_pointwise {n : Nat} {f g : Nat → Int}
    (h : ∀ i, i < n → f i ≤ g i) :
    sumRange n f ≤ sumRange n g := by
  induction n with
  | zero => exact Int.le_refl 0
  | succ n ih =>
    rw [sumRange_succ, sumRange_succ]
    exact Int.add_le_add (ih (fun i hi => h i (Nat.lt_succ_of_lt hi)))
      (h n (Nat.lt_succ_self n))

/-! ### 4. `listSum` Algebraic & Order Laws -/

theorem listSum_nil : listSum [] = 0 := rfl

theorem listSum_cons (x : Int) (xs : List Int) : listSum (x :: xs) = x + listSum xs := rfl

theorem listSum_append (xs ys : List Int) :
    listSum (xs ++ ys) = listSum xs + listSum ys :=
  LinAlg.sumInt_append xs ys

theorem listSum_scale (c : Int) (xs : List Int) :
    listSum (xs.map (fun x => c * x)) = c * listSum xs := by
  induction xs with
  | nil =>
    show (0 : Int) = c * 0
    rw [Int.mul_zero]
  | cons x xs ih =>
    show c * x + listSum (xs.map (fun y => c * y)) = c * (x + listSum xs)
    rw [ih, Int.mul_add]

theorem listSum_nonneg {xs : List Int} (h : ∀ x, x ∈ xs → (0 : Int) ≤ x) :
    (0 : Int) ≤ listSum xs := by
  induction xs with
  | nil => exact Int.le_refl 0
  | cons x xs ih =>
    rw [listSum_cons]
    have hx : (0 : Int) ≤ x := h x (List.Mem.head xs)
    have hxs : (0 : Int) ≤ listSum xs := ih (fun y hy => h y (List.Mem.tail x hy))
    have hsum := Int.add_le_add hx hxs
    rw [Int.add_zero] at hsum
    exact hsum

theorem listSum_le_of_listLe {xs ys : List Int} (h : listLe xs ys) :
    listSum xs ≤ listSum ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => exact Int.le_refl 0
    | cons _ _ => exact False.elim h
  | cons x xs ih =>
    cases ys with
    | nil => exact False.elim h
    | cons y ys =>
      rw [listSum_cons, listSum_cons]
      exact Int.add_le_add h.1 (ih h.2)

theorem listSum_le_mul_len {xs : List Int} {bound : Int}
    (h : ∀ x, x ∈ xs → x ≤ bound) :
    listSum xs ≤ bound * (xs.length : Int) := by
  induction xs with
  | nil =>
    show (0 : Int) ≤ bound * ((0 : Nat) : Int)
    rw [Int.natCast_zero, Int.mul_zero]
    exact Int.le_refl 0
  | cons x xs ih =>
    rw [listSum_cons]
    have hx : x ≤ bound := h x (List.Mem.head xs)
    have hxs : listSum xs ≤ bound * (xs.length : Int) :=
      ih (fun y hy => h y (List.Mem.tail x hy))
    have hstep : x + listSum xs ≤ bound + bound * (xs.length : Int) :=
      Int.add_le_add hx hxs
    have hrhs : bound * (((x :: xs).length : Nat) : Int) =
        bound + bound * (xs.length : Int) := by
      show bound * ((xs.length + 1 : Nat) : Int) = bound + bound * (xs.length : Int)
      rw [Int.natCast_succ, Int.mul_add, Int.mul_one, Int.add_comm]
    rw [hrhs]
    exact hstep

end ConstellationCore.FinSum
