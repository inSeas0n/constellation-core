/-
  ConstellationCore.LinAlg — Pillar 2: Fin/Int/RatQ Sums, Dot Products, MatMul & Cauchy-Schwarz
  Pure Init-only Lean 4.37.0 (zero Mathlib, zero Classical.choice, zero sorryAx).
  Axiom ceiling: strictly <= {propext, Quot.sound}.
-/
import ConstellationCore.RatQ

namespace ConstellationCore.LinAlg

open ConstellationCore
open ConstellationCore.RatQ

/-! ### Finite Sums, Vector Operations & Matrix Multiplication -/

def sumFin : {n : Nat} → (Fin n → Int) → Int
  | 0, _ => 0
  | n + 1, f =>
    sumFin (fun i : Fin n => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) +
      f ⟨n, Nat.lt_succ_self n⟩

def sumFinRatQ : {n : Nat} → (Fin n → RatQ) → RatQ
  | 0, _ => RatQ.zero
  | n + 1, f =>
    RatQ.add (sumFinRatQ (fun i : Fin n => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩))
      (f ⟨n, Nat.lt_succ_self n⟩)

def sumInt : List Int → Int
  | [] => 0
  | x :: xs => x + sumInt xs

def vecAdd {n : Nat} (u v : Fin n → Int) : Fin n → Int :=
  fun i => u i + v i

def vecScale {n : Nat} (c : Int) (u : Fin n → Int) : Fin n → Int :=
  fun i => c * u i

def dotInt {n : Nat} (u v : Fin n → Int) : Int :=
  sumFin (fun i => u i * v i)

def normSqInt {n : Nat} (u : Fin n → Int) : Int :=
  dotInt u u

def matMul {m k n : Nat} (A : Fin m → Fin k → Int) (B : Fin k → Fin n → Int) :
    Fin m → Fin n → Int :=
  fun i j => sumFin (fun t => A i t * B t j)

/-- Single-argument structural recursion list dot product (zero `Classical.choice`). -/
def dotIntList : List Int → List Int → Int
  | [], _ => 0
  | a :: as, bs =>
    match bs with
    | [] => 0
    | b :: bs' => a * b + dotIntList as bs'

def normSqIntList (xs : List Int) : Int :=
  dotIntList xs xs

def vecAddList : List Int → List Int → List Int
  | [], _ => []
  | a :: as, bs =>
    match bs with
    | [] => []
    | b :: bs' => (a + b) :: vecAddList as bs'

/-! ### `sumFin` & `sumInt` Algebraic Laws -/

theorem sumInt_append (xs ys : List Int) : sumInt (xs ++ ys) = sumInt xs + sumInt ys := by
  induction xs with
  | nil =>
    show sumInt ys = 0 + sumInt ys
    rw [Int.zero_add]
  | cons x xs ih =>
    show x + sumInt (xs ++ ys) = (x + sumInt xs) + sumInt ys
    rw [ih, Int.add_assoc]

theorem sumFin_congr {n : Nat} {f g : Fin n → Int} (h : ∀ i, f i = g i) :
    sumFin f = sumFin g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show sumFin (fun i : Fin n => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) + f ⟨n, Nat.lt_succ_self n⟩ =
         sumFin (fun i : Fin n => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) + g ⟨n, Nat.lt_succ_self n⟩
    rw [ih (fun i => h ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩), h ⟨n, Nat.lt_succ_self n⟩]

theorem sumFin_add {n : Nat} (f g : Fin n → Int) :
    sumFin (fun i => f i + g i) = sumFin f + sumFin g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show sumFin (fun i : Fin n =>
           f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ + g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) +
         (f ⟨n, Nat.lt_succ_self n⟩ + g ⟨n, Nat.lt_succ_self n⟩) =
         (sumFin (fun i : Fin n => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) + f ⟨n, Nat.lt_succ_self n⟩) +
         (sumFin (fun i : Fin n => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) + g ⟨n, Nat.lt_succ_self n⟩)
    rw [ih]
    rw [Int.add_assoc, Int.add_left_comm (sumFin (fun i : Fin n => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)),
        ← Int.add_assoc, ← Int.add_assoc]

theorem sumFin_sub {n : Nat} (f g : Fin n → Int) :
    sumFin (fun i => f i - g i) = sumFin f - sumFin g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show sumFin (fun i : Fin n =>
           f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ - g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) +
         (f ⟨n, Nat.lt_succ_self n⟩ - g ⟨n, Nat.lt_succ_self n⟩) =
         (sumFin (fun i : Fin n => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) + f ⟨n, Nat.lt_succ_self n⟩) -
         (sumFin (fun i : Fin n => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) + g ⟨n, Nat.lt_succ_self n⟩)
    rw [ih]
    rw [Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.neg_add]
    rw [Int.add_assoc, Int.add_left_comm (-sumFin (fun i : Fin n => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)),
        ← Int.add_assoc, ← Int.add_assoc]

theorem sumFin_mul_left {n : Nat} (c : Int) (f : Fin n → Int) :
    sumFin (fun i => c * f i) = c * sumFin f := by
  induction n with
  | zero =>
    show (0 : Int) = c * 0
    rw [Int.mul_zero]
  | succ n ih =>
    show sumFin (fun i : Fin n => c * f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) +
         c * f ⟨n, Nat.lt_succ_self n⟩ =
         c * (sumFin (fun i : Fin n => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) +
              f ⟨n, Nat.lt_succ_self n⟩)
    rw [ih, Int.mul_add]

theorem sumFin_mul_right {n : Nat} (f : Fin n → Int) (c : Int) :
    sumFin (fun i => f i * c) = sumFin f * c := by
  induction n with
  | zero =>
    show (0 : Int) = 0 * c
    rw [Int.zero_mul]
  | succ n ih =>
    show sumFin (fun i : Fin n => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ * c) +
         f ⟨n, Nat.lt_succ_self n⟩ * c =
         (sumFin (fun i : Fin n => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) +
          f ⟨n, Nat.lt_succ_self n⟩) * c
    rw [ih, Int.add_mul]

theorem sumFin_nonneg {n : Nat} {f : Fin n → Int} (h : ∀ i, (0 : Int) ≤ f i) :
    (0 : Int) ≤ sumFin f := by
  induction n with
  | zero => exact Int.le_refl 0
  | succ n ih =>
    show (0 : Int) ≤ sumFin (fun i : Fin n => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) +
                     f ⟨n, Nat.lt_succ_self n⟩
    have h1 := ih (fun i => h ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
    have h2 := h ⟨n, Nat.lt_succ_self n⟩
    have hadd := int_add_le_add h1 h2
    rw [Int.add_zero] at hadd
    exact hadd

theorem sumFin_le_sum {n : Nat} {f g : Fin n → Int} (h : ∀ i, f i ≤ g i) :
    sumFin f ≤ sumFin g := by
  induction n with
  | zero => exact Int.le_refl 0
  | succ n ih =>
    show sumFin (fun i : Fin n => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) + f ⟨n, Nat.lt_succ_self n⟩ ≤
         sumFin (fun i : Fin n => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) + g ⟨n, Nat.lt_succ_self n⟩
    exact int_add_le_add (ih (fun i => h ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩))
      (h ⟨n, Nat.lt_succ_self n⟩)

theorem sumFin_swap {m n : Nat} (f : Fin m → Fin n → Int) :
    sumFin (fun i => sumFin (fun j => f i j)) =
    sumFin (fun j => sumFin (fun i => f i j)) := by
  induction m with
  | zero =>
    have hzero : ∀ k : Nat, sumFin (fun _ : Fin k => (0 : Int)) = 0 := by
      intro k
      induction k with
      | zero => rfl
      | succ k ihk =>
        show sumFin (fun _ : Fin k => (0 : Int)) + 0 = 0
        rw [ihk, Int.add_zero]
    exact (hzero n).symm
  | succ m ihm =>
    show sumFin (fun i : Fin m => sumFin (fun j => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ j)) +
         sumFin (fun j => f ⟨m, Nat.lt_succ_self m⟩ j) =
         sumFin (fun j =>
           sumFin (fun i : Fin m => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ j) +
           f ⟨m, Nat.lt_succ_self m⟩ j)
    rw [ihm (fun i j => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ j)]
    exact (sumFin_add (fun j => sumFin (fun i : Fin m => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ j))
                      (fun j => f ⟨m, Nat.lt_succ_self m⟩ j)).symm

theorem sumFinRatQ_nonneg {n : Nat} {f : Fin n → RatQ} (h : ∀ i, RatQ.le RatQ.zero (f i)) :
    RatQ.le RatQ.zero (sumFinRatQ f) := by
  induction n with
  | zero => exact RatQ.le_refl RatQ.zero
  | succ n ih =>
    show RatQ.le RatQ.zero
      (RatQ.add (sumFinRatQ (fun i : Fin n => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩))
                (f ⟨n, Nat.lt_succ_self n⟩))
    have h1 := ih (fun i => h ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
    have h2 := h ⟨n, Nat.lt_succ_self n⟩
    exact RatQ.le_trans (RatQ.le_of_eqv (by show (0 : Int) * 1 = (0 * 1 + 0 * 1) * 1; rfl))
      (RatQ.add_le_add h1 h2)

/-- Pointwise equivalence congruence for finite rational sums (`v2.3.0`). -/
theorem sumFinRatQ_congr {n : Nat} {f g : Fin n → RatQ} (h : ∀ i, RatQ.eqv (f i) (g i)) :
    RatQ.eqv (sumFinRatQ f) (sumFinRatQ g) := by
  induction n with
  | zero => exact RatQ.eqv_refl RatQ.zero
  | succ n ih =>
    show RatQ.eqv
      (RatQ.add (sumFinRatQ (fun i : Fin n => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩))
                (f ⟨n, Nat.lt_succ_self n⟩))
      (RatQ.add (sumFinRatQ (fun i : Fin n => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩))
                (g ⟨n, Nat.lt_succ_self n⟩))
    exact RatQ.add_eqv_congr
      (ih (fun i => h ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩))
      (h ⟨n, Nat.lt_succ_self n⟩)

/-- Pointwise order monotonicity for finite rational sums (`v2.3.0`, 3-repo Evergreen E8 canon). -/
theorem sumFinRatQ_le_sum {n : Nat} {f g : Fin n → RatQ} (h : ∀ i, RatQ.le (f i) (g i)) :
    RatQ.le (sumFinRatQ f) (sumFinRatQ g) := by
  induction n with
  | zero => exact RatQ.le_refl RatQ.zero
  | succ n ih =>
    show RatQ.le
      (RatQ.add (sumFinRatQ (fun i : Fin n => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩))
                (f ⟨n, Nat.lt_succ_self n⟩))
      (RatQ.add (sumFinRatQ (fun i : Fin n => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩))
                (g ⟨n, Nat.lt_succ_self n⟩))
    exact RatQ.add_le_add
      (ih (fun i => h ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩))
      (h ⟨n, Nat.lt_succ_self n⟩)

/-- Additivity of finite rational sums modulo `RatQ.eqv` (`v2.3.0`). -/
theorem sumFinRatQ_add_eqv {n : Nat} (f g : Fin n → RatQ) :
    RatQ.eqv (sumFinRatQ (fun i => RatQ.add (f i) (g i)))
             (RatQ.add (sumFinRatQ f) (sumFinRatQ g)) := by
  induction n with
  | zero => exact RatQ.eqv_symm (RatQ.add_zero_eqv RatQ.zero)
  | succ n ih =>
    let sf := sumFinRatQ (fun i : Fin n => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
    let sg := sumFinRatQ (fun i : Fin n => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
    let fl := f ⟨n, Nat.lt_succ_self n⟩
    let gl := g ⟨n, Nat.lt_succ_self n⟩
    have hstep : RatQ.eqv (RatQ.add (sumFinRatQ (fun i : Fin n =>
        RatQ.add (f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) (g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)))
        (RatQ.add fl gl))
      (RatQ.add (RatQ.add sf sg) (RatQ.add fl gl)) :=
      RatQ.add_eqv_congr
        (ih (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) (fun i => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩))
        (RatQ.eqv_refl (RatQ.add fl gl))
    have hrearr : RatQ.eqv (RatQ.add (RatQ.add sf sg) (RatQ.add fl gl))
                           (RatQ.add (RatQ.add sf fl) (RatQ.add sg gl)) :=
      RatQ.eqv_trans (RatQ.add_assoc_eqv sf sg (RatQ.add fl gl))
        (RatQ.eqv_trans
          (RatQ.add_eqv_congr (RatQ.eqv_refl sf)
            (RatQ.eqv_trans (RatQ.eqv_symm (RatQ.add_assoc_eqv sg fl gl))
              (RatQ.eqv_trans
                (RatQ.add_eqv_congr (RatQ.add_comm_eqv sg fl) (RatQ.eqv_refl gl))
                (RatQ.add_assoc_eqv fl sg gl))))
          (RatQ.eqv_symm (RatQ.add_assoc_eqv sf fl (RatQ.add sg gl))))
    exact RatQ.eqv_trans hstep hrearr

/-! ### Inner Product, Norm & Exact Integer Cauchy-Schwarz (Lagrange Double Sum) -/

theorem dotInt_comm {n : Nat} (u v : Fin n → Int) : dotInt u v = dotInt v u :=
  sumFin_congr (fun i => Int.mul_comm (u i) (v i))

theorem dotInt_add_left {n : Nat} (u v w : Fin n → Int) :
    dotInt (vecAdd u v) w = dotInt u w + dotInt v w := by
  show sumFin (fun i => (u i + v i) * w i) = sumFin (fun i => u i * w i) + sumFin (fun i => v i * w i)
  rw [sumFin_congr (fun i => Int.add_mul (u i) (v i) (w i))]
  exact sumFin_add (fun i => u i * w i) (fun i => v i * w i)

theorem dotInt_scale_left {n : Nat} (c : Int) (u v : Fin n → Int) :
    dotInt (vecScale c u) v = c * dotInt u v := by
  show sumFin (fun i => c * u i * v i) = c * sumFin (fun i => u i * v i)
  rw [sumFin_congr (fun i => Int.mul_assoc c (u i) (v i))]
  exact sumFin_mul_left c (fun i => u i * v i)

theorem normSqInt_nonneg {n : Nat} (u : Fin n → Int) : (0 : Int) ≤ normSqInt u :=
  sumFin_nonneg (fun i => int_sq_nonneg (u i))

private theorem lagrange_term_expand (a b c d : Int) :
    (a * d - c * b) * (a * d - c * b) =
    (a * a) * (d * d) + (c * c) * (b * b) - 2 * ((a * b) * (c * d)) := by
  rw [int_sub_sq_expand]
  have h1 : (a * d) * (a * d) = (a * a) * (d * d) := int_mul4 a d a d
  have h2 : (c * b) * (c * b) = (c * c) * (b * b) := int_mul4 c b c b
  have h3 : 2 * (a * d) * (c * b) = 2 * ((a * b) * (c * d)) := by
    rw [Int.mul_assoc 2, Int.mul_comm c b, int_mul4 a d b c, Int.mul_comm d c]
  rw [h1, h2, h3]

theorem lagrange_identity {n : Nat} (u v : Fin n → Int) :
    sumFin (fun i => sumFin (fun j =>
      (u i * v j - u j * v i) * (u i * v j - u j * v i))) =
    2 * (normSqInt u * normSqInt v - dotInt u v * dotInt u v) := by
  have hexp :
      sumFin (fun i => sumFin (fun j =>
        (u i * v j - u j * v i) * (u i * v j - u j * v i))) =
      sumFin (fun i => sumFin (fun j =>
        ((u i * u i) * (v j * v j) + (u j * u j) * (v i * v i)) -
        2 * ((u i * v i) * (u j * v j)))) :=
    sumFin_congr (fun i => sumFin_congr (fun j => lagrange_term_expand (u i) (v i) (u j) (v j)))
  rw [hexp]
  have hsplit1 :
      sumFin (fun i => sumFin (fun j =>
        ((u i * u i) * (v j * v j) + (u j * u j) * (v i * v i)) -
        2 * ((u i * v i) * (u j * v j)))) =
      (sumFin (fun i => sumFin (fun j => (u i * u i) * (v j * v j))) +
       sumFin (fun i => sumFin (fun j => (u j * u j) * (v i * v i)))) -
      sumFin (fun i => sumFin (fun j => 2 * ((u i * v i) * (u j * v j)))) := by
    rw [sumFin_congr (fun i =>
      sumFin_sub (fun j => (u i * u i) * (v j * v j) + (u j * u j) * (v i * v i))
                 (fun j => 2 * ((u i * v i) * (u j * v j))))]
    rw [sumFin_sub]
    rw [sumFin_congr (fun i =>
      sumFin_add (fun j => (u i * u i) * (v j * v j))
                 (fun j => (u j * u j) * (v i * v i)))]
    rw [sumFin_add]
  rw [hsplit1]
  have ht1 : sumFin (fun i => sumFin (fun j => (u i * u i) * (v j * v j))) =
             normSqInt u * normSqInt v := by
    rw [sumFin_congr (fun i => sumFin_mul_left (u i * u i) (fun j => v j * v j))]
    exact sumFin_mul_right (fun i => u i * u i) (normSqInt v)
  have ht2 : sumFin (fun i => sumFin (fun j => (u j * u j) * (v i * v i))) =
             normSqInt u * normSqInt v := by
    rw [sumFin_swap (fun i j => (u j * u j) * (v i * v i))]
    exact ht1
  have ht3 : sumFin (fun i => sumFin (fun j => 2 * ((u i * v i) * (u j * v j)))) =
             2 * (dotInt u v * dotInt u v) := by
    rw [sumFin_congr (fun i => sumFin_mul_left 2 (fun j => (u i * v i) * (u j * v j)))]
    rw [sumFin_mul_left 2]
    rw [sumFin_congr (fun i => sumFin_mul_left (u i * v i) (fun j => u j * v j))]
    rw [sumFin_mul_right (fun i => u i * v i) (sumFin (fun j => u j * v j))]
    rfl
  rw [ht1, ht2, ht3]
  have h2x : normSqInt u * normSqInt v + normSqInt u * normSqInt v =
             2 * (normSqInt u * normSqInt v) := by
    have h11 : (2 : Int) = 1 + 1 := rfl
    rw [h11, Int.add_mul, Int.one_mul]
  rw [h2x, ← Int.mul_sub]

/-- Exact integer Cauchy-Schwarz proved constructively via Lagrange's double sum (`0` choice). -/
theorem cauchy_schwarz_int {n : Nat} (u v : Fin n → Int) :
    dotInt u v * dotInt u v ≤ normSqInt u * normSqInt v := by
  have hnn : (0 : Int) ≤
      sumFin (fun i => sumFin (fun j =>
        (u i * v j - u j * v i) * (u i * v j - u j * v i))) :=
    sumFin_nonneg (fun i => sumFin_nonneg (fun j => int_sq_nonneg _))
  rw [lagrange_identity u v] at hnn
  have h2 : (0 : Int) * 2 ≤ (normSqInt u * normSqInt v - dotInt u v * dotInt u v) * 2 := by
    rw [Int.zero_mul, Int.mul_comm _ 2]
    exact hnn
  have hsub : (0 : Int) ≤ normSqInt u * normSqInt v - dotInt u v * dotInt u v :=
    int_le_of_mul_le_mul_right h2 (by decide : (0 : Int) < 2)
  exact Int.sub_nonneg.mp hsub

theorem matMul_scale_left {m k n : Nat} (c : Int)
    (A : Fin m → Fin k → Int) (B : Fin k → Fin n → Int) :
    ∀ i j, matMul (fun r t => c * A r t) B i j = c * matMul A B i j := by
  intro i j
  show sumFin (fun t => c * A i t * B t j) = c * sumFin (fun t => A i t * B t j)
  rw [sumFin_congr (fun t => Int.mul_assoc c (A i t) (B t j))]
  exact sumFin_mul_left c (fun t => A i t * B t j)

end ConstellationCore.LinAlg
