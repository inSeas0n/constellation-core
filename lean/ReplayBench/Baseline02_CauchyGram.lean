/-
  ReplayBench 02 Baseline (Inline Self-Contained Pure-Init, zero ConstellationCore import):
  Proves the identical 2x2 Gram determinant non-negativity theorem from scratch.
-/

namespace ReplayBench.Baseline02

def sumFin : {n : Nat} → (Fin n → Int) → Int
  | 0, _ => 0
  | n + 1, f =>
    sumFin (fun i : Fin n => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) +
      f ⟨n, Nat.lt_succ_self n⟩

def dotInt {n : Nat} (u v : Fin n → Int) : Int := sumFin (fun i => u i * v i)
def normSqInt {n : Nat} (u : Fin n → Int) : Int := dotInt u u

private theorem mul4 (a b c d : Int) : a * b * (c * d) = a * c * (b * d) := by
  rw [Int.mul_assoc, Int.mul_left_comm b c d, ← Int.mul_assoc]

private theorem sq_nn (x : Int) : (0 : Int) ≤ x * x := by
  cases x with
  | ofNat n =>
    show (0 : Int) ≤ (n : Int) * (n : Int)
    rw [← Int.natCast_mul]
    exact Int.natCast_nonneg (n * n)
  | negSucc n =>
    have h : Int.negSucc n * Int.negSucc n = (((n + 1) * (n + 1) : Nat) : Int) := rfl
    rw [h]
    exact Int.natCast_nonneg ((n + 1) * (n + 1))

private theorem sum_congr {n : Nat} {f g : Fin n → Int} (h : ∀ i, f i = g i) :
    sumFin f = sumFin g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show sumFin (fun i : Fin n => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) + f ⟨n, Nat.lt_succ_self n⟩ =
         sumFin (fun i : Fin n => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) + g ⟨n, Nat.lt_succ_self n⟩
    rw [ih (fun i => h ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩), h ⟨n, Nat.lt_succ_self n⟩]

private theorem sum_add {n : Nat} (f g : Fin n → Int) :
    sumFin (fun i => f i + g i) = sumFin f + sumFin g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show sumFin (fun i : Fin n => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ + g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) +
         (f ⟨n, Nat.lt_succ_self n⟩ + g ⟨n, Nat.lt_succ_self n⟩) =
         (sumFin (fun i : Fin n => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) + f ⟨n, Nat.lt_succ_self n⟩) +
         (sumFin (fun i : Fin n => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) + g ⟨n, Nat.lt_succ_self n⟩)
    rw [ih, Int.add_assoc, Int.add_left_comm (sumFin (fun i : Fin n => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)),
        ← Int.add_assoc, ← Int.add_assoc]

private theorem sum_sub {n : Nat} (f g : Fin n → Int) :
    sumFin (fun i => f i - g i) = sumFin f - sumFin g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show sumFin (fun i : Fin n => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ - g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) +
         (f ⟨n, Nat.lt_succ_self n⟩ - g ⟨n, Nat.lt_succ_self n⟩) =
         (sumFin (fun i : Fin n => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) + f ⟨n, Nat.lt_succ_self n⟩) -
         (sumFin (fun i : Fin n => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) + g ⟨n, Nat.lt_succ_self n⟩)
    rw [ih, Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.neg_add]
    rw [Int.add_assoc, Int.add_left_comm (-sumFin (fun i : Fin n => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)),
        ← Int.add_assoc, ← Int.add_assoc]

private theorem sum_mul_l {n : Nat} (c : Int) (f : Fin n → Int) :
    sumFin (fun i => c * f i) = c * sumFin f := by
  induction n with
  | zero => show (0 : Int) = c * 0; rw [Int.mul_zero]
  | succ n ih =>
    show sumFin (fun i : Fin n => c * f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) + c * f ⟨n, Nat.lt_succ_self n⟩ =
         c * (sumFin (fun i : Fin n => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) + f ⟨n, Nat.lt_succ_self n⟩)
    rw [ih, Int.mul_add]

private theorem sum_mul_r {n : Nat} (f : Fin n → Int) (c : Int) :
    sumFin (fun i => f i * c) = sumFin f * c := by
  induction n with
  | zero => show (0 : Int) = 0 * c; rw [Int.zero_mul]
  | succ n ih =>
    show sumFin (fun i : Fin n => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ * c) + f ⟨n, Nat.lt_succ_self n⟩ * c =
         (sumFin (fun i : Fin n => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) + f ⟨n, Nat.lt_succ_self n⟩) * c
    rw [ih, Int.add_mul]

private theorem sum_nn {n : Nat} {f : Fin n → Int} (h : ∀ i, (0 : Int) ≤ f i) :
    (0 : Int) ≤ sumFin f := by
  induction n with
  | zero => exact Int.le_refl 0
  | succ n ih =>
    have h1 := ih (fun i => h ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
    have h2 := h ⟨n, Nat.lt_succ_self n⟩
    have ha := Int.le_trans (Int.add_le_add_right h1 0) (Int.add_le_add_left h2 _)
    rw [Int.add_zero] at ha
    exact ha

private theorem sum_swap {m n : Nat} (f : Fin m → Fin n → Int) :
    sumFin (fun i => sumFin (fun j => f i j)) = sumFin (fun j => sumFin (fun i => f i j)) := by
  induction m with
  | zero =>
    have hz : ∀ k : Nat, sumFin (fun _ : Fin k => (0 : Int)) = 0 := by
      intro k; induction k with
      | zero => rfl
      | succ k ihk => show sumFin (fun _ : Fin k => (0 : Int)) + 0 = 0; rw [ihk, Int.add_zero]
    exact (hz n).symm
  | succ m ihm =>
    show sumFin (fun i : Fin m => sumFin (fun j => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ j)) +
         sumFin (fun j => f ⟨m, Nat.lt_succ_self m⟩ j) =
         sumFin (fun j =>
           sumFin (fun i : Fin m => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ j) +
           f ⟨m, Nat.lt_succ_self m⟩ j)
    rw [ihm (fun i j => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ j)]
    exact (sum_add _ _).symm

private theorem term_exp (a b c d : Int) :
    (a * d - c * b) * (a * d - c * b) =
    (a * a) * (d * d) + (c * c) * (b * b) - 2 * ((a * b) * (c * d)) := by
  have h2 : (2 : Int) * (a * d) * (c * b) = (a * d) * (c * b) + (a * d) * (c * b) := by
    have h11 : (2 : Int) = 1 + 1 := rfl
    rw [h11, Int.add_mul, Int.one_mul, Int.add_mul]
  have hsq : (a * d - c * b) * (a * d - c * b) =
      (a * d) * (a * d) + (c * b) * (c * b) - 2 * (a * d) * (c * b) := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm (c * b) (a * d)]
    rw [Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.sub_eq_add_neg]
    rw [Int.neg_add, Int.neg_neg, h2, Int.neg_add]
    rw [Int.add_assoc ((a * d) * (a * d)) (-((a * d) * (c * b)))]
    rw [Int.add_comm (-((a * d) * (c * b))) ((c * b) * (c * b))]
    rw [Int.add_left_comm (-((a * d) * (c * b))) ((c * b) * (c * b))]
    rw [← Int.add_assoc ((a * d) * (a * d)) ((c * b) * (c * b))]
  rw [hsq, mul4 a d a d, mul4 c b c b]
  rw [Int.mul_assoc 2, Int.mul_comm c b, mul4 a d b c, Int.mul_comm d c]

theorem consumer_gram_det_nonneg {n : Nat} (u v : Fin n → Int) :
    (0 : Int) ≤ normSqInt u * normSqInt v - dotInt u v * dotInt u v := by
  have hnn : (0 : Int) ≤ sumFin (fun i => sumFin (fun j =>
      (u i * v j - u j * v i) * (u i * v j - u j * v i))) :=
    sum_nn (fun i => sum_nn (fun j => sq_nn _))
  rw [sum_congr (fun i => sum_congr (fun j => term_exp (u i) (v i) (u j) (v j)))] at hnn
  rw [sum_congr (fun i => sum_sub _ _), sum_sub, sum_congr (fun i => sum_add _ _), sum_add] at hnn
  have ht1 : sumFin (fun i => sumFin (fun j => (u i * u i) * (v j * v j))) = normSqInt u * normSqInt v := by
    rw [sum_congr (fun i => sum_mul_l (u i * u i) (fun j => v j * v j))]
    exact sum_mul_r (fun i => u i * u i) (normSqInt v)
  have ht2 : sumFin (fun i => sumFin (fun j => (u j * u j) * (v i * v i))) = normSqInt u * normSqInt v := by
    rw [sum_swap (fun i j => (u j * u j) * (v i * v i))]; exact ht1
  have ht3 : sumFin (fun i => sumFin (fun j => 2 * ((u i * v i) * (u j * v j)))) =
      2 * (dotInt u v * dotInt u v) := by
    rw [sum_congr (fun i => sum_mul_l 2 _), sum_mul_l 2]
    rw [sum_congr (fun i => sum_mul_l (u i * v i) (fun j => u j * v j))]
    rw [sum_mul_r (fun i => u i * v i) (sumFin (fun j => u j * v j))]; rfl
  rw [ht1, ht2, ht3] at hnn
  have h2x : normSqInt u * normSqInt v + normSqInt u * normSqInt v = 2 * (normSqInt u * normSqInt v) := by
    have h11 : (2 : Int) = 1 + 1 := rfl; rw [h11, Int.add_mul, Int.one_mul]
  rw [h2x, ← Int.mul_sub] at hnn
  have h2 : (0 : Int) * 2 ≤ (normSqInt u * normSqInt v - dotInt u v * dotInt u v) * 2 := by
    rw [Int.zero_mul, Int.mul_comm _ 2]; exact hnn
  exact Int.le_of_mul_le_mul_right h2 (by decide : (0 : Int) < 2)

end ReplayBench.Baseline02
