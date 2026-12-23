/-
  Baseline 11 (Inline Pure-Init proof without ConstellationCore.PairwiseWitness):
  Re-implements paired frame/witness checking, strict upper-triangular pairwise row &
  all-pairs checkers, sublist closure, pairwise lifting, shifted-Nat dot product identity,
  and squared & linear shifted-Nat bound soundness inline.
-/
namespace ReplayBench.Baseline11

private theorem bool_and_left {a b : Bool} (h : (a && b) = true) : a = true := by
  cases a with
  | true => rfl
  | false => exact Bool.noConfusion h

private theorem bool_and_right {a b : Bool} (h : (a && b) = true) : b = true := by
  cases a with
  | true => exact h
  | false => exact Bool.noConfusion h

private def checkNatPairRow {α : Type} (p : α → α → Bool) (x : α) : List α → Bool
  | [] => true
  | y :: rest => p x y && checkNatPairRow p x rest

private def checkAllNatPairs {α : Type} (p : α → α → Bool) : List α → Bool
  | [] => true
  | x :: rest => checkNatPairRow p x rest && checkAllNatPairs p rest

private def checkAllValid {α β : Type} (valid : α → β → Bool) : List α → List β → Bool
  | [], [] => true
  | [], _ :: _ => false
  | _ :: _, [] => false
  | x :: xs, y :: ys => valid x y && checkAllValid valid xs ys

private def checkWitnessCert {α β : Type} (valid : α → β → Bool) (pairOk : β → β → Bool)
    (frames : List α) (shifted : List β) : Bool :=
  checkAllValid valid frames shifted && checkAllNatPairs pairOk shifted

private def sumListNat : List Nat → Nat
  | [] => 0
  | x :: xs => x + sumListNat xs

private def dotListNat : List Nat → List Nat → Nat
  | [], [] => 0
  | [], _ :: _ => 0
  | _ :: _, [] => 0
  | a :: as, b :: bs => a * b + dotListNat as bs

private def dotShiftedInt (si sj : Int) : List Nat → List Nat → Int
  | [], [] => 0
  | [], _ :: _ => 0
  | _ :: _, [] => 0
  | a :: as, b :: bs => ((a : Int) - si) * ((b : Int) - sj) + dotShiftedInt si sj as bs

private def checkShiftedLinearLt (qScale pBound rawNat shiftNat : Nat) : Bool :=
  Nat.blt (qScale * rawNat) (pBound + qScale * shiftNat)

private def checkShiftedSqLt (qSq rhsBound rawNat shiftNat : Nat) : Bool :=
  if Nat.ble rawNat shiftNat then
    true
  else
    let d := rawNat - shiftNat
    Nat.blt (qSq * (d * d)) rhsBound

private theorem checkNatPairRow_getElem_sound {α : Type} (p : α → α → Bool) (x : α) :
    ∀ (ys : List α), checkNatPairRow p x ys = true →
    ∀ (j : Nat) (hj : j < ys.length), p x ys[j] = true
  | [], _, _, hj => False.elim (Nat.not_lt_zero _ hj)
  | _ :: _, h, 0, _ => bool_and_left h
  | _ :: rest, h, j + 1, hj =>
    checkNatPairRow_getElem_sound p x rest (bool_and_right h) j (Nat.lt_of_succ_lt_succ hj)

private theorem checkNatPairRow_sublist {α : Type} (p : α → α → Bool) (x : α)
    {ys zs : List α} (hsub : List.Sublist ys zs) (hz : checkNatPairRow p x zs = true) :
    checkNatPairRow p x ys = true := by
  induction hsub with
  | slnil => rfl
  | cons _ _ ih => exact ih (bool_and_right hz)
  | cons_cons a _ ih =>
    show (p x a && checkNatPairRow p x _) = true
    rw [bool_and_left hz, ih (bool_and_right hz)]
    rfl

private theorem checkAllNatPairs_sound {α : Type} (p : α → α → Bool) :
    ∀ (xs : List α), checkAllNatPairs p xs = true →
    ∀ (i j : Nat) (hi : i < xs.length) (hj : j < xs.length), i < j → p xs[i] xs[j] = true
  | [], _, _, _, _, hj, _ => False.elim (Nat.not_lt_zero _ hj)
  | _ :: _, _, _, 0, _, _, hij => False.elim (Nat.not_lt_zero _ hij)
  | x :: rest, h, 0, j + 1, _, hj, _ =>
    checkNatPairRow_getElem_sound p x rest (bool_and_left h) j (Nat.lt_of_succ_lt_succ hj)
  | _ :: rest, h, i + 1, j + 1, hi, hj, hij =>
    checkAllNatPairs_sound p rest (bool_and_right h) i j
      (Nat.lt_of_succ_lt_succ hi) (Nat.lt_of_succ_lt_succ hj) (Nat.lt_of_succ_lt_succ hij)

private theorem checkAllNatPairs_sublist {α : Type} (p : α → α → Bool)
    {xs ys : List α} (hsub : List.Sublist xs ys) (hy : checkAllNatPairs p ys = true) :
    checkAllNatPairs p xs = true := by
  induction hsub with
  | slnil => rfl
  | cons _ _ ih => exact ih (bool_and_right hy)
  | cons_cons a h' ih =>
    show (checkNatPairRow p a _ && checkAllNatPairs p _) = true
    rw [checkNatPairRow_sublist p a h' (bool_and_left hy), ih (bool_and_right hy)]
    rfl

private theorem checkAllValid_sound {α β : Type} (valid : α → β → Bool) :
    ∀ (xs : List α) (ys : List β), checkAllValid valid xs ys = true →
    xs.length = ys.length ∧
    ∀ (i : Nat) (hx : i < xs.length) (hy : i < ys.length), valid xs[i] ys[i] = true
  | [], [], _ => ⟨rfl, fun _ hx _ => False.elim (Nat.not_lt_zero _ hx)⟩
  | [], _ :: _, h => Bool.noConfusion h
  | _ :: _, [], h => Bool.noConfusion h
  | _ :: xs, _ :: ys, h => by
    have ih := checkAllValid_sound valid xs ys (bool_and_right h)
    refine ⟨congrArg Nat.succ ih.1, ?_⟩
    intro i hx hy
    cases i with
    | zero => exact bool_and_left h
    | succ k => exact ih.2 k (Nat.lt_of_succ_lt_succ hx) (Nat.lt_of_succ_lt_succ hy)

private theorem int_add4_swap (a b c d : Int) : (a + b) + (c + d) = (a + c) + (b + d) := by
  rw [Int.add_assoc, Int.add_left_comm b c d, ← Int.add_assoc]

private theorem int_shifted_prod_id (x y si sj : Int) :
    (x - si) * (y - sj) + (sj * x + si * y) = x * y + si * sj := by
  rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
  rw [Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.sub_eq_add_neg]
  rw [Int.neg_add, Int.neg_neg]
  rw [Int.add_comm (-(si * y)) (si * sj)]
  rw [int_add4_swap (x * y) (-(x * sj)) (si * sj) (-(si * y))]
  rw [Int.add_assoc (x * y + si * sj)]
  rw [int_add4_swap (-(x * sj)) (-(si * y)) (sj * x) (si * y)]
  rw [Int.mul_comm sj x, Int.add_left_neg, Int.add_left_neg, Int.add_zero, Int.add_zero]

private theorem dotShiftedInt_shift_identity (si sj : Nat) :
    ∀ (xs ys : List Nat), xs.length = ys.length →
    dotShiftedInt (si : Int) (sj : Int) xs ys +
      ((sj * sumListNat xs + si * sumListNat ys : Nat) : Int) =
    ((dotListNat xs ys + xs.length * (si * sj) : Nat) : Int)
  | [], [], _ => by
    show (0 : Int) + ((sj * 0 + si * 0 : Nat) : Int) = ((0 + 0 * (si * sj) : Nat) : Int)
    rw [Nat.mul_zero, Nat.mul_zero, Nat.zero_mul]
    rfl
  | [], _ :: _, h => Nat.noConfusion h
  | _ :: _, [], h => Nat.noConfusion h
  | x :: xs, y :: ys, h => by
    have ih := dotShiftedInt_shift_identity si sj xs ys (Nat.succ.inj h)
    show (((x : Int) - (si : Int)) * ((y : Int) - (sj : Int)) +
            dotShiftedInt (si : Int) (sj : Int) xs ys) +
          ((sj * (x + sumListNat xs) + si * (y + sumListNat ys) : Nat) : Int) =
          (((x * y + dotListNat xs ys) + (xs.length + 1) * (si * sj) : Nat) : Int)
    have hshift :
        ((sj * (x + sumListNat xs) + si * (y + sumListNat ys) : Nat) : Int) =
        ((sj : Int) * (x : Int) + (si : Int) * (y : Int)) +
          ((sj * sumListNat xs + si * sumListNat ys : Nat) : Int) := by
      rw [Nat.mul_add, Nat.mul_add]
      rw [Int.natCast_add, Int.natCast_add, Int.natCast_add]
      rw [Int.natCast_mul sj x, Int.natCast_mul si y]
      rw [int_add4_swap ((sj : Int) * (x : Int)) ((sj * sumListNat xs : Nat) : Int)
            ((si : Int) * (y : Int)) ((si * sumListNat ys : Nat) : Int)]
      rw [← Int.natCast_add]
    have hrhs :
        (((x * y + dotListNat xs ys) + (xs.length + 1) * (si * sj) : Nat) : Int) =
        ((x : Int) * (y : Int) + (si : Int) * (sj : Int)) +
          ((dotListNat xs ys + xs.length * (si * sj) : Nat) : Int) := by
      rw [Nat.add_mul, Nat.one_mul]
      rw [Int.natCast_add, Int.natCast_add, Int.natCast_add]
      rw [Int.natCast_mul x y, Int.natCast_mul si sj]
      rw [Int.add_comm ((xs.length * (si * sj) : Nat) : Int) ((si : Int) * (sj : Int))]
      rw [int_add4_swap ((x : Int) * (y : Int)) ((dotListNat xs ys : Nat) : Int)
            ((si : Int) * (sj : Int)) ((xs.length * (si * sj) : Nat) : Int)]
      rw [← Int.natCast_add]
    rw [hshift, int_add4_swap, int_shifted_prod_id, ih, ← hrhs]

theorem baseline_pairwise_witness_cert_guard
    {α : Type} {β : Type}
    (valid : α → β → Bool) (pairOk : β → β → Bool) (Rel : α → α → Prop)
    (frames : List α) (shifted sub : List β)
    (hCert : checkWitnessCert valid pairOk frames shifted = true)
    (hSub : List.Sublist sub shifted)
    (hBridge : ∀ (f1 f2 : α) (s1 s2 : β),
      valid f1 s1 = true → valid f2 s2 = true → pairOk s1 s2 = true → Rel f1 f2)
    (s si sj qScale pBound qSq rhsBound : Nat) (xs ys : List Nat) (hlen : xs.length = ys.length)
    (hSq : checkShiftedSqLt qSq rhsBound
      (dotListNat xs ys + xs.length * (s * s))
      (s * (sumListNat xs + sumListNat ys)) = true)
    (hLin : checkShiftedLinearLt qScale pBound
      (dotListNat xs ys + xs.length * (si * sj))
      (sj * sumListNat xs + si * sumListNat ys) = true) :
    (∀ (i j : Nat) (hi : i < frames.length) (hj : j < frames.length),
      i < j → Rel frames[i] frames[j]) ∧
    checkAllNatPairs pairOk sub = true ∧
    (dotShiftedInt (s : Int) (s : Int) xs ys ≤ 0 ∨
      (qSq : Int) * (dotShiftedInt (s : Int) (s : Int) xs ys *
        dotShiftedInt (s : Int) (s : Int) xs ys) < (rhsBound : Int)) ∧
    (qScale : Int) * dotShiftedInt (si : Int) (sj : Int) xs ys < (pBound : Int) := by
  have ⟨hlenF, hval⟩ := checkAllValid_sound valid frames shifted (bool_and_left hCert)
  have hpairs := checkAllNatPairs_sound pairOk shifted (bool_and_right hCert)
  have hLift : ∀ (i j : Nat) (hi : i < frames.length) (hj : j < frames.length),
      i < j → Rel frames[i] frames[j] := by
    intro i j hi hj hij
    have hsi : i < shifted.length := hlenF ▸ hi
    have hsj : j < shifted.length := hlenF ▸ hj
    exact hBridge frames[i] frames[j] shifted[i] shifted[j]
      (hval i hi hsi) (hval j hj hsj) (hpairs i j hsi hsj hij)
  have hSubOk := checkAllNatPairs_sublist pairOk hSub (bool_and_right hCert)
  have hSymEq : dotShiftedInt (s : Int) (s : Int) xs ys +
      ((s * (sumListNat xs + sumListNat ys) : Nat) : Int) =
      ((dotListNat xs ys + xs.length * (s * s) : Nat) : Int) := by
    have h := dotShiftedInt_shift_identity s s xs ys hlen
    rw [Nat.mul_add]
    exact h
  have hSqRes : dotShiftedInt (s : Int) (s : Int) xs ys ≤ 0 ∨
      (qSq : Int) * (dotShiftedInt (s : Int) (s : Int) xs ys *
        dotShiftedInt (s : Int) (s : Int) xs ys) < (rhsBound : Int) := by
    unfold checkShiftedSqLt at hSq
    cases hble : Nat.ble (dotListNat xs ys + xs.length * (s * s)) (s * (sumListNat xs + sumListNat ys)) with
    | true =>
      have hle : dotListNat xs ys + xs.length * (s * s) ≤ 0 + s * (sumListNat xs + sumListNat ys) := by
        rw [Nat.zero_add]
        exact Nat.le_of_ble_eq_true hble
      have hi : ((dotListNat xs ys + xs.length * (s * s) : Nat) : Int) ≤
          ((0 + s * (sumListNat xs + sumListNat ys) : Nat) : Int) := Int.ofNat_le.mpr hle
      rw [Int.natCast_add 0, ← hSymEq] at hi
      exact Or.inl (Int.le_of_add_le_add_right hi)
    | false =>
      rw [hble] at hSq
      have hlt_n : qSq * ((dotListNat xs ys + xs.length * (s * s) - s * (sumListNat xs + sumListNat ys)) *
          (dotListNat xs ys + xs.length * (s * s) - s * (sumListNat xs + sumListNat ys))) < rhsBound :=
        Nat.le_of_ble_eq_true hSq
      have hgt : s * (sumListNat xs + sumListNat ys) < dotListNat xs ys + xs.length * (s * s) := by
        cases Nat.lt_or_ge (s * (sumListNat xs + sumListNat ys)) (dotListNat xs ys + xs.length * (s * s)) with
        | inl hlt => exact hlt
        | inr hle =>
          have ht : Nat.ble (dotListNat xs ys + xs.length * (s * s)) (s * (sumListNat xs + sumListNat ys)) = true :=
            Nat.ble_eq_true_of_le hle
          rw [hble] at ht
          exact Bool.noConfusion ht
      have hsub_add := Nat.sub_add_cancel (Nat.le_of_lt hgt)
      have hz_eq : dotShiftedInt (s : Int) (s : Int) xs ys =
          ((dotListNat xs ys + xs.length * (s * s) - s * (sumListNat xs + sumListNat ys) : Nat) : Int) := by
        have h1 : dotShiftedInt (s : Int) (s : Int) xs ys + ((s * (sumListNat xs + sumListNat ys) : Nat) : Int) =
            ((dotListNat xs ys + xs.length * (s * s) - s * (sumListNat xs + sumListNat ys) : Nat) : Int) +
              ((s * (sumListNat xs + sumListNat ys) : Nat) : Int) := by
          rw [hSymEq, ← Int.natCast_add, hsub_add]
        have h2 := congrArg (fun t => t + -((s * (sumListNat xs + sumListNat ys) : Nat) : Int)) h1
        rw [Int.add_assoc, Int.add_right_neg, Int.add_zero,
            Int.add_assoc, Int.add_right_neg, Int.add_zero] at h2
        exact h2
      have hlt_i := Int.ofNat_lt.mpr hlt_n
      rw [Int.natCast_mul, Int.natCast_mul, ← hz_eq] at hlt_i
      exact Or.inr hlt_i
  have hLinRes : (qScale : Int) * dotShiftedInt (si : Int) (sj : Int) xs ys < (pBound : Int) := by
    have hlt_n : qScale * (dotListNat xs ys + xs.length * (si * sj)) <
        pBound + qScale * (sj * sumListNat xs + si * sumListNat ys) :=
      Nat.le_of_ble_eq_true hLin
    have hEq := dotShiftedInt_shift_identity si sj xs ys hlen
    have hScaled : (qScale : Int) * dotShiftedInt (si : Int) (sj : Int) xs ys +
        ((qScale * (sj * sumListNat xs + si * sumListNat ys) : Nat) : Int) =
        ((qScale * (dotListNat xs ys + xs.length * (si * sj)) : Nat) : Int) := by
      rw [Int.natCast_mul, Int.natCast_mul, ← Int.mul_add, hEq]
    have hi := Int.ofNat_lt.mpr hlt_n
    rw [Int.natCast_add pBound, ← hScaled] at hi
    exact Int.lt_of_add_lt_add_right hi
  exact ⟨hLift, hSubOk, hSqRes, hLinRes⟩

end ReplayBench.Baseline11
