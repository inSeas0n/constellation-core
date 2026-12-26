/-
  ConstellationCore.PairwiseWitness — Pillar 11: Strict Upper-Triangular Pairwise
  Witness Checkers, Paired Frame-Witness Validators & Shifted-Nat Bound Bridges.
  Pure Init-only Lean 4.37.0 (zero Mathlib, zero Classical.choice, zero Quot.sound, zero sorryAx).
  Axiom ceiling: strictly <= {propext} (0 Classical.choice, 0 Quot.sound).
-/
import ConstellationCore.CertComb

namespace ConstellationCore.PairwiseWitness

open ConstellationCore
open ConstellationCore.CertComb

/-! ### 1. Strict Upper-Triangular Pairwise Checkers (`checkNatPairRow`, `checkAllNatPairs`) -/

/-- Check predicate `p x y` against every element `y` in the trailing row `ys`. -/
def checkNatPairRow {α : Type u} (p : α → α → Bool) (x : α) : List α → Bool
  | [] => true
  | y :: rest => p x y && checkNatPairRow p x rest

/-- Check predicate `p xs[i] xs[j]` across all strict upper-triangular pairs `i < j`. -/
def checkAllNatPairs {α : Type u} (p : α → α → Bool) : List α → Bool
  | [] => true
  | x :: rest => checkNatPairRow p x rest && checkAllNatPairs p rest

theorem checkNatPairRow_sound {α : Type u} (p : α → α → Bool) (x : α) (ys : List α)
    (h : checkNatPairRow p x ys = true) : ∀ y, y ∈ ys → p x y = true := by
  induction ys with
  | nil =>
    intro y hy
    cases hy
  | cons hd tl ih =>
    intro y hy
    cases hy with
    | head => exact bool_and_left h
    | tail _ hmem => exact ih (bool_and_right h) y hmem

theorem checkNatPairRow_complete {α : Type u} (p : α → α → Bool) (x : α) (ys : List α)
    (h : ∀ y, y ∈ ys → p x y = true) : checkNatPairRow p x ys = true := by
  induction ys with
  | nil => rfl
  | cons hd tl ih =>
    show (p x hd && checkNatPairRow p x tl) = true
    have hhd : p x hd = true := h hd (List.Mem.head tl)
    have htl : checkNatPairRow p x tl = true :=
      ih (fun y hy => h y (List.Mem.tail hd hy))
    rw [hhd, htl]
    rfl

theorem checkNatPairRow_iff {α : Type u} (p : α → α → Bool) (x : α) (ys : List α) :
    checkNatPairRow p x ys = true ↔ ∀ y, y ∈ ys → p x y = true :=
  ⟨checkNatPairRow_sound p x ys, checkNatPairRow_complete p x ys⟩

theorem checkNatPairRow_getElem_sound {α : Type u} (p : α → α → Bool) (x : α) :
    ∀ (ys : List α), checkNatPairRow p x ys = true →
    ∀ (j : Nat) (hj : j < ys.length), p x ys[j] = true
  | [], _, _, hj => False.elim (Nat.not_lt_zero _ hj)
  | _ :: _, h, 0, _ => bool_and_left h
  | _ :: rest, h, j + 1, hj =>
    checkNatPairRow_getElem_sound p x rest (bool_and_right h) j (Nat.lt_of_succ_lt_succ hj)

theorem checkNatPairRow_getElem_complete {α : Type u} (p : α → α → Bool) (x : α) :
    ∀ (ys : List α),
    (∀ (j : Nat) (hj : j < ys.length), p x ys[j] = true) →
    checkNatPairRow p x ys = true
  | [], _ => rfl
  | hd :: tl, hall => by
    show (p x hd && checkNatPairRow p x tl) = true
    have hhd : p x hd = true := hall 0 (Nat.zero_lt_succ _)
    have htl : checkNatPairRow p x tl = true :=
      checkNatPairRow_getElem_complete p x tl
        (fun j hj => hall (j + 1) (Nat.succ_lt_succ hj))
    rw [hhd, htl]
    rfl

theorem checkNatPairRow_append {α : Type u} (p : α → α → Bool) (x : α) :
    ∀ (ys zs : List α),
    checkNatPairRow p x (ys ++ zs) = (checkNatPairRow p x ys && checkNatPairRow p x zs)
  | [], zs => by
    show checkNatPairRow p x zs = (true && checkNatPairRow p x zs)
    cases checkNatPairRow p x zs <;> rfl
  | y :: ys, zs => by
    show (p x y && checkNatPairRow p x (ys ++ zs)) =
      ((p x y && checkNatPairRow p x ys) && checkNatPairRow p x zs)
    rw [checkNatPairRow_append p x ys zs]
    cases p x y <;> cases checkNatPairRow p x ys <;> cases checkNatPairRow p x zs <;> rfl

theorem checkNatPairRow_sublist {α : Type u} (p : α → α → Bool) (x : α)
    {ys zs : List α} (hsub : List.Sublist ys zs) (hz : checkNatPairRow p x zs = true) :
    checkNatPairRow p x ys = true := by
  induction hsub with
  | slnil => rfl
  | cons _ _ ih => exact ih (bool_and_right hz)
  | cons_cons a _ ih =>
    show (p x a && checkNatPairRow p x _) = true
    rw [bool_and_left hz, ih (bool_and_right hz)]
    rfl

theorem checkNatPairRow_mono {α : Type u} (p q : α → α → Bool)
    (himp : ∀ a b, p a b = true → q a b = true) (x : α) :
    ∀ (ys : List α), checkNatPairRow p x ys = true → checkNatPairRow q x ys = true
  | [], _ => rfl
  | y :: ys, h => by
    show (q x y && checkNatPairRow q x ys) = true
    rw [himp x y (bool_and_left h), checkNatPairRow_mono p q himp x ys (bool_and_right h)]
    rfl

theorem checkAllNatPairs_sound {α : Type u} (p : α → α → Bool) :
    ∀ (xs : List α), checkAllNatPairs p xs = true →
    ∀ (i j : Nat) (hi : i < xs.length) (hj : j < xs.length), i < j → p xs[i] xs[j] = true
  | [], _, _, _, _, hj, _ => False.elim (Nat.not_lt_zero _ hj)
  | _ :: _, _, _, 0, _, _, hij => False.elim (Nat.not_lt_zero _ hij)
  | x :: rest, h, 0, j + 1, _, hj, _ =>
    checkNatPairRow_getElem_sound p x rest (bool_and_left h) j (Nat.lt_of_succ_lt_succ hj)
  | _ :: rest, h, i + 1, j + 1, hi, hj, hij =>
    checkAllNatPairs_sound p rest (bool_and_right h) i j
      (Nat.lt_of_succ_lt_succ hi) (Nat.lt_of_succ_lt_succ hj) (Nat.lt_of_succ_lt_succ hij)

theorem checkAllNatPairs_mem_sound {α : Type u} (p : α → α → Bool) (xs : List α)
    (h : checkAllNatPairs p xs = true) :
    ∀ a tl, xs = a :: tl → (∀ b, b ∈ tl → p a b = true) ∧ checkAllNatPairs p tl = true := by
  intro a tl heq
  rw [heq] at h
  exact ⟨checkNatPairRow_sound p a tl (bool_and_left h), bool_and_right h⟩

theorem checkAllNatPairs_complete {α : Type u} (p : α → α → Bool) :
    ∀ (xs : List α),
    (∀ (i j : Nat) (hi : i < xs.length) (hj : j < xs.length), i < j → p xs[i] xs[j] = true) →
    checkAllNatPairs p xs = true
  | [], _ => rfl
  | x :: rest, hall => by
    show (checkNatPairRow p x rest && checkAllNatPairs p rest) = true
    have hrow : checkNatPairRow p x rest = true :=
      checkNatPairRow_getElem_complete p x rest
        (fun j hj => hall 0 (j + 1) (Nat.zero_lt_succ _) (Nat.succ_lt_succ hj) (Nat.zero_lt_succ _))
    have htl : checkAllNatPairs p rest = true :=
      checkAllNatPairs_complete p rest
        (fun i j hi hj hij =>
          hall (i + 1) (j + 1) (Nat.succ_lt_succ hi) (Nat.succ_lt_succ hj) (Nat.succ_lt_succ hij))
    rw [hrow, htl]
    rfl

theorem checkAllNatPairs_iff {α : Type u} (p : α → α → Bool) (xs : List α) :
    checkAllNatPairs p xs = true ↔
    ∀ (i j : Nat) (hi : i < xs.length) (hj : j < xs.length), i < j → p xs[i] xs[j] = true :=
  ⟨checkAllNatPairs_sound p xs, checkAllNatPairs_complete p xs⟩

theorem checkAllNatPairs_append_cons {α : Type u} (p : α → α → Bool) :
    ∀ (xs : List α) (y : α) (ys : List α),
    checkAllNatPairs p (xs ++ y :: ys) = true →
    (∀ x, x ∈ xs → p x y = true) ∧
    checkNatPairRow p y ys = true ∧
    checkAllNatPairs p (xs ++ ys) = true
  | [], _, _, h =>
    ⟨(fun _ hx => by cases hx), bool_and_left h, bool_and_right h⟩
  | x :: xs, y, ys, h => by
    have hrow : checkNatPairRow p x (xs ++ y :: ys) = true := bool_and_left h
    have htl : checkAllNatPairs p (xs ++ y :: ys) = true := bool_and_right h
    rw [checkNatPairRow_append] at hrow
    have hrow_xs : checkNatPairRow p x xs = true := bool_and_left hrow
    have hrow_yys : checkNatPairRow p x (y :: ys) = true := bool_and_right hrow
    have hxy : p x y = true := bool_and_left hrow_yys
    have hrow_ys : checkNatPairRow p x ys = true := bool_and_right hrow_yys
    have ih := checkAllNatPairs_append_cons p xs y ys htl
    refine ⟨?_, ih.2.1, ?_⟩
    · intro a ha
      cases ha with
      | head => exact hxy
      | tail _ hmem => exact ih.1 a hmem
    · show (checkNatPairRow p x (xs ++ ys) && checkAllNatPairs p (xs ++ ys)) = true
      rw [checkNatPairRow_append, hrow_xs, hrow_ys, ih.2.2]
      rfl

theorem checkAllNatPairs_sublist {α : Type u} (p : α → α → Bool)
    {xs ys : List α} (hsub : List.Sublist xs ys) (hy : checkAllNatPairs p ys = true) :
    checkAllNatPairs p xs = true := by
  induction hsub with
  | slnil => rfl
  | cons _ _ ih => exact ih (bool_and_right hy)
  | cons_cons a h' ih =>
    show (checkNatPairRow p a _ && checkAllNatPairs p _) = true
    rw [checkNatPairRow_sublist p a h' (bool_and_left hy), ih (bool_and_right hy)]
    rfl

theorem checkAllNatPairs_mono {α : Type u} (p q : α → α → Bool)
    (himp : ∀ a b, p a b = true → q a b = true) :
    ∀ (xs : List α), checkAllNatPairs p xs = true → checkAllNatPairs q xs = true
  | [], _ => rfl
  | x :: xs, h => by
    show (checkNatPairRow q x xs && checkAllNatPairs q xs) = true
    rw [checkNatPairRow_mono p q himp x xs (bool_and_left h),
        checkAllNatPairs_mono p q himp xs (bool_and_right h)]
    rfl

/-! ### 2. Paired Frame-Witness Validators & One-Shot Certificate Combinators -/

/-- Paired frame + shifted-witness validator delegating directly to `CertComb.checkAllZip`. -/
def checkAllValid {α : Type u} {β : Type v} (valid : α → β → Bool)
    (xs : List α) (ys : List β) : Bool :=
  checkAllZip valid xs ys

/-- Combined certificate gate checking both frame/witness alignment (`checkAllValid`)
    and strict upper-triangular pairwise bounds (`checkAllNatPairs`). -/
def checkWitnessCert {α : Type u} {β : Type v}
    (valid : α → β → Bool) (pairOk : β → β → Bool)
    (frames : List α) (shifted : List β) : Bool :=
  checkAllValid valid frames shifted && checkAllNatPairs pairOk shifted

theorem checkAllValid_length {α : Type u} {β : Type v} (valid : α → β → Bool)
    (xs : List α) (ys : List β) (h : checkAllValid valid xs ys = true) :
    xs.length = ys.length :=
  checkAllZip_length valid xs ys h

theorem checkAllValid_sound {α : Type u} {β : Type v} (valid : α → β → Bool)
    (xs : List α) (ys : List β) (h : checkAllValid valid xs ys = true) :
    xs.length = ys.length ∧
    ∀ (i : Nat) (hx : i < xs.length) (hy : i < ys.length), valid xs[i] ys[i] = true :=
  checkAllZip_sound valid xs ys h

theorem checkAllValid_getElem_sound {α : Type u} {β : Type v} (valid : α → β → Bool)
    (xs : List α) (ys : List β) (h : checkAllValid valid xs ys = true) :
    ∀ (i : Nat) (hx : i < xs.length) (hy : i < ys.length), valid xs[i] ys[i] = true :=
  (checkAllZip_sound valid xs ys h).2

theorem checkAllValid_complete {α : Type u} {β : Type v} (valid : α → β → Bool)
    (xs : List α) (ys : List β) (hlen : xs.length = ys.length)
    (hall : ∀ (i : Nat) (hx : i < xs.length) (hy : i < ys.length), valid xs[i] ys[i] = true) :
    checkAllValid valid xs ys = true :=
  checkAllZip_complete valid xs ys hlen hall

theorem checkAllValid_iff {α : Type u} {β : Type v} (valid : α → β → Bool)
    (xs : List α) (ys : List β) :
    checkAllValid valid xs ys = true ↔
      (xs.length = ys.length ∧
       ∀ (i : Nat) (hx : i < xs.length) (hy : i < ys.length), valid xs[i] ys[i] = true) :=
  checkAllZip_iff valid xs ys

theorem checkAllValid_append {α : Type u} {β : Type v} (valid : α → β → Bool)
    (xs1 xs2 : List α) (ys1 ys2 : List β) (hlen : xs1.length = ys1.length) :
    checkAllValid valid (xs1 ++ xs2) (ys1 ++ ys2) =
      (checkAllValid valid xs1 ys1 && checkAllValid valid xs2 ys2) :=
  checkAllZip_append valid xs1 xs2 ys1 ys2 hlen

theorem witness_valid_all_of_check {α : Type u} {β : Type v}
    (valid : α → β → Bool) (frames : List α) (shifted : List β)
    (h : checkAllValid valid frames shifted = true) :
    frames.length = shifted.length ∧
    ∀ (i : Nat) (hf : i < frames.length) (hs : i < shifted.length),
      valid frames[i] shifted[i] = true :=
  checkAllValid_sound valid frames shifted h

theorem witness_pairs_nat_ok_of_check {β : Type v}
    (pairOk : β → β → Bool) (shifted : List β)
    (h : checkAllNatPairs pairOk shifted = true) :
    ∀ (i j : Nat) (hi : i < shifted.length) (hj : j < shifted.length),
      i < j → pairOk shifted[i] shifted[j] = true :=
  checkAllNatPairs_sound pairOk shifted h

theorem witness_valid_and_pairs_sound {α : Type u} {β : Type v}
    (valid : α → β → Bool) (pairOk : β → β → Bool)
    (frames : List α) (shifted : List β)
    (h : checkWitnessCert valid pairOk frames shifted = true) :
    frames.length = shifted.length ∧
    (∀ (i : Nat) (hf : i < frames.length) (hs : i < shifted.length),
      valid frames[i] shifted[i] = true) ∧
    (∀ (i j : Nat) (hi : i < shifted.length) (hj : j < shifted.length),
      i < j → pairOk shifted[i] shifted[j] = true) := by
  have hv := checkAllValid_sound valid frames shifted (bool_and_left h)
  have hp := checkAllNatPairs_sound pairOk shifted (bool_and_right h)
  exact ⟨hv.1, hv.2, hp⟩

theorem witness_pairwise_lift {α : Type u} {β : Type v}
    (valid : α → β → Bool) (pairOk : β → β → Bool)
    (Rel : α → α → Prop)
    (frames : List α) (shifted : List β)
    (hCert : checkWitnessCert valid pairOk frames shifted = true)
    (hBridge : ∀ (f1 f2 : α) (s1 s2 : β),
      valid f1 s1 = true → valid f2 s2 = true → pairOk s1 s2 = true → Rel f1 f2) :
    ∀ (i j : Nat) (hi : i < frames.length) (hj : j < frames.length),
      i < j → Rel frames[i] frames[j] := by
  have ⟨hlen, hval, hpairs⟩ := witness_valid_and_pairs_sound valid pairOk frames shifted hCert
  intro i j hi hj hij
  have hsi : i < shifted.length := hlen ▸ hi
  have hsj : j < shifted.length := hlen ▸ hj
  exact hBridge frames[i] frames[j] shifted[i] shifted[j]
    (hval i hi hsi) (hval j hj hsj) (hpairs i j hsi hsj hij)

/-! ### 3. Shifted-Nat Arithmetic & Inner-Product Bound Bridges -/

/-- Sum of a `List Nat` of shifted coordinates. -/
def sumListNat : List Nat → Nat
  | [] => 0
  | x :: xs => x + sumListNat xs

/-- Pure-`Nat` dot product of two shifted coordinate lists. -/
def dotListNat : List Nat → List Nat → Nat
  | [], [] => 0
  | [], _ :: _ => 0
  | _ :: _, [] => 0
  | a :: as, b :: bs => a * b + dotListNat as bs

/-- Exact unshifted integer inner product `∑ (a_k - si) * (b_k - sj)`. -/
def dotShiftedInt (si sj : Int) : List Nat → List Nat → Int
  | [], [] => 0
  | [], _ :: _ => 0
  | _ :: _, [] => 0
  | a :: as, b :: bs => ((a : Int) - si) * ((b : Int) - sj) + dotShiftedInt si sj as bs

/-- Pure-`Nat` linear shifted bound check certifying `qScale * z < pBound` when `z + shiftNat = rawNat`. -/
def checkShiftedLinearLt (qScale pBound rawNat shiftNat : Nat) : Bool :=
  Nat.blt (qScale * rawNat) (pBound + qScale * shiftNat)

/-- Pure-`Nat` squared shifted bound check certifying `z ≤ 0 ∨ qSq * z^2 < rhsBound`
    when `z + shiftNat = rawNat`. -/
def checkShiftedSqLt (qSq rhsBound rawNat shiftNat : Nat) : Bool :=
  if Nat.ble rawNat shiftNat then
    true
  else
    let d := rawNat - shiftNat
    Nat.blt (qSq * (d * d)) rhsBound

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

private theorem int_ofNat_le_of_le {a b : Nat} (h : a ≤ b) : (a : Int) ≤ (b : Int) :=
  Int.ofNat_le.mpr h

private theorem int_ofNat_lt_of_lt {a b : Nat} (h : a < b) : (a : Int) < (b : Int) :=
  Int.ofNat_lt.mpr h

private theorem nat_le_of_ble_true {a b : Nat} (h : Nat.ble a b = true) : a ≤ b :=
  Nat.le_of_ble_eq_true h

private theorem nat_lt_of_ble_false {a b : Nat} (h : Nat.ble a b = false) : b < a := by
  cases Nat.lt_or_ge b a with
  | inl hlt => exact hlt
  | inr hle =>
    have htrue : Nat.ble a b = true := Nat.ble_eq_true_of_le hle
    rw [h] at htrue
    exact Bool.noConfusion htrue

private theorem nat_lt_of_blt_true {a b : Nat} (h : Nat.blt a b = true) : a < b :=
  Nat.le_of_ble_eq_true h

theorem natSq_le_of_le {a b : Nat} (h : a ≤ b) : a * a ≤ b * b :=
  Nat.mul_le_mul h h

theorem natSq_lt_of_lt {a b : Nat} (h : a < b) : a * a < b * b := by
  have hbpos : 0 < b := Nat.lt_of_le_of_lt (Nat.zero_le a) h
  exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left a (Nat.le_of_lt h))
    (Nat.mul_lt_mul_of_pos_right h hbpos)

theorem natShift_add_le {z : Int} {a b c : Nat}
    (hEq : z + (c : Int) = (a : Int)) (hle : a ≤ b + c) :
    z ≤ (b : Int) := by
  have hi : (a : Int) ≤ ((b + c : Nat) : Int) := int_ofNat_le_of_le hle
  rw [Int.natCast_add] at hi
  rw [← hEq] at hi
  exact Int.le_of_add_le_add_right hi

theorem natShift_add_lt {z : Int} {a b c : Nat}
    (hEq : z + (c : Int) = (a : Int)) (hlt : a < b + c) :
    z < (b : Int) := by
  have hi : (a : Int) < ((b + c : Nat) : Int) := int_ofNat_lt_of_lt hlt
  rw [Int.natCast_add] at hi
  rw [← hEq] at hi
  exact Int.lt_of_add_lt_add_right hi

theorem dotShiftedInt_shift_identity (si sj : Nat) :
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

theorem dotShiftedInt_symm_shift (s : Nat) (xs ys : List Nat) (hlen : xs.length = ys.length) :
    dotShiftedInt (s : Int) (s : Int) xs ys +
      ((s * (sumListNat xs + sumListNat ys) : Nat) : Int) =
    ((dotListNat xs ys + xs.length * (s * s) : Nat) : Int) := by
  have h := dotShiftedInt_shift_identity s s xs ys hlen
  rw [Nat.mul_add]
  exact h

theorem checkShiftedLinearLt_sound (qScale pBound rawNat shiftNat : Nat) (z : Int)
    (hEq : z + (shiftNat : Int) = (rawNat : Int))
    (hchk : checkShiftedLinearLt qScale pBound rawNat shiftNat = true) :
    (qScale : Int) * z < (pBound : Int) := by
  have hlt : qScale * rawNat < pBound + qScale * shiftNat := nat_lt_of_blt_true hchk
  have hScaledEq : (qScale : Int) * z + ((qScale * shiftNat : Nat) : Int) = ((qScale * rawNat : Nat) : Int) := by
    rw [Int.natCast_mul, Int.natCast_mul, ← Int.mul_add, hEq]
  exact natShift_add_lt hScaledEq hlt

theorem natPairBound_of_shifted_check (qSq rhsBound rawNat shiftNat : Nat) (z : Int)
    (hEq : z + (shiftNat : Int) = (rawNat : Int))
    (hchk : checkShiftedSqLt qSq rhsBound rawNat shiftNat = true) :
    z ≤ 0 ∨ (qSq : Int) * (z * z) < (rhsBound : Int) := by
  unfold checkShiftedSqLt at hchk
  cases hble : Nat.ble rawNat shiftNat with
  | true =>
    have hle : rawNat ≤ 0 + shiftNat := by
      rw [Nat.zero_add]
      exact nat_le_of_ble_true hble
    exact Or.inl (natShift_add_le hEq hle)
  | false =>
    rw [hble] at hchk
    have hlt_n : qSq * ((rawNat - shiftNat) * (rawNat - shiftNat)) < rhsBound :=
      nat_lt_of_blt_true hchk
    have hgt : shiftNat < rawNat := nat_lt_of_ble_false hble
    have hsub_add : (rawNat - shiftNat) + shiftNat = rawNat :=
      Nat.sub_add_cancel (Nat.le_of_lt hgt)
    have hz_eq : z = ((rawNat - shiftNat : Nat) : Int) := by
      have h1 : z + (shiftNat : Int) = ((rawNat - shiftNat : Nat) : Int) + (shiftNat : Int) := by
        rw [hEq, ← Int.natCast_add, hsub_add]
      have h2 := congrArg (fun t => t + -(shiftNat : Int)) h1
      rw [Int.add_assoc, Int.add_right_neg, Int.add_zero,
          Int.add_assoc, Int.add_right_neg, Int.add_zero] at h2
      exact h2
    have hlt_i : ((qSq * ((rawNat - shiftNat) * (rawNat - shiftNat)) : Nat) : Int) < (rhsBound : Int) :=
      int_ofNat_lt_of_lt hlt_n
    rw [Int.natCast_mul, Int.natCast_mul, ← hz_eq] at hlt_i
    exact Or.inr hlt_i

theorem shiftedDot_bound_sound (s qSq rhsBound : Nat) (xs ys : List Nat)
    (hlen : xs.length = ys.length)
    (hchk : checkShiftedSqLt qSq rhsBound
      (dotListNat xs ys + xs.length * (s * s))
      (s * (sumListNat xs + sumListNat ys)) = true) :
    dotShiftedInt (s : Int) (s : Int) xs ys ≤ 0 ∨
      (qSq : Int) * (dotShiftedInt (s : Int) (s : Int) xs ys *
        dotShiftedInt (s : Int) (s : Int) xs ys) < (rhsBound : Int) :=
  natPairBound_of_shifted_check qSq rhsBound
    (dotListNat xs ys + xs.length * (s * s))
    (s * (sumListNat xs + sumListNat ys))
    (dotShiftedInt (s : Int) (s : Int) xs ys)
    (dotShiftedInt_symm_shift s xs ys hlen)
    hchk

theorem shiftedDot_linear_lt_sound (si sj qScale pBound : Nat) (xs ys : List Nat)
    (hlen : xs.length = ys.length)
    (hchk : checkShiftedLinearLt qScale pBound
      (dotListNat xs ys + xs.length * (si * sj))
      (sj * sumListNat xs + si * sumListNat ys) = true) :
    (qScale : Int) * dotShiftedInt (si : Int) (sj : Int) xs ys < (pBound : Int) :=
  checkShiftedLinearLt_sound qScale pBound
    (dotListNat xs ys + xs.length * (si * sj))
    (sj * sumListNat xs + si * sumListNat ys)
    (dotShiftedInt (si : Int) (sj : Int) xs ys)
    (dotShiftedInt_shift_identity si sj xs ys hlen)
    hchk

/-! ### 4. Cross-Repo `checkOneNatPair`, `witness_count` & `witness_all_nonzero` Lift Combinators (`v1.7.0`) -/

/-- Canonical single-element-against-tail checker unifying downstream `checkOneNatPair` helpers. -/
def checkOneNatPair {α : Type u} (p : α → α → Bool) (x : α) (ys : List α) : Bool :=
  checkNatPairRow p x ys

theorem checkOneNatPair_sound {α : Type u} (p : α → α → Bool) (x : α) (ys : List α)
    (h : checkOneNatPair p x ys = true) :
    ∀ (j : Nat) (hj : j < ys.length), p x ys[j] = true :=
  checkNatPairRow_getElem_sound p x ys h

/-- Decidable exact witness-count gate unifying cross-repo `witness_count` certificates. -/
def witnessCountOk {α : Type u} (xs : List α) (n : Nat) : Bool :=
  decide (xs.length = n)

theorem witness_count_of_check {α : Type u} (xs : List α) (n : Nat)
    (h : witnessCountOk xs n = true) : xs.length = n :=
  of_decide_eq_true h

/-- Decidable all-positive squared-norm gate unifying cross-repo `witness_all_nonzero` certificates. -/
def checkAllPositiveNorm {α : Type u} (normSq : α → Nat) (xs : List α) : Bool :=
  checkAll (fun v => Nat.blt 0 (normSq v)) xs

theorem witness_all_nonzero_mem {α : Type u} (normSq : α → Nat) (xs : List α)
    (h : checkAllPositiveNorm normSq xs = true) :
    ∀ v, v ∈ xs → 0 < normSq v := by
  intro v hv
  exact nat_lt_of_blt_true (checkAll_sound (fun w => Nat.blt 0 (normSq w)) xs h v hv)

theorem witness_all_nonzero_of_check {α : Type u} (normSq : α → Nat) :
    ∀ (xs : List α), checkAllPositiveNorm normSq xs = true →
    ∀ (i : Nat) (hi : i < xs.length), 0 < normSq xs[i]
  | [], _, _, hi => False.elim (Nat.not_lt_zero _ hi)
  | _ :: _, h, 0, _ => nat_lt_of_blt_true (bool_and_left h)
  | _ :: tl, h, i + 1, hi =>
    witness_all_nonzero_of_check normSq tl (bool_and_right h) i (Nat.lt_of_succ_lt_succ hi)

/-! ### 5. `E8` Proof-Motif Canonical Lift Bridges (`witness_valid_all`, `witness_pairs_nat_ok`, `v1.8.0`) -/

/-- Monotonicity lift across weakened paired frame-witness validators (`0` axioms). -/
theorem checkAllValid_mono {α : Type u} {β : Type v} (v1 v2 : α → β → Bool)
    (himp : ∀ a b, v1 a b = true → v2 a b = true) :
    ∀ (xs : List α) (ys : List β), checkAllValid v1 xs ys = true → checkAllValid v2 xs ys = true
  | [], [], _ => rfl
  | [], _ :: _, h => Bool.noConfusion h
  | _ :: _, [], h => Bool.noConfusion h
  | x :: xs, y :: ys, h => by
    show (v2 x y && checkAllValid v2 xs ys) = true
    rw [himp x y (bool_and_left h), checkAllValid_mono v1 v2 himp xs ys (bool_and_right h)]
    rfl

/-- Canonical `E8` motif theorem `witness_valid_all`: lifts a decidable paired frame-witness
    check (`checkAllValid valid frames shifted = true`) into an arbitrary `Prop` invariant `P`
    over every aligned index (`0` axioms). -/
theorem witness_valid_all {α : Type u} {β : Type v}
    (valid : α → β → Bool) (P : α → β → Prop)
    (frames : List α) (shifted : List β)
    (hchk : checkAllValid valid frames shifted = true)
    (hlift : ∀ f s, valid f s = true → P f s) :
    frames.length = shifted.length ∧
    ∀ (i : Nat) (hf : i < frames.length) (hs : i < shifted.length),
      P frames[i] shifted[i] := by
  have ⟨hlen, hall⟩ := checkAllValid_sound valid frames shifted hchk
  exact ⟨hlen, fun i hf hs => hlift frames[i] shifted[i] (hall i hf hs)⟩

/-- Canonical `E8` motif theorem `witness_pairs_nat_ok`: lifts a decidable upper-triangular
    pairwise check (`checkAllNatPairs pairOk shifted = true`) into an arbitrary `Prop` relation
    `R` across all strict pairs `i < j` (`0` axioms). -/
theorem witness_pairs_nat_ok {β : Type v}
    (pairOk : β → β → Bool) (R : β → β → Prop)
    (shifted : List β)
    (hchk : checkAllNatPairs pairOk shifted = true)
    (hlift : ∀ s1 s2, pairOk s1 s2 = true → R s1 s2) :
    ∀ (i j : Nat) (hi : i < shifted.length) (hj : j < shifted.length),
      i < j → R shifted[i] shifted[j] := by
  intro i j hi hj hij
  exact hlift shifted[i] shifted[j] (checkAllNatPairs_sound pairOk shifted hchk i j hi hj hij)

/-- Unified one-shot `E8` lift combining `witness_valid_all` and `witness_pairs_nat_ok` from a
    single `checkWitnessCert valid pairOk frames shifted = true` decision (`0` axioms). -/
theorem witness_cert_valid_and_pairs_lift {α : Type u} {β : Type v}
    (valid : α → β → Bool) (pairOk : β → β → Bool)
    (P : α → β → Prop) (R : β → β → Prop)
    (frames : List α) (shifted : List β)
    (hchk : checkWitnessCert valid pairOk frames shifted = true)
    (hP : ∀ f s, valid f s = true → P f s)
    (hR : ∀ s1 s2, pairOk s1 s2 = true → R s1 s2) :
    frames.length = shifted.length ∧
    (∀ (i : Nat) (hf : i < frames.length) (hs : i < shifted.length), P frames[i] shifted[i]) ∧
    (∀ (i j : Nat) (hi : i < shifted.length) (hj : j < shifted.length),
      i < j → R shifted[i] shifted[j]) := by
  have ⟨hlen, hval⟩ := witness_valid_all valid P frames shifted (bool_and_left hchk) hP
  exact ⟨hlen, hval, witness_pairs_nat_ok pairOk R shifted (bool_and_right hchk) hR⟩

/-! ### 6. Cross-Repo `v2.0.0` `ShiftedProj`, `mkVec` & Shifted-Projection Bound Bridges -/

/-- Canonical shifted-Nat projection witness record unifying cross-repo `ShiftedProj` motifs. -/
structure ShiftedProj where
  shift : Nat
  coords : List Nat
  deriving Repr, DecidableEq

/-- Canonical shifted-projection vector constructor unifying cross-repo `mkVec` helpers. -/
def mkVec (shift : Nat) (coords : List Nat) : ShiftedProj :=
  ⟨shift, coords⟩

/-- Exact unshifted integer inner product of two `ShiftedProj` witnesses. -/
def shiftedProjDot (p q : ShiftedProj) : Int :=
  dotShiftedInt (p.shift : Int) (q.shift : Int) p.coords q.coords

/-- Decidable shifted-projection inner-product upper bound gate
    (`p.shift = q.shift ∧ p.coords.length = q.coords.length ∧ dot ≤ bound`). -/
def checkShiftedProjBound (bound : Int) (p q : ShiftedProj) : Bool :=
  decide (p.shift = q.shift) &&
    decide (p.coords.length = q.coords.length) &&
    decide (shiftedProjDot p q ≤ bound)

/-- Decidable strict upper-triangular all-pairs shifted-projection bound gate. -/
def checkAllShiftedProjPairs (bound : Int) (ps : List ShiftedProj) : Bool :=
  checkAllNatPairs (checkShiftedProjBound bound) ps

theorem mkVec_shift (shift : Nat) (coords : List Nat) :
    (mkVec shift coords).shift = shift := rfl

theorem mkVec_coords (shift : Nat) (coords : List Nat) :
    (mkVec shift coords).coords = coords := rfl

theorem dotShiftedInt_comm (si sj : Int) :
    ∀ (xs ys : List Nat), dotShiftedInt si sj xs ys = dotShiftedInt sj si ys xs
  | [], [] => rfl
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl
  | a :: as, b :: bs => by
    show ((a : Int) - si) * ((b : Int) - sj) + dotShiftedInt si sj as bs =
         ((b : Int) - sj) * ((a : Int) - si) + dotShiftedInt sj si bs as
    rw [Int.mul_comm ((a : Int) - si) ((b : Int) - sj), dotShiftedInt_comm si sj as bs]

theorem shiftedProjDot_comm (p q : ShiftedProj) :
    shiftedProjDot p q = shiftedProjDot q p :=
  dotShiftedInt_comm (p.shift : Int) (q.shift : Int) p.coords q.coords

theorem dotShiftedInt_self_nonneg (s : Int) :
    ∀ (xs : List Nat), (0 : Int) ≤ dotShiftedInt s s xs xs
  | [] => Int.le_refl 0
  | a :: as => by
    show (0 : Int) ≤ ((a : Int) - s) * ((a : Int) - s) + dotShiftedInt s s as as
    exact Int.add_nonneg (RatQ.int_sq_nonneg ((a : Int) - s)) (dotShiftedInt_self_nonneg s as)

theorem shiftedProjDot_self_nonneg (p : ShiftedProj) :
    (0 : Int) ≤ shiftedProjDot p p :=
  dotShiftedInt_self_nonneg (p.shift : Int) p.coords

theorem checkShiftedProjBound_sound (bound : Int) (p q : ShiftedProj)
    (h : checkShiftedProjBound bound p q = true) :
    p.shift = q.shift ∧ p.coords.length = q.coords.length ∧ shiftedProjDot p q ≤ bound :=
  ⟨of_decide_eq_true (bool_and_left (bool_and_left h)),
   of_decide_eq_true (bool_and_right (bool_and_left h)),
   of_decide_eq_true (bool_and_right h)⟩

theorem checkAllShiftedProjPairs_sound (bound : Int) (ps : List ShiftedProj)
    (h : checkAllShiftedProjPairs bound ps = true) :
    ∀ (i j : Nat) (hi : i < ps.length) (hj : j < ps.length),
      i < j → ps[i].shift = ps[j].shift ∧
        ps[i].coords.length = ps[j].coords.length ∧
        shiftedProjDot ps[i] ps[j] ≤ bound :=
  witness_pairs_nat_ok (checkShiftedProjBound bound)
    (fun p q => p.shift = q.shift ∧ p.coords.length = q.coords.length ∧ shiftedProjDot p q ≤ bound)
    ps h (fun p q hpq => checkShiftedProjBound_sound bound p q hpq)

/-! ### 7. Cross-Repo `v2.2.0` Canonical List Squared-Norm (`normSq`, `normSq_nonneg`, `normSq_eq_zero_iff`) -/

/-- Exact squared Euclidean norm `∑ x_i^2` of an integer coordinate vector (`List Int`). -/
def normSq : List Int → Int
  | [] => 0
  | a :: as => a * a + normSq as

/-- Squared Euclidean norm of a shifted-Nat projection witness (`shiftedProjDot p p`). -/
def shiftedProjNormSq (p : ShiftedProj) : Int :=
  shiftedProjDot p p

private theorem int_sq_eq_zero_iff (a : Int) : a * a = 0 ↔ a = 0 := by
  constructor
  · intro h
    cases a with
    | ofNat n =>
      cases n with
      | zero => rfl
      | succ k =>
        have hpos : (0 : Int) < ((k + 1) * (k + 1) : Nat) :=
          Int.ofNat_lt.mpr (Nat.mul_pos (Nat.succ_pos k) (Nat.succ_pos k))
        have heq : (Int.ofNat (k + 1)) * (Int.ofNat (k + 1)) = ((k + 1) * (k + 1) : Nat) := rfl
        rw [heq] at h
        rw [h] at hpos
        exact False.elim (Int.lt_irrefl 0 hpos)
    | negSucc k =>
      have hpos : (0 : Int) < ((k + 1) * (k + 1) : Nat) :=
        Int.ofNat_lt.mpr (Nat.mul_pos (Nat.succ_pos k) (Nat.succ_pos k))
      have heq : Int.negSucc k * Int.negSucc k = ((k + 1) * (k + 1) : Nat) := rfl
      rw [heq] at h
      rw [h] at hpos
      exact False.elim (Int.lt_irrefl 0 hpos)
  · intro h
    rw [h]
    rfl

private theorem int_add_eq_zero_of_nonneg {x y : Int}
    (hx : (0 : Int) ≤ x) (hy : (0 : Int) ≤ y) (hxy : x + y = 0) :
    x = 0 ∧ y = 0 := by
  have hxle : x ≤ 0 := by
    have h1 : x + 0 ≤ x + y := Int.add_le_add_left hy x
    rw [Int.add_zero, hxy] at h1
    exact h1
  have hx0 : x = 0 := Int.le_antisymm hxle hx
  rw [hx0, Int.zero_add] at hxy
  exact ⟨hx0, hxy⟩

theorem normSq_nil : normSq [] = 0 := rfl

theorem normSq_cons (a : Int) (as : List Int) : normSq (a :: as) = a * a + normSq as := rfl

theorem normSq_append (xs ys : List Int) : normSq (xs ++ ys) = normSq xs + normSq ys := by
  induction xs with
  | nil =>
    show normSq ys = 0 + normSq ys
    rw [Int.zero_add]
  | cons a as ih =>
    show a * a + normSq (as ++ ys) = (a * a + normSq as) + normSq ys
    rw [ih, Int.add_assoc]

theorem normSq_nonneg : ∀ (xs : List Int), (0 : Int) ≤ normSq xs
  | [] => Int.le_refl 0
  | a :: as => Int.add_nonneg (RatQ.int_sq_nonneg a) (normSq_nonneg as)

theorem normSq_eq_zero_iff (xs : List Int) : normSq xs = 0 ↔ ∀ x, x ∈ xs → x = 0 := by
  induction xs with
  | nil =>
    constructor
    · intro _ _ hx
      cases hx
    · intro _
      rfl
  | cons a as ih =>
    constructor
    · intro h
      have ⟨haa0, has0⟩ := int_add_eq_zero_of_nonneg (RatQ.int_sq_nonneg a) (normSq_nonneg as) h
      have ha0 : a = 0 := (int_sq_eq_zero_iff a).mp haa0
      have hrest : ∀ x, x ∈ as → x = 0 := ih.mp has0
      intro x hx
      cases hx with
      | head => exact ha0
      | tail _ hmem => exact hrest x hmem
    · intro hall
      have ha0 : a = 0 := hall a (List.Mem.head as)
      have has0 : normSq as = 0 := ih.mpr (fun y hy => hall y (List.Mem.tail a hy))
      show a * a + normSq as = 0
      rw [ha0, has0]
      rfl

theorem normSq_pos_of_nonzero_mem {xs : List Int} {x : Int}
    (hmem : x ∈ xs) (hne : x ≠ 0) : (0 : Int) < normSq xs := by
  have hnn : (0 : Int) ≤ normSq xs := normSq_nonneg xs
  have hnz : normSq xs ≠ 0 := by
    intro h0
    exact hne ((normSq_eq_zero_iff xs).mp h0 x hmem)
  cases h : normSq xs with
  | ofNat n =>
    cases n with
    | zero => exact False.elim (hnz h)
    | succ k => exact Int.ofNat_lt.mpr (Nat.succ_pos k)
  | negSucc k =>
    rw [h] at hnn
    exact False.elim (Int.not_le.mpr (Int.negSucc_lt_zero k) hnn)

private theorem dotShiftedInt_self_eq_normSq (s : Int) :
    ∀ (xs : List Nat),
      dotShiftedInt s s xs xs = normSq (xs.map (fun (a : Nat) => (a : Int) - s))
  | [] => rfl
  | a :: as => by
    show ((a : Int) - s) * ((a : Int) - s) + dotShiftedInt s s as as =
         ((a : Int) - s) * ((a : Int) - s) + normSq (as.map (fun (b : Nat) => (b : Int) - s))
    rw [dotShiftedInt_self_eq_normSq s as]

theorem shiftedProjNormSq_eq_normSq (p : ShiftedProj) :
    shiftedProjNormSq p = normSq (p.coords.map (fun (a : Nat) => (a : Int) - (p.shift : Int))) :=
  dotShiftedInt_self_eq_normSq (p.shift : Int) p.coords

theorem shiftedProjNormSq_nonneg (p : ShiftedProj) : (0 : Int) ≤ shiftedProjNormSq p :=
  shiftedProjDot_self_nonneg p

end ConstellationCore.PairwiseWitness
