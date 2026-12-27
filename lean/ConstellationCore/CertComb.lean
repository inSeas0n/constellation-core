/-
  ConstellationCore.CertComb — Pillar 3: Decidable Certificate & Witness Soundness Combinators
  Pure Init-only Lean 4.37.0 (zero Mathlib, zero Classical.choice, zero sorryAx).
  Axiom ceiling: strictly <= {propext, Quot.sound}.
-/
import ConstellationCore.RatQ

namespace ConstellationCore.CertComb

open ConstellationCore
open ConstellationCore.RatQ

/-! ### Constructive Structural Certificate Checkers -/

def checkAll {α : Type u} (p : α → Bool) : List α → Bool
  | [] => true
  | x :: xs => p x && checkAll p xs

def checkAllPairs {α : Type u} (p : α → α → Bool) (xs : List α) : Bool :=
  checkAll (fun x => checkAll (fun y => p x y) xs) xs

def checkAllDistinctPairs {α : Type u} (p : α → α → Bool) : List α → Bool
  | [] => true
  | x :: xs => checkAll (p x) xs && checkAllDistinctPairs p xs

def witnessAllNonzero (xs : List Int) : Bool :=
  checkAll (fun x => decide (x ≠ 0)) xs

def checkMargin (lo hi gap : RatQ) : Bool :=
  decide (RatQ.le (RatQ.add lo gap) hi)

def checkAllMargins (gap : RatQ) (pairs : List (RatQ × RatQ)) : Bool :=
  checkAll (fun pr => checkMargin pr.1 pr.2 gap) pairs

def checkAllZip {α : Type u} {β : Type v} (p : α → β → Bool) : List α → List β → Bool
  | [], [] => true
  | [], _ :: _ => false
  | _ :: _, [] => false
  | x :: xs, y :: ys => p x y && checkAllZip p xs ys

/-! ### Constructive Boolean & Soundness/Completeness Bridges (Zero `Classical.choice`) -/

theorem bool_and_left {a b : Bool} (h : (a && b) = true) : a = true := by
  cases a with
  | true => rfl
  | false => exact Bool.noConfusion h

theorem bool_and_right {a b : Bool} (h : (a && b) = true) : b = true := by
  cases a with
  | true => exact h
  | false => exact Bool.noConfusion h

theorem bool_or_cases {a b : Bool} (h : (a || b) = true) : a = true ∨ b = true := by
  cases a with
  | true => exact Or.inl rfl
  | false => exact Or.inr h

theorem bool_eq_false_of_not_true {b : Bool} (h : b = true → False) : b = false := by
  cases b with
  | false => rfl
  | true => exact False.elim (h rfl)

theorem checkAll_sound {α : Type u} (p : α → Bool) (xs : List α)
    (h : checkAll p xs = true) : ∀ x, x ∈ xs → p x = true := by
  induction xs with
  | nil =>
    intro x hx
    cases hx
  | cons hd tl ih =>
    intro x hx
    have hhd : p hd = true := bool_and_left h
    have htl : checkAll p tl = true := bool_and_right h
    cases hx with
    | head => exact hhd
    | tail _ hmem => exact ih htl x hmem

theorem checkAll_complete {α : Type u} (p : α → Bool) (xs : List α)
    (h : ∀ x, x ∈ xs → p x = true) : checkAll p xs = true := by
  induction xs with
  | nil => rfl
  | cons hd tl ih =>
    show (p hd && checkAll p tl) = true
    have hhd : p hd = true := h hd (List.Mem.head tl)
    have htl : checkAll p tl = true := ih (fun x hx => h x (List.Mem.tail hd hx))
    rw [hhd, htl]
    rfl

theorem checkAll_iff {α : Type u} (p : α → Bool) (xs : List α) :
    checkAll p xs = true ↔ ∀ x, x ∈ xs → p x = true :=
  ⟨checkAll_sound p xs, checkAll_complete p xs⟩

theorem checkAllPairs_sound {α : Type u} (p : α → α → Bool) (xs : List α)
    (h : checkAllPairs p xs = true) :
    ∀ x, x ∈ xs → ∀ y, y ∈ xs → p x y = true := by
  intro x hx y hy
  have hrow : checkAll (fun z => p x z) xs = true :=
    checkAll_sound (fun a => checkAll (fun b => p a b) xs) xs h x hx
  exact checkAll_sound (fun z => p x z) xs hrow y hy

theorem checkAllDistinctPairs_sound {α : Type u} (p : α → α → Bool) (xs : List α)
    (h : checkAllDistinctPairs p xs = true) :
    ∀ a tl, xs = a :: tl → (∀ b, b ∈ tl → p a b = true) ∧ checkAllDistinctPairs p tl = true := by
  intro a tl heq
  rw [heq] at h
  exact ⟨checkAll_sound (p a) tl (bool_and_left h), bool_and_right h⟩

theorem witnessAllNonzero_sound (xs : List Int)
    (h : witnessAllNonzero xs = true) : ∀ x, x ∈ xs → x ≠ 0 := by
  intro x hx
  have hd : decide (x ≠ 0) = true :=
    checkAll_sound (fun z => decide (z ≠ 0)) xs h x hx
  exact of_decide_eq_true hd

theorem checkMargin_sound (lo hi gap : RatQ)
    (h : checkMargin lo hi gap = true) : RatQ.le (RatQ.add lo gap) hi :=
  of_decide_eq_true h

theorem checkMargin_strict {lo hi gap : RatQ}
    (h : checkMargin lo hi gap = true) (hpos : RatQ.lt RatQ.zero gap) :
    RatQ.lt lo hi :=
  RatQ.lt_of_lt_of_le (RatQ.lt_add_of_pos_right lo gap hpos) (checkMargin_sound lo hi gap h)

theorem checkAllMargins_sound (gap : RatQ) (pairs : List (RatQ × RatQ))
    (h : checkAllMargins gap pairs = true) :
    ∀ pr, pr ∈ pairs → RatQ.le (RatQ.add pr.1 gap) pr.2 := by
  intro pr hmem
  have hm : checkMargin pr.1 pr.2 gap = true :=
    checkAll_sound (fun (p : RatQ × RatQ) => checkMargin p.1 p.2 gap) pairs h pr hmem
  exact checkMargin_sound pr.1 pr.2 gap hm

theorem checkAllZip_length {α : Type u} {β : Type v} (p : α → β → Bool) :
    ∀ (xs : List α) (ys : List β), checkAllZip p xs ys = true → xs.length = ys.length
  | [], [] => fun _ => rfl
  | [], _ :: _ => fun h => Bool.noConfusion h
  | _ :: _, [] => fun h => Bool.noConfusion h
  | _ :: xs, _ :: ys => fun h => congrArg Nat.succ (checkAllZip_length p xs ys (bool_and_right h))

theorem checkAllZip_sound {α : Type u} {β : Type v} (p : α → β → Bool) :
    ∀ (xs : List α) (ys : List β),
      checkAllZip p xs ys = true →
      xs.length = ys.length ∧
      ∀ (i : Nat) (hx : i < xs.length) (hy : i < ys.length), p xs[i] ys[i] = true
  | [], [] => fun _ => ⟨rfl, fun _ hx _ => False.elim (Nat.not_lt_zero _ hx)⟩
  | [], _ :: _ => fun h => Bool.noConfusion h
  | _ :: _, [] => fun h => Bool.noConfusion h
  | x :: xs, y :: ys => fun h => by
    have hhd : p x y = true := bool_and_left h
    have ih := checkAllZip_sound p xs ys (bool_and_right h)
    refine ⟨congrArg Nat.succ ih.1, ?_⟩
    intro i hx hy
    cases i with
    | zero => exact hhd
    | succ k => exact ih.2 k (Nat.lt_of_succ_lt_succ hx) (Nat.lt_of_succ_lt_succ hy)

theorem checkAllZip_complete {α : Type u} {β : Type v} (p : α → β → Bool) :
    ∀ (xs : List α) (ys : List β),
      xs.length = ys.length →
      (∀ (i : Nat) (hx : i < xs.length) (hy : i < ys.length), p xs[i] ys[i] = true) →
      checkAllZip p xs ys = true
  | [], [] => fun _ _ => rfl
  | [], _ :: _ => fun hlen _ => Nat.noConfusion hlen
  | _ :: _, [] => fun hlen _ => Nat.noConfusion hlen
  | x :: xs, y :: ys => fun hlen hall => by
    show (p x y && checkAllZip p xs ys) = true
    have hhd : p x y = true := hall 0 (Nat.zero_lt_succ _) (Nat.zero_lt_succ _)
    have htl : checkAllZip p xs ys = true :=
      checkAllZip_complete p xs ys (Nat.succ.inj hlen)
        (fun k hx hy => hall (k + 1) (Nat.succ_lt_succ hx) (Nat.succ_lt_succ hy))
    rw [hhd, htl]
    rfl

theorem checkAllZip_iff {α : Type u} {β : Type v} (p : α → β → Bool) (xs : List α) (ys : List β) :
    checkAllZip p xs ys = true ↔
      (xs.length = ys.length ∧
       ∀ (i : Nat) (hx : i < xs.length) (hy : i < ys.length), p xs[i] ys[i] = true) :=
  ⟨checkAllZip_sound p xs ys, fun h => checkAllZip_complete p xs ys h.1 h.2⟩

theorem checkAllZip_append {α : Type u} {β : Type v} (p : α → β → Bool) :
    ∀ (xs1 xs2 : List α) (ys1 ys2 : List β),
      xs1.length = ys1.length →
      checkAllZip p (xs1 ++ xs2) (ys1 ++ ys2) = (checkAllZip p xs1 ys1 && checkAllZip p xs2 ys2)
  | [], xs2, [], ys2 => fun _ => by
    show checkAllZip p xs2 ys2 = (true && checkAllZip p xs2 ys2)
    cases checkAllZip p xs2 ys2 <;> rfl
  | [], _, _ :: _, _ => fun hlen => Nat.noConfusion hlen
  | _ :: _, _, [], _ => fun hlen => Nat.noConfusion hlen
  | x :: xs1, xs2, y :: ys1, ys2 => fun hlen => by
    show (p x y && checkAllZip p (xs1 ++ xs2) (ys1 ++ ys2)) =
      ((p x y && checkAllZip p xs1 ys1) && checkAllZip p xs2 ys2)
    rw [checkAllZip_append p xs1 xs2 ys1 ys2 (Nat.succ.inj hlen)]
    cases p x y <;> cases checkAllZip p xs1 ys1 <;> cases checkAllZip p xs2 ys2 <;> rfl

/-! ### `v2.3.0` Evergreen E8 Canon: Zero-Axiom `containsNat` Membership Combinators -/

/-- Decidable `Nat` list membership checker unifying 4-repo `containsNat` canon (`sum_in_deg = 72`). -/
def containsNat (x : Nat) : List Nat → Bool
  | [] => false
  | y :: ys => decide (x = y) || containsNat x ys

theorem containsNat_sound (x : Nat) (xs : List Nat) (h : containsNat x xs = true) : x ∈ xs := by
  induction xs with
  | nil => exact False.elim (Bool.noConfusion h)
  | cons y ys ih =>
    cases bool_or_cases h with
    | inl heq =>
      have hxy : x = y := of_decide_eq_true heq
      rw [hxy]
      exact List.Mem.head ys
    | inr htl =>
      exact List.Mem.tail y (ih htl)

theorem containsNat_complete (x : Nat) (xs : List Nat) (h : x ∈ xs) : containsNat x xs = true := by
  induction xs with
  | nil => cases h
  | cons y ys ih =>
    cases h with
    | head =>
      show (decide (x = x) || containsNat x ys) = true
      have hxx : decide (x = x) = true := decide_eq_true rfl
      rw [hxx]
      rfl
    | tail _ hmem =>
      show (decide (x = y) || containsNat x ys) = true
      rw [ih hmem]
      cases decide (x = y) <;> rfl

theorem containsNat_iff (x : Nat) (xs : List Nat) : containsNat x xs = true ↔ x ∈ xs :=
  ⟨containsNat_sound x xs, containsNat_complete x xs⟩

theorem containsNat_append (x : Nat) (xs ys : List Nat) :
    containsNat x (xs ++ ys) = (containsNat x xs || containsNat x ys) := by
  induction xs with
  | nil => rfl
  | cons z zs ih =>
    show (decide (x = z) || containsNat x (zs ++ ys)) =
      ((decide (x = z) || containsNat x zs) || containsNat x ys)
    rw [ih]
    cases decide (x = z) <;> cases containsNat x zs <;> cases containsNat x ys <;> rfl

end ConstellationCore.CertComb
