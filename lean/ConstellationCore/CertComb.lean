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

/-! ### Soundness & Completeness Bridges (Zero `Classical.choice`) -/

private theorem bool_and_left {a b : Bool} (h : (a && b) = true) : a = true := by
  cases a with
  | true => rfl
  | false => exact Bool.noConfusion h

private theorem bool_and_right {a b : Bool} (h : (a && b) = true) : b = true := by
  cases a with
  | true => exact h
  | false => exact Bool.noConfusion h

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

end ConstellationCore.CertComb
