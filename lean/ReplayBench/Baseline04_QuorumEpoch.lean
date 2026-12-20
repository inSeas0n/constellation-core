/-
  ReplayBench 04 Baseline (Inline Self-Contained Pure-Init, zero ConstellationCore import):
  Proves the identical consensus epoch anti-rollback + quorum intersection theorem inline.
-/

namespace ReplayBench.Baseline04

structure TransSys (S : Type) where
  init : S → Prop
  step : S → S → Prop

def EpochMono {S : Type} (sys : TransSys S) (epoch : S → Nat) : Prop :=
  ∀ s s', sys.step s s' → epoch s ≤ epoch s'

inductive ReachableFrom {S : Type} (sys : TransSys S) (s0 : S) : S → Prop where
  | refl : ReachableFrom sys s0 s0
  | step {s s' : S} : ReachableFrom sys s0 s → sys.step s s' → ReachableFrom sys s0 s'

def boolBit (b : Bool) : Nat :=
  match b with | true => 1 | false => 0

def countFin : {n : Nat} → (Fin n → Bool) → Nat
  | 0, _ => 0
  | n + 1, p =>
    countFin (fun i : Fin n => p ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) +
      boolBit (p ⟨n, Nat.lt_succ_self n⟩)

private theorem epoch_mono_reach {S : Type} (sys : TransSys S) (epoch : S → Nat)
    (hmono : EpochMono sys epoch) {s0 s : S} (hr : ReachableFrom sys s0 s) :
    epoch s0 ≤ epoch s := by
  induction hr with
  | refl => exact Nat.le_refl _
  | step _ hs ih => exact Nat.le_trans ih (hmono _ _ hs)

private theorem bbit_le (b : Bool) : boolBit b ≤ 1 := by
  cases b with | true => exact Nat.le_refl 1 | false => exact Nat.zero_le 1

private theorem bbit_ui (a b : Bool) :
    boolBit (a || b) + boolBit (a && b) = boolBit a + boolBit b := by
  cases a <;> cases b <;> rfl

private theorem cfin_le {n : Nat} (p : Fin n → Bool) : countFin p ≤ n := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ n ih => exact Nat.add_le_add (ih _) (bbit_le _)

private theorem cfin_ui {n : Nat} (p q : Fin n → Bool) :
    countFin (fun i => p i || q i) + countFin (fun i => p i && q i) = countFin p + countFin q := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hs := ih (fun i => p ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
                  (fun i => q ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
    have hb := bbit_ui (p ⟨n, Nat.lt_succ_self n⟩) (q ⟨n, Nat.lt_succ_self n⟩)
    have h4 : ∀ a b c d : Nat, (a + b) + (c + d) = (a + c) + (b + d) := by
      intro a b c d
      rw [Nat.add_assoc a b (c + d), Nat.add_left_comm b c d, ← Nat.add_assoc a c (b + d)]
    exact Eq.trans (h4 _ _ _ _) (Eq.trans (by rw [hs, hb]) (h4 _ _ _ _).symm)

private theorem ex_of_pos {n : Nat} (p : Fin n → Bool) (h : 0 < countFin p) :
    ∃ i : Fin n, p i = true := by
  induction n with
  | zero => exact False.elim (Nat.not_lt_zero 0 h)
  | succ n ih =>
    cases hl : p ⟨n, Nat.lt_succ_self n⟩ with
    | true => exact ⟨⟨n, Nat.lt_succ_self n⟩, hl⟩
    | false =>
      have hp : 0 < countFin (fun i : Fin n => p ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) := by
        have heq : countFin p =
            countFin (fun i : Fin n => p ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) + 0 := by
          show countFin (fun i : Fin n => p ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) +
               boolBit (p ⟨n, Nat.lt_succ_self n⟩) = _
          rw [hl]; rfl
        rw [heq, Nat.add_zero] at h
        exact h
      match ih (fun i => p ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) hp with
      | ⟨j, hj⟩ => exact ⟨⟨j.val, Nat.lt_succ_of_lt j.isLt⟩, hj⟩

theorem consumer_consensus_safety {S : Type} (sys : TransSys S) (epoch : S → Nat)
    (hmono : EpochMono sys epoch) {s0 s : S} (hr : ReachableFrom sys s0 s)
    {n q : Nat} (Q1 Q2 : Fin n → Bool)
    (h1 : q ≤ countFin Q1) (h2 : q ≤ countFin Q2) (hmaj : n < 2 * q) :
    (¬ (epoch s < epoch s0)) ∧ (∃ v : Fin n, Q1 v = true ∧ Q2 v = true) := by
  constructor
  · exact fun hlt => Nat.not_lt_of_ge (epoch_mono_reach sys epoch hmono hr) hlt
  · have h2q : 2 * q = q + q := by rw [Nat.succ_mul 1 q, Nat.one_mul]
    rw [h2q] at hmaj
    have hsum := Nat.lt_of_lt_of_le hmaj (Nat.add_le_add h1 h2)
    have hgt : countFin (fun i => Q1 i || Q2 i) <
        countFin (fun i => Q1 i || Q2 i) + countFin (fun i => Q1 i && Q2 i) := by
      rw [cfin_ui Q1 Q2]; exact Nat.lt_of_le_of_lt (cfin_le _) hsum
    have hpos : 0 < countFin (fun i => Q1 i && Q2 i) := by
      cases hk : countFin (fun i => Q1 i && Q2 i) with
      | zero => rw [hk, Nat.add_zero] at hgt; exact False.elim (Nat.lt_irrefl _ hgt)
      | succ k => exact Nat.zero_lt_succ k
    match ex_of_pos (fun i => Q1 i && Q2 i) hpos with
    | ⟨v, hv⟩ =>
      cases hq1 : Q1 v with
      | false => rw [hq1] at hv; exact False.elim (Bool.noConfusion hv)
      | true => rw [hq1] at hv; exact ⟨v, hq1, hv⟩

end ReplayBench.Baseline04
