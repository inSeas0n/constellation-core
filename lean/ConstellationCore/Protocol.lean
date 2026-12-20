/-
  ConstellationCore.Protocol — Pillar 4: Transition-System Safety, Epoch Monotonicity,
  Finite Pigeonhole Quorum Intersection & Exact Rational Finite-Info Tangent Bounds.
  Pure Init-only Lean 4.37.0 (zero Mathlib, zero Classical.choice, zero sorryAx).
  Axiom ceiling: strictly <= {propext, Quot.sound}.
-/
import ConstellationCore.RatQ
import ConstellationCore.LinAlg

namespace ConstellationCore.Protocol

open ConstellationCore
open ConstellationCore.RatQ
open ConstellationCore.LinAlg

/-! ### Transition Systems & Reachability Invariant Induction -/

structure TransSys (S : Type u) where
  init : S → Prop
  step : S → S → Prop

inductive Reachable {S : Type u} (sys : TransSys S) : S → Prop where
  | init {s : S} : sys.init s → Reachable sys s
  | step {s s' : S} : Reachable sys s → sys.step s s' → Reachable sys s'

def InvPreserved {S : Type u} (sys : TransSys S) (Inv : S → Prop) : Prop :=
  (∀ s, sys.init s → Inv s) ∧ (∀ s s', Inv s → sys.step s s' → Inv s')

theorem inv_holds_all_reachable {S : Type u} (sys : TransSys S) (Inv : S → Prop)
    (h : InvPreserved sys Inv) : ∀ s, Reachable sys s → Inv s := by
  intro s hr
  induction hr with
  | init hinit => exact h.1 _ hinit
  | step _ hstep ih => exact h.2 _ _ ih hstep

/-! ### Monotone Epoch / Nonce Anti-Rollback (`EpochMono`) -/

def EpochMono {S : Type u} (sys : TransSys S) (epoch : S → Nat) : Prop :=
  ∀ s s', sys.step s s' → epoch s ≤ epoch s'

inductive ReachableFrom {S : Type u} (sys : TransSys S) (s0 : S) : S → Prop where
  | refl : ReachableFrom sys s0 s0
  | step {s s' : S} : ReachableFrom sys s0 s → sys.step s s' → ReachableFrom sys s0 s'

theorem epoch_mono_reachable {S : Type u} (sys : TransSys S) (epoch : S → Nat)
    (hmono : EpochMono sys epoch) {s0 s : S} (hr : ReachableFrom sys s0 s) :
    epoch s0 ≤ epoch s := by
  induction hr with
  | refl => exact Nat.le_refl (epoch s0)
  | step _ hstep ih => exact Nat.le_trans ih (hmono _ _ hstep)

theorem epoch_no_rollback {S : Type u} (sys : TransSys S) (epoch : S → Nat)
    (hmono : EpochMono sys epoch) {s0 s : S} (hr : ReachableFrom sys s0 s)
    (hlt : epoch s < epoch s0) : False :=
  Nat.not_lt_of_ge (epoch_mono_reachable sys epoch hmono hr) hlt

/-! ### Finite Pigeonhole Quorum Intersection on `Fin n` Decidable Bitsets -/

def boolBit (b : Bool) : Nat :=
  match b with
  | true => 1
  | false => 0

def countFin : {n : Nat} → (Fin n → Bool) → Nat
  | 0, _ => 0
  | n + 1, p =>
    countFin (fun i : Fin n => p ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) +
      boolBit (p ⟨n, Nat.lt_succ_self n⟩)

private theorem boolBit_le_one (b : Bool) : boolBit b ≤ 1 := by
  cases b with
  | true => exact Nat.le_refl 1
  | false => exact Nat.zero_le 1

private theorem boolBit_union_inter (a b : Bool) :
    boolBit (a || b) + boolBit (a && b) = boolBit a + boolBit b := by
  cases a <;> cases b <;> rfl

theorem countFin_le {n : Nat} (p : Fin n → Bool) : countFin p ≤ n := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ n ih =>
    show countFin (fun i : Fin n => p ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) +
         boolBit (p ⟨n, Nat.lt_succ_self n⟩) ≤ n + 1
    exact Nat.add_le_add (ih _) (boolBit_le_one _)

theorem countFin_union_inter {n : Nat} (p q : Fin n → Bool) :
    countFin (fun i => p i || q i) + countFin (fun i => p i && q i) =
    countFin p + countFin q := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show (countFin (fun i : Fin n => p ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ ||
                                     q ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) +
          boolBit (p ⟨n, Nat.lt_succ_self n⟩ || q ⟨n, Nat.lt_succ_self n⟩)) +
         (countFin (fun i : Fin n => p ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ &&
                                     q ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) +
          boolBit (p ⟨n, Nat.lt_succ_self n⟩ && q ⟨n, Nat.lt_succ_self n⟩)) =
         (countFin (fun i : Fin n => p ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) +
          boolBit (p ⟨n, Nat.lt_succ_self n⟩)) +
         (countFin (fun i : Fin n => q ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) +
          boolBit (q ⟨n, Nat.lt_succ_self n⟩))
    have hsub := ih (fun i => p ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
                    (fun i => q ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
    have hbit := boolBit_union_inter (p ⟨n, Nat.lt_succ_self n⟩) (q ⟨n, Nat.lt_succ_self n⟩)
    have hlhs :
        ∀ a b c d : Nat, (a + b) + (c + d) = (a + c) + (b + d) := by
      intro a b c d
      rw [Nat.add_assoc a b (c + d), Nat.add_left_comm b c d, ← Nat.add_assoc a c (b + d)]
    exact Eq.trans (hlhs _ _ _ _) (Eq.trans (by rw [hsub, hbit]) (hlhs _ _ _ _).symm)

theorem exists_of_countFin_pos {n : Nat} (p : Fin n → Bool) (h : 0 < countFin p) :
    ∃ i : Fin n, p i = true := by
  induction n with
  | zero => exact False.elim (Nat.not_lt_zero 0 h)
  | succ n ih =>
    cases hlast : p ⟨n, Nat.lt_succ_self n⟩ with
    | true => exact ⟨⟨n, Nat.lt_succ_self n⟩, hlast⟩
    | false =>
      have hprev : 0 < countFin (fun i : Fin n => p ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) := by
        have heq : countFin p =
            countFin (fun i : Fin n => p ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) + 0 := by
          show countFin (fun i : Fin n => p ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) +
               boolBit (p ⟨n, Nat.lt_succ_self n⟩) = _
          rw [hlast]
          rfl
        rw [heq, Nat.add_zero] at h
        exact h
      match ih (fun i => p ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) hprev with
      | ⟨j, hj⟩ => exact ⟨⟨j.val, Nat.lt_succ_of_lt j.isLt⟩, hj⟩

/-- Finite pigeonhole quorum intersection (`2 * q > n -> ∃ v, Q1 v ∧ Q2 v`, `0` choice). -/
theorem quorum_intersection {n q : Nat} (Q1 Q2 : Fin n → Bool)
    (h1 : q ≤ countFin Q1) (h2 : q ≤ countFin Q2) (hmaj : n < 2 * q) :
    ∃ v : Fin n, Q1 v = true ∧ Q2 v = true := by
  have h2q : 2 * q = q + q := by
    rw [Nat.succ_mul 1 q, Nat.one_mul]
  have hsum : n < countFin Q1 + countFin Q2 := by
    rw [h2q] at hmaj
    exact Nat.lt_of_lt_of_le hmaj (Nat.add_le_add h1 h2)
  have hu : countFin (fun i => Q1 i || Q2 i) ≤ n := countFin_le _
  have hgt : countFin (fun i => Q1 i || Q2 i) <
             countFin (fun i => Q1 i || Q2 i) + countFin (fun i => Q1 i && Q2 i) := by
    rw [countFin_union_inter Q1 Q2]
    exact Nat.lt_of_le_of_lt hu hsum
  have hinter_pos : 0 < countFin (fun i => Q1 i && Q2 i) := by
    cases hk : countFin (fun i => Q1 i && Q2 i) with
    | zero =>
      rw [hk, Nat.add_zero] at hgt
      exact False.elim (Nat.lt_irrefl _ hgt)
    | succ k => exact Nat.zero_lt_succ k
  match exists_of_countFin_pos (fun i => Q1 i && Q2 i) hinter_pos with
  | ⟨v, hv⟩ =>
    cases hq1 : Q1 v with
    | false =>
      rw [hq1] at hv
      exact False.elim (Bool.noConfusion hv)
    | true =>
      rw [hq1] at hv
      exact ⟨v, hq1, hv⟩

/-! ### Exact Rational Finite-Info / Padé Log & Gibbs / Chi-Square Tangent Bounds -/

/-- Exact rational lower tangent `x / (1 + x)` for `x ≥ 0`. -/
def logLowerNonneg (x : RatQ) : RatQ :=
  ⟨x.num, x.num.toNat + x.den, Nat.add_pos_right x.num.toNat x.den_pos⟩

/-- Exact rational `[1,1]` Padé approximation `2x / (2 + x)` for `x ≥ 0`. -/
def padeLogNonneg (x : RatQ) : RatQ :=
  ⟨2 * x.num, x.num.toNat + 2 * x.den,
    Nat.add_pos_right x.num.toNat (Nat.mul_pos (by decide : 0 < 2) x.den_pos)⟩

/-- Exact rational bracket `x / (1 + x) ≤ 2x / (2 + x) ≤ x` for all `x ≥ 0` (`0` choice). -/
theorem log_tangent_sandwich (x : RatQ) (hx : RatQ.le RatQ.zero x) :
    RatQ.le (logLowerNonneg x) (padeLogNonneg x) ∧ RatQ.le (padeLogNonneg x) x := by
  have hxnum : (0 : Int) ≤ x.num := (RatQ.zero_le_iff x).mp hx
  have htoNat : (x.num.toNat : Int) = x.num := Int.toNat_of_nonneg hxnum
  have hsq : (0 : Int) ≤ x.num * x.num := int_sq_nonneg x.num
  have h11 : (2 : Int) = 1 + 1 := rfl
  have h2cast : ((2 : Nat) : Int) = 2 := rfl
  constructor
  · show x.num * ((x.num.toNat + 2 * x.den : Nat) : Int) ≤
         (2 * x.num) * ((x.num.toNat + x.den : Nat) : Int)
    rw [Int.natCast_add, Int.natCast_add, Int.natCast_mul, h2cast, htoNat]
    rw [Int.mul_add, Int.mul_add]
    have hleft : x.num * (2 * (x.den : Int)) = 2 * x.num * (x.den : Int) := by
      rw [← Int.mul_assoc, Int.mul_comm x.num 2]
    have hright : 2 * x.num * x.num = x.num * x.num + x.num * x.num := by
      rw [h11, Int.add_mul, Int.one_mul, Int.add_mul]
    rw [hleft, hright]
    have hstep := Int.add_le_add_left hsq (x.num * x.num)
    rw [Int.add_zero] at hstep
    exact Int.add_le_add_right hstep (2 * x.num * (x.den : Int))
  · show (2 * x.num) * (x.den : Int) ≤
         x.num * ((x.num.toNat + 2 * x.den : Nat) : Int)
    rw [Int.natCast_add, Int.natCast_mul, h2cast, htoNat, Int.mul_add]
    have hleft : x.num * (2 * (x.den : Int)) = 2 * x.num * (x.den : Int) := by
      rw [← Int.mul_assoc, Int.mul_comm x.num 2]
    rw [hleft]
    have hstep := Int.add_le_add_right hsq (2 * x.num * (x.den : Int))
    rw [Int.zero_add] at hstep
    exact hstep

/-- Exact rational Pearson chi-square term `(p - q)^2 / q` for `q > 0`. -/
def chiSqTerm (p q : RatQ) (hq : RatQ.lt RatQ.zero q) : RatQ :=
  RatQ.divPos (RatQ.sq (RatQ.sub p q)) q hq

theorem chiSqTerm_nonneg (p q : RatQ) (hq : RatQ.lt RatQ.zero q) :
    RatQ.le RatQ.zero (chiSqTerm p q hq) := by
  rw [RatQ.zero_le_iff]
  show (0 : Int) ≤ (RatQ.sub p q).num * (RatQ.sub p q).num * (q.den : Int)
  exact int_mul_nonneg (int_sq_nonneg _) (RatQ.den_int_nonneg q)

/-- Exact rational finite-info Gibbs/chi-square divergence sum over `Fin n` is non-negative. -/
def chiSqFin {n : Nat} (p q : Fin n → RatQ) (hq : ∀ i, RatQ.lt RatQ.zero (q i)) : RatQ :=
  sumFinRatQ (fun i => chiSqTerm (p i) (q i) (hq i))

theorem chiSqFin_nonneg {n : Nat} (p q : Fin n → RatQ) (hq : ∀ i, RatQ.lt RatQ.zero (q i)) :
    RatQ.le RatQ.zero (chiSqFin p q hq) :=
  sumFinRatQ_nonneg (fun i => chiSqTerm_nonneg (p i) (q i) (hq i))

end ConstellationCore.Protocol
