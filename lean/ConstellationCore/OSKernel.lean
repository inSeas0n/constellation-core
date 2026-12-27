/-
  ConstellationCore.OSKernel — Pillar 21: Operating Systems Scheduling & Capability Confinement
  Pure Init-only Lean 4.37.0 (zero Mathlib, zero Classical.choice, zero Quot.sound, zero sorryAx).
  Axiom ceiling: strictly <= {propext}.

  Formalizes exact kernel invariants grounded in os-kernel-virt-runtimes-rag:
  1. Linux EEVDF scheduler exact weighted virtual-lag conservation `sum_i w_i (M - W * v_i) = 0`,
     constructive starvation-freedom (every non-empty positive-weight runqueue has >= 1 eligible task),
     negative-lag exclusion, and earliest-virtual-deadline optimality among eligible tasks.
  2. Landlock LSM hierarchical capability confinement: monotone rights narrowing across stacked
     rulesets (`landlock_restrict_self` / `fork` / `exec`) and path-confined access inheritance.
-/
import ConstellationCore.RatQ
import ConstellationCore.ByteSec
import ConstellationCore.CertComb

namespace ConstellationCore.OSKernel

open ConstellationCore
open ConstellationCore.ByteSec
open ConstellationCore.CertComb

/-! ### Linux EEVDF Scheduler Virtual-Lag Conservation & Eligibility -/

structure EevdfTask where
  tid : Nat
  weight : Nat
  vruntime : Int
  slice : Nat
  deriving Repr, DecidableEq

def totalWeight : List EevdfTask → Nat
  | [] => 0
  | t :: rest => t.weight + totalWeight rest

def weightedVruntime : List EevdfTask → Int
  | [] => 0
  | t :: rest => (t.weight : Int) * t.vruntime + weightedVruntime rest

def scaledLag (W : Nat) (M : Int) (t : EevdfTask) : Int :=
  M - (W : Int) * t.vruntime

def sumWeightedLag (W : Nat) (M : Int) : List EevdfTask → Int
  | [] => 0
  | t :: rest => (t.weight : Int) * scaledLag W M t + sumWeightedLag W M rest

private theorem int_sub_add_sub (a b c d : Int) : (a - b) + (c - d) = (a + c) - (b + d) := by
  rw [Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.neg_add]
  rw [Int.add_assoc a (-b) (c + -d), Int.add_left_comm (-b) c (-d), ← Int.add_assoc a c (-b + -d)]

theorem sumWeightedLag_formula (W : Nat) (M : Int) :
    ∀ ts : List EevdfTask,
      sumWeightedLag W M ts = (totalWeight ts : Int) * M - (W : Int) * weightedVruntime ts
  | [] => by
    simp only [sumWeightedLag, totalWeight, weightedVruntime, Int.natCast_zero, Int.zero_mul,
      Int.mul_zero, Int.sub_self]
  | t :: rest => by
    simp only [sumWeightedLag, totalWeight, weightedVruntime, scaledLag]
    rw [sumWeightedLag_formula W M rest]
    rw [Int.natCast_add, Int.add_mul, Int.mul_add, Int.mul_sub]
    have hswap : (t.weight : Int) * ((W : Int) * t.vruntime) =
        (W : Int) * ((t.weight : Int) * t.vruntime) := by
      rw [← Int.mul_assoc, Int.mul_comm (t.weight : Int) (W : Int), Int.mul_assoc]
    rw [hswap]
    exact int_sub_add_sub _ _ _ _

/-- Exact Linux EEVDF zero weighted-lag conservation: `sum_i w_i * (M - W * v_i) = 0`. -/
theorem eevdf_weighted_lag_conservation (ts : List EevdfTask) :
    sumWeightedLag (totalWeight ts) (weightedVruntime ts) ts = 0 := by
  rw [sumWeightedLag_formula]
  exact Int.sub_self _

def isEligible (W : Nat) (M : Int) (t : EevdfTask) : Bool :=
  decide (0 ≤ scaledLag W M t)

def findFirstEligible (W : Nat) (M : Int) : List EevdfTask → Option EevdfTask
  | [] => none
  | t :: rest => if isEligible W M t then some t else findFirstEligible W M rest

theorem sumWeightedLag_neg_of_findFirstEligible_none (W : Nat) (M : Int) :
    ∀ ts : List EevdfTask,
      ts ≠ [] →
      (∀ t, t ∈ ts → 0 < t.weight) →
      findFirstEligible W M ts = none →
      sumWeightedLag W M ts < 0
  | [], hne, _, _ => False.elim (hne rfl)
  | [t], _, hw, hnone => by
    simp only [findFirstEligible] at hnone
    cases he : isEligible W M t with
    | true => simp [he] at hnone
    | false =>
      have hneg : scaledLag W M t < 0 := by
        unfold isEligible at he
        exact Int.not_le.mp (of_decide_eq_false he)
      have hwt : (0 : Int) < (t.weight : Int) := Int.ofNat_lt.mpr (hw t List.mem_cons_self)
      simp only [sumWeightedLag, Int.add_zero]
      have hmul : (t.weight : Int) * scaledLag W M t < (t.weight : Int) * 0 :=
        Int.mul_lt_mul_of_pos_left hneg hwt
      rw [Int.mul_zero] at hmul
      exact hmul
  | t :: u :: rest, _, hw, hnone => by
    simp only [findFirstEligible] at hnone
    cases he : isEligible W M t with
    | true => simp [he] at hnone
    | false =>
      simp only [he, Bool.false_eq_true, ↓reduceIte] at hnone
      have hneg : scaledLag W M t < 0 := by
        unfold isEligible at he
        exact Int.not_le.mp (of_decide_eq_false he)
      have hwt : (0 : Int) < (t.weight : Int) := Int.ofNat_lt.mpr (hw t List.mem_cons_self)
      have hterm : (t.weight : Int) * scaledLag W M t < 0 := by
        have hmul := Int.mul_lt_mul_of_pos_left hneg hwt
        rw [Int.mul_zero] at hmul
        exact hmul
      have hrest_neg : sumWeightedLag W M (u :: rest) < 0 :=
        sumWeightedLag_neg_of_findFirstEligible_none W M (u :: rest)
          (by intro h; cases h)
          (fun x hx => hw x (List.mem_cons_of_mem t hx))
          hnone
      simp only [sumWeightedLag]
      exact Int.add_lt_add_of_lt_of_le hterm (Int.le_of_lt hrest_neg)

/-- Constructive EEVDF starvation-freedom: every non-empty positive-weight runqueue has >= 1 eligible task. -/
theorem eevdf_exists_eligible_of_nonempty (ts : List EevdfTask)
    (hne : ts ≠ []) (hw : ∀ t, t ∈ ts → 0 < t.weight) :
    findFirstEligible (totalWeight ts) (weightedVruntime ts) ts ≠ none := by
  intro hnone
  have hneg := sumWeightedLag_neg_of_findFirstEligible_none
    (totalWeight ts) (weightedVruntime ts) ts hne hw hnone
  have hzero := eevdf_weighted_lag_conservation ts
  rw [hzero] at hneg
  exact Int.lt_irrefl 0 hneg

/-- Exact cleared-denominator virtual deadline order: `v1 + r1/w1 <= v2 + r2/w2`. -/
def deadlineLe (a b : EevdfTask) : Bool :=
  decide ((a.vruntime * (a.weight : Int) + (a.slice : Int)) * (b.weight : Int) ≤
    (b.vruntime * (b.weight : Int) + (b.slice : Int)) * (a.weight : Int))

theorem deadlineLe_refl (a : EevdfTask) : deadlineLe a a = true := by
  unfold deadlineLe
  exact decide_eq_true (Int.le_refl _)

theorem deadlineLe_trans {a b c : EevdfTask}
    (hb : 0 < b.weight)
    (hab : deadlineLe a b = true) (hbc : deadlineLe b c = true) :
    deadlineLe a c = true := by
  unfold deadlineLe at *
  simp only [decide_eq_true_eq] at *
  have hbw : (0 : Int) < (b.weight : Int) := Int.ofNat_lt.mpr hb
  have haw : (0 : Int) ≤ (a.weight : Int) := Int.natCast_nonneg a.weight
  have hcw : (0 : Int) ≤ (c.weight : Int) := Int.natCast_nonneg c.weight
  have h1 := Int.mul_le_mul_of_nonneg_right hab hcw
  have h2 := Int.mul_le_mul_of_nonneg_right hbc haw
  let ka := a.vruntime * (a.weight : Int) + (a.slice : Int)
  let kb := b.vruntime * (b.weight : Int) + (b.slice : Int)
  let kc := c.vruntime * (c.weight : Int) + (c.slice : Int)
  have hmid : kb * (a.weight : Int) * (c.weight : Int) = kb * (c.weight : Int) * (a.weight : Int) := by
    rw [Int.mul_assoc, Int.mul_comm (a.weight : Int) (c.weight : Int), ← Int.mul_assoc]
  have hchain : ka * (b.weight : Int) * (c.weight : Int) ≤ kc * (b.weight : Int) * (a.weight : Int) :=
    Int.le_trans h1 (by rw [hmid]; exact h2)
  have hL : ka * (b.weight : Int) * (c.weight : Int) = (ka * (c.weight : Int)) * (b.weight : Int) := by
    rw [Int.mul_assoc, Int.mul_comm (b.weight : Int) (c.weight : Int), ← Int.mul_assoc]
  have hR : kc * (b.weight : Int) * (a.weight : Int) = (kc * (a.weight : Int)) * (b.weight : Int) := by
    rw [Int.mul_assoc, Int.mul_comm (b.weight : Int) (a.weight : Int), ← Int.mul_assoc]
  rw [hL, hR] at hchain
  exact Int.le_of_mul_le_mul_right hchain hbw

theorem deadlineLe_total (a b : EevdfTask) :
    deadlineLe a b = true ∨ deadlineLe b a = true := by
  unfold deadlineLe
  cases Int.le_total
      ((a.vruntime * (a.weight : Int) + (a.slice : Int)) * (b.weight : Int))
      ((b.vruntime * (b.weight : Int) + (b.slice : Int)) * (a.weight : Int)) with
  | inl h => exact Or.inl (decide_eq_true h)
  | inr h => exact Or.inr (decide_eq_true h)

def pickMinDeadlineAux (best : EevdfTask) : List EevdfTask → EevdfTask
  | [] => best
  | t :: rest =>
    if deadlineLe t best then pickMinDeadlineAux t rest else pickMinDeadlineAux best rest

def pickEevdf (ts : List EevdfTask) : Option EevdfTask :=
  let W := totalWeight ts
  let M := weightedVruntime ts
  match ts.filter (isEligible W M) with
  | [] => none
  | first :: rest => some (pickMinDeadlineAux first rest)

theorem pickMinDeadlineAux_mem (best : EevdfTask) :
    ∀ xs : List EevdfTask, pickMinDeadlineAux best xs = best ∨ pickMinDeadlineAux best xs ∈ xs
  | [] => Or.inl rfl
  | t :: rest => by
    simp only [pickMinDeadlineAux]
    cases deadlineLe t best with
    | true =>
      cases pickMinDeadlineAux_mem t rest with
      | inl h =>
        rw [h]
        exact Or.inr List.mem_cons_self
      | inr h => exact Or.inr (List.mem_cons_of_mem t h)
    | false =>
      cases pickMinDeadlineAux_mem best rest with
      | inl h => exact Or.inl h
      | inr h => exact Or.inr (List.mem_cons_of_mem t h)

theorem pickMinDeadlineAux_le (best : EevdfTask) :
    ∀ (xs : List EevdfTask),
      0 < best.weight →
      (∀ x, x ∈ xs → 0 < x.weight) →
      deadlineLe (pickMinDeadlineAux best xs) best = true ∧
        ∀ x, x ∈ xs → deadlineLe (pickMinDeadlineAux best xs) x = true
  | [], _, _ => ⟨deadlineLe_refl best, fun _ hx => nomatch hx⟩
  | t :: rest, hbw, hxw => by
    have htw : 0 < t.weight := hxw t List.mem_cons_self
    have hrw : ∀ x, x ∈ rest → 0 < x.weight := fun x hx => hxw x (List.mem_cons_of_mem t hx)
    simp only [pickMinDeadlineAux]
    cases htb : deadlineLe t best with
    | true =>
      have ⟨hpt, hpr⟩ := pickMinDeadlineAux_le t rest htw hrw
      refine ⟨deadlineLe_trans htw hpt htb, ?_⟩
      intro x hx
      cases hx with
      | head => exact hpt
      | tail _ hmem => exact hpr x hmem
    | false =>
      have ⟨hpb, hpr⟩ := pickMinDeadlineAux_le best rest hbw hrw
      have hbt : deadlineLe best t = true := by
        cases deadlineLe_total t best with
        | inl h => rw [h] at htb; cases htb
        | inr h => exact h
      refine ⟨hpb, ?_⟩
      intro x hx
      cases hx with
      | head => exact deadlineLe_trans hbw hpb hbt
      | tail _ hmem => exact hpr x hmem

/-- EEVDF never picks an ineligible (negative-lag) task and minimizes virtual deadline over eligible tasks. -/
theorem pickEevdf_sound_and_optimal (ts : List EevdfTask) (w : EevdfTask)
    (hw : ∀ t, t ∈ ts → 0 < t.weight)
    (hpick : pickEevdf ts = some w) :
    w ∈ ts ∧
      0 ≤ scaledLag (totalWeight ts) (weightedVruntime ts) w ∧
      (∀ u, u ∈ ts → 0 ≤ scaledLag (totalWeight ts) (weightedVruntime ts) u → deadlineLe w u = true) := by
  dsimp only [pickEevdf] at hpick
  cases hf : ts.filter (isEligible (totalWeight ts) (weightedVruntime ts)) with
  | nil => simp [hf] at hpick
  | cons first rest =>
    simp [hf] at hpick
    subst hpick
    have hmem_filt : ∀ x, x ∈ first :: rest →
        x ∈ ts ∧ isEligible (totalWeight ts) (weightedVruntime ts) x = true := by
      intro x hx
      rw [← hf] at hx
      exact List.mem_filter.mp hx
    have hw_first : 0 < first.weight := hw first (hmem_filt first List.mem_cons_self).1
    have hw_rest : ∀ x, x ∈ rest → 0 < x.weight :=
      fun x hx => hw x (hmem_filt x (List.mem_cons_of_mem first hx)).1
    have hpick_mem : pickMinDeadlineAux first rest ∈ first :: rest := by
      cases pickMinDeadlineAux_mem first rest with
      | inl h =>
        rw [h]
        exact List.mem_cons_self
      | inr h => exact List.mem_cons_of_mem first h
    have ⟨hwin_ts, hwin_elig⟩ := hmem_filt (pickMinDeadlineAux first rest) hpick_mem
    have ⟨hle_first, hle_rest⟩ := pickMinDeadlineAux_le first rest hw_first hw_rest
    refine ⟨hwin_ts, of_decide_eq_true hwin_elig, ?_⟩
    intro u hu helig
    have hu_filt : u ∈ first :: rest := by
      rw [← hf]
      exact List.mem_filter.mpr ⟨hu, decide_eq_true helig⟩
    cases hu_filt with
    | head => exact hle_first
    | tail _ hmem => exact hle_rest u hmem

/-! ### Landlock LSM Hierarchical Capability Confinement (Zero-Axiom `[]`) -/

abbrev RightsMask := List Bool

def rightGet : RightsMask → Nat → Bool
  | [], _ => false
  | b :: _, 0 => b
  | _ :: bs, i + 1 => rightGet bs i

def rightsInter : RightsMask → RightsMask → RightsMask
  | [], _ => []
  | _, [] => []
  | a :: as, b :: bs => (a && b) :: rightsInter as bs

def rightsSubsetB : RightsMask → RightsMask → Bool
  | [], _ => true
  | a :: as, [] => !a && rightsSubsetB as []
  | a :: as, b :: bs => (!a || b) && rightsSubsetB as bs

def rightsSubset (sub sup : RightsMask) : Prop :=
  ∀ i : Nat, rightGet sub i = true → rightGet sup i = true

theorem rightGet_rightsInter :
    ∀ (a b : RightsMask) (i : Nat),
      rightGet (rightsInter a b) i = (rightGet a i && rightGet b i)
  | [], _, _ => by simp [rightsInter, rightGet]
  | _ :: _, [], _ => by simp [rightsInter, rightGet]
  | _ :: _, _ :: _, 0 => by simp [rightsInter, rightGet]
  | _ :: as, _ :: bs, i + 1 => by
    simp only [rightsInter, rightGet]
    exact rightGet_rightsInter as bs i

theorem rightsInter_subset_left (a b : RightsMask) : rightsSubset (rightsInter a b) a := by
  intro i hi
  rw [rightGet_rightsInter] at hi
  exact (Bool.and_eq_true _ _ ▸ hi).1

theorem rightsInter_subset_right (a b : RightsMask) : rightsSubset (rightsInter a b) b := by
  intro i hi
  rw [rightGet_rightsInter] at hi
  exact (Bool.and_eq_true _ _ ▸ hi).2

theorem rightsSubset_trans {a b c : RightsMask}
    (hab : rightsSubset a b) (hbc : rightsSubset b c) : rightsSubset a c :=
  fun i hi => hbc i (hab i hi)

theorem rightsSubsetB_sound :
    ∀ (sub sup : RightsMask), rightsSubsetB sub sup = true → rightsSubset sub sup
  | [], _, _, i, hi => by simp [rightGet] at hi
  | a :: as, [], h, 0, hi => by
    simp only [rightsSubsetB, Bool.and_eq_true, Bool.not_eq_true'] at h
    simp only [rightGet] at hi
    rw [hi] at h
    cases h.1
  | a :: as, [], h, i + 1, hi => by
    simp only [rightsSubsetB, Bool.and_eq_true] at h
    exact rightsSubsetB_sound as [] h.2 i hi
  | a :: as, b :: bs, h, 0, hi => by
    simp only [rightsSubsetB, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at h
    simp only [rightGet] at hi ⊢
    cases h.1 with
    | inl ha => rw [hi] at ha; cases ha
    | inr hb => exact hb
  | a :: as, b :: bs, h, i + 1, hi => by
    simp only [rightsSubsetB, Bool.and_eq_true] at h
    exact rightsSubsetB_sound as bs h.2 i hi

/-- Effective Landlock rights after stacking ruleset layers via `landlock_restrict_self`. -/
def effectiveRights (base : RightsMask) : List RightsMask → RightsMask
  | [] => base
  | r :: rs => effectiveRights (rightsInter base r) rs

theorem landlock_effectiveRights_subset_base :
    ∀ (layers : List RightsMask) (base : RightsMask),
      rightsSubset (effectiveRights base layers) base
  | [], _ => fun _ hi => hi
  | r :: rs, base =>
    rightsSubset_trans (landlock_effectiveRights_subset_base rs (rightsInter base r))
      (rightsInter_subset_left base r)

theorem effectiveRights_append (base : RightsMask) (layers : List RightsMask) (r : RightsMask) :
    effectiveRights base (layers ++ [r]) = rightsInter (effectiveRights base layers) r := by
  induction layers generalizing base with
  | nil => rfl
  | cons hd tl ih =>
    simp only [List.cons_append, effectiveRights]
    exact ih (rightsInter base hd)

/-- Stacking a new Landlock ruleset `r` can strictly only narrow (never amplify) effective rights. -/
theorem landlock_restrict_monotone (base : RightsMask) (layers : List RightsMask) (r : RightsMask) :
    rightsSubset (effectiveRights base (layers ++ [r])) (effectiveRights base layers) := by
  rw [effectiveRights_append]
  exact rightsInter_subset_left (effectiveRights base layers) r

/-- Combined Landlock capability + `ByteSec` root-path confinement gate. -/
def landlockAllowAccess (base : RightsMask) (layers : List RightsMask)
    (req : RightsMask) (root path : List Nat) : Bool :=
  rightsSubsetB req (effectiveRights base layers) && ByteSec.confinedUnderRoot root path

/-- Any access permitted under a restricted child Landlock domain is permitted under its parent. -/
theorem landlock_child_access_implies_parent (base : RightsMask) (layers : List RightsMask)
    (childRule req : RightsMask) (root path : List Nat)
    (h : landlockAllowAccess base (layers ++ [childRule]) req root path = true) :
    rightsSubset req (effectiveRights base layers) ∧
      ByteSec.confinedUnderRoot root path = true := by
  unfold landlockAllowAccess at h
  simp only [Bool.and_eq_true] at h
  have hsub := rightsSubsetB_sound req _ h.1
  exact ⟨rightsSubset_trans hsub (landlock_restrict_monotone base layers childRule), h.2⟩

theorem oskernel_concrete_witness :
    let tBatch : EevdfTask := ⟨1, 1024, 9, 12⟩
    let tInter : EevdfTask := ⟨2, 1024, 10, 2⟩
    let tAhead : EevdfTask := ⟨3, 1024, 11, 1⟩
    let q := [tBatch, tInter, tAhead]
    sumWeightedLag (totalWeight q) (weightedVruntime q) q = 0 ∧
      isEligible (totalWeight q) (weightedVruntime q) tAhead = false ∧
      pickEevdf q = some tBatch ∧
      landlockAllowAccess [true, true, false] [[true, false, true]] [true, false, false]
        [47, 97] [47, 97, 47, 98] = true ∧
      landlockAllowAccess [true, true, false] [[true, false, true]] [true, true, false]
        [47, 97] [47, 97, 47, 98] = false := by
  decide

end ConstellationCore.OSKernel
