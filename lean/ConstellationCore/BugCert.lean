/-
  ConstellationCore.BugCert — Pillar 12: Constructive Bug-Injection Disproof,
  Non-Vacuity Separation, Multi-Clause Witness Aggregation, Symmetric Transition-System
  Violation Observers & Differential Parity Witness Combinators.
  Pure Init-only Lean 4.37.0 (zero Mathlib, zero Classical.choice, zero Quot.sound, zero sorryAx).
  Axiom ceiling: strictly <= {propext} (ZERO Classical.choice, ZERO Quot.sound).
-/
import ConstellationCore.CertComb
import ConstellationCore.Protocol

namespace ConstellationCore.BugCert

open ConstellationCore
open ConstellationCore.CertComb
open ConstellationCore.Protocol

/-! ### 1. Constructive Disproof, `buggy_not_safe`, & Non-Vacuity Combinators -/

/-- A single counterexample witness constructively refutes a universal safety claim. -/
theorem not_forall_of_counterexample {α : Type u} {P : α → Prop}
    (w : α) (hw : ¬ P w) : ¬ (∀ x, P x) :=
  fun hall => hw (hall w)

/-- If a decidable safety evaluator returns `false` on witness `w`, `safe w = true` is refuted. -/
theorem buggy_not_safe_of_bool {α : Type u} (safe : α → Bool) (w : α)
    (h : safe w = false) : ¬ (safe w = true) := by
  intro ht
  rw [h] at ht
  exact Bool.noConfusion ht

/-- Universal Boolean safety disproof from a single `false` counterexample witness. -/
theorem disproof_forall_bool {α : Type u} (safe : α → Bool) (w : α)
    (h : safe w = false) : ¬ (∀ x, safe x = true) :=
  not_forall_of_counterexample w (buggy_not_safe_of_bool safe w h)

/-- Non-vacuity separation: distinct outputs on a single witness prove `clean ≠ buggy`. -/
theorem nonvacuous_separates {α : Type u} {β : Type v}
    (clean buggy : α → β) (w : α) (hne : clean w ≠ buggy w) :
    clean ≠ buggy :=
  fun heq => hne (congrArg (fun f => f w) heq)

/-- Boolean non-vacuity separation: `clean w = true` and `buggy w = false` prove `clean ≠ buggy`. -/
theorem clean_ne_buggy_of_bool_witness {α : Type u}
    (clean buggy : α → Bool) (w : α)
    (hc : clean w = true) (hb : buggy w = false) :
    clean ≠ buggy := by
  refine nonvacuous_separates clean buggy w ?_
  intro heq
  rw [hc, hb] at heq
  exact Bool.noConfusion heq

/-- Paired non-vacuity certificate: clean satisfies `P`, buggy violates `P`, and `clean ≠ buggy`. -/
theorem nonvacuous_of_witness_pair {α : Type u} {β : Type v}
    {P : β → Prop} {clean buggy : α → β} (w : α)
    (hc : P (clean w)) (hb : ¬ P (buggy w)) :
    P (clean w) ∧ ¬ P (buggy w) ∧ clean ≠ buggy := by
  refine ⟨hc, hb, nonvacuous_separates clean buggy w ?_⟩
  intro heq
  rw [heq] at hc
  exact hb hc

/-- Projection refutation helper: differing observable projections prove `x ≠ y`. -/
theorem disproof_of_proj_ne {α : Type u} {β : Type v}
    (proj : α → β) {x y : α} (h : proj x ≠ proj y) : x ≠ y :=
  fun heq => h (congrArg proj heq)

/-! ### 2. Multi-Clause Security Witness & Slot-Summary Aggregation -/

/-- Outcome of an individual clause inside a multi-clause security witness. -/
inductive ClauseResult where
  | pass
  | fail (code : Nat)
deriving DecidableEq, Repr

/-- Boolean projection of a single clause outcome. -/
def clausePassed : ClauseResult → Bool
  | .pass => true
  | .fail _ => false

theorem clausePassed_eq_true_iff (c : ClauseResult) :
    clausePassed c = true ↔ c = ClauseResult.pass := by
  cases c with
  | pass => exact ⟨fun _ => rfl, fun _ => rfl⟩
  | fail _ => exact ⟨fun h => False.elim (Bool.noConfusion h), fun h => False.elim (ClauseResult.noConfusion h)⟩

/-- A multi-clause witness passes iff every clause returns `.pass` (vacuously `true` on `[]`;
    callers requiring at least one executed clause should pair with `cs ≠ []`). -/
def allClausesPass : List ClauseResult → Bool
  | [] => true
  | c :: rest => clausePassed c && allClausesPass rest

/-- Extract the first failing clause code, or `none` if all clauses passed. -/
def firstFailCode : List ClauseResult → Option Nat
  | [] => none
  | .pass :: rest => firstFailCode rest
  | .fail code :: _ => some code

/-- Aggregated verification summary for one SMAT security slot. -/
structure SlotSummary where
  slotId : Nat
  clauses : List ClauseResult
deriving DecidableEq, Repr

/-- Executable pass/fail predicate for a single slot summary. -/
def slotSummaryOk (s : SlotSummary) : Bool :=
  allClausesPass s.clauses

/-- Executable pass/fail predicate across all slots in a campaign (vacuously `true` on `[]`;
    callers requiring at least one executed slot should pair with `slots ≠ []`). -/
def allSlotsPass (slots : List SlotSummary) : Bool :=
  checkAll slotSummaryOk slots

theorem allClausesPass_sound (cs : List ClauseResult)
    (h : allClausesPass cs = true) :
    ∀ c, c ∈ cs → c = ClauseResult.pass := by
  induction cs with
  | nil =>
    intro c hc
    cases hc
  | cons hd tl ih =>
    cases hd with
    | pass =>
      intro c hc
      cases hc with
      | head => rfl
      | tail _ hmem => exact ih h c hmem
    | fail code =>
      exact False.elim (Bool.noConfusion h)

theorem allClausesPass_complete (cs : List ClauseResult)
    (h : ∀ c, c ∈ cs → c = ClauseResult.pass) :
    allClausesPass cs = true := by
  induction cs with
  | nil => rfl
  | cons hd tl ih =>
    have hhd : hd = ClauseResult.pass := h hd (List.Mem.head tl)
    rw [hhd]
    exact ih (fun c hc => h c (List.Mem.tail hd hc))

theorem allClausesPass_iff (cs : List ClauseResult) :
    allClausesPass cs = true ↔ ∀ c, c ∈ cs → c = ClauseResult.pass :=
  ⟨allClausesPass_sound cs, allClausesPass_complete cs⟩

theorem allClausesPass_false_of_fail_mem (cs : List ClauseResult) (code : Nat)
    (hm : ClauseResult.fail code ∈ cs) :
    allClausesPass cs = false :=
  bool_eq_false_of_not_true fun htrue =>
    ClauseResult.noConfusion (allClausesPass_sound cs htrue (ClauseResult.fail code) hm)

theorem allClausesPass_append (cs1 cs2 : List ClauseResult) :
    allClausesPass (cs1 ++ cs2) = (allClausesPass cs1 && allClausesPass cs2) := by
  induction cs1 with
  | nil =>
    show allClausesPass cs2 = (true && allClausesPass cs2)
    cases allClausesPass cs2 <;> rfl
  | cons hd tl ih =>
    cases hd with
    | pass => exact ih
    | fail code => rfl

theorem firstFailCode_none_of_pass (cs : List ClauseResult)
    (h : allClausesPass cs = true) :
    firstFailCode cs = none := by
  induction cs with
  | nil => rfl
  | cons hd tl ih =>
    cases hd with
    | pass => exact ih h
    | fail code => exact False.elim (Bool.noConfusion h)

theorem firstFailCode_some_implies_false (cs : List ClauseResult) (code : Nat)
    (h : firstFailCode cs = some code) :
    allClausesPass cs = false := by
  induction cs with
  | nil => cases h
  | cons hd tl ih =>
    cases hd with
    | pass => exact ih h
    | fail _ => rfl

theorem firstFailCode_some_mem (cs : List ClauseResult) (code : Nat)
    (h : firstFailCode cs = some code) :
    ClauseResult.fail code ∈ cs := by
  induction cs with
  | nil => cases h
  | cons hd tl ih =>
    cases hd with
    | pass => exact List.Mem.tail _ (ih h)
    | fail c =>
      have hc : c = code := Option.some.inj h
      rw [hc]
      exact List.Mem.head tl

theorem firstFailCode_none_iff (cs : List ClauseResult) :
    firstFailCode cs = none ↔ allClausesPass cs = true := by
  constructor
  · induction cs with
    | nil => intro _; rfl
    | cons hd tl ih =>
      intro h
      cases hd with
      | pass => exact ih h
      | fail _ => cases h
  · exact firstFailCode_none_of_pass cs

theorem slotSummary_fail_of_clause_fail (s : SlotSummary) (code : Nat)
    (hm : ClauseResult.fail code ∈ s.clauses) :
    slotSummaryOk s = false :=
  allClausesPass_false_of_fail_mem s.clauses code hm

theorem allSlotsPass_sound (slots : List SlotSummary)
    (h : allSlotsPass slots = true) :
    ∀ s, s ∈ slots → ∀ c, c ∈ s.clauses → c = ClauseResult.pass := by
  intro s hs c hc
  have hsok : slotSummaryOk s = true := checkAll_sound slotSummaryOk slots h s hs
  exact allClausesPass_sound s.clauses hsok c hc

theorem allSlotsPass_complete (slots : List SlotSummary)
    (h : ∀ s, s ∈ slots → ∀ c, c ∈ s.clauses → c = ClauseResult.pass) :
    allSlotsPass slots = true :=
  checkAll_complete slotSummaryOk slots (fun s hs => allClausesPass_complete s.clauses (h s hs))

theorem allSlotsPass_iff (slots : List SlotSummary) :
    allSlotsPass slots = true ↔ ∀ s, s ∈ slots → ∀ c, c ∈ s.clauses → c = ClauseResult.pass :=
  ⟨allSlotsPass_sound slots, allSlotsPass_complete slots⟩

theorem allSlotsPass_false_of_slot_fail (slots : List SlotSummary)
    (s : SlotSummary) (hs : s ∈ slots)
    (code : Nat) (hc : ClauseResult.fail code ∈ s.clauses) :
    allSlotsPass slots = false :=
  bool_eq_false_of_not_true fun htrue =>
    ClauseResult.noConfusion (allSlotsPass_sound slots htrue s hs (ClauseResult.fail code) hc)

/-! ### 3. Symmetric `Protocol.TransSys` Violation-Observer Latch (Anti-Question-Begging) -/

/-- State augmented with a monotone boolean violation latch shared by clean and buggy models. -/
structure ObsState (S : Type u) where
  core : S
  violated : Bool

/-- Initial predicate for an observed transition system: `core` satisfies `initCore` and the
    violation latch is initialized honestly from `viol st.core` (closing any initial-state blind spot). -/
def obsInit {S : Type u} (initCore : S → Prop) (viol : S → Bool) : ObsState S → Prop :=
  fun st => initCore st.core ∧ st.violated = viol st.core

/-- Observed transition step: advances `core` via `rawStep` and monotonically latches `viol`. -/
def obsStep {S : Type u} (rawStep : S → S → Prop) (viol : S → Bool) :
    ObsState S → ObsState S → Prop :=
  fun st st' => rawStep st.core st'.core ∧ st'.violated = (st.violated || viol st'.core)

/-- Canonical `Protocol.TransSys` parameterized by a shared violation observer `viol`. -/
def obsSys {S : Type u} (initCore : S → Prop) (rawStep : S → S → Prop) (viol : S → Bool) :
    TransSys (ObsState S) :=
  ⟨obsInit initCore viol, obsStep rawStep viol⟩

/-- Safety property on an observed state: no violation has latched along the execution trace. -/
def noViolation {S : Type u} (st : ObsState S) : Prop :=
  st.violated = false

theorem obsStep_latch_mono {S : Type u} {rawStep : S → S → Prop} {viol : S → Bool}
    {st st' : ObsState S} (hstep : obsStep rawStep viol st st') (hv : st.violated = true) :
    st'.violated = true := by
  rw [hstep.2, hv]
  rfl

theorem obsReachable_latch_mono {S : Type u}
    {initCore : S → Prop} {rawStep : S → S → Prop} {viol : S → Bool}
    {st0 st : ObsState S}
    (hr : ReachableFrom (obsSys initCore rawStep viol) st0 st)
    (hv : st0.violated = true) :
    st.violated = true := by
  induction hr with
  | refl => exact hv
  | step _ hstep ih => exact obsStep_latch_mono hstep ih

theorem obsSys_clean_safe {S : Type u}
    {initCore : S → Prop} {rawStep : S → S → Prop} {viol : S → Bool}
    (hinit : ∀ s, initCore s → viol s = false)
    (hclean : ∀ s s', rawStep s s' → viol s' = false) :
    ∀ st, Reachable (obsSys initCore rawStep viol) st → noViolation st := by
  refine inv_holds_all_reachable (obsSys initCore rawStep viol) noViolation ⟨?_, ?_⟩
  · intro st hst
    show st.violated = false
    rw [hst.2]
    exact hinit st.core hst.1
  · intro st st' hinv hstep
    show st'.violated = false
    rw [hstep.2, hinv, hclean st.core st'.core hstep.1]
    rfl

theorem obsSys_buggy_refutes_safe {S : Type u}
    {initCore : S → Prop} {rawStep : S → S → Prop} {viol : S → Bool}
    {s0 s1 : S}
    (hi : initCore s0) (hstep : rawStep s0 s1) (hviol : viol s1 = true) :
    ¬ (∀ st, Reachable (obsSys initCore rawStep viol) st → noViolation st) := by
  intro hall
  let st0 : ObsState S := ⟨s0, viol s0⟩
  let st1 : ObsState S := ⟨s1, true⟩
  have hr0 : Reachable (obsSys initCore rawStep viol) st0 :=
    Reachable.init ⟨hi, rfl⟩
  have hobs : obsStep rawStep viol st0 st1 := by
    refine ⟨hstep, ?_⟩
    show true = (viol s0 || viol s1)
    rw [hviol]
    cases viol s0 <;> rfl
  have hr1 : Reachable (obsSys initCore rawStep viol) st1 :=
    Reachable.step hr0 hobs
  have hsafe : st1.violated = false := hall st1 hr1
  exact Bool.noConfusion hsafe

/-- Multi-step counterexample refutation using `obsReachable_latch_mono`: once a violation
    latches at any reachable state `st1`, any further reachable suffix `st2` also refutes safety. -/
theorem obsSys_buggy_refutes_safe_of_reach {S : Type u}
    {initCore : S → Prop} {rawStep : S → S → Prop} {viol : S → Bool}
    {st1 st2 : ObsState S}
    (hr1 : Reachable (obsSys initCore rawStep viol) st1)
    (hv1 : st1.violated = true)
    (hsuf : ReachableFrom (obsSys initCore rawStep viol) st1 st2) :
    ¬ (∀ st, Reachable (obsSys initCore rawStep viol) st → noViolation st) := by
  intro hall
  have hr2 : Reachable (obsSys initCore rawStep viol) st2 := by
    induction hsuf with
    | refl => exact hr1
    | step _ hstep ih => exact Reachable.step ih hstep
  have hv2 : st2.violated = true := obsReachable_latch_mono hsuf hv1
  have hsafe : st2.violated = false := hall st2 hr2
  rw [hv2] at hsafe
  exact Bool.noConfusion hsafe

theorem obsSys_clean_and_buggy_separate {S : Type u}
    {initCore : S → Prop} {cleanStep buggyStep : S → S → Prop} {viol : S → Bool}
    {s0 s1 : S}
    (hinit : ∀ s, initCore s → viol s = false)
    (hclean : ∀ s s', cleanStep s s' → viol s' = false)
    (hi : initCore s0) (hbug : buggyStep s0 s1) (hviol : viol s1 = true) :
    (∀ st, Reachable (obsSys initCore cleanStep viol) st → noViolation st) ∧
    ¬ (∀ st, Reachable (obsSys initCore buggyStep viol) st → noViolation st) :=
  ⟨obsSys_clean_safe hinit hclean, obsSys_buggy_refutes_safe hi hbug hviol⟩

/-! ### 4. Differential Parity Witness Combinators (`ParityRow`) -/

/-- One row comparing the Lean reference verdict against a live upstream implementation verdict. -/
structure ParityRow where
  rowId : Nat
  leanAccept : Bool
  implAccept : Bool
deriving DecidableEq, Repr

/-- Exact boolean agreement predicate for a single parity vector row. -/
def parityRowOk (r : ParityRow) : Bool :=
  r.leanAccept == r.implAccept

/-- Check that every row in a golden-vector differential parity table agrees (vacuously `true` on `[]`;
    callers requiring at least one vector row should pair with `rows ≠ []`). -/
def allParityMatch (rows : List ParityRow) : Bool :=
  checkAll parityRowOk rows

/-- Exact count of matching rows in a differential parity table. -/
def countParityMatches : List ParityRow → Nat
  | [] => 0
  | r :: rest => (if parityRowOk r then 1 else 0) + countParityMatches rest

theorem parityRowOk_sound (r : ParityRow) (h : parityRowOk r = true) :
    r.leanAccept = r.implAccept := by
  cases ha : r.leanAccept <;> cases hb : r.implAccept
  · rfl
  · unfold parityRowOk at h
    rw [ha, hb] at h
    exact False.elim (Bool.noConfusion h)
  · unfold parityRowOk at h
    rw [ha, hb] at h
    exact False.elim (Bool.noConfusion h)
  · rfl

theorem parityRowOk_complete (r : ParityRow) (h : r.leanAccept = r.implAccept) :
    parityRowOk r = true := by
  unfold parityRowOk
  rw [h]
  cases r.implAccept <;> rfl

theorem allParityMatch_sound (rows : List ParityRow)
    (h : allParityMatch rows = true) :
    ∀ r, r ∈ rows → r.leanAccept = r.implAccept := by
  intro r hr
  exact parityRowOk_sound r (checkAll_sound parityRowOk rows h r hr)

theorem allParityMatch_complete (rows : List ParityRow)
    (h : ∀ r, r ∈ rows → r.leanAccept = r.implAccept) :
    allParityMatch rows = true :=
  checkAll_complete parityRowOk rows (fun r hr => parityRowOk_complete r (h r hr))

theorem allParityMatch_iff (rows : List ParityRow) :
    allParityMatch rows = true ↔ ∀ r, r ∈ rows → r.leanAccept = r.implAccept :=
  ⟨allParityMatch_sound rows, allParityMatch_complete rows⟩

theorem parity_witness_refutes_mismatch (rows : List ParityRow)
    (r : ParityRow) (hm : r ∈ rows) (hne : r.leanAccept ≠ r.implAccept) :
    allParityMatch rows = false :=
  bool_eq_false_of_not_true fun htrue =>
    hne (allParityMatch_sound rows htrue r hm)

theorem countParityMatches_eq_length_of_allMatch (rows : List ParityRow)
    (h : allParityMatch rows = true) :
    countParityMatches rows = rows.length := by
  induction rows with
  | nil => rfl
  | cons hd tl ih =>
    have hhd : parityRowOk hd = true := bool_and_left h
    have htl : allParityMatch tl = true := bool_and_right h
    show (if parityRowOk hd then 1 else 0) + countParityMatches tl = tl.length + 1
    rw [hhd, ih htl, Nat.add_comm]
    rfl

/-! ### 5. Cross-Repo Short-Name Bug-Disproof Combinators (`v1.7.0`) -/

/-- Short-name canonical disproof combinator unifying downstream `disproof` theorems. -/
theorem disproof {α : Type u} (safe : α → Bool) (w : α)
    (h : safe w = false) : ¬ (∀ x, safe x = true) :=
  disproof_forall_bool safe w h

/-- Short-name canonical point-refutation combinator unifying downstream `buggy_not_safe` theorems. -/
theorem buggy_not_safe {α : Type u} (safe : α → Bool) (w : α)
    (h : safe w = false) : ¬ (safe w = true) :=
  buggy_not_safe_of_bool safe w h

/-- Short-name canonical non-vacuity combinator unifying downstream `nonvacuous` theorems. -/
theorem nonvacuous {α : Type u} {β : Type v}
    {P : β → Prop} {clean buggy : α → β} (w : α)
    (hc : P (clean w)) (hb : ¬ P (buggy w)) :
    P (clean w) ∧ ¬ P (buggy w) ∧ clean ≠ buggy :=
  nonvacuous_of_witness_pair w hc hb

/-! ### 6. `v2.3.0` Evergreen E8 Canon: `AntiGoodhartDualTcbSpec` Dual-TCB Contract (7-Repo Canon) -/

/-- Universal dual-TCB certification contract unifying 7-repo `AntiGoodhartDualTcbSpec` canon:
    requires clean Lean model safe, live implementation safe, injected mutant unsafe, an explicit
    separating mutant witness, and bit-exact Tier-1/Tier-2 TCB parity. -/
structure AntiGoodhartDualTcbSpec where
  leanSafe : Bool
  implSafe : Bool
  buggySafe : Bool
  hasMutantWitness : Bool
  tcbParityOk : Bool
deriving DecidableEq, Repr

/-- Executable zero-axiom checker for an `AntiGoodhartDualTcbSpec` dual-TCB receipt. -/
def antiGoodhartDualTcbOk (s : AntiGoodhartDualTcbSpec) : Bool :=
  s.leanSafe && s.implSafe && !s.buggySafe && s.hasMutantWitness && s.tcbParityOk

theorem antiGoodhartDualTcbOk_sound (s : AntiGoodhartDualTcbSpec)
    (h : antiGoodhartDualTcbOk s = true) :
    s.leanSafe = true ∧ s.implSafe = true ∧ s.buggySafe = false ∧
    s.hasMutantWitness = true ∧ s.tcbParityOk = true := by
  cases s with
  | mk l i b m p =>
    cases l <;> cases i <;> cases b <;> cases m <;> cases p <;>
      first
      | exact ⟨rfl, rfl, rfl, rfl, rfl⟩
      | exact False.elim (Bool.noConfusion h)

theorem antiGoodhartDualTcbOk_complete (s : AntiGoodhartDualTcbSpec)
    (hl : s.leanSafe = true) (hi : s.implSafe = true) (hb : s.buggySafe = false)
    (hm : s.hasMutantWitness = true) (hp : s.tcbParityOk = true) :
    antiGoodhartDualTcbOk s = true := by
  cases s with
  | mk l i b m p =>
    simp only at hl hi hb hm hp
    rw [hl, hi, hb, hm, hp]
    rfl

theorem antiGoodhartDualTcbOk_iff (s : AntiGoodhartDualTcbSpec) :
    antiGoodhartDualTcbOk s = true ↔
      (s.leanSafe = true ∧ s.implSafe = true ∧ s.buggySafe = false ∧
       s.hasMutantWitness = true ∧ s.tcbParityOk = true) :=
  ⟨antiGoodhartDualTcbOk_sound s, fun h =>
    antiGoodhartDualTcbOk_complete s h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2⟩

theorem antiGoodhartDualTcb_rejects_buggy_safe (s : AntiGoodhartDualTcbSpec)
    (hb : s.buggySafe = true) : antiGoodhartDualTcbOk s = false :=
  bool_eq_false_of_not_true fun htrue =>
    Bool.noConfusion (hb.symm.trans (antiGoodhartDualTcbOk_sound s htrue).2.2.1)

theorem antiGoodhartDualTcb_rejects_missing_mutant (s : AntiGoodhartDualTcbSpec)
    (hm : s.hasMutantWitness = false) : antiGoodhartDualTcbOk s = false :=
  bool_eq_false_of_not_true fun htrue =>
    Bool.noConfusion (hm.symm.trans (antiGoodhartDualTcbOk_sound s htrue).2.2.2.1)

end ConstellationCore.BugCert
