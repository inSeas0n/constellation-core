/-
  ReplayBench 12 (Inline Baseline WITHOUT ConstellationCore.BugCert):
  Re-proves multi-clause slot soundness, symmetric transition-system violation-observer
  invariance & constructive counterexample refutation, and differential parity table
  soundness & match counting from raw Lean 4.37.0 Init primitives.
-/

namespace ReplayBench.Baseline12

structure TransSys (S : Type) where
  init : S → Prop
  step : S → S → Prop

inductive Reachable {S : Type} (sys : TransSys S) : S → Prop where
  | init {s : S} : sys.init s → Reachable sys s
  | step {s s' : S} : Reachable sys s → sys.step s s' → Reachable sys s'

structure ObsState (S : Type) where
  core : S
  violated : Bool

def obsInit {S : Type} (initCore : S → Prop) (viol : S → Bool) : ObsState S → Prop :=
  fun st => initCore st.core ∧ st.violated = viol st.core

def obsStep {S : Type} (rawStep : S → S → Prop) (viol : S → Bool) :
    ObsState S → ObsState S → Prop :=
  fun st st' => rawStep st.core st'.core ∧ st'.violated = (st.violated || viol st'.core)

def obsSys {S : Type} (initCore : S → Prop) (rawStep : S → S → Prop) (viol : S → Bool) :
    TransSys (ObsState S) :=
  ⟨obsInit initCore viol, obsStep rawStep viol⟩

def noViolation {S : Type} (st : ObsState S) : Prop :=
  st.violated = false

inductive ClauseResult where
  | pass
  | fail (code : Nat)
deriving DecidableEq, Repr

def allClausesPass : List ClauseResult → Bool
  | [] => true
  | .pass :: rest => allClausesPass rest
  | .fail _ :: _ => false

structure SlotSummary where
  slotId : Nat
  clauses : List ClauseResult
deriving DecidableEq, Repr

def slotSummaryOk (s : SlotSummary) : Bool :=
  allClausesPass s.clauses

def checkAll {α : Type} (p : α → Bool) : List α → Bool
  | [] => true
  | x :: xs => p x && checkAll p xs

def allSlotsPass (slots : List SlotSummary) : Bool :=
  checkAll slotSummaryOk slots

structure ParityRow where
  rowId : Nat
  leanAccept : Bool
  implAccept : Bool
deriving DecidableEq, Repr

def parityRowOk (r : ParityRow) : Bool :=
  r.leanAccept == r.implAccept

def allParityMatch (rows : List ParityRow) : Bool :=
  checkAll parityRowOk rows

def countParityMatches : List ParityRow → Nat
  | [] => 0
  | r :: rest => (if parityRowOk r then 1 else 0) + countParityMatches rest

private theorem bool_and_left {a b : Bool} (h : (a && b) = true) : a = true := by
  cases a with
  | true => rfl
  | false => exact Bool.noConfusion h

private theorem bool_and_right {a b : Bool} (h : (a && b) = true) : b = true := by
  cases a with
  | true => exact h
  | false => exact Bool.noConfusion h

private theorem checkAll_sound {α : Type} (p : α → Bool) (xs : List α)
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

private theorem allClausesPass_sound (cs : List ClauseResult)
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
    | fail _ => exact False.elim (Bool.noConfusion h)

private theorem parityRowOk_sound (r : ParityRow) (h : parityRowOk r = true) :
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

private theorem countParityMatches_eq_length (rows : List ParityRow)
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

theorem baseline_bugcert_campaign_guard
    {S : Type} (initCore : S → Prop) (cleanStep buggyStep : S → S → Prop) (viol : S → Bool)
    (s0 s1 : S) (slots : List SlotSummary) (rows : List ParityRow)
    (hInitClean : ∀ s, initCore s → viol s = false)
    (hClean : ∀ s s', cleanStep s s' → viol s' = false)
    (hInit : initCore s0) (hBug : buggyStep s0 s1) (hViol : viol s1 = true)
    (hSlots : allSlotsPass slots = true)
    (hParity : allParityMatch rows = true) :
    (∀ st, Reachable (obsSys initCore cleanStep viol) st → noViolation st) ∧
    ¬ (∀ st, Reachable (obsSys initCore buggyStep viol) st → noViolation st) ∧
    (∀ s, s ∈ slots → ∀ c, c ∈ s.clauses → c = ClauseResult.pass) ∧
    (∀ r, r ∈ rows → r.leanAccept = r.implAccept) ∧
    countParityMatches rows = rows.length := by
  refine ⟨?_, ?_, ?_, ?_, countParityMatches_eq_length rows hParity⟩
  · intro st hr
    induction hr with
    | init hi =>
      show _ = false
      rw [hi.2]
      exact hInitClean _ hi.1
    | step _ hstep ih =>
      show _ = false
      rw [hstep.2, ih, hClean _ _ hstep.1]
      rfl
  · intro hall
    let st0 : ObsState S := ⟨s0, viol s0⟩
    let st1 : ObsState S := ⟨s1, true⟩
    have hr0 : Reachable (obsSys initCore buggyStep viol) st0 := Reachable.init ⟨hInit, rfl⟩
    have hobs : obsStep buggyStep viol st0 st1 := by
      refine ⟨hBug, ?_⟩
      show true = (viol s0 || viol s1)
      rw [hViol]
      cases viol s0 <;> rfl
    have hsafe : st1.violated = false := hall st1 (Reachable.step hr0 hobs)
    exact Bool.noConfusion hsafe
  · intro s hs c hc
    exact allClausesPass_sound s.clauses (checkAll_sound slotSummaryOk slots hSlots s hs) c hc
  · intro r hr
    exact parityRowOk_sound r (checkAll_sound parityRowOk rows hParity r hr)

end ReplayBench.Baseline12
