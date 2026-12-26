/-
  ConstellationCore.CapFlow — Pillar 15: Bounded Provenance Lattice & Monotonic `pc` Noninterference
  Pure Init-only Lean 4.37.0 (zero Mathlib, zero Classical.choice, zero Quot.sound, zero sorryAx).
  Axiom ceiling: strictly <= {propext} (100% zero-axiom `[]`).

  Distills domain-independent capability provenance (`Taint` x arbitrary-width `ReaderMask`),
  match-only `pc` confinement combinators (`modeCap`, `branchPc`, `catchPc`), policy monotonicity,
  and two-phase relational trusted-trace noninterference (`StrictPcTraceInv`) from CaMeLCert
  (arXiv:2503.18813).
-/
import ConstellationCore.CertComb

namespace ConstellationCore.CapFlow

open ConstellationCore
open ConstellationCore.CertComb

/-! ### 1. Taint Lattice & Arbitrary-Width Structural Reader-Set Provenance -/

inductive Taint where
  | trusted
  | untrusted
  deriving DecidableEq, Repr

/-- Match-only taint join (zero wildcards => zero `Classical.choice`). -/
def taintJoin (a b : Taint) : Taint :=
  match a, b with
  | .trusted, .trusted => .trusted
  | .trusted, .untrusted => .untrusted
  | .untrusted, .trusted => .untrusted
  | .untrusted, .untrusted => .untrusted

/-- Boolean taint ordering (`trusted <= _`, `untrusted <= untrusted`). -/
def taintLe (a b : Taint) : Bool :=
  match a, b with
  | .trusted, .trusted => true
  | .trusted, .untrusted => true
  | .untrusted, .trusted => false
  | .untrusted, .untrusted => true

/-- Arbitrary-width principal reader mask (LSB-first `List Bool`; trailing missing bits are `false`). -/
abbrev ReaderMask := List Bool

/-- Decode a `Nat` bitmask of width `w` into an LSB-first `ReaderMask`. -/
def maskOfNat : Nat → Nat → ReaderMask
  | 0, _ => []
  | w + 1, m => Nat.beq (m % 2) 1 :: maskOfNat w (m / 2)

/-- Index-wise principal lookup on an arbitrary-width `ReaderMask` (out-of-range bits are `false`). -/
def maskGet : ReaderMask → Nat → Bool
  | [], _ => false
  | a :: _, 0 => a
  | _ :: as, i + 1 => maskGet as i

/-- Structural reader-set intersection (narrowing permitted audience on value combination). -/
def readerInter : ReaderMask → ReaderMask → ReaderMask
  | [], _ => []
  | _ :: _, [] => []
  | a :: as, b :: bs => (a && b) :: readerInter as bs

/-- Decidable subset predicate `sub ⊆ sup` on reader masks (missing trailing bits denote `false`). -/
def readerSubsetB : ReaderMask → ReaderMask → Bool
  | [], _ => true
  | a :: as, [] => !a && readerSubsetB as []
  | a :: as, b :: bs => (!a || b) && readerSubsetB as bs

/-- Semantic index-wise subset predicate on arbitrary-width reader masks. -/
def readerSubset (sub sup : ReaderMask) : Prop :=
  ∀ i : Nat, maskGet sub i = true → maskGet sup i = true

structure Cap where
  taint : Taint
  readers : ReaderMask
  deriving DecidableEq, Repr

def capTrusted (readers : ReaderMask) : Cap := ⟨.trusted, readers⟩
def capUntrusted (readers : ReaderMask) : Cap := ⟨.untrusted, readers⟩

/-- Capability join: taint escalates (`trusted < untrusted`), reader set narrows (`readerInter`). -/
def capJoin (c1 c2 : Cap) : Cap :=
  ⟨taintJoin c1.taint c2.taint, readerInter c1.readers c2.readers⟩

/-- Capability partial order (`c1 <= c2` iff `c1.taint <= c2.taint` and `c2.readers ⊆ c1.readers`). -/
def capLe (c1 c2 : Cap) : Prop :=
  taintLe c1.taint c2.taint = true ∧ readerSubset c2.readers c1.readers

def capLeB (c1 c2 : Cap) : Bool :=
  taintLe c1.taint c2.taint && readerSubsetB c2.readers c1.readers

/-! ### 2. `pc`-Confinement Mode & Policy Gate -/

inductive PcMode where
  | base
  | strictPc
  deriving DecidableEq, Repr

/-- Effective capability stamped onto a value or side effect under `PcMode`. -/
def modeCap (m : PcMode) (pc v : Cap) : Cap :=
  match m with
  | .base => v
  | .strictPc => capJoin pc v

/-- Branch `pc` update when entering an `if` conditioned on capability `condCap`. -/
def branchPc (m : PcMode) (pc condCap : Cap) : Cap :=
  match m with
  | .base => pc
  | .strictPc => capJoin pc condCap

/-- Exception-handler `pc` update (`strictPc` retains `raisedPc` across `except` handlers). -/
def catchPc (m : PcMode) (prePc raisedPc : Cap) : Cap :=
  match m with
  | .base => prePc
  | .strictPc => capJoin prePc raisedPc

/-- Fail-closed capability policy gate: requires `.trusted` taint and `requiredReaders ⊆ c.readers`. -/
def policyAllows (c : Cap) (requiredReaders : ReaderMask) : Bool :=
  match c.taint with
  | .trusted => readerSubsetB requiredReaders c.readers
  | .untrusted => false

/-! ### 3. Two-Phase Relational Trusted-Trace Invariant -/

structure TaggedEvent (α : Type u) where
  cap : Cap
  payload : α
  deriving DecidableEq, Repr

def filterTrustedEvents {α : Type u} : List (TaggedEvent α) → List (TaggedEvent α)
  | [] => []
  | e :: es =>
    match e.cap.taint with
    | .trusted => e :: filterTrustedEvents es
    | .untrusted => filterTrustedEvents es

/-- Two-phase relational invariant: synchronized low-visible execution OR absorbing untrusted-`pc` silence. -/
def StrictPcTraceInv {α : Type u} (pc1 pc2 : Cap) (tr1 tr2 : List (TaggedEvent α)) : Prop :=
  (pc1 = pc2 ∧ tr1 = tr2) ∨
    (pc1.taint = .untrusted ∧ pc2.taint = .untrusted ∧
      filterTrustedEvents tr1 = filterTrustedEvents tr2)

/-! ### 4. Zero-Axiom Lattice & Reader-Mask Laws (`[]`) -/

theorem taintJoin_comm (a b : Taint) : taintJoin a b = taintJoin b a := by
  cases a <;> cases b <;> rfl

theorem taintJoin_assoc (a b c : Taint) :
    taintJoin (taintJoin a b) c = taintJoin a (taintJoin b c) := by
  cases a <;> cases b <;> cases c <;> rfl

theorem taintJoin_idem (a : Taint) : taintJoin a a = a := by
  cases a <;> rfl

theorem taintJoin_trusted_left (a : Taint) : taintJoin .trusted a = a := by
  cases a <;> rfl

theorem taintJoin_untrusted_left (a : Taint) : taintJoin .untrusted a = .untrusted := by
  cases a <;> rfl

theorem taintJoin_untrusted_right (a : Taint) : taintJoin a .untrusted = .untrusted := by
  cases a <;> rfl

private theorem bool_and_comm (a b : Bool) : (a && b) = (b && a) := by
  cases a <;> cases b <;> rfl

private theorem bool_and_assoc (a b c : Bool) : ((a && b) && c) = (a && (b && c)) := by
  cases a <;> cases b <;> cases c <;> rfl

private theorem bool_and_self (a : Bool) : (a && a) = a := by
  cases a <;> rfl

private theorem bool_imp_trans {a b c : Bool}
    (hab : (!a || b) = true) (hbc : (!b || c) = true) : (!a || c) = true := by
  cases a <;> cases b <;> cases c <;> first | rfl | exact Bool.noConfusion hab | exact Bool.noConfusion hbc

theorem readerInter_comm (r1 r2 : ReaderMask) : readerInter r1 r2 = readerInter r2 r1 := by
  induction r1 generalizing r2 with
  | nil => cases r2 <;> rfl
  | cons a as ih =>
    cases r2 with
    | nil => rfl
    | cons b bs =>
      show (a && b) :: readerInter as bs = (b && a) :: readerInter bs as
      rw [bool_and_comm a b, ih bs]

theorem readerInter_assoc (r1 r2 r3 : ReaderMask) :
    readerInter (readerInter r1 r2) r3 = readerInter r1 (readerInter r2 r3) := by
  induction r1 generalizing r2 r3 with
  | nil => rfl
  | cons a as ih =>
    cases r2 with
    | nil => rfl
    | cons b bs =>
      cases r3 with
      | nil => rfl
      | cons c cs =>
        show ((a && b) && c) :: readerInter (readerInter as bs) cs =
          (a && (b && c)) :: readerInter as (readerInter bs cs)
        rw [bool_and_assoc a b c, ih bs cs]

theorem readerInter_idem (r : ReaderMask) : readerInter r r = r := by
  induction r with
  | nil => rfl
  | cons a as ih =>
    show (a && a) :: readerInter as as = a :: as
    rw [bool_and_self a, ih]

private theorem maskGet_readerInter (r1 r2 : ReaderMask) (i : Nat) :
    maskGet (readerInter r1 r2) i = (maskGet r1 i && maskGet r2 i) := by
  induction r1 generalizing r2 i with
  | nil => rfl
  | cons a as ih =>
    cases r2 with
    | nil =>
      show false = (maskGet (a :: as) i && false)
      cases maskGet (a :: as) i <;> rfl
    | cons b bs =>
      cases i with
      | zero => rfl
      | succ k => exact ih bs k

theorem readerSubsetB_iff (sub sup : ReaderMask) :
    readerSubsetB sub sup = true ↔ readerSubset sub sup := by
  constructor
  · intro h
    induction sub generalizing sup with
    | nil =>
      intro i hi
      exact False.elim (Bool.noConfusion hi)
    | cons a as ih =>
      cases sup with
      | nil =>
        have ha : (!a) = true := bool_and_left h
        have has : readerSubsetB as [] = true := bool_and_right h
        intro i hi
        cases i with
        | zero =>
          cases a with
          | false => exact False.elim (Bool.noConfusion hi)
          | true => exact False.elim (Bool.noConfusion ha)
        | succ k => exact ih [] has k hi
      | cons b bs =>
        have hab : (!a || b) = true := bool_and_left h
        have has : readerSubsetB as bs = true := bool_and_right h
        intro i hi
        cases i with
        | zero =>
          cases a with
          | false => exact False.elim (Bool.noConfusion hi)
          | true =>
            cases b with
            | false => exact False.elim (Bool.noConfusion hab)
            | true => rfl
        | succ k => exact ih bs has k hi
  · intro h
    induction sub generalizing sup with
    | nil => rfl
    | cons a as ih =>
      cases sup with
      | nil =>
        have ha : (!a) = true := by
          cases a with
          | false => rfl
          | true => exact False.elim (Bool.noConfusion (h 0 rfl))
        have has : readerSubsetB as [] = true := ih [] (fun k hk => h (k + 1) hk)
        show (!a && readerSubsetB as []) = true
        rw [ha, has]
        rfl
      | cons b bs =>
        have hab : (!a || b) = true := by
          cases a with
          | false => rfl
          | true =>
            have hb : b = true := h 0 rfl
            rw [hb]
            rfl
        have has : readerSubsetB as bs = true := ih bs (fun k hk => h (k + 1) hk)
        show ((!a || b) && readerSubsetB as bs) = true
        rw [hab, has]
        rfl

theorem readerSubset_refl (r : ReaderMask) : readerSubset r r :=
  fun _ hi => hi

theorem readerSubset_trans {a b c : ReaderMask}
    (hab : readerSubset a b) (hbc : readerSubset b c) : readerSubset a c :=
  fun i hi => hbc i (hab i hi)

theorem readerInter_subset_left (r1 r2 : ReaderMask) :
    readerSubset (readerInter r1 r2) r1 := by
  intro i hi
  rw [maskGet_readerInter] at hi
  exact bool_and_left hi

theorem readerInter_subset_right (r1 r2 : ReaderMask) :
    readerSubset (readerInter r1 r2) r2 := by
  intro i hi
  rw [maskGet_readerInter] at hi
  exact bool_and_right hi

theorem capJoin_comm (c1 c2 : Cap) : capJoin c1 c2 = capJoin c2 c1 := by
  cases c1 with
  | mk t1 r1 =>
    cases c2 with
    | mk t2 r2 =>
      unfold capJoin
      rw [taintJoin_comm t1 t2, readerInter_comm r1 r2]

theorem capJoin_assoc (c1 c2 c3 : Cap) :
    capJoin (capJoin c1 c2) c3 = capJoin c1 (capJoin c2 c3) := by
  cases c1 with
  | mk t1 r1 =>
    cases c2 with
    | mk t2 r2 =>
      cases c3 with
      | mk t3 r3 =>
        unfold capJoin
        rw [taintJoin_assoc t1 t2 t3, readerInter_assoc r1 r2 r3]

theorem capJoin_idem (c : Cap) : capJoin c c = c := by
  cases c with
  | mk t r =>
    unfold capJoin
    rw [taintJoin_idem t, readerInter_idem r]

theorem capLeB_iff (c1 c2 : Cap) : capLeB c1 c2 = true ↔ capLe c1 c2 := by
  constructor
  · intro h
    exact ⟨bool_and_left h, (readerSubsetB_iff c2.readers c1.readers).1 (bool_and_right h)⟩
  · intro ⟨ht, hr⟩
    show (taintLe c1.taint c2.taint && readerSubsetB c2.readers c1.readers) = true
    rw [ht, (readerSubsetB_iff c2.readers c1.readers).2 hr]
    rfl

theorem capJoin_ge_left (c1 c2 : Cap) : capLe c1 (capJoin c1 c2) := by
  cases c1 with
  | mk t1 r1 =>
    cases c2 with
    | mk t2 r2 =>
      refine ⟨?_, readerInter_subset_left r1 r2⟩
      cases t1 <;> cases t2 <;> rfl

theorem capJoin_ge_right (c1 c2 : Cap) : capLe c2 (capJoin c1 c2) := by
  rw [capJoin_comm]
  exact capJoin_ge_left c2 c1

/-! ### 5. Policy Monotonicity & Strict-`pc` Trace Noninterference (`[]`) -/

theorem policyAllows_sound (c : Cap) (req : ReaderMask) (h : policyAllows c req = true) :
    c.taint = .trusted ∧ readerSubset req c.readers := by
  cases ht : c.taint with
  | trusted =>
    unfold policyAllows at h
    rw [ht] at h
    exact ⟨rfl, (readerSubsetB_iff req c.readers).1 h⟩
  | untrusted =>
    unfold policyAllows at h
    rw [ht] at h
    exact False.elim (Bool.noConfusion h)

theorem policyAllows_denies_untrusted (c : Cap) (req : ReaderMask)
    (ht : c.taint = .untrusted) : policyAllows c req = false := by
  unfold policyAllows
  rw [ht]

theorem policyAllows_monotone_join (c1 c2 : Cap) (req : ReaderMask)
    (h : policyAllows (capJoin c1 c2) req = true) :
    policyAllows c1 req = true ∧ policyAllows c2 req = true := by
  have ⟨htj, hrj⟩ := policyAllows_sound (capJoin c1 c2) req h
  cases ht1 : c1.taint with
  | untrusted =>
    unfold capJoin at htj
    rw [ht1, taintJoin_untrusted_left] at htj
    exact False.elim (Taint.noConfusion htj)
  | trusted =>
    cases ht2 : c2.taint with
    | untrusted =>
      unfold capJoin at htj
      rw [ht2, taintJoin_untrusted_right] at htj
      exact False.elim (Taint.noConfusion htj)
    | trusted =>
      have hr1 : readerSubset req c1.readers :=
        readerSubset_trans hrj (readerInter_subset_left c1.readers c2.readers)
      have hr2 : readerSubset req c2.readers :=
        readerSubset_trans hrj (readerInter_subset_right c1.readers c2.readers)
      constructor
      · unfold policyAllows; rw [ht1]; exact (readerSubsetB_iff req c1.readers).2 hr1
      · unfold policyAllows; rw [ht2]; exact (readerSubsetB_iff req c2.readers).2 hr2

theorem modeCap_strictPc_untrusted_of_pc (pc v : Cap) (hpc : pc.taint = .untrusted) :
    (modeCap .strictPc pc v).taint = .untrusted := by
  show taintJoin pc.taint v.taint = .untrusted
  rw [hpc]
  exact taintJoin_untrusted_left v.taint

theorem branchPc_strictPc_absorbs_untrusted (pc condCap : Cap)
    (hcond : condCap.taint = .untrusted) :
    (branchPc .strictPc pc condCap).taint = .untrusted := by
  show taintJoin pc.taint condCap.taint = .untrusted
  rw [hcond]
  exact taintJoin_untrusted_right pc.taint

theorem catchPc_strictPc_retains_untrusted (prePc raisedPc : Cap)
    (hraised : raisedPc.taint = .untrusted) :
    (catchPc .strictPc prePc raisedPc).taint = .untrusted := by
  show taintJoin prePc.taint raisedPc.taint = .untrusted
  rw [hraised]
  exact taintJoin_untrusted_right prePc.taint

theorem filterTrustedEvents_append {α : Type u} (xs ys : List (TaggedEvent α)) :
    filterTrustedEvents (xs ++ ys) = filterTrustedEvents xs ++ filterTrustedEvents ys := by
  induction xs with
  | nil => rfl
  | cons e es ih =>
    cases ht : e.cap.taint with
    | trusted =>
      show (match e.cap.taint with
        | .trusted => e :: filterTrustedEvents (es ++ ys)
        | .untrusted => filterTrustedEvents (es ++ ys)) =
        (match e.cap.taint with
          | .trusted => e :: filterTrustedEvents es
          | .untrusted => filterTrustedEvents es) ++ filterTrustedEvents ys
      rw [ht, ih]
      rfl
    | untrusted =>
      show (match e.cap.taint with
        | .trusted => e :: filterTrustedEvents (es ++ ys)
        | .untrusted => filterTrustedEvents (es ++ ys)) =
        (match e.cap.taint with
          | .trusted => e :: filterTrustedEvents es
          | .untrusted => filterTrustedEvents es) ++ filterTrustedEvents ys
      rw [ht, ih]

theorem filterTrustedEvents_cons_untrusted {α : Type u} (e : TaggedEvent α)
    (es : List (TaggedEvent α)) (hu : e.cap.taint = .untrusted) :
    filterTrustedEvents (e :: es) = filterTrustedEvents es := by
  show (match e.cap.taint with
    | .trusted => e :: filterTrustedEvents es
    | .untrusted => filterTrustedEvents es) = filterTrustedEvents es
  rw [hu]

private theorem list_append_nil_local {α : Type u} : ∀ xs : List α, xs ++ [] = xs
  | [] => rfl
  | x :: xs => congrArg (x :: ·) (list_append_nil_local xs)

/-- Emitting an event stamped with `modeCap .strictPc` under untrusted `pc` preserves trusted traces. -/
theorem strictPcTraceInv_emit_untrusted_left {α : Type u}
    (pc1 pc2 v : Cap) (p : α) (tr1 tr2 : List (TaggedEvent α))
    (hinv : StrictPcTraceInv pc1 pc2 tr1 tr2) (hpc1 : pc1.taint = .untrusted) :
    StrictPcTraceInv pc1 pc2 (tr1 ++ [⟨modeCap .strictPc pc1 v, p⟩]) tr2 := by
  have he : (modeCap .strictPc pc1 v).taint = .untrusted :=
    modeCap_strictPc_untrusted_of_pc pc1 v hpc1
  have htr : filterTrustedEvents (tr1 ++ [⟨modeCap .strictPc pc1 v, p⟩]) = filterTrustedEvents tr1 := by
    rw [filterTrustedEvents_append, filterTrustedEvents_cons_untrusted _ [] he]
    exact list_append_nil_local _
  cases hinv with
  | inl hsync =>
    rcases hsync with ⟨hpceq, htreq⟩
    right
    refine ⟨hpc1, ?_, ?_⟩
    · rw [← hpceq]; exact hpc1
    · rw [htr, htreq]
  | inr hsil =>
    rcases hsil with ⟨_, hpc2, hfilt⟩
    right
    exact ⟨hpc1, hpc2, by rw [htr, hfilt]⟩

theorem strictPcTraceInv_implies_trusted_trace_eq {α : Type u}
    {pc1 pc2 : Cap} {tr1 tr2 : List (TaggedEvent α)}
    (hinv : StrictPcTraceInv pc1 pc2 tr1 tr2) :
    filterTrustedEvents tr1 = filterTrustedEvents tr2 := by
  cases hinv with
  | inl hsync => rw [hsync.2]
  | inr hsil => exact hsil.2.2

end ConstellationCore.CapFlow
