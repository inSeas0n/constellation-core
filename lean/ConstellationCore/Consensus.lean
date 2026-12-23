/-
  ConstellationCore.Consensus — Pillar 9: Raft Election Safety, Log-Matching Prefix Induction,
  Lexicographic Up-to-Date Voting Order, MVCC Compaction Floor, Lease TTL & RBAC Key Ranges.
  Pure Init-only Lean 4.37.0 (zero Mathlib, zero Classical.choice, zero Quot.sound, zero sorryAx).
  Axiom ceiling: strictly <= {propext}.

  Builds directly on `ConstellationCore.Protocol` (`quorum_intersection`, `countFin`,
  `EpochMono`, `ReachableFrom`) and `ConstellationCore.CertComb` (`bool_and_left`,
  `bool_and_right`, `bool_or_cases`, `bool_eq_false_of_not_true`) to distill recurring
  distributed-consensus and storage-engine invariants across CodeCert stacks (Raft, etcd, NATS):
    1. Raft Election Safety (`VoteRecord`, `quorumVotes`, `quorumCheck_sound`, `election_safety`)
    2. Log-Matching Prefix Induction (`LogEntry`, `LogHistory`, `LogValid`, `log_matching_prefix`)
    3. Lexicographic `(term, index)` Up-to-Date Voting Order & Commit Monotonicity
       (`LogPos`, `logUpToDate`, `logUpToDate_iff`/`refl`/`trans`/`total`, `commit_mono_no_rollback`)
    4. MVCC Revision & Compaction Floor (`RevPair`, `revLe`, `revLeBool_iff`, `compactionAdmit`,
       `compactionAdmit_sound`, `compaction_rejects_stale`)
    5. Lease TTL Expiry & RBAC Half-Open Key-Range Containment (`LeaseState`, `leaseActive`,
       `lease_expired_after_ttl`, `lease_revoked_inactive`, `KeyRange`, `keyInRange`,
       `rangeSubsumes`, `rangeSubsumes_sound`, `range_empty_reject`)
-/
import ConstellationCore.CertComb
import ConstellationCore.Protocol

namespace ConstellationCore.Consensus

open ConstellationCore.CertComb
open ConstellationCore.Protocol

/-! ### 1. Raft Election Safety (`VoteRecord`, `quorumVotes`, `election_safety`) -/

/-- Single-term vote table over an `n`-node cluster: each voter casts at most one vote. -/
structure VoteRecord (n : Nat) where
  term : Nat
  votedFor : Fin n → Option Nat

/-- Decidable indicator of cluster members that voted for candidate `cand`. -/
def votesFor {n : Nat} (vr : VoteRecord n) (cand : Nat) : Fin n → Bool :=
  fun v =>
    match vr.votedFor v with
    | some c => decide (c = cand)
    | none => false

/-- Total number of votes cast for candidate `cand` in `vr`. -/
def quorumVotes {n : Nat} (vr : VoteRecord n) (cand : Nat) : Nat :=
  Protocol.countFin (votesFor vr cand)

/-- Decidable strict-majority quorum predicate (`q ≤ quorumVotes vr cand ∧ n < 2 * q`). -/
def quorumCheck {n : Nat} (vr : VoteRecord n) (cand q : Nat) : Bool :=
  decide (q ≤ quorumVotes vr cand ∧ n < 2 * q)

theorem votesFor_eq_true_iff {n : Nat} (vr : VoteRecord n) (cand : Nat) (v : Fin n) :
    votesFor vr cand v = true ↔ vr.votedFor v = some cand := by
  unfold votesFor
  cases h : vr.votedFor v with
  | none =>
    constructor
    · intro hf
      exact Bool.noConfusion hf
    · intro hne
      cases hne
  | some c =>
    constructor
    · intro ht
      have hce : c = cand := of_decide_eq_true ht
      rw [hce]
    · intro heq
      have hce : c = cand := Option.some.inj heq
      rw [hce]
      exact decide_eq_true rfl

theorem quorumCheck_sound {n : Nat} (vr : VoteRecord n) (cand q : Nat)
    (h : quorumCheck vr cand q = true) :
    q ≤ quorumVotes vr cand ∧ n < 2 * q :=
  of_decide_eq_true h

/-- Raft Election Safety: if candidates `c1` and `c2` both hold strict-majority quorums
    (`q ≤ quorumVotes vr c1`, `q ≤ quorumVotes vr c2`, `n < 2 * q`) under single-vote-per-term
    `VoteRecord`, then `c1 = c2`. Built directly on `Protocol.quorum_intersection`. -/
theorem election_safety {n q : Nat} (vr : VoteRecord n) (c1 c2 : Nat)
    (h1 : q ≤ quorumVotes vr c1) (h2 : q ≤ quorumVotes vr c2) (hmaj : n < 2 * q) :
    c1 = c2 := by
  match Protocol.quorum_intersection (votesFor vr c1) (votesFor vr c2) h1 h2 hmaj with
  | ⟨v, hv1, hv2⟩ =>
    have he1 : vr.votedFor v = some c1 := (votesFor_eq_true_iff vr c1 v).mp hv1
    have he2 : vr.votedFor v = some c2 := (votesFor_eq_true_iff vr c2 v).mp hv2
    exact Option.some.inj (Eq.trans he1.symm he2)

theorem election_safety_of_check {n q : Nat} (vr : VoteRecord n) (c1 c2 : Nat)
    (h1 : quorumCheck vr c1 q = true) (h2 : quorumCheck vr c2 q = true) :
    c1 = c2 := by
  have hs1 := quorumCheck_sound vr c1 q h1
  have hs2 := quorumCheck_sound vr c2 q h2
  exact election_safety vr c1 c2 hs1.1 hs2.1 hs1.2

/-! ### 2. Log-Matching Prefix Induction (`LogEntry`, `LogValid`, `log_matching_prefix`) -/

/-- Replicated log entry carrying its creation `term` and opaque `cmd` payload. -/
structure LogEntry where
  term : Nat
  cmd : Nat
  deriving DecidableEq, Repr

/-- Leader-append history induced by Election Safety: at most one entry command `cmdAt`
    and preceding-entry term `prevTermAt` are ever created for a given `(index, term)`. -/
structure LogHistory where
  cmdAt : Nat → Nat → Nat
  prevTermAt : Nat → Nat → Nat

/-- Raft log validity invariant relative to `hist`:
    1. Every entry at `(i, term)` carries the unique leader command `hist.cmdAt i term`.
    2. Every non-initial entry at `k + 1` satisfies the `AppendEntries` prev-entry invariant:
       its predecessor at `k` has term `hist.prevTermAt (k + 1) log[k + 1].term`. -/
def LogValid (hist : LogHistory) (log : List LogEntry) : Prop :=
  ∀ (i : Nat) (hi : i < log.length),
    log[i].cmd = hist.cmdAt i log[i].term ∧
    ∀ (k : Nat), i = k + 1 →
      ∃ (hk : k < log.length), log[k].term = hist.prevTermAt (k + 1) log[i].term

/-- Executable prefix validator checking `LogValid` on indices `< n`. -/
def logValidUpTo (hist : LogHistory) (log : List LogEntry) : Nat → Bool
  | 0 => true
  | n + 1 =>
    logValidUpTo hist log n &&
    match Nat.decLt n log.length with
    | isFalse _ => true
    | isTrue hn =>
      let e := log[n]
      let cmdOk := decide (e.cmd = hist.cmdAt n e.term)
      let prevOk :=
        match n with
        | 0 => true
        | k + 1 =>
          decide ((log[k]'(Nat.lt_of_succ_lt hn)).term = hist.prevTermAt (k + 1) e.term)
      cmdOk && prevOk

/-- Executable Raft log validator over the full log. -/
def logValidCheck (hist : LogHistory) (log : List LogEntry) : Bool :=
  logValidUpTo hist log log.length

private theorem logValidUpTo_sound (hist : LogHistory) (log : List LogEntry) :
    ∀ (n : Nat), logValidUpTo hist log n = true →
      ∀ (i : Nat) (hi : i < log.length), i < n →
        log[i].cmd = hist.cmdAt i log[i].term ∧
        ∀ (k : Nat), i = k + 1 →
          ∃ (hk : k < log.length), log[k].term = hist.prevTermAt (k + 1) log[i].term
  | 0, _, _, _, hlt => False.elim (Nat.not_lt_zero _ hlt)
  | n + 1, h, i, hi, hlt => by
    unfold logValidUpTo at h
    have hprev := bool_and_left h
    have hcur := bool_and_right h
    cases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hlt) with
    | inl heq =>
      subst heq
      cases hdec : Nat.decLt i log.length with
      | isFalse hnot => exact False.elim (hnot hi)
      | isTrue hn =>
        rw [hdec] at hcur
        have hcmd : log[i].cmd = hist.cmdAt i log[i].term :=
          of_decide_eq_true (bool_and_left hcur)
        have hp := bool_and_right hcur
        refine ⟨hcmd, ?_⟩
        intro k hik
        subst hik
        have hk : k < log.length := Nat.lt_of_succ_lt hi
        exact ⟨hk, of_decide_eq_true hp⟩
    | inr hlt' =>
      exact logValidUpTo_sound hist log n hprev i hi hlt'

theorem logValidCheck_sound (hist : LogHistory) (log : List LogEntry)
    (h : logValidCheck hist log = true) : LogValid hist log :=
  fun i hi => logValidUpTo_sound hist log log.length h i hi hi

theorem log_matching_entry_eq (hist : LogHistory) (log1 log2 : List LogEntry)
    (hv1 : LogValid hist log1) (hv2 : LogValid hist log2)
    {i : Nat} (h1 : i < log1.length) (h2 : i < log2.length)
    (hterm : log1[i].term = log2[i].term) :
    log1[i] = log2[i] := by
  have hc1 : log1[i].cmd = hist.cmdAt i log1[i].term := (hv1 i h1).1
  have hc2 : log2[i].cmd = hist.cmdAt i log2[i].term := (hv2 i h2).1
  have hcmd : log1[i].cmd = log2[i].cmd := by
    rw [hc1, hc2, hterm]
  cases he1 : log1[i] with
  | mk t1 c1 =>
    cases he2 : log2[i] with
    | mk t2 c2 =>
      rw [he1, he2] at hterm hcmd
      have ht : t1 = t2 := hterm
      have hc : c1 = c2 := hcmd
      rw [ht, hc]

/-- Raft Log-Matching Prefix Induction: if two valid logs agree on `(index, term)`,
    then they agree entry-for-entry at every `j ≤ index`. -/
theorem log_matching_prefix (hist : LogHistory) (log1 log2 : List LogEntry)
    (hv1 : LogValid hist log1) (hv2 : LogValid hist log2) :
    ∀ {idx : Nat} (h1 : idx < log1.length) (h2 : idx < log2.length),
      log1[idx].term = log2[idx].term →
      ∀ (j : Nat) (hj : j ≤ idx),
        log1[j]'(Nat.lt_of_le_of_lt hj h1) = log2[j]'(Nat.lt_of_le_of_lt hj h2)
  | 0, h1, h2, hterm, j, hj => by
    have hj0 : j = 0 := Nat.eq_zero_of_le_zero hj
    subst hj0
    exact log_matching_entry_eq hist log1 log2 hv1 hv2 h1 h2 hterm
  | k + 1, h1, h2, hterm, j, hj => by
    cases Nat.eq_or_lt_of_le hj with
    | inl heq =>
      subst heq
      exact log_matching_entry_eq hist log1 log2 hv1 hv2 h1 h2 hterm
    | inr hlt =>
      have hjk : j ≤ k := Nat.le_of_lt_succ hlt
      have hk1 : k < log1.length := Nat.lt_of_succ_lt h1
      have hk2 : k < log2.length := Nat.lt_of_succ_lt h2
      match (hv1 (k + 1) h1).2 k rfl, (hv2 (k + 1) h2).2 k rfl with
      | ⟨_, hp1⟩, ⟨_, hp2⟩ =>
        have hprevTerm : log1[k].term = log2[k].term := by
          rw [hp1, hp2, hterm]
        exact log_matching_prefix hist log1 log2 hv1 hv2 hk1 hk2 hprevTerm j hjk

/-- Total 0-indexed lookup in a Raft log (`none` when `i ≥ log.length`). -/
def logEntryAt : List LogEntry → Nat → Option LogEntry
  | [], _ => none
  | e :: _, 0 => some e
  | _ :: es, i + 1 => logEntryAt es i

private theorem logEntryAt_eq_some_getElem :
    ∀ (xs : List LogEntry) (i : Nat) (hi : i < xs.length), logEntryAt xs i = some xs[i]
  | [], _, hi => False.elim (Nat.not_lt_zero _ hi)
  | _ :: _, 0, _ => rfl
  | _ :: xs, i + 1, hi => logEntryAt_eq_some_getElem xs i (Nat.lt_of_succ_lt_succ hi)

theorem log_matching_prefix_entryAt (hist : LogHistory) (log1 log2 : List LogEntry)
    (hv1 : LogValid hist log1) (hv2 : LogValid hist log2)
    {idx : Nat} (h1 : idx < log1.length) (h2 : idx < log2.length)
    (hterm : log1[idx].term = log2[idx].term) :
    ∀ (j : Nat), j ≤ idx → logEntryAt log1 j = logEntryAt log2 j := by
  intro j hj
  have hj1 : j < log1.length := Nat.lt_of_le_of_lt hj h1
  have hj2 : j < log2.length := Nat.lt_of_le_of_lt hj h2
  rw [logEntryAt_eq_some_getElem log1 j hj1, logEntryAt_eq_some_getElem log2 j hj2]
  exact congrArg some (log_matching_prefix hist log1 log2 hv1 hv2 h1 h2 hterm j hj)

/-! ### 3. Lexicographic `(term, index)` Up-to-Date Voting Order & Commit Monotonicity -/

/-- Summary position `(lastTerm, lastIndex)` of a Raft log for RequestVote checks (§5.4.1). -/
structure LogPos where
  lastTerm : Nat
  lastIndex : Nat
  deriving DecidableEq, Repr

/-- Prop-level lexicographic `(lastTerm, lastIndex)` up-to-date order (`voter ≤_lex cand`). -/
def LogUpToDate (voter cand : LogPos) : Prop :=
  voter.lastTerm < cand.lastTerm ∨
  (voter.lastTerm = cand.lastTerm ∧ voter.lastIndex ≤ cand.lastIndex)

/-- Executable Bool comparator for Raft §5.4.1 log up-to-date voting restriction. -/
def logUpToDate (voter cand : LogPos) : Bool :=
  decide (voter.lastTerm < cand.lastTerm) ||
  (decide (voter.lastTerm = cand.lastTerm) && decide (voter.lastIndex ≤ cand.lastIndex))

theorem logUpToDate_iff (voter cand : LogPos) :
    logUpToDate voter cand = true ↔ LogUpToDate voter cand := by
  unfold logUpToDate LogUpToDate
  constructor
  · intro h
    cases bool_or_cases h with
    | inl hlt => exact Or.inl (of_decide_eq_true hlt)
    | inr heqle =>
      exact Or.inr ⟨of_decide_eq_true (bool_and_left heqle),
                    of_decide_eq_true (bool_and_right heqle)⟩
  · intro h
    cases h with
    | inl hlt =>
      rw [decide_eq_true hlt]
      rfl
    | inr heqle =>
      rw [decide_eq_true heqle.1, decide_eq_true heqle.2]
      cases decide (voter.lastTerm < cand.lastTerm) <;> rfl

theorem logUpToDate_refl (p : LogPos) : logUpToDate p p = true :=
  (logUpToDate_iff p p).mpr (Or.inr ⟨rfl, Nat.le_refl p.lastIndex⟩)

theorem logUpToDate_trans {a b c : LogPos}
    (hab : logUpToDate a b = true) (hbc : logUpToDate b c = true) :
    logUpToDate a c = true := by
  apply (logUpToDate_iff a c).mpr
  cases (logUpToDate_iff a b).mp hab with
  | inl h1 =>
    cases (logUpToDate_iff b c).mp hbc with
    | inl h2 => exact Or.inl (Nat.lt_trans h1 h2)
    | inr h2 =>
      exact Or.inl (by rw [← h2.1]; exact h1)
  | inr h1 =>
    cases (logUpToDate_iff b c).mp hbc with
    | inl h2 =>
      exact Or.inl (by rw [h1.1]; exact h2)
    | inr h2 =>
      exact Or.inr ⟨Eq.trans h1.1 h2.1, Nat.le_trans h1.2 h2.2⟩

theorem logUpToDate_total (a b : LogPos) :
    logUpToDate a b = true ∨ logUpToDate b a = true := by
  cases Nat.lt_trichotomy a.lastTerm b.lastTerm with
  | inl hlt => exact Or.inl ((logUpToDate_iff a b).mpr (Or.inl hlt))
  | inr hge =>
    cases hge with
    | inl heq =>
      cases Nat.le_total a.lastIndex b.lastIndex with
      | inl hle => exact Or.inl ((logUpToDate_iff a b).mpr (Or.inr ⟨heq, hle⟩))
      | inr hgei => exact Or.inr ((logUpToDate_iff b a).mpr (Or.inr ⟨heq.symm, hgei⟩))
    | inr hgt => exact Or.inr ((logUpToDate_iff b a).mpr (Or.inl hgt))

theorem logUpToDate_antisymm {a b : LogPos}
    (hab : logUpToDate a b = true) (hba : logUpToDate b a = true) :
    a = b := by
  have hp1 := (logUpToDate_iff a b).mp hab
  have hp2 := (logUpToDate_iff b a).mp hba
  have ht : a.lastTerm = b.lastTerm := by
    cases hp1 with
    | inl h1 =>
      cases hp2 with
      | inl h2 => exact False.elim (Nat.lt_asymm h1 h2)
      | inr h2 => exact False.elim (Nat.ne_of_lt h1 h2.1.symm)
    | inr h1 => exact h1.1
  have hi : a.lastIndex = b.lastIndex := by
    cases hp1 with
    | inl h1 => exact False.elim (Nat.ne_of_lt h1 ht)
    | inr h1 =>
      cases hp2 with
      | inl h2 => exact False.elim (Nat.ne_of_lt h2 ht.symm)
      | inr h2 => exact Nat.le_antisymm h1.2 h2.2
  cases a with
  | mk t1 i1 =>
    cases b with
    | mk t2 i2 =>
      dsimp at ht hi
      rw [ht, hi]

/-- Commit-index monotonicity and anti-rollback over any consensus state machine `sys`
    preserving `EpochMono sys commitIndex`. -/
theorem commit_mono_no_rollback {S : Type u} (sys : Protocol.TransSys S)
    (commitIndex : S → Nat) (hmono : Protocol.EpochMono sys commitIndex)
    {s0 s : S} (hr : Protocol.ReachableFrom sys s0 s) :
    commitIndex s0 ≤ commitIndex s ∧ ¬ (commitIndex s < commitIndex s0) :=
  ⟨Protocol.epoch_mono_reachable sys commitIndex hmono hr,
   fun hlt => Protocol.epoch_no_rollback sys commitIndex hmono hr hlt⟩

/-! ### 4. MVCC Revision & Compaction Floor (`RevPair`, `revLe`, `compactionAdmit`) -/

/-- MVCC `(main, sub)` storage revision pair (e.g., etcd key-value store revisions). -/
structure RevPair where
  main : Nat
  sub : Nat
  deriving DecidableEq, Repr

/-- Lexicographic partial/total order `≤` on MVCC `RevPair`s. -/
def revLe (a b : RevPair) : Prop :=
  a.main < b.main ∨ (a.main = b.main ∧ a.sub ≤ b.sub)

/-- Strict lexicographic `<` on MVCC `RevPair`s (for stale pre-compaction rejection). -/
def revLt (a b : RevPair) : Prop :=
  a.main < b.main ∨ (a.main = b.main ∧ a.sub < b.sub)

/-- Executable Bool comparator for MVCC `revLe`. -/
def revLeBool (a b : RevPair) : Bool :=
  decide (a.main < b.main) || (decide (a.main = b.main) && decide (a.sub ≤ b.sub))

theorem revLeBool_iff (a b : RevPair) : revLeBool a b = true ↔ revLe a b := by
  unfold revLeBool revLe
  constructor
  · intro h
    cases bool_or_cases h with
    | inl hlt => exact Or.inl (of_decide_eq_true hlt)
    | inr heqle =>
      exact Or.inr ⟨of_decide_eq_true (bool_and_left heqle),
                    of_decide_eq_true (bool_and_right heqle)⟩
  · intro h
    cases h with
    | inl hlt =>
      rw [decide_eq_true hlt]
      rfl
    | inr heqle =>
      rw [decide_eq_true heqle.1, decide_eq_true heqle.2]
      cases decide (a.main < b.main) <;> rfl

theorem revLe_refl (a : RevPair) : revLe a a :=
  Or.inr ⟨rfl, Nat.le_refl a.sub⟩

theorem revLe_trans {a b c : RevPair} (hab : revLe a b) (hbc : revLe b c) : revLe a c := by
  cases hab with
  | inl h1 =>
    cases hbc with
    | inl h2 => exact Or.inl (Nat.lt_trans h1 h2)
    | inr h2 =>
      exact Or.inl (by rw [← h2.1]; exact h1)
  | inr h1 =>
    cases hbc with
    | inl h2 =>
      exact Or.inl (by rw [h1.1]; exact h2)
    | inr h2 =>
      exact Or.inr ⟨Eq.trans h1.1 h2.1, Nat.le_trans h1.2 h2.2⟩

theorem revLe_antisymm {a b : RevPair} (hab : revLe a b) (hba : revLe b a) : a = b := by
  have hm : a.main = b.main := by
    cases hab with
    | inl h1 =>
      cases hba with
      | inl h2 => exact False.elim (Nat.lt_asymm h1 h2)
      | inr h2 => exact False.elim (Nat.ne_of_lt h1 h2.1.symm)
    | inr h1 => exact h1.1
  have hs : a.sub = b.sub := by
    cases hab with
    | inl h1 => exact False.elim (Nat.ne_of_lt h1 hm)
    | inr h1 =>
      cases hba with
      | inl h2 => exact False.elim (Nat.ne_of_lt h2 hm.symm)
      | inr h2 => exact Nat.le_antisymm h1.2 h2.2
  cases a with
  | mk m1 s1 =>
    cases b with
    | mk m2 s2 =>
      dsimp at hm hs
      rw [hm, hs]

theorem revLe_total (a b : RevPair) : revLe a b ∨ revLe b a := by
  cases Nat.lt_trichotomy a.main b.main with
  | inl hlt => exact Or.inl (Or.inl hlt)
  | inr hge =>
    cases hge with
    | inl heq =>
      cases Nat.le_total a.sub b.sub with
      | inl hle => exact Or.inl (Or.inr ⟨heq, hle⟩)
      | inr hges => exact Or.inr (Or.inr ⟨heq.symm, hges⟩)
    | inr hgt => exact Or.inr (Or.inl hgt)

/-- Executable MVCC compaction-floor admission check (`compacted ≤ rev`). -/
def compactionAdmit (compacted rev : RevPair) : Bool :=
  revLeBool compacted rev

theorem compactionAdmit_sound (compacted rev : RevPair)
    (h : compactionAdmit compacted rev = true) : revLe compacted rev :=
  (revLeBool_iff compacted rev).mp h

theorem compaction_rejects_stale (compacted rev : RevPair) (hstale : revLt rev compacted) :
    compactionAdmit compacted rev = false := by
  apply bool_eq_false_of_not_true
  intro hadm
  have hle : revLe compacted rev := compactionAdmit_sound compacted rev hadm
  cases hstale with
  | inl hltm =>
    cases hle with
    | inl hgtm => exact Nat.lt_asymm hltm hgtm
    | inr heqm => exact Nat.ne_of_lt hltm heqm.1.symm
  | inr heqs =>
    cases hle with
    | inl hgtm => exact Nat.ne_of_lt hgtm heqs.1.symm
    | inr heqm => exact Nat.not_lt_of_ge heqm.2 heqs.2

/-! ### 5. Lease TTL Expiry & RBAC Half-Open Key-Range Containment -/

/-- Distributed lease state tracking grant tick, TTL window, and explicit revocation. -/
structure LeaseState where
  grantTick : Nat
  ttl : Nat
  revoked : Bool
  deriving DecidableEq, Repr

/-- Executable lease liveness predicate: active iff unrevoked and `nowTick < grantTick + ttl`. -/
def leaseActive (ls : LeaseState) (nowTick : Nat) : Bool :=
  (!ls.revoked) && decide (nowTick < ls.grantTick + ls.ttl)

theorem leaseActive_sound (ls : LeaseState) (nowTick : Nat)
    (h : leaseActive ls nowTick = true) :
    ls.revoked = false ∧ nowTick < ls.grantTick + ls.ttl := by
  unfold leaseActive at h
  have hnr : (!ls.revoked) = true := bool_and_left h
  have hlt : nowTick < ls.grantTick + ls.ttl := of_decide_eq_true (bool_and_right h)
  cases hr : ls.revoked with
  | false => exact ⟨rfl, hlt⟩
  | true =>
    rw [hr] at hnr
    exact Bool.noConfusion hnr

theorem lease_expired_after_ttl (ls : LeaseState) (nowTick : Nat)
    (hexp : ls.grantTick + ls.ttl ≤ nowTick) :
    leaseActive ls nowTick = false := by
  apply bool_eq_false_of_not_true
  intro hact
  exact Nat.not_lt_of_ge hexp (leaseActive_sound ls nowTick hact).2

theorem lease_revoked_inactive (ls : LeaseState) (nowTick : Nat)
    (hrev : ls.revoked = true) :
    leaseActive ls nowTick = false := by
  unfold leaseActive
  rw [hrev]
  rfl

/-- Half-open integer key range `[lo, hi)` for RBAC key-space authorization grants. -/
structure KeyRange where
  lo : Nat
  hi : Nat
  deriving DecidableEq, Repr

/-- Half-open key membership `k ∈ [r.lo, r.hi)`. -/
def keyInRange (r : KeyRange) (k : Nat) : Prop :=
  r.lo ≤ k ∧ k < r.hi

/-- Executable Bool membership check for half-open key range `[r.lo, r.hi)`. -/
def keyInRangeBool (r : KeyRange) (k : Nat) : Bool :=
  decide (r.lo ≤ k) && decide (k < r.hi)

theorem keyInRangeBool_iff (r : KeyRange) (k : Nat) :
    keyInRangeBool r k = true ↔ keyInRange r k := by
  unfold keyInRangeBool keyInRange
  constructor
  · intro h
    exact ⟨of_decide_eq_true (bool_and_left h), of_decide_eq_true (bool_and_right h)⟩
  · intro h
    rw [decide_eq_true h.1, decide_eq_true h.2]
    rfl

/-- Executable RBAC half-open range subsumption check (`outer.lo ≤ inner.lo ∧ inner.hi ≤ outer.hi`). -/
def rangeSubsumes (outer inner : KeyRange) : Bool :=
  decide (outer.lo ≤ inner.lo) && decide (inner.hi ≤ outer.hi)

theorem rangeSubsumes_sound (outer inner : KeyRange)
    (h : rangeSubsumes outer inner = true) :
    ∀ k, keyInRange inner k → keyInRange outer k := by
  unfold rangeSubsumes at h
  have hlo : outer.lo ≤ inner.lo := of_decide_eq_true (bool_and_left h)
  have hhi : inner.hi ≤ outer.hi := of_decide_eq_true (bool_and_right h)
  intro k hk
  exact ⟨Nat.le_trans hlo hk.1, Nat.lt_of_lt_of_le hk.2 hhi⟩

theorem rangeSubsumes_refl (r : KeyRange) : rangeSubsumes r r = true := by
  unfold rangeSubsumes
  rw [decide_eq_true (Nat.le_refl r.lo), decide_eq_true (Nat.le_refl r.hi)]
  rfl

theorem rangeSubsumes_trans {a b c : KeyRange}
    (hab : rangeSubsumes a b = true) (hbc : rangeSubsumes b c = true) :
    rangeSubsumes a c = true := by
  unfold rangeSubsumes at hab hbc ⊢
  have hlo := Nat.le_trans (of_decide_eq_true (bool_and_left hab))
                           (of_decide_eq_true (bool_and_left hbc))
  have hhi := Nat.le_trans (of_decide_eq_true (bool_and_right hbc))
                           (of_decide_eq_true (bool_and_right hab))
  rw [decide_eq_true hlo, decide_eq_true hhi]
  rfl

theorem range_empty_reject (r : KeyRange) (hempty : r.hi ≤ r.lo) (k : Nat) :
    ¬ keyInRange r k := by
  intro hk
  exact Nat.not_lt_of_ge hempty (Nat.lt_of_le_of_lt hk.1 hk.2)

theorem keyInRangeBool_empty_false (r : KeyRange) (hempty : r.hi ≤ r.lo) (k : Nat) :
    keyInRangeBool r k = false := by
  apply bool_eq_false_of_not_true
  intro h
  exact range_empty_reject r hempty k ((keyInRangeBool_iff r k).mp h)

end ConstellationCore.Consensus
