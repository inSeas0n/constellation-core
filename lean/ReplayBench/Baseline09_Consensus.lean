/-
  Baseline 09 (Inline Pure-Init proof without ConstellationCore.Consensus):
  Re-implements finite pigeonhole quorum intersection, Raft election safety, log-matching
  prefix induction, lexicographic log up-to-date transitivity, MVCC revision ordering &
  compaction floor rejection, lease TTL expiry, and RBAC key-range subsumption inline.
-/
namespace ReplayBench.Baseline09

private theorem bool_and_left {a b : Bool} (h : (a && b) = true) : a = true := by
  cases a with
  | true => rfl
  | false => exact Bool.noConfusion h

private theorem bool_and_right {a b : Bool} (h : (a && b) = true) : b = true := by
  cases a with
  | true => exact h
  | false => exact Bool.noConfusion h

private theorem bool_or_cases {a b : Bool} (h : (a || b) = true) : a = true ∨ b = true := by
  cases a with
  | true => exact Or.inl rfl
  | false => exact Or.inr h

private theorem bool_eq_false_of_not_true {b : Bool} (h : b = true → False) : b = false := by
  cases b with
  | false => rfl
  | true => exact False.elim (h rfl)

private def boolBit : Bool → Nat
  | true => 1
  | false => 0

private def countFin : {n : Nat} → (Fin n → Bool) → Nat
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

private theorem countFin_le {n : Nat} (p : Fin n → Bool) : countFin p ≤ n := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ n ih =>
    show countFin (fun i : Fin n => p ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) +
         boolBit (p ⟨n, Nat.lt_succ_self n⟩) ≤ n + 1
    exact Nat.add_le_add (ih _) (boolBit_le_one _)

private theorem countFin_union_inter {n : Nat} (p q : Fin n → Bool) :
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
    have hlhs : ∀ a b c d : Nat, (a + b) + (c + d) = (a + c) + (b + d) := by
      intro a b c d
      rw [Nat.add_assoc a b (c + d), Nat.add_left_comm b c d, ← Nat.add_assoc a c (b + d)]
    exact Eq.trans (hlhs _ _ _ _) (Eq.trans (by rw [hsub, hbit]) (hlhs _ _ _ _).symm)

private theorem exists_of_countFin_pos {n : Nat} (p : Fin n → Bool) (h : 0 < countFin p) :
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
          rw [hlast]; rfl
        rw [heq, Nat.add_zero] at h
        exact h
      match ih (fun i => p ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) hprev with
      | ⟨j, hj⟩ => exact ⟨⟨j.val, Nat.lt_succ_of_lt j.isLt⟩, hj⟩

private theorem quorum_intersection {n q : Nat} (Q1 Q2 : Fin n → Bool)
    (h1 : q ≤ countFin Q1) (h2 : q ≤ countFin Q2) (hmaj : n < 2 * q) :
    ∃ v : Fin n, Q1 v = true ∧ Q2 v = true := by
  have h2q : 2 * q = q + q := by rw [Nat.succ_mul 1 q, Nat.one_mul]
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
    | zero => rw [hk, Nat.add_zero] at hgt; exact False.elim (Nat.lt_irrefl _ hgt)
    | succ k => exact Nat.zero_lt_succ k
  match exists_of_countFin_pos (fun i => Q1 i && Q2 i) hinter_pos with
  | ⟨v, hv⟩ =>
    cases hq1 : Q1 v with
    | false => rw [hq1] at hv; exact False.elim (Bool.noConfusion hv)
    | true => rw [hq1] at hv; exact ⟨v, hq1, hv⟩

structure VoteRecord (n : Nat) where
  term : Nat
  votedFor : Fin n → Option Nat

private def votesFor {n : Nat} (vr : VoteRecord n) (cand : Nat) : Fin n → Bool :=
  fun v => match vr.votedFor v with | some c => decide (c = cand) | none => false

private def quorumCheck {n : Nat} (vr : VoteRecord n) (cand q : Nat) : Bool :=
  decide (q ≤ countFin (votesFor vr cand) ∧ n < 2 * q)

structure LogEntry where
  term : Nat
  cmd : Nat

structure LogHistory where
  cmdAt : Nat → Nat → Nat
  prevTermAt : Nat → Nat → Nat

private def LogValid (hist : LogHistory) (log : List LogEntry) : Prop :=
  ∀ (i : Nat) (hi : i < log.length),
    log[i].cmd = hist.cmdAt i log[i].term ∧
    ∀ (k : Nat), i = k + 1 →
      ∃ (hk : k < log.length), log[k].term = hist.prevTermAt (k + 1) log[i].term

private theorem log_matching_entry_eq (hist : LogHistory) (log1 log2 : List LogEntry)
    (hv1 : LogValid hist log1) (hv2 : LogValid hist log2)
    {i : Nat} (h1 : i < log1.length) (h2 : i < log2.length)
    (hterm : log1[i].term = log2[i].term) : log1[i] = log2[i] := by
  have hcmd : log1[i].cmd = log2[i].cmd := by
    rw [(hv1 i h1).1, (hv2 i h2).1, hterm]
  cases he1 : log1[i] with
  | mk t1 c1 =>
    cases he2 : log2[i] with
    | mk t2 c2 =>
      rw [he1, he2] at hterm hcmd
      have ht : t1 = t2 := hterm
      have hc : c1 = c2 := hcmd
      rw [ht, hc]

private theorem log_matching_prefix (hist : LogHistory) (log1 log2 : List LogEntry)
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
      match (hv1 (k + 1) h1).2 k rfl, (hv2 (k + 1) h2).2 k rfl with
      | ⟨_, hp1⟩, ⟨_, hp2⟩ =>
        have hprev : log1[k].term = log2[k].term := by rw [hp1, hp2, hterm]
        exact log_matching_prefix hist log1 log2 hv1 hv2
          (Nat.lt_of_succ_lt h1) (Nat.lt_of_succ_lt h2) hprev j (Nat.le_of_lt_succ hlt)

structure LogPos where
  lastTerm : Nat
  lastIndex : Nat

private def logUpToDate (a b : LogPos) : Bool :=
  decide (a.lastTerm < b.lastTerm) ||
  (decide (a.lastTerm = b.lastTerm) && decide (a.lastIndex ≤ b.lastIndex))

structure RevPair where
  main : Nat
  sub : Nat

private def revLe (a b : RevPair) : Prop :=
  a.main < b.main ∨ (a.main = b.main ∧ a.sub ≤ b.sub)

private def revLt (a b : RevPair) : Prop :=
  a.main < b.main ∨ (a.main = b.main ∧ a.sub < b.sub)

private def compactionAdmit (a b : RevPair) : Bool :=
  decide (a.main < b.main) || (decide (a.main = b.main) && decide (a.sub ≤ b.sub))

structure LeaseState where
  grantTick : Nat
  ttl : Nat
  revoked : Bool

private def leaseActive (ls : LeaseState) (nowTick : Nat) : Bool :=
  (!ls.revoked) && decide (nowTick < ls.grantTick + ls.ttl)

structure KeyRange where
  lo : Nat
  hi : Nat

private def keyInRange (r : KeyRange) (k : Nat) : Prop :=
  r.lo ≤ k ∧ k < r.hi

private def rangeSubsumes (outer inner : KeyRange) : Bool :=
  decide (outer.lo ≤ inner.lo) && decide (inner.hi ≤ outer.hi)

theorem baseline_consensus_kv_guard
    {n q : Nat} (vr : VoteRecord n) (c1 c2 : Nat)
    (hq1 : quorumCheck vr c1 q = true) (hq2 : quorumCheck vr c2 q = true)
    (hist : LogHistory) (log1 log2 : List LogEntry)
    (hv1 : LogValid hist log1) (hv2 : LogValid hist log2)
    {idx : Nat} (h1 : idx < log1.length) (h2 : idx < log2.length)
    (hterm : log1[idx].term = log2[idx].term)
    (p1 p2 p3 : LogPos) (hp12 : logUpToDate p1 p2 = true) (hp23 : logUpToDate p2 p3 = true)
    (compacted goodRev staleRev : RevPair)
    (hadm : compactionAdmit compacted goodRev = true) (hstale : revLt staleRev compacted)
    (ls : LeaseState) (nowTick : Nat) (hexp : ls.grantTick + ls.ttl ≤ nowTick)
    (outer inner : KeyRange) (hsub : rangeSubsumes outer inner = true) (k : Nat) (hk : keyInRange inner k) :
    c1 = c2 ∧
    (∀ (j : Nat) (hj : j ≤ idx),
      log1[j]'(Nat.lt_of_le_of_lt hj h1) = log2[j]'(Nat.lt_of_le_of_lt hj h2)) ∧
    logUpToDate p1 p3 = true ∧
    revLe compacted goodRev ∧
    compactionAdmit compacted staleRev = false ∧
    leaseActive ls nowTick = false ∧
    keyInRange outer k := by
  have hs1 := of_decide_eq_true hq1
  have hs2 := of_decide_eq_true hq2
  have helec : c1 = c2 := by
    match quorum_intersection (votesFor vr c1) (votesFor vr c2) hs1.1 hs2.1 hs1.2 with
    | ⟨v, hv1', hv2'⟩ =>
      unfold votesFor at hv1' hv2'
      cases hv : vr.votedFor v with
      | none => rw [hv] at hv1'; exact Bool.noConfusion hv1'
      | some c =>
        rw [hv] at hv1' hv2'
        exact Eq.trans (of_decide_eq_true hv1').symm (of_decide_eq_true hv2')
  have hutd : logUpToDate p1 p3 = true := by
    unfold logUpToDate at hp12 hp23 ⊢
    cases bool_or_cases hp12 with
    | inl hlt12 =>
      have hl1 := of_decide_eq_true hlt12
      cases bool_or_cases hp23 with
      | inl hlt23 => rw [decide_eq_true (Nat.lt_trans hl1 (of_decide_eq_true hlt23))]; rfl
      | inr heq23 =>
        have he2 := of_decide_eq_true (bool_and_left heq23)
        rw [decide_eq_true (by rw [← he2]; exact hl1)]; rfl
    | inr heq12 =>
      have he1 := of_decide_eq_true (bool_and_left heq12)
      have hi1 := of_decide_eq_true (bool_and_right heq12)
      cases bool_or_cases hp23 with
      | inl hlt23 =>
        have hl2 := of_decide_eq_true hlt23
        rw [decide_eq_true (by rw [he1]; exact hl2)]; rfl
      | inr heq23 =>
        have he2 := of_decide_eq_true (bool_and_left heq23)
        have hi2 := of_decide_eq_true (bool_and_right heq23)
        rw [decide_eq_true (Eq.trans he1 he2), decide_eq_true (Nat.le_trans hi1 hi2)]
        cases decide (p1.lastTerm < p3.lastTerm) <;> rfl
  have hgood : revLe compacted goodRev := by
    unfold compactionAdmit at hadm
    cases bool_or_cases hadm with
    | inl hlt => exact Or.inl (of_decide_eq_true hlt)
    | inr heq => exact Or.inr ⟨of_decide_eq_true (bool_and_left heq), of_decide_eq_true (bool_and_right heq)⟩
  have hrej : compactionAdmit compacted staleRev = false := by
    apply bool_eq_false_of_not_true
    intro ha
    unfold compactionAdmit at ha
    have hle : revLe compacted staleRev := by
      cases bool_or_cases ha with
      | inl hlt => exact Or.inl (of_decide_eq_true hlt)
      | inr heq => exact Or.inr ⟨of_decide_eq_true (bool_and_left heq), of_decide_eq_true (bool_and_right heq)⟩
    cases hstale with
    | inl hltm =>
      cases hle with
      | inl hgtm => exact Nat.lt_asymm hltm hgtm
      | inr heqm => exact Nat.ne_of_lt hltm heqm.1.symm
    | inr heqs =>
      cases hle with
      | inl hgtm => exact Nat.ne_of_lt hgtm heqs.1.symm
      | inr heqm => exact Nat.not_lt_of_ge heqm.2 heqs.2
  have hlease : leaseActive ls nowTick = false := by
    apply bool_eq_false_of_not_true
    intro hact
    exact Nat.not_lt_of_ge hexp (of_decide_eq_true (bool_and_right hact))
  have hkey : keyInRange outer k := by
    unfold rangeSubsumes at hsub
    exact ⟨Nat.le_trans (of_decide_eq_true (bool_and_left hsub)) hk.1,
           Nat.lt_of_lt_of_le hk.2 (of_decide_eq_true (bool_and_right hsub))⟩
  exact ⟨helec, log_matching_prefix hist log1 log2 hv1 hv2 h1 h2 hterm, hutd, hgood, hrej, hlease, hkey⟩

end ReplayBench.Baseline09
