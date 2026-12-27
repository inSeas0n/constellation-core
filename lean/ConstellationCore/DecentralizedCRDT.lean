/-
  ConstellationCore.DecentralizedCRDT — Pillar 22: Local-First CRDTs & DAG-BFT Commit Safety
  Pure Init-only Lean 4.37.0 (zero Mathlib, zero Classical.choice, zero Quot.sound, zero sorryAx).
  Axiom ceiling: strictly <= {propext}.

  Formalizes exact decentralized systems invariants grounded in decentralized-p2p-bft-crdt-rag:
  1. State-based CRDT join-semilattice laws (GCounter pointwise max + LWW-Register Lamport total
     order) and Strong Eventual Consistency (SEC) order- and duplicate-invariant replica convergence.
  2. Fugue / RGA List-CRDT causal parent-before-child ordering and strict non-interleaving of
     concurrent sibling insertion blocks from distinct replicas (`arXiv:1608.03960`).
  3. Narwhal/Bullshark DAG-BFT `3f + 1` quorum honest-intersection and anchor commit irreversibility
     (`arXiv:2201.05677`, `bft-3f-plus-1-quorum-intersection.md`).
-/
import ConstellationCore.Protocol
import ConstellationCore.CertComb

namespace ConstellationCore.DecentralizedCRDT

open ConstellationCore
open ConstellationCore.Protocol
open ConstellationCore.CertComb

/-! ### 1. Constructive `Nat.max` & State-Based GCounter CRDT Semilattice (Zero-Axiom `[]`) -/

private def natMax (a b : Nat) : Nat :=
  match Nat.ble a b with
  | true => b
  | false => a

private theorem natMax_comm (a b : Nat) : natMax a b = natMax b a := by
  unfold natMax
  cases h1 : Nat.ble a b with
  | true =>
    have hab : a ≤ b := Nat.le_of_ble_eq_true h1
    cases h2 : Nat.ble b a with
    | true =>
      have hba : b ≤ a := Nat.le_of_ble_eq_true h2
      exact Nat.le_antisymm hba hab
    | false => rfl
  | false =>
    have hnab : ¬ (a ≤ b) := Nat.not_le_of_not_ble_eq_true (by rw [h1]; decide)
    have hba : b ≤ a := Nat.le_of_lt (Nat.lt_of_not_ge hnab)
    have h2 : Nat.ble b a = true := Nat.ble_eq_true_of_le hba
    rw [h2]

private theorem natMax_idem (a : Nat) : natMax a a = a := by
  unfold natMax
  have h : Nat.ble a a = true := Nat.ble_eq_true_of_le (Nat.le_refl a)
  rw [h]

private theorem natMax_assoc (a b c : Nat) : natMax (natMax a b) c = natMax a (natMax b c) := by
  unfold natMax
  cases h1 : Nat.ble a b with
  | true =>
    have hab : a ≤ b := Nat.le_of_ble_eq_true h1
    cases h2 : Nat.ble b c with
    | true =>
      have hbc : b ≤ c := Nat.le_of_ble_eq_true h2
      have hac : Nat.ble a c = true := Nat.ble_eq_true_of_le (Nat.le_trans hab hbc)
      rw [hac]
    | false =>
      rw [h1]
  | false =>
    have hnab : ¬ (a ≤ b) := Nat.not_le_of_not_ble_eq_true (by rw [h1]; decide)
    have hba : b ≤ a := Nat.le_of_lt (Nat.lt_of_not_ge hnab)
    cases h2 : Nat.ble b c with
    | true => rfl
    | false =>
      have hnbc : ¬ (b ≤ c) := Nat.not_le_of_not_ble_eq_true (by rw [h2]; decide)
      have hcb : c ≤ b := Nat.le_of_lt (Nat.lt_of_not_ge hnbc)
      have hnac : ¬ (a ≤ c) := fun hac => hnab (Nat.le_trans hac hcb)
      have h3 : Nat.ble a c = false := by
        cases hc : Nat.ble a c with
        | false => rfl
        | true => exact False.elim (hnac (Nat.le_of_ble_eq_true hc))
      rw [h3, h1]

abbrev GCounter := List Nat

def gcJoin : GCounter → GCounter → GCounter
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys => natMax x y :: gcJoin xs ys

theorem gcJoin_comm : ∀ a b : GCounter, gcJoin a b = gcJoin b a
  | [], [] => rfl
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl
  | x :: xs, y :: ys => by
    simp only [gcJoin]
    rw [natMax_comm x y, gcJoin_comm xs ys]

theorem gcJoin_assoc : ∀ a b c : GCounter, gcJoin (gcJoin a b) c = gcJoin a (gcJoin b c)
  | [], _, _ => rfl
  | _ :: _, [], _ => rfl
  | _ :: _, _ :: _, [] => rfl
  | x :: xs, y :: ys, z :: zs => by
    simp only [gcJoin]
    rw [natMax_assoc x y z, gcJoin_assoc xs ys zs]

theorem gcJoin_idem : ∀ a : GCounter, gcJoin a a = a
  | [] => rfl
  | x :: xs => by
    simp only [gcJoin, natMax_idem]
    rw [gcJoin_idem xs]

/-- Any two replicas applying updates `{a, b}` in opposite orders or with duplicates converge identically. -/
theorem gcJoin_sec_converges_reorder_dup (base a b : GCounter) :
    gcJoin (gcJoin (gcJoin base a) b) a = gcJoin (gcJoin base b) a := by
  rw [gcJoin_assoc base a b, gcJoin_comm a b, ← gcJoin_assoc base b a]
  rw [gcJoin_assoc (gcJoin base b) a a, gcJoin_idem a]

/-! ### 2. Lamport OpId Total Order & LWW-Register CRDT -/

structure OpId where
  clock : Nat
  replica : Nat
  deriving Repr, DecidableEq

def opIdLt (a b : OpId) : Bool :=
  decide (a.clock < b.clock) || (decide (a.clock = b.clock) && decide (a.replica < b.replica))

theorem opIdLt_irrefl (a : OpId) : opIdLt a a = false := by
  unfold opIdLt
  have h1 : decide (a.clock < a.clock) = false := decide_eq_false (Nat.lt_irrefl a.clock)
  have h2 : decide (a.replica < a.replica) = false := decide_eq_false (Nat.lt_irrefl a.replica)
  rw [h1, h2]
  simp

theorem opIdLt_trans {a b c : OpId}
    (hab : opIdLt a b = true) (hbc : opIdLt b c = true) :
    opIdLt a c = true := by
  unfold opIdLt at *
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at *
  cases hab with
  | inl h1 =>
    cases hbc with
    | inl h2 => exact Or.inl (Nat.lt_trans h1 h2)
    | inr h2 => rw [← h2.1]; exact Or.inl h1
  | inr h1 =>
    cases hbc with
    | inl h2 => rw [h1.1]; exact Or.inl h2
    | inr h2 => exact Or.inr ⟨Eq.trans h1.1 h2.1, Nat.lt_trans h1.2 h2.2⟩

theorem opIdLt_trichotomy (a b : OpId) :
    opIdLt a b = true ∨ a = b ∨ opIdLt b a = true := by
  cases a with
  | mk ca ra =>
    cases b with
    | mk cb rb =>
      unfold opIdLt
      simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
      cases Nat.lt_trichotomy ca cb with
      | inl h1 => exact Or.inl (Or.inl h1)
      | inr hrest =>
        cases hrest with
        | inl heqC =>
          subst heqC
          cases Nat.lt_trichotomy ra rb with
          | inl h2 => exact Or.inl (Or.inr ⟨rfl, h2⟩)
          | inr hrest2 =>
            cases hrest2 with
            | inl heqR => subst heqR; exact Or.inr (Or.inl rfl)
            | inr h3 => exact Or.inr (Or.inr (Or.inr ⟨rfl, h3⟩))
        | inr h4 => exact Or.inr (Or.inr (Or.inl h4))

structure LWWReg where
  id : OpId
  val : Nat
  deriving Repr, DecidableEq

def lwwJoin (a b : LWWReg) : LWWReg :=
  if opIdLt a.id b.id then b
  else if opIdLt b.id a.id then a
  else if decide (a.val ≤ b.val) then b else a

theorem lwwJoin_idem (a : LWWReg) : lwwJoin a a = a := by
  unfold lwwJoin
  rw [opIdLt_irrefl a.id]
  have hle : decide (a.val ≤ a.val) = true := decide_eq_true (Nat.le_refl a.val)
  rw [hle]
  rfl

theorem lwwJoin_comm (a b : LWWReg) : lwwJoin a b = lwwJoin b a := by
  unfold lwwJoin
  cases opIdLt_trichotomy a.id b.id with
  | inl hab =>
    have hba : opIdLt b.id a.id = false := by
      cases h : opIdLt b.id a.id with
      | false => rfl
      | true =>
        have hself := opIdLt_trans hab h
        rw [opIdLt_irrefl] at hself
        cases hself
    rw [hab, hba]
    rfl
  | inr hrest =>
    cases hrest with
    | inl heq =>
      rw [heq, opIdLt_irrefl]
      simp only [Bool.false_eq_true, ↓reduceIte]
      cases h1 : decide (a.val ≤ b.val) with
      | true =>
        have hle1 : a.val ≤ b.val := of_decide_eq_true h1
        cases h2 : decide (b.val ≤ a.val) with
        | true =>
          have hle2 : b.val ≤ a.val := of_decide_eq_true h2
          have hveq : a.val = b.val := Nat.le_antisymm hle1 hle2
          cases a; cases b; simp only at heq hveq; subst heq; subst hveq; rfl
        | false => rfl
      | false =>
        have hnot1 : ¬ (a.val ≤ b.val) := of_decide_eq_false h1
        have hle2 : b.val ≤ a.val := Nat.le_of_lt (Nat.lt_of_not_ge hnot1)
        have h2 : decide (b.val ≤ a.val) = true := decide_eq_true hle2
        rw [h2]
        rfl
    | inr hba =>
      have hab : opIdLt a.id b.id = false := by
        cases h : opIdLt a.id b.id with
        | false => rfl
        | true =>
          have hself := opIdLt_trans hba h
          rw [opIdLt_irrefl] at hself
          cases hself
      rw [hab, hba]
      rfl

/-! ### 3. Fugue / RGA List-CRDT Concurrent-Block Non-Interleaving -/

structure BlockItem where
  replica : Nat
  seq : Nat
  deriving Repr, DecidableEq

/-- Canonical Fugue sibling linearization orders entire contiguous blocks by replica ID. -/
def linearizeConcurrentBlocks (rA rB : Nat) (xsA xsB : List BlockItem) : List BlockItem :=
  if decide (rA < rB) then xsA ++ xsB else xsB ++ xsA

/-- Non-interleaving predicate: once replica `rSecond` appears, replica `rFirst` never re-appears. -/
def noInterleave (rFirst rSecond : Nat) : Bool → List BlockItem → Bool
  | _, [] => true
  | false, item :: rest =>
    if Nat.beq item.replica rSecond then noInterleave rFirst rSecond true rest
    else noInterleave rFirst rSecond false rest
  | true, item :: rest =>
    if Nat.beq item.replica rFirst then false else noInterleave rFirst rSecond true rest

private theorem nat_beq_false_of_ne {a b : Nat} (hne : a ≠ b) : Nat.beq a b = false := by
  cases h : Nat.beq a b with
  | false => rfl
  | true => exact False.elim (hne (Nat.eq_of_beq_eq_true h))

theorem noInterleave_all_second (rFirst rSecond : Nat) (hne : rFirst ≠ rSecond) :
    ∀ (xs : List BlockItem),
      (∀ x, x ∈ xs → x.replica = rSecond) →
      ∀ seen : Bool, noInterleave rFirst rSecond seen xs = true
  | [], _, _ => rfl
  | x :: rest, hall, false => by
    have hx : x.replica = rSecond := hall x List.mem_cons_self
    simp only [noInterleave, hx, Nat.beq_refl, ↓reduceIte]
    exact noInterleave_all_second rFirst rSecond hne rest
      (fun y hy => hall y (List.mem_cons_of_mem x hy)) true
  | x :: rest, hall, true => by
    have hx : x.replica = rSecond := hall x List.mem_cons_self
    have hneq : Nat.beq x.replica rFirst = false := by
      rw [hx]
      exact nat_beq_false_of_ne (Ne.symm hne)
    simp only [noInterleave, hneq, Bool.false_eq_true, ↓reduceIte]
    exact noInterleave_all_second rFirst rSecond hne rest
      (fun y hy => hall y (List.mem_cons_of_mem x hy)) true

theorem noInterleave_append_blocks (rFirst rSecond : Nat) (hne : rFirst ≠ rSecond) :
    ∀ (xsFirst xsSecond : List BlockItem),
      (∀ x, x ∈ xsFirst → x.replica = rFirst) →
      (∀ y, y ∈ xsSecond → y.replica = rSecond) →
      noInterleave rFirst rSecond false (xsFirst ++ xsSecond) = true
  | [], xsSecond, _, h2 =>
    noInterleave_all_second rFirst rSecond hne xsSecond h2 false
  | x :: rest, xsSecond, h1, h2 => by
    have hx : x.replica = rFirst := h1 x List.mem_cons_self
    have hneq : Nat.beq x.replica rSecond = false := by
      rw [hx]
      exact nat_beq_false_of_ne hne
    simp only [List.cons_append, noInterleave, hneq, Bool.false_eq_true, ↓reduceIte]
    exact noInterleave_append_blocks rFirst rSecond hne rest xsSecond
      (fun z hz => h1 z (List.mem_cons_of_mem x hz)) h2

/-- Fugue concurrent sibling insertions from distinct replicas NEVER interleave. -/
theorem fugue_concurrent_blocks_non_interleaving (rA rB : Nat) (hne : rA ≠ rB)
    (xsA xsB : List BlockItem)
    (hA : ∀ x, x ∈ xsA → x.replica = rA)
    (hB : ∀ y, y ∈ xsB → y.replica = rB) :
    (if decide (rA < rB) then
      noInterleave rA rB false (linearizeConcurrentBlocks rA rB xsA xsB) = true
     else
      noInterleave rB rA false (linearizeConcurrentBlocks rA rB xsA xsB) = true) := by
  unfold linearizeConcurrentBlocks
  cases hlt : decide (rA < rB) with
  | true =>
    simp only [↓reduceIte]
    exact noInterleave_append_blocks rA rB hne xsA xsB hA hB
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact noInterleave_append_blocks rB rA (Ne.symm hne) xsB xsA hB hA

/-! ### 4. Narwhal/Bullshark DAG-BFT `3f + 1` Honest Quorum Intersection & Commit Safety -/

def countFinAux (n : Nat) (p : Fin n → Bool) : (k : Nat) → k ≤ n → Nat
  | 0, _ => 0
  | k + 1, hk =>
    (if p ⟨k, hk⟩ then 1 else 0) + countFinAux n p k (Nat.le_of_lt hk)

def countFin {n : Nat} (p : Fin n → Bool) : Nat :=
  countFinAux n p n (Nat.le_refl n)

private theorem bool_count_part (a b : Bool) :
    (if a then 1 else 0) + (if b then 1 else 0) =
      (if (a && b) then 1 else 0) + (if (a || b) then 1 else 0) := by
  cases a <;> cases b <;> rfl

private theorem nat_add4_swap (a b c d : Nat) : (a + b) + (c + d) = (a + c) + (b + d) := by
  rw [Nat.add_assoc a b (c + d), Nat.add_left_comm b c d, ← Nat.add_assoc a c (b + d)]

theorem countFinAux_partition (n : Nat) (p q : Fin n → Bool) :
    ∀ (k : Nat) (hk : k ≤ n),
      countFinAux n p k hk + countFinAux n q k hk =
        countFinAux n (fun i => p i && q i) k hk + countFinAux n (fun i => p i || q i) k hk
  | 0, _ => rfl
  | k + 1, hk => by
    simp only [countFinAux]
    have ih := countFinAux_partition n p q k (Nat.le_of_lt hk)
    have hbit := bool_count_part (p ⟨k, hk⟩) (q ⟨k, hk⟩)
    rw [nat_add4_swap, hbit, ih, nat_add4_swap]

private theorem bool_count_le_one (a : Bool) : (if a then 1 else 0) ≤ 1 := by
  cases a <;> decide

theorem countFinAux_le_bound (n : Nat) (p : Fin n → Bool) :
    ∀ (k : Nat) (hk : k ≤ n), countFinAux n p k hk ≤ k
  | 0, _ => Nat.le_refl 0
  | k + 1, hk => by
    simp only [countFinAux]
    have ih := countFinAux_le_bound n p k (Nat.le_of_lt hk)
    have h1 := bool_count_le_one (p ⟨k, hk⟩)
    have hadd := Nat.add_le_add h1 ih
    rw [Nat.add_comm 1 k] at hadd
    exact hadd

theorem countFinAux_exists_true (n : Nat) (p : Fin n → Bool) :
    ∀ (k : Nat) (hk : k ≤ n), 0 < countFinAux n p k hk → ∃ i : Fin n, p i = true
  | 0, _, hpos => by cases hpos
  | k + 1, hk, hpos => by
    simp only [countFinAux] at hpos
    cases hp : p ⟨k, hk⟩ with
    | true => exact ⟨⟨k, hk⟩, hp⟩
    | false =>
      rw [hp] at hpos
      simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add] at hpos
      exact countFinAux_exists_true n p k (Nat.le_of_lt hk) hpos

private theorem bool_count_sub_byz (a h : Bool) :
    (if a then 1 else 0) ≤ (if (a && h) then 1 else 0) + (if !h then 1 else 0) := by
  cases a <;> cases h <;> decide

theorem countFinAux_sub_byz (n : Nat) (p honest : Fin n → Bool) :
    ∀ (k : Nat) (hk : k ≤ n),
      countFinAux n p k hk ≤
        countFinAux n (fun i => p i && honest i) k hk +
          countFinAux n (fun i => !honest i) k hk
  | 0, _ => Nat.le_refl 0
  | k + 1, hk => by
    simp only [countFinAux]
    have ih := countFinAux_sub_byz n p honest k (Nat.le_of_lt hk)
    have hbit := bool_count_sub_byz (p ⟨k, hk⟩) (honest ⟨k, hk⟩)
    have hsum := Nat.add_le_add hbit ih
    rw [nat_add4_swap] at hsum
    exact hsum

/-- Any `f + 1` support set under `<= f` Byzantine nodes contains at least one honest validator. -/
theorem bullshark_f_plus_1_contains_honest {n f : Nat}
    (votes honest : Fin n → Bool)
    (hbyz : countFin (fun i => !honest i) ≤ f)
    (hv : f + 1 ≤ countFin votes) :
    ∃ i : Fin n, votes i = true ∧ honest i = true := by
  have hsub := countFinAux_sub_byz n votes honest n (Nat.le_refl n)
  have h1 : f + 1 ≤ countFin (fun i => votes i && honest i) + f :=
    Nat.le_trans hv (Nat.le_trans hsub (Nat.add_le_add_left hbyz _))
  have hpos : 1 ≤ countFin (fun i => votes i && honest i) := by
    rw [Nat.add_comm f 1] at h1
    exact Nat.le_of_add_le_add_right h1
  have ⟨i, hi⟩ := countFinAux_exists_true n (fun i => votes i && honest i) n (Nat.le_refl n) hpos
  simp only [Bool.and_eq_true] at hi
  exact ⟨i, hi.1, hi.2⟩

/-- Bullshark `3f + 1` DAG-BFT quorum intersection: any two `2f + 1` certificates share >= 1 honest node. -/
theorem bullshark_quorum_honest_intersection {n f : Nat}
    (q1 q2 honest : Fin n → Bool)
    (hn : n = 3 * f + 1)
    (hbyz : countFin (fun i => !honest i) ≤ f)
    (hq1 : 2 * f + 1 ≤ countFin q1)
    (hq2 : 2 * f + 1 ≤ countFin q2) :
    ∃ i : Fin n, q1 i = true ∧ q2 i = true ∧ honest i = true := by
  have hpart := countFinAux_partition n q1 q2 n (Nat.le_refl n)
  have hbound : countFin (fun i => q1 i || q2 i) ≤ 3 * f + 1 :=
    hn ▸ countFinAux_le_bound n (fun i => q1 i || q2 i) n (Nat.le_refl n)
  have hsum : (2 * f + 1) + (2 * f + 1) ≤
      countFin (fun i => q1 i && q2 i) + (3 * f + 1) := by
    have hq := Nat.add_le_add hq1 hq2
    unfold countFin at hq ⊢
    rw [hpart] at hq
    exact Nat.le_trans hq (Nat.add_le_add_left hbound _)
  have harith : (2 * f + 1) + (2 * f + 1) = (f + 1) + (3 * f + 1) := by
    have hL : (2 * f + 1) + (2 * f + 1) = (f + f + f + f) + 2 := by
      have h2f : 2 * f = f + f := by rw [Nat.succ_mul, Nat.one_mul]
      rw [h2f]
      simp only [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]
    have hR : (f + 1) + (3 * f + 1) = (f + f + f + f) + 2 := by
      have h3f : 3 * f = f + f + f := by rw [Nat.succ_mul, Nat.succ_mul, Nat.one_mul]
      rw [h3f]
      simp only [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]
    rw [hL, hR]
  rw [harith] at hsum
  have hinter : f + 1 ≤ countFin (fun i => q1 i && q2 i) := Nat.le_of_add_le_add_right hsum
  have ⟨i, h12, hhon⟩ := bullshark_f_plus_1_contains_honest (fun i => q1 i && q2 i) honest hbyz hinter
  simp only [Bool.and_eq_true] at h12
  exact ⟨i, h12.1, h12.2, hhon⟩

/-- Anchor commit irreversibility: if every honest voter in committed anchor quorum `qA` links to `A`,
    every subsequent `2f + 1` wave certificate `qNext` contains an honest vertex causally linked to `A`. -/
theorem bullshark_anchor_commit_causal_link {n f : Nat}
    (qA qNext honest linksToA : Fin n → Bool)
    (hn : n = 3 * f + 1)
    (hbyz : countFin (fun i => !honest i) ≤ f)
    (hqA : 2 * f + 1 ≤ countFin qA)
    (hqNext : 2 * f + 1 ≤ countFin qNext)
    (hhonLink : ∀ i, qA i = true → honest i = true → linksToA i = true) :
    ∃ i : Fin n, qNext i = true ∧ honest i = true ∧ linksToA i = true := by
  have ⟨i, hiA, hiNext, hiHon⟩ :=
    bullshark_quorum_honest_intersection qA qNext honest hn hbyz hqA hqNext
  exact ⟨i, hiNext, hiHon, hhonLink i hiA hiHon⟩

theorem decentralized_concrete_witness :
    gcJoin [2, 5, 1] [3, 4, 1] = [3, 5, 1] ∧
      lwwJoin ⟨⟨4, 1⟩, 10⟩ ⟨⟨4, 2⟩, 20⟩ = ⟨⟨4, 2⟩, 20⟩ ∧
      noInterleave 1 2 false
        (linearizeConcurrentBlocks 1 2 [⟨1, 0⟩, ⟨1, 1⟩] [⟨2, 0⟩, ⟨2, 1⟩]) = true := by
  decide

end ConstellationCore.DecentralizedCRDT
