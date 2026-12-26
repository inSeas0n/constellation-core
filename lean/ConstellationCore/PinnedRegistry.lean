/-
  ConstellationCore.PinnedRegistry — Pillar 16: SHA-256 Hash-Pinned Scoped Registry & Non-Shadowing
  Pure Init-only Lean 4.37.0 (zero Mathlib, zero Classical.choice, zero Quot.sound, zero sorryAx).
  Axiom ceiling: strictly <= {propext}.

  Composes `ByteSec`, `CryptoPrim.sha256Bytes` (NIST FIPS 180-4), `WireJson.sha256HexChars`, and
  `CertComb.checkAllDistinctPairs` into a domain-general hash-pinned scoped dispatch registry
  (generalizing MCP tool servers, OCI/Helm/npm/PyPI package manifests, and signed plugin registries;
  distilled from CaMeLCert / arXiv:2503.23278).
-/
import ConstellationCore.CertComb
import ConstellationCore.ByteSec
import ConstellationCore.WireJson

namespace ConstellationCore.PinnedRegistry

open ConstellationCore
open ConstellationCore.CryptoPrim (Digest256)

/-! ### 1. Scoped Registry Entry & Fail-Closed SHA-256 Pinning -/

structure PinnedEntry where
  scopeId : Nat
  entryId : Nat
  payload : List Nat
  pinnedDigest : Digest256
  deriving DecidableEq

/-- Byte-level hygiene gate: valid bytes `< 256`, zero NUL bytes, zero raw CTL/CRLF header bytes. -/
def entryHygieneOk (payload : List Nat) : Bool :=
  ByteSec.allBytes payload && ByteSec.noNullBytes payload && ByteSec.noCtlHeader payload

/-- Fail-closed entry pin verifier: byte hygiene AND exact NIST FIPS 180-4 SHA-256 digest match. -/
def checkEntryPin (e : PinnedEntry) : Bool :=
  entryHygieneOk e.payload && CryptoPrim.digestEq (CryptoPrim.sha256Bytes e.payload) e.pinnedDigest

/-- Pairwise scoped key disjointness (`(scopeId, entryId)` must be unique). -/
def entriesDisjointKey (e1 e2 : PinnedEntry) : Bool :=
  decide (e1.scopeId ≠ e2.scopeId ∨ e1.entryId ≠ e2.entryId)

/-- Registry-wide non-shadowing check via `CertComb.checkAllDistinctPairs`. -/
def registryNoShadowing (reg : List PinnedEntry) : Bool :=
  CertComb.checkAllDistinctPairs entriesDisjointKey reg

/-- Every entry in the registry passes hygiene and SHA-256 digest pinning. -/
def registryAllPinned (reg : List PinnedEntry) : Bool :=
  CertComb.checkAll checkEntryPin reg

/-- Complete registry admission invariant: all entries pinned AND zero key shadowing. -/
def registryValid (reg : List PinnedEntry) : Bool :=
  registryAllPinned reg && registryNoShadowing reg

/-- Scope-qualified lookup returning the first matching `(sid, eid)` entry. -/
def lookupScoped : List PinnedEntry → Nat → Nat → Option PinnedEntry
  | [], _, _ => none
  | e :: rest, sid, eid =>
    match Nat.beq e.scopeId sid && Nat.beq e.entryId eid with
    | true => some e
    | false => lookupScoped rest sid eid

/-- Fail-closed scoped dispatcher: looks up `(sid, eid)` and re-checks `checkEntryPin`. -/
def dispatchPinned (reg : List PinnedEntry) (sid eid : Nat) : Option PinnedEntry :=
  match lookupScoped reg sid eid with
  | none => none
  | some e =>
    match checkEntryPin e with
    | true => some e
    | false => none

/-! ### 2. `Digest256` Equality & Hygiene Bridges -/

theorem digestEq_refl (d : Digest256) : CryptoPrim.digestEq d d = true := by
  cases d with
  | mk h0 h1 h2 h3 h4 h5 h6 h7 =>
    unfold CryptoPrim.digestEq
    rw [Nat.beq_refl, Nat.beq_refl, Nat.beq_refl, Nat.beq_refl,
        Nat.beq_refl, Nat.beq_refl, Nat.beq_refl, Nat.beq_refl]
    rfl

theorem digestEq_iff (a b : Digest256) :
    CryptoPrim.digestEq a b = true ↔ a = b := by
  constructor
  · intro h
    cases a with
    | mk a0 a1 a2 a3 a4 a5 a6 a7 =>
      cases b with
      | mk b0 b1 b2 b3 b4 b5 b6 b7 =>
        have h0123456 := CertComb.bool_and_left h
        have h7 : a7 = b7 := Nat.eq_of_beq_eq_true (CertComb.bool_and_right h)
        have h012345 := CertComb.bool_and_left h0123456
        have h6 : a6 = b6 := Nat.eq_of_beq_eq_true (CertComb.bool_and_right h0123456)
        have h01234 := CertComb.bool_and_left h012345
        have h5 : a5 = b5 := Nat.eq_of_beq_eq_true (CertComb.bool_and_right h012345)
        have h0123 := CertComb.bool_and_left h01234
        have h4 : a4 = b4 := Nat.eq_of_beq_eq_true (CertComb.bool_and_right h01234)
        have h012 := CertComb.bool_and_left h0123
        have h3 : a3 = b3 := Nat.eq_of_beq_eq_true (CertComb.bool_and_right h0123)
        have h01 := CertComb.bool_and_left h012
        have h2 : a2 = b2 := Nat.eq_of_beq_eq_true (CertComb.bool_and_right h012)
        have h0 : a0 = b0 := Nat.eq_of_beq_eq_true (CertComb.bool_and_left h01)
        have h1 : a1 = b1 := Nat.eq_of_beq_eq_true (CertComb.bool_and_right h01)
        rw [h0, h1, h2, h3, h4, h5, h6, h7]
  · intro h
    rw [h]
    exact digestEq_refl b

theorem entryHygieneOk_sound (payload : List Nat) (h : entryHygieneOk payload = true) :
    ByteSec.allBytes payload = true ∧
      ByteSec.noNullBytes payload = true ∧
      ByteSec.noCtlHeader payload = true ∧
      ByteSec.noCrLfInject payload = true := by
  have h12 := CertComb.bool_and_left h
  have hctl := CertComb.bool_and_right h
  have hbytes := CertComb.bool_and_left h12
  have hnull := CertComb.bool_and_right h12
  exact ⟨hbytes, hnull, hctl, ByteSec.noCtlHeader_implies_noCrLf payload hctl⟩

theorem checkEntryPin_sound (e : PinnedEntry) (h : checkEntryPin e = true) :
    entryHygieneOk e.payload = true ∧
      CryptoPrim.sha256Bytes e.payload = e.pinnedDigest := by
  exact ⟨CertComb.bool_and_left h, (digestEq_iff _ _).1 (CertComb.bool_and_right h)⟩

theorem checkEntryPin_certifies_hex (e : PinnedEntry) (h : checkEntryPin e = true) :
    WireJson.sha256HexChars e.payload = WireJson.digest256ToHexChars e.pinnedDigest ∧
      (WireJson.sha256HexChars e.payload).length = 64 ∧
      WireJson.allLowerHex (WireJson.sha256HexChars e.payload) = true := by
  have ⟨_, hsha⟩ := checkEntryPin_sound e h
  refine ⟨?_, WireJson.sha256HexChars_length e.payload, WireJson.sha256HexChars_allLowerHex e.payload⟩
  unfold WireJson.sha256HexChars
  rw [hsha]

theorem checkEntryPin_rejects_digest_mismatch (e : PinnedEntry)
    (hne : CryptoPrim.sha256Bytes e.payload ≠ e.pinnedDigest) :
    checkEntryPin e = false := by
  apply CertComb.bool_eq_false_of_not_true
  intro h
  exact hne (checkEntryPin_sound e h).2

/-! ### 3. Scoped Dispatch & Universal Cross-Scope Non-Shadowing -/

theorem entriesDisjointKey_symm (e1 e2 : PinnedEntry) :
    entriesDisjointKey e1 e2 = entriesDisjointKey e2 e1 := by
  cases h12 : entriesDisjointKey e1 e2 with
  | true =>
    have hd : e1.scopeId ≠ e2.scopeId ∨ e1.entryId ≠ e2.entryId := of_decide_eq_true h12
    have hrev : e2.scopeId ≠ e1.scopeId ∨ e2.entryId ≠ e1.entryId :=
      match hd with
      | Or.inl hs => Or.inl hs.symm
      | Or.inr he => Or.inr he.symm
    exact (decide_eq_true hrev).symm
  | false =>
    have hnot : ¬(e1.scopeId ≠ e2.scopeId ∨ e1.entryId ≠ e2.entryId) := of_decide_eq_false h12
    have hrev : ¬(e2.scopeId ≠ e1.scopeId ∨ e2.entryId ≠ e1.entryId) := by
      intro hc
      exact hnot (match hc with | Or.inl hs => Or.inl hs.symm | Or.inr he => Or.inr he.symm)
    exact (decide_eq_false hrev).symm

theorem entriesDisjointKey_irrefl (e : PinnedEntry) :
    entriesDisjointKey e e = false := by
  unfold entriesDisjointKey
  apply decide_eq_false
  intro hc
  cases hc with
  | inl hs => exact hs rfl
  | inr he => exact he rfl

theorem registryAllPinned_sound (reg : List PinnedEntry)
    (h : registryAllPinned reg = true) :
    ∀ e, e ∈ reg → checkEntryPin e = true :=
  CertComb.checkAll_sound checkEntryPin reg h

theorem registryValid_sound (reg : List PinnedEntry) (h : registryValid reg = true) :
    registryAllPinned reg = true ∧ registryNoShadowing reg = true :=
  ⟨CertComb.bool_and_left h, CertComb.bool_and_right h⟩

theorem lookupScoped_cons_other_scope (e : PinnedEntry) (reg : List PinnedEntry)
    (sid eid : Nat) (hne : e.scopeId ≠ sid) :
    lookupScoped (e :: reg) sid eid = lookupScoped reg sid eid := by
  have hb : Nat.beq e.scopeId sid = false := by
    apply CertComb.bool_eq_false_of_not_true
    intro heq
    exact hne (Nat.eq_of_beq_eq_true heq)
  show (match Nat.beq e.scopeId sid && Nat.beq e.entryId eid with
    | true => some e
    | false => lookupScoped reg sid eid) = lookupScoped reg sid eid
  rw [hb]
  rfl

theorem lookupScoped_cons_same_key (e : PinnedEntry) (reg : List PinnedEntry) :
    lookupScoped (e :: reg) e.scopeId e.entryId = some e := by
  show (match Nat.beq e.scopeId e.scopeId && Nat.beq e.entryId e.entryId with
    | true => some e
    | false => lookupScoped reg e.scopeId e.entryId) = some e
  rw [Nat.beq_refl, Nat.beq_refl]
  rfl

theorem lookupScoped_mem_and_key {reg : List PinnedEntry} {sid eid : Nat} {e : PinnedEntry}
    (h : lookupScoped reg sid eid = some e) :
    e ∈ reg ∧ e.scopeId = sid ∧ e.entryId = eid := by
  induction reg with
  | nil => nomatch h
  | cons hd tl ih =>
    change (match Nat.beq hd.scopeId sid && Nat.beq hd.entryId eid with
      | true => some hd
      | false => lookupScoped tl sid eid) = some e at h
    cases hm : (Nat.beq hd.scopeId sid && Nat.beq hd.entryId eid) with
    | true =>
      rw [hm] at h
      have heq : hd = e := Option.some.inj h
      subst heq
      exact ⟨List.Mem.head tl,
        Nat.eq_of_beq_eq_true (CertComb.bool_and_left hm),
        Nat.eq_of_beq_eq_true (CertComb.bool_and_right hm)⟩
    | false =>
      rw [hm] at h
      have ⟨hmem, hsid, heid⟩ := ih h
      exact ⟨List.Mem.tail hd hmem, hsid, heid⟩

theorem lookupScoped_unique_of_noShadowing (reg : List PinnedEntry)
    (hns : registryNoShadowing reg = true) (e : PinnedEntry) (hmem : e ∈ reg) :
    lookupScoped reg e.scopeId e.entryId = some e := by
  induction reg with
  | nil => cases hmem
  | cons hd tl ih =>
    have hhdDisj : CertComb.checkAll (entriesDisjointKey hd) tl = true := CertComb.bool_and_left hns
    have htlNs : registryNoShadowing tl = true := CertComb.bool_and_right hns
    cases hmem with
    | head => exact lookupScoped_cons_same_key e tl
    | tail _ hmemTl =>
      have hdisj : entriesDisjointKey hd e = true :=
        CertComb.checkAll_sound (entriesDisjointKey hd) tl hhdDisj e hmemTl
      have hne : hd.scopeId ≠ e.scopeId ∨ hd.entryId ≠ e.entryId := of_decide_eq_true hdisj
      have hbf : (Nat.beq hd.scopeId e.scopeId && Nat.beq hd.entryId e.entryId) = false := by
        apply CertComb.bool_eq_false_of_not_true
        intro hb
        have hs := Nat.eq_of_beq_eq_true (CertComb.bool_and_left hb)
        have he := Nat.eq_of_beq_eq_true (CertComb.bool_and_right hb)
        cases hne with
        | inl hnsid => exact hnsid hs
        | inr hneid => exact hneid he
      show (match Nat.beq hd.scopeId e.scopeId && Nat.beq hd.entryId e.entryId with
        | true => some hd
        | false => lookupScoped tl e.scopeId e.entryId) = some e
      rw [hbf]
      exact ih htlNs hmemTl

theorem dispatchPinned_sound {reg : List PinnedEntry} {sid eid : Nat} {e : PinnedEntry}
    (h : dispatchPinned reg sid eid = some e) :
    e ∈ reg ∧ e.scopeId = sid ∧ e.entryId = eid ∧
      entryHygieneOk e.payload = true ∧
      CryptoPrim.sha256Bytes e.payload = e.pinnedDigest := by
  unfold dispatchPinned at h
  cases hl : lookupScoped reg sid eid with
  | none =>
    rw [hl] at h
    nomatch h
  | some found =>
    rw [hl] at h
    dsimp only at h
    cases hp : checkEntryPin found with
    | false =>
      rw [hp] at h
      nomatch h
    | true =>
      rw [hp] at h
      have heq : found = e := Option.some.inj h
      subst heq
      have ⟨hmem, hsid, heid⟩ := lookupScoped_mem_and_key hl
      have ⟨hhyg, hsha⟩ := checkEntryPin_sound found hp
      exact ⟨hmem, hsid, heid, hhyg, hsha⟩

theorem dispatchPinned_immune_to_other_scope_shadowing
    (attacker : PinnedEntry) (reg : List PinnedEntry) (sid eid : Nat)
    (hne : attacker.scopeId ≠ sid) :
    dispatchPinned (attacker :: reg) sid eid = dispatchPinned reg sid eid := by
  unfold dispatchPinned
  rw [lookupScoped_cons_other_scope attacker reg sid eid hne]

theorem dispatchPinned_complete_of_valid (reg : List PinnedEntry)
    (hvalid : registryValid reg = true) (e : PinnedEntry) (hmem : e ∈ reg) :
    dispatchPinned reg e.scopeId e.entryId = some e := by
  have ⟨hall, hns⟩ := registryValid_sound reg hvalid
  have hlu := lookupScoped_unique_of_noShadowing reg hns e hmem
  have hpin := registryAllPinned_sound reg hall e hmem
  unfold dispatchPinned
  rw [hlu]
  dsimp only
  rw [hpin]

end ConstellationCore.PinnedRegistry
