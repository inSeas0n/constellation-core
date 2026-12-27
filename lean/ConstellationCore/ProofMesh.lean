/-
  ConstellationCore.ProofMesh — Pillar 25: End-to-End Six-Pillar Synthesis Calculus
  OS Capability Sandbox · PQ Commit-Reveal & Merkle Auth · Local-First Merkle-CRDT ·
  Anti-Illusion Mastery & Detritivore Conservation · Palomar Kernel #6 Composition
  Pure-Init Lean 4.37.0 | 0 Mathlib | 0 Classical.choice | 0 Quot.sound | 0 sorryAx | <= {propext}

  Unifies all six Core Mission Pillars (OS, Cryptography, Decentralized Technologies,
  Learning, Teaching, Open Source) into a single machine-verified end-to-end learning
  and verification integrity theorem (`proofMesh_end_to_end_verified_learning_sound`).
-/
import ConstellationCore.TrustedClosure

namespace ConstellationCore.ProofMesh

/-! ### Constructive Zero-Axiom Equality & Ordering Helpers -/

private theorem bool_eq_true_of_beq : ∀ (a b : Bool), (a == b) = true → a = b
  | true, true, _ => rfl
  | false, false, _ => rfl
  | true, false, h => by cases h
  | false, true, h => by cases h

private theorem nat_beq_false_of_pos : ∀ (n : Nat), 0 < n → Nat.beq n 0 = false
  | 0, h => nomatch h
  | _ + 1, _ => rfl

private theorem nat_beq_false_of_ne (a b : Nat) (h : a ≠ b) : Nat.beq a b = false := by
  cases heq : Nat.beq a b with
  | false => rfl
  | true =>
    exfalso
    exact h (Nat.eq_of_beq_eq_true heq)

private theorem bool_and_elim {a b : Bool} (h : (a && b) = true) : a = true ∧ b = true := by
  cases a with
  | false => cases h
  | true =>
    cases b with
    | false => cases h
    | true => exact ⟨rfl, rfl⟩

private theorem bool_or_elim {a b : Bool} (h : (a || b) = true) : a = true ∨ b = true := by
  cases a with
  | true => exact Or.inl rfl
  | false =>
    cases b with
    | true => exact Or.inr rfl
    | false => cases h

private theorem bool_and_false_left (b : Bool) : (false && b) = false := rfl

private theorem bool_and_false_right : ∀ (a : Bool), (a && false) = false
  | true => rfl
  | false => rfl

private theorem nat_lt_of_blt : ∀ (a b : Nat), Nat.blt a b = true → a < b
  | _, _, h => Nat.le_of_ble_eq_true h

/-! ### 1. OS Pillar — Capability-Attenuating Sandbox -/

/-- Six-bit structured OS capability mask for a sandboxed mutant/proof runner. -/
structure CapRights where
  readSpec : Bool
  execMutant : Bool
  emitReceipt : Bool
  writeHost : Bool
  netAccess : Bool
  privEsc : Bool
  deriving DecidableEq, Repr

/-- Constructive boolean equality on `CapRights`. -/
def capRightsEq (a b : CapRights) : Bool :=
  (a.readSpec == b.readSpec) &&
  (a.execMutant == b.execMutant) &&
  (a.emitReceipt == b.emitReceipt) &&
  (a.writeHost == b.writeHost) &&
  (a.netAccess == b.netAccess) &&
  (a.privEsc == b.privEsc)

private theorem capRightsEq_sound (a b : CapRights) (h : capRightsEq a b = true) : a = b := by
  cases a; cases b
  unfold capRightsEq at h
  have h1 := bool_and_elim h
  have h2 := bool_and_elim h1.1
  have h3 := bool_and_elim h2.1
  have h4 := bool_and_elim h3.1
  have h5 := bool_and_elim h4.1
  have e1 := bool_eq_true_of_beq _ _ h5.1
  have e2 := bool_eq_true_of_beq _ _ h5.2
  have e3 := bool_eq_true_of_beq _ _ h4.2
  have e4 := bool_eq_true_of_beq _ _ h3.2
  have e5 := bool_eq_true_of_beq _ _ h2.2
  have e6 := bool_eq_true_of_beq _ _ h1.2
  subst e1; subst e2; subst e3; subst e4; subst e5; subst e6
  rfl

/-- Capability attenuation via componentwise conjunction (`parent ∩ policy`). -/
def attenuateRights (p q : CapRights) : CapRights :=
  { readSpec := p.readSpec && q.readSpec
    execMutant := p.execMutant && q.execMutant
    emitReceipt := p.emitReceipt && q.emitReceipt
    writeHost := p.writeHost && q.writeHost
    netAccess := p.netAccess && q.netAccess
    privEsc := p.privEsc && q.privEsc }

/-- Constructive boolean implication (`a → b`). -/
def boolImp (a b : Bool) : Bool := (!a) || b

/-- Partial order `a ⊆ b` on `CapRights`: child never holds a right absent from parent. -/
def rightsSubset (a b : CapRights) : Bool :=
  boolImp a.readSpec b.readSpec &&
  boolImp a.execMutant b.execMutant &&
  boolImp a.emitReceipt b.emitReceipt &&
  boolImp a.writeHost b.writeHost &&
  boolImp a.netAccess b.netAccess &&
  boolImp a.privEsc b.privEsc

/-- Strict hermetic policy: read spec, run mutant, emit receipt; forbid host write, net, privEsc. -/
def hermeticPolicy : CapRights :=
  { readSpec := true
    execMutant := true
    emitReceipt := true
    writeHost := false
    netAccess := false
    privEsc := false }

/-- Execution receipt emitted by a Landlock + Seccomp-BPF capability sandbox. -/
structure SandboxReceipt where
  parentRights : CapRights
  policyRights : CapRights
  effectiveRights : CapRights
  nnpEnabled : Bool
  seccompArchOk : Bool
  hostWrites : Nat
  deriving DecidableEq, Repr

/-- Fail-closed OS sandbox admission gate. -/
def sandboxAdmit (s : SandboxReceipt) : Bool :=
  s.nnpEnabled &&
  s.seccompArchOk &&
  Nat.beq s.hostWrites 0 &&
  capRightsEq s.effectiveRights (attenuateRights s.parentRights s.policyRights) &&
  rightsSubset s.effectiveRights s.parentRights &&
  rightsSubset s.effectiveRights hermeticPolicy

theorem attenuateRights_comm (p q : CapRights) :
    attenuateRights p q = attenuateRights q p := by
  cases p; cases q
  simp [attenuateRights, Bool.and_comm]

theorem attenuateRights_assoc (p q r : CapRights) :
    attenuateRights (attenuateRights p q) r = attenuateRights p (attenuateRights q r) := by
  cases p; cases q; cases r
  simp [attenuateRights, Bool.and_assoc]

theorem attenuateRights_idem (p : CapRights) :
    attenuateRights p p = p := by
  cases p
  simp [attenuateRights]

private theorem boolImp_and_left (a b : Bool) : boolImp (a && b) a = true := by
  cases a <;> cases b <;> rfl

private theorem boolImp_and_right (a b : Bool) : boolImp (a && b) b = true := by
  cases a <;> cases b <;> rfl

theorem attenuateRights_subset_left (p q : CapRights) :
    rightsSubset (attenuateRights p q) p = true := by
  cases p; cases q
  simp [attenuateRights, rightsSubset, boolImp_and_left]

theorem attenuateRights_subset_right (p q : CapRights) :
    rightsSubset (attenuateRights p q) q = true := by
  cases p; cases q
  simp [attenuateRights, rightsSubset, boolImp_and_right]

private theorem boolImp_false_elim (a : Bool) (h : boolImp a false = true) : a = false := by
  cases a
  · rfl
  · cases h

theorem sandboxAdmit_sound (s : SandboxReceipt) (h : sandboxAdmit s = true) :
    s.nnpEnabled = true ∧
    s.seccompArchOk = true ∧
    s.hostWrites = 0 ∧
    s.effectiveRights = attenuateRights s.parentRights s.policyRights ∧
    rightsSubset s.effectiveRights s.parentRights = true ∧
    s.effectiveRights.writeHost = false ∧
    s.effectiveRights.netAccess = false ∧
    s.effectiveRights.privEsc = false := by
  unfold sandboxAdmit at h
  have h1 := bool_and_elim h
  have h2 := bool_and_elim h1.1
  have h3 := bool_and_elim h2.1
  have h4 := bool_and_elim h3.1
  have h5 := bool_and_elim h4.1
  have hW0 : s.hostWrites = 0 := Nat.eq_of_beq_eq_true h4.2
  have hEff : s.effectiveRights = attenuateRights s.parentRights s.policyRights :=
    capRightsEq_sound _ _ h3.2
  have hSubH := h1.2
  unfold rightsSubset hermeticPolicy at hSubH
  have s1 := bool_and_elim hSubH
  have s2 := bool_and_elim s1.1
  have s3 := bool_and_elim s2.1
  exact ⟨h5.1, h5.2, hW0, hEff, h2.2,
    boolImp_false_elim _ s3.2, boolImp_false_elim _ s2.2, boolImp_false_elim _ s1.2⟩

theorem sandboxAdmit_rejects_host_write (s : SandboxReceipt) (h : 0 < s.hostWrites) :
    sandboxAdmit s = false := by
  unfold sandboxAdmit
  rw [nat_beq_false_of_pos s.hostWrites h, bool_and_false_right]
  rfl

/-! ### 2. Cryptography Pillar — PQ Domain-Separated Commit-Reveal & Merkle Credential -/

/-- Strict domain-separation tags preventing cross-protocol hash confusion. -/
inductive DomainTag where
  | commitTag
  | receiptTag
  | crdtNodeTag
  deriving DecidableEq, Repr

/-- Constructive boolean equality on `DomainTag` (explicit 9-way match, zero wildcards). -/
def domainTagEq : DomainTag → DomainTag → Bool
  | .commitTag, .commitTag => true
  | .commitTag, .receiptTag => false
  | .commitTag, .crdtNodeTag => false
  | .receiptTag, .commitTag => false
  | .receiptTag, .receiptTag => true
  | .receiptTag, .crdtNodeTag => false
  | .crdtNodeTag, .commitTag => false
  | .crdtNodeTag, .receiptTag => false
  | .crdtNodeTag, .crdtNodeTag => true

private theorem domainTagEq_sound : ∀ (a b : DomainTag), domainTagEq a b = true → a = b
  | .commitTag, .commitTag, _ => rfl
  | .receiptTag, .receiptTag, _ => rfl
  | .crdtNodeTag, .crdtNodeTag, _ => rfl
  | .commitTag, .receiptTag, h => by cases h
  | .commitTag, .crdtNodeTag, h => by cases h
  | .receiptTag, .commitTag, h => by cases h
  | .receiptTag, .crdtNodeTag, h => by cases h
  | .crdtNodeTag, .commitTag, h => by cases h
  | .crdtNodeTag, .receiptTag, h => by cases h

/-- Canonical single-byte wire encoding for each `DomainTag`. -/
def tagByte : DomainTag → Nat
  | .commitTag => 80
  | .receiptTag => 81
  | .crdtNodeTag => 82

theorem tagByte_injective (a b : DomainTag) (h : tagByte a = tagByte b) : a = b := by
  cases a <;> cases b <;> cases h <;> rfl

/-- Post-quantum hash-based (WOTS+/Merkle) commit-then-reveal credential witness. -/
structure PqCredential where
  commitTag : DomainTag
  revealTag : DomainTag
  commitRound : Nat
  revealRound : Nat
  preCommitLeak : Nat
  commitDigest : Nat
  expectedCommitDigest : Nat
  wotsChainLen : Nat
  wotsStepsVerified : Nat
  merkleRoot : Nat
  expectedMerkleRoot : Nat
  deriving DecidableEq, Repr

/-- Fail-closed post-quantum credential & anti-peek commit-reveal gate. -/
def verifyPqCredential (c : PqCredential) : Bool :=
  domainTagEq c.commitTag .commitTag &&
  domainTagEq c.revealTag .receiptTag &&
  (!(Nat.beq (tagByte c.commitTag) (tagByte c.revealTag))) &&
  Nat.blt c.commitRound c.revealRound &&
  Nat.beq c.preCommitLeak 0 &&
  Nat.beq c.commitDigest c.expectedCommitDigest &&
  Nat.blt 0 c.wotsChainLen &&
  Nat.beq c.wotsStepsVerified c.wotsChainLen &&
  Nat.beq c.merkleRoot c.expectedMerkleRoot

theorem verifyPqCredential_sound (c : PqCredential) (h : verifyPqCredential c = true) :
    c.commitTag = .commitTag ∧
    c.revealTag = .receiptTag ∧
    c.commitRound < c.revealRound ∧
    c.preCommitLeak = 0 ∧
    c.commitDigest = c.expectedCommitDigest ∧
    0 < c.wotsChainLen ∧
    c.wotsStepsVerified = c.wotsChainLen ∧
    c.merkleRoot = c.expectedMerkleRoot := by
  unfold verifyPqCredential at h
  have h1 := bool_and_elim h
  have h2 := bool_and_elim h1.1
  have h3 := bool_and_elim h2.1
  have h4 := bool_and_elim h3.1
  have h5 := bool_and_elim h4.1
  have h6 := bool_and_elim h5.1
  have h7 := bool_and_elim h6.1
  have h8 := bool_and_elim h7.1
  exact ⟨domainTagEq_sound _ _ h8.1,
    domainTagEq_sound _ _ h8.2,
    nat_lt_of_blt _ _ h6.2,
    Nat.eq_of_beq_eq_true h5.2,
    Nat.eq_of_beq_eq_true h4.2,
    nat_lt_of_blt _ _ h3.2,
    Nat.eq_of_beq_eq_true h2.2,
    Nat.eq_of_beq_eq_true h1.2⟩

theorem verifyPqCredential_rejects_peek (c : PqCredential) (h : 0 < c.preCommitLeak) :
    verifyPqCredential c = false := by
  unfold verifyPqCredential
  rw [nat_beq_false_of_pos c.preCommitLeak h, bool_and_false_right]
  rfl

theorem verifyPqCredential_rejects_tampered_root (c : PqCredential)
    (h : c.merkleRoot ≠ c.expectedMerkleRoot) :
    verifyPqCredential c = false := by
  unfold verifyPqCredential
  rw [nat_beq_false_of_ne c.merkleRoot c.expectedMerkleRoot h, bool_and_false_right]

/-! ### 3. Decentralized Pillar — Local-First Merkle-CRDT Causal DAG -/

/-- Membership check in a peer's verified causal receipt ID log. -/
def memId (x : Nat) : List Nat → Bool
  | [] => false
  | h :: t =>
    match Nat.beq h x with
    | true => true
    | false => memId x t

/-- Duplicate-free insertion into a peer's receipt log. -/
def insertId (x : Nat) (xs : List Nat) : List Nat :=
  match memId x xs with
  | true => xs
  | false => x :: xs

/-- Peer-to-peer set-union merge of verified causal receipt IDs. -/
def mergeIds : List Nat → List Nat → List Nat
  | [], ys => ys
  | x :: xs, ys => mergeIds xs (insertId x ys)

theorem memId_insertId_iff (x y : Nat) (xs : List Nat) :
    memId y (insertId x xs) = (Nat.beq x y || memId y xs) := by
  unfold insertId
  cases hm : memId x xs with
  | false =>
    simp only [memId]
    cases Nat.beq x y <;> rfl
  | true =>
    cases hxy : Nat.beq x y with
    | false => rfl
    | true =>
      have heq : x = y := Nat.eq_of_beq_eq_true hxy
      subst heq
      exact hm

theorem memId_mergeIds_iff (y : Nat) (xs ys : List Nat) :
    memId y (mergeIds xs ys) = (memId y xs || memId y ys) := by
  induction xs generalizing ys with
  | nil => rfl
  | cons x xs ih =>
    simp only [mergeIds, memId]
    rw [ih (insertId x ys), memId_insertId_iff]
    cases Nat.beq x y <;> cases memId y xs <;> cases memId y ys <;> rfl

theorem mergeIds_comm_mem (y : Nat) (a b : List Nat) :
    memId y (mergeIds a b) = memId y (mergeIds b a) := by
  rw [memId_mergeIds_iff, memId_mergeIds_iff, Bool.or_comm]

theorem mergeIds_assoc_mem (y : Nat) (a b c : List Nat) :
    memId y (mergeIds (mergeIds a b) c) = memId y (mergeIds a (mergeIds b c)) := by
  rw [memId_mergeIds_iff, memId_mergeIds_iff, memId_mergeIds_iff, memId_mergeIds_iff, Bool.or_assoc]

theorem mergeIds_idem_mem (y : Nat) (a : List Nat) :
    memId y (mergeIds a a) = memId y a := by
  rw [memId_mergeIds_iff, Bool.or_self]

/-- Incoming causal Merkle-CRDT receipt block. -/
structure CrdtBlock where
  nodeId : Nat
  parentId : Nat
  isGenesis : Bool
  blockTag : DomainTag
  contentHash : Nat
  expectedHash : Nat
  deriving DecidableEq, Repr

/-- Fail-closed causal Merkle-CRDT block admission: rejects orphans, bad tags, or tampered hashes. -/
def admitCrdtBlock (log : List Nat) (blk : CrdtBlock) : Bool :=
  domainTagEq blk.blockTag .crdtNodeTag &&
  Nat.beq blk.contentHash blk.expectedHash &&
  (blk.isGenesis || memId blk.parentId log)

theorem admitCrdtBlock_sound (log : List Nat) (blk : CrdtBlock)
    (h : admitCrdtBlock log blk = true) :
    blk.blockTag = .crdtNodeTag ∧
    blk.contentHash = blk.expectedHash ∧
    (blk.isGenesis = true ∨ memId blk.parentId log = true) := by
  unfold admitCrdtBlock at h
  have h1 := bool_and_elim h
  have h2 := bool_and_elim h1.1
  exact ⟨domainTagEq_sound _ _ h2.1, Nat.eq_of_beq_eq_true h2.2, bool_or_elim h1.2⟩

theorem admitCrdtBlock_rejects_orphan (log : List Nat) (blk : CrdtBlock)
    (hNotGen : blk.isGenesis = false) (hNoParent : memId blk.parentId log = false) :
    admitCrdtBlock log blk = false := by
  unfold admitCrdtBlock
  rw [hNotGen, hNoParent]
  exact bool_and_false_right _

/-! ### 4. Learning & Teaching Pillar — Anti-Illusion Mastery & Detritivore Conservation -/

/-- Anti-illusion mastery gain: strictly zero unless a real BugInjection mutant was caught. -/
def boundedMasteryGain (mutantCaught : Bool) (rawGain maxCap : Nat) : Nat :=
  match mutantCaught with
  | true =>
    match Nat.ble rawGain maxCap with
    | true => rawGain
    | false => maxCap
  | false => 0

theorem mastery_gain_zero_without_mutant (rawGain maxCap : Nat) :
    boundedMasteryGain false rawGain maxCap = 0 := rfl

theorem mastery_gain_le_cap (mutantCaught : Bool) (rawGain maxCap : Nat) :
    boundedMasteryGain mutantCaught rawGain maxCap ≤ maxCap := by
  cases mutantCaught with
  | false => exact Nat.zero_le maxCap
  | true =>
    unfold boundedMasteryGain
    cases hle : Nat.ble rawGain maxCap with
    | true => exact Nat.le_of_ble_eq_true hle
    | false => exact Nat.le_refl maxCap

/-- Detritivore failure-to-negative-control recycling accounting record. -/
structure DetritivoreRecord where
  failedAttempts : Nat
  recycledNegControls : Nat
  leachedFailures : Nat
  toxicAdmitted : Nat
  deriving DecidableEq, Repr

/-- Fail-closed Detritivore recycling gate (`BM-3` conservation + `BM-6` quarantine). -/
def detritivoreGate (d : DetritivoreRecord) : Bool :=
  Nat.beq (d.recycledNegControls + d.leachedFailures) d.failedAttempts &&
  Nat.beq d.leachedFailures 0 &&
  Nat.beq d.toxicAdmitted 0

theorem detritivoreGate_sound (d : DetritivoreRecord) (h : detritivoreGate d = true) :
    d.recycledNegControls = d.failedAttempts ∧
    d.leachedFailures = 0 ∧
    d.toxicAdmitted = 0 := by
  unfold detritivoreGate at h
  have h1 := bool_and_elim h
  have h2 := bool_and_elim h1.1
  have hBal : d.recycledNegControls + d.leachedFailures = d.failedAttempts := Nat.eq_of_beq_eq_true h2.1
  have hLeach : d.leachedFailures = 0 := Nat.eq_of_beq_eq_true h2.2
  have hTox : d.toxicAdmitted = 0 := Nat.eq_of_beq_eq_true h1.2
  rw [hLeach, Nat.add_zero] at hBal
  exact ⟨hBal, hLeach, hTox⟩

/-! ### 5. End-to-End Six-Pillar Composition Theorem -/

/-- Complete six-pillar `ProofMesh` verification bundle uniting OS, Crypto, Decentralized,
    Learning, Teaching, and Open-Source Palomar Kernel #6 (`#trusted_closure`). -/
structure ProofMeshBundle where
  sandbox : SandboxReceipt
  pq : PqCredential
  crdtLog : List Nat
  crdtBlock : CrdtBlock
  mutantCaught : Bool
  rawMasteryGain : Nat
  maxMasteryCap : Nat
  detritivore : DetritivoreRecord
  kernel6 : TrustedClosure.QedLeafInputs
  deriving DecidableEq, Repr

/-- Fail-closed end-to-end six-pillar `ProofMesh` admission & credential issuance gate. -/
def verifyProofMeshBundle (b : ProofMeshBundle) : Bool :=
  sandboxAdmit b.sandbox &&
  verifyPqCredential b.pq &&
  admitCrdtBlock b.crdtLog b.crdtBlock &&
  b.mutantCaught &&
  Nat.blt 0 b.rawMasteryGain &&
  Nat.blt 0 b.maxMasteryCap &&
  detritivoreGate b.detritivore &&
  TrustedClosure.evalQedLeafGate b.kernel6

/-- **Master Six-Pillar Composition Theorem**: any admitted `ProofMeshBundle` simultaneously
    guarantees OS sandbox containment, PQ commit-reveal authenticity with zero answer peek,
    causal tamper-free Merkle-CRDT membership, genuine non-illusion mutant-verified mastery
    with Detritivore conservation, and Palomar Kernel #6 zero-smuggle formal soundness. -/
theorem proofMesh_end_to_end_verified_learning_sound (b : ProofMeshBundle)
    (h : verifyProofMeshBundle b = true) :
    b.sandbox.nnpEnabled = true ∧
    b.sandbox.seccompArchOk = true ∧
    b.sandbox.hostWrites = 0 ∧
    b.sandbox.effectiveRights.writeHost = false ∧
    b.sandbox.effectiveRights.privEsc = false ∧
    b.pq.commitRound < b.pq.revealRound ∧
    b.pq.preCommitLeak = 0 ∧
    b.pq.merkleRoot = b.pq.expectedMerkleRoot ∧
    b.crdtBlock.contentHash = b.crdtBlock.expectedHash ∧
    (b.crdtBlock.isGenesis = true ∨ memId b.crdtBlock.parentId b.crdtLog = true) ∧
    0 < boundedMasteryGain b.mutantCaught b.rawMasteryGain b.maxMasteryCap ∧
    boundedMasteryGain b.mutantCaught b.rawMasteryGain b.maxMasteryCap ≤ b.maxMasteryCap ∧
    b.detritivore.recycledNegControls = b.detritivore.failedAttempts ∧
    b.detritivore.toxicAdmitted = 0 ∧
    b.kernel6.smuggledCount = 0 ∧
    b.kernel6.forbiddenAxioms = 0 ∧
    b.kernel6.axiomStubs = 0 := by
  unfold verifyProofMeshBundle at h
  have h1 := bool_and_elim h
  have h2 := bool_and_elim h1.1
  have h3 := bool_and_elim h2.1
  have h4 := bool_and_elim h3.1
  have h5 := bool_and_elim h4.1
  have h6 := bool_and_elim h5.1
  have h7 := bool_and_elim h6.1
  have sS := sandboxAdmit_sound b.sandbox h7.1
  have pS := verifyPqCredential_sound b.pq h7.2
  have cS := admitCrdtBlock_sound b.crdtLog b.crdtBlock h6.2
  have hMut : b.mutantCaught = true := h5.2
  have hRaw : 0 < b.rawMasteryGain := nat_lt_of_blt _ _ h4.2
  have hCap : 0 < b.maxMasteryCap := nat_lt_of_blt _ _ h3.2
  have dS := detritivoreGate_sound b.detritivore h2.2
  have kS := TrustedClosure.evalQedLeafGate_sound b.kernel6 h1.2
  have hGainPos : 0 < boundedMasteryGain b.mutantCaught b.rawMasteryGain b.maxMasteryCap := by
    rw [hMut]
    unfold boundedMasteryGain
    cases Nat.ble b.rawMasteryGain b.maxMasteryCap with
    | true => exact hRaw
    | false => exact hCap
  have hGainCap : boundedMasteryGain b.mutantCaught b.rawMasteryGain b.maxMasteryCap ≤ b.maxMasteryCap :=
    mastery_gain_le_cap b.mutantCaught b.rawMasteryGain b.maxMasteryCap
  exact ⟨sS.1, sS.2.1, sS.2.2.1, sS.2.2.2.2.2.1, sS.2.2.2.2.2.2.2,
    pS.2.2.1, pS.2.2.2.1, pS.2.2.2.2.2.2.2,
    cS.2.1, cS.2.2, hGainPos, hGainCap, dS.1, dS.2.2,
    kS.2.2.2.2.2.2.1, kS.2.2.2.2.2.1, kS.2.2.2.1⟩

/-- Concrete zero-axiom witness: an authentic six-pillar `ProofMeshBundle` passes, while
    four cross-pillar adversarial mutations (OS host-write escape, PQ pre-commit peek,
    CRDT orphan block, and no-mutant mastery illusion) are all deterministically rejected. -/
theorem proofMesh_concrete_witness :
    let validSb : SandboxReceipt :=
      { parentRights := { readSpec := true, execMutant := true, emitReceipt := true,
                          writeHost := true, netAccess := true, privEsc := false }
        policyRights := hermeticPolicy
        effectiveRights := hermeticPolicy
        nnpEnabled := true
        seccompArchOk := true
        hostWrites := 0 }
    let validPq : PqCredential :=
      { commitTag := .commitTag
        revealTag := .receiptTag
        commitRound := 1
        revealRound := 2
        preCommitLeak := 0
        commitDigest := 4201
        expectedCommitDigest := 4201
        wotsChainLen := 16
        wotsStepsVerified := 16
        merkleRoot := 9901
        expectedMerkleRoot := 9901 }
    let validBlk : CrdtBlock :=
      { nodeId := 102
        parentId := 101
        isGenesis := false
        blockTag := .crdtNodeTag
        contentHash := 7711
        expectedHash := 7711 }
    let validDet : DetritivoreRecord :=
      { failedAttempts := 5, recycledNegControls := 5, leachedFailures := 0, toxicAdmitted := 0 }
    let validK6 : TrustedClosure.QedLeafInputs :=
      ⟨28, 28, 0, 0, 0, 0, 0, 12, 100, 1, 1⟩
    let bundle : ProofMeshBundle :=
      { sandbox := validSb
        pq := validPq
        crdtLog := [100, 101]
        crdtBlock := validBlk
        mutantCaught := true
        rawMasteryGain := 15
        maxMasteryCap := 20
        detritivore := validDet
        kernel6 := validK6 }
    verifyProofMeshBundle bundle = true ∧
    verifyProofMeshBundle { bundle with sandbox := { validSb with hostWrites := 1 } } = false ∧
    verifyProofMeshBundle { bundle with pq := { validPq with preCommitLeak := 1 } } = false ∧
    verifyProofMeshBundle { bundle with crdtBlock := { validBlk with parentId := 999 } } = false ∧
    verifyProofMeshBundle { bundle with mutantCaught := false } = false ∧
    boundedMasteryGain false 15 20 = 0 ∧
    memId 102 (mergeIds [100, 101] [101, 102]) = true := by
  decide

end ConstellationCore.ProofMesh
