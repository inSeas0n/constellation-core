/-
  ConstellationCore.ProofLedger — Pillar 27: Six-Pillar Verifiable Proof-Carrying Ledger
  QED_LEAF Eq. (1) Three-Valued Dual-Ledger Release Gate (arXiv:2612.17783) ·
  Sigstore PQC Hash-Only Transparency Leaf & Strict Mode Isolation (2026-12) ·
  SPQR Chunked PQ-KEM Post-Compromise Security PQ-PCS (arXiv:2612.26424 Table 1 Row 7 Gap) ·
  Jolt Atlas Prefix-Suffix Lookup, Streaming Dominance, Sumcheck, Twist/Shout & BlindFold (arXiv:2602.17452) ·
  QED_LEAF §5.6 Protected-First Landlock Sandbox Gate ·
  RFC 9162 / C2SP Append-Only Merkle Transparency Log & Witness Quorum Intersection ·
  AlphaProof Code Spec-Audit & Advisor-vs-Gate Non-Interference Pedagogy
  Pure-Init Lean 4.37.0 | 0 Mathlib | 0 Classical.choice | 0 Quot.sound | 0 sorryAx | <= {propext}
-/
import ConstellationCore.TrustedClosure

namespace ConstellationCore.ProofLedger

/-! ### Constructive Zero-Axiom Boolean & Nat Helpers -/

private theorem bool_and_elim {a b : Bool} (h : (a && b) = true) : a = true ∧ b = true := by
  cases a with
  | false => cases h
  | true =>
    cases b with
    | false => cases h
    | true => exact ⟨rfl, rfl⟩

private theorem bool_not_elim {a : Bool} (h : (!a) = true) : a = false := by
  cases a with
  | false => rfl
  | true => cases h

private theorem bool_and_false_right : ∀ (a : Bool), (a && false) = false
  | true => rfl
  | false => rfl

private theorem nat_beq_false_of_pos : ∀ (n : Nat), 0 < n → Nat.beq n 0 = false
  | 0, h => nomatch h
  | _ + 1, _ => rfl

private theorem nat_beq_false_of_ne (a b : Nat) (h : a ≠ b) : Nat.beq a b = false := by
  cases heq : Nat.beq a b with
  | false => rfl
  | true =>
    exfalso
    exact h (Nat.eq_of_beq_eq_true heq)

private theorem nat_beq_self : ∀ (n : Nat), Nat.beq n n = true
  | 0 => rfl
  | n + 1 => nat_beq_self n

private theorem nat_ne_of_beq_false (a b : Nat) (h : Nat.beq a b = false) : a ≠ b := by
  intro heq
  rw [heq] at h
  have hs : Nat.beq b b = true := nat_beq_self b
  rw [hs] at h
  cases h

private theorem nat_lt_of_blt : ∀ (a b : Nat), Nat.blt a b = true → a < b
  | _, _, h => Nat.le_of_ble_eq_true h

private theorem nat_ble_true_of_le : ∀ (a b : Nat), a ≤ b → Nat.ble a b = true
  | 0, _, _ => rfl
  | _ + 1, 0, h => nomatch h
  | a + 1, b + 1, h => nat_ble_true_of_le a b (Nat.le_of_succ_le_succ h)

private theorem nat_blt_true_of_lt (a b : Nat) (h : a < b) : Nat.blt a b = true :=
  nat_ble_true_of_le (a + 1) b h

private theorem nat_ble_false_of_gt (a b : Nat) (h : b < a) : Nat.ble a b = false := by
  cases hle : Nat.ble a b with
  | false => rfl
  | true =>
    exfalso
    exact Nat.not_lt_of_ge (Nat.le_of_ble_eq_true hle) h

/-- Constructive structural equality on `Int` (`0 Classical.choice`, `0 Quot.sound`, `0 propext`). -/
def intEqB : Int → Int → Bool
  | Int.ofNat m, Int.ofNat n => Nat.beq m n
  | Int.negSucc m, Int.negSucc n => Nat.beq m n
  | Int.ofNat _, Int.negSucc _ => false
  | Int.negSucc _, Int.ofNat _ => false

private theorem intEqB_sound : ∀ (a b : Int), intEqB a b = true → a = b
  | Int.ofNat m, Int.ofNat n, h => congrArg Int.ofNat (Nat.eq_of_beq_eq_true h)
  | Int.negSucc m, Int.negSucc n, h => congrArg Int.negSucc (Nat.eq_of_beq_eq_true h)
  | Int.ofNat _, Int.negSucc _, h => by cases h
  | Int.negSucc _, Int.ofNat _, h => by cases h

private theorem intEqB_false_of_ne : ∀ (a b : Int), a ≠ b → intEqB a b = false
  | Int.ofNat m, Int.ofNat n, h =>
    nat_beq_false_of_ne m n (fun hmn => h (congrArg Int.ofNat hmn))
  | Int.negSucc m, Int.negSucc n, h =>
    nat_beq_false_of_ne m n (fun hmn => h (congrArg Int.negSucc hmn))
  | Int.ofNat _, Int.negSucc _, _ => rfl
  | Int.negSucc _, Int.ofNat _, _ => rfl

/-! ### 1. Open Source Pillar — `QED_LEAF` Eq. (1) Three-Valued Gate & Dual Trust Ledgers
    (`arXiv:2612.17783`) -/

/-- Proved three-valued release gate verdict (`QED_LEAF` Eq. (1)). -/
inductive GateOutcome where
  | passed
  | failed
  | inconclusive
  deriving DecidableEq, Repr

/-- Constructive boolean equality on `GateOutcome` (explicit 9-way match, zero axioms). -/
def gateOutcomeEq : GateOutcome → GateOutcome → Bool
  | .passed, .passed => true
  | .passed, .failed => false
  | .passed, .inconclusive => false
  | .failed, .passed => false
  | .failed, .failed => true
  | .failed, .inconclusive => false
  | .inconclusive, .passed => false
  | .inconclusive, .failed => false
  | .inconclusive, .inconclusive => true

private theorem gateOutcomeEq_sound :
    ∀ (a b : GateOutcome), gateOutcomeEq a b = true → a = b
  | .passed, .passed, _ => rfl
  | .failed, .failed, _ => rfl
  | .inconclusive, .inconclusive, _ => rfl
  | .passed, .failed, h => by cases h
  | .passed, .inconclusive, h => by cases h
  | .failed, .passed, h => by cases h
  | .failed, .inconclusive, h => by cases h
  | .inconclusive, .passed, h => by cases h
  | .inconclusive, .failed, h => by cases h

/-- Exact `QED_LEAF` Eq. (1) three-valued release policy decision function. -/
def decideGate (envOk allReqAcc ledgersOk attrReject disagree : Bool) : GateOutcome :=
  if envOk && allReqAcc && ledgersOk && !disagree then .passed
  else if envOk && attrReject then .failed
  else .inconclusive

/-- Execution-boundary ledger tracking compiled `.olean` hooks outside Lean's logical axiom set:
    unpermitted `@[implemented_by]`, `@[extern]`, `unsafe`, `partial`, and `initialize` hooks. -/
structure ExecBoundaryLedger where
  unpermittedImplementedBy : Nat
  unpermittedExtern : Nat
  unpermittedUnsafe : Nat
  unpermittedPartial : Nat
  unpermittedInitialize : Nat
  deriving DecidableEq, Repr

/-- Execution trust ledger passes iff all 5 execution-boundary violation counters are zero. -/
def execLedgerOk (e : ExecBoundaryLedger) : Bool :=
  Nat.beq e.unpermittedImplementedBy 0 &&
  Nat.beq e.unpermittedExtern 0 &&
  Nat.beq e.unpermittedUnsafe 0 &&
  Nat.beq e.unpermittedPartial 0 &&
  Nat.beq e.unpermittedInitialize 0

/-- Complete release-gate evidence combining logical + execution ledgers and untrusted advisor hint. -/
structure QedLeafReleaseCase where
  envOk : Bool
  allReqAcc : Bool
  logicalAxiomsOk : Bool
  execLedger : ExecBoundaryLedger
  attrReject : Bool
  disagree : Bool
  advisorPassed : Bool
  deriving DecidableEq, Repr

/-- Dual-ledger release-gate evaluation (`ledgersOk = logicalAxiomsOk && execLedgerOk`).
    Structurally ignores `advisorPassed`. -/
def evalReleaseGate (c : QedLeafReleaseCase) : GateOutcome :=
  decideGate c.envOk c.allReqAcc (c.logicalAxiomsOk && execLedgerOk c.execLedger)
    c.attrReject c.disagree

/-- Target-scoped axiom pattern matcher (`{target}.<suffix>`): requires exact target owner ID
    match alongside permitted suffix flag, preventing cross-target axiom smuggling. -/
def scopedAxiomPatternMatches (targetId axiomOwnerId : Nat) (isPermittedSuffix : Bool) : Bool :=
  Nat.beq axiomOwnerId targetId && isPermittedSuffix

theorem decideGate_passed_iff (envOk allReqAcc ledgersOk attrReject disagree : Bool) :
    decideGate envOk allReqAcc ledgersOk attrReject disagree = .passed ↔
    (envOk = true ∧ allReqAcc = true ∧ ledgersOk = true ∧ disagree = false) := by
  cases envOk <;> cases allReqAcc <;> cases ledgersOk <;> cases attrReject <;> cases disagree <;>
    decide

theorem decideGate_failed_iff (envOk allReqAcc ledgersOk attrReject disagree : Bool) :
    decideGate envOk allReqAcc ledgersOk attrReject disagree = .failed ↔
    (envOk = true ∧ attrReject = true ∧
      ¬(allReqAcc = true ∧ ledgersOk = true ∧ disagree = false)) := by
  cases envOk <;> cases allReqAcc <;> cases ledgersOk <;> cases attrReject <;> cases disagree <;>
    decide

theorem decideGate_passed_ne_failed (envOk allReqAcc ledgersOk attrReject disagree : Bool) :
    ¬(decideGate envOk allReqAcc ledgersOk attrReject disagree = .passed ∧
      decideGate envOk allReqAcc ledgersOk attrReject disagree = .failed) := by
  intro h
  have heq : GateOutcome.passed = GateOutcome.failed := Eq.trans h.1.symm h.2
  cases heq

theorem decideGate_disagreement_blocks_passed (envOk allReqAcc ledgersOk attrReject : Bool) :
    decideGate envOk allReqAcc ledgersOk attrReject true ≠ .passed := by
  intro h
  have hp := (decideGate_passed_iff envOk allReqAcc ledgersOk attrReject true).mp h
  cases hp.2.2.2

theorem decideGate_env_failure_forces_inconclusive
    (allReqAcc ledgersOk attrReject disagree : Bool) :
    decideGate false allReqAcc ledgersOk attrReject disagree = .inconclusive := rfl

theorem execLedgerOk_sound (e : ExecBoundaryLedger) (h : execLedgerOk e = true) :
    e.unpermittedImplementedBy = 0 ∧
    e.unpermittedExtern = 0 ∧
    e.unpermittedUnsafe = 0 ∧
    e.unpermittedPartial = 0 ∧
    e.unpermittedInitialize = 0 := by
  unfold execLedgerOk at h
  have h1 := bool_and_elim h
  have h2 := bool_and_elim h1.1
  have h3 := bool_and_elim h2.1
  have h4 := bool_and_elim h3.1
  exact ⟨Nat.eq_of_beq_eq_true h4.1, Nat.eq_of_beq_eq_true h4.2,
    Nat.eq_of_beq_eq_true h3.2, Nat.eq_of_beq_eq_true h2.2,
    Nat.eq_of_beq_eq_true h1.2⟩

theorem decideGate_exec_boundary_blocks_passed (c : QedLeafReleaseCase)
    (h : 0 < c.execLedger.unpermittedImplementedBy ∨
         0 < c.execLedger.unpermittedExtern ∨
         0 < c.execLedger.unpermittedUnsafe ∨
         0 < c.execLedger.unpermittedPartial ∨
         0 < c.execLedger.unpermittedInitialize) :
    evalReleaseGate c ≠ .passed := by
  intro hp
  unfold evalReleaseGate at hp
  have hpass := (decideGate_passed_iff c.envOk c.allReqAcc
    (c.logicalAxiomsOk && execLedgerOk c.execLedger) c.attrReject c.disagree).mp hp
  have he := (bool_and_elim hpass.2.2.1).2
  have hs := execLedgerOk_sound c.execLedger he
  cases h with
  | inl h1 => rw [hs.1] at h1; exact nomatch h1
  | inr hrest =>
    cases hrest with
    | inl h2 => rw [hs.2.1] at h2; exact nomatch h2
    | inr hrest2 =>
      cases hrest2 with
      | inl h3 => rw [hs.2.2.1] at h3; exact nomatch h3
      | inr hrest3 =>
        cases hrest3 with
        | inl h4 => rw [hs.2.2.2.1] at h4; exact nomatch h4
        | inr h5 => rw [hs.2.2.2.2] at h5; exact nomatch h5

theorem scoped_axiom_pattern_requires_target_prefix
    (targetId axiomOwnerId : Nat) (isPermittedSuffix : Bool)
    (h : scopedAxiomPatternMatches targetId axiomOwnerId isPermittedSuffix = true) :
    axiomOwnerId = targetId ∧ isPermittedSuffix = true := by
  unfold scopedAxiomPatternMatches at h
  have hp := bool_and_elim h
  exact ⟨Nat.eq_of_beq_eq_true hp.1, hp.2⟩

/-! ### 2. Open Source / Crypto — Sigstore PQC Design (`2026-12`) -/

/-- Strict Sigstore API verification mode separation (`classicalOnly` vs `pqcOnly`). -/
inductive VerifyApiMode where
  | classicalOnly
  | pqcOnly
  deriving DecidableEq, Repr

/-- Signature algorithm family under Sigstore PQC design (`2026-12`). -/
inductive SigstoreAlg where
  | ecdsaP256
  | mlDsa65
  | slhDsaShake128s
  | hashMlDsaExternalMu
  deriving DecidableEq, Repr

/-- Mode-isolated algorithm admission: forbids cross-mode downgrade and unconditionally
    forbids `hashMlDsaExternalMu`. -/
def sigstoreAlgAllowedInMode : VerifyApiMode → SigstoreAlg → Bool
  | .classicalOnly, .ecdsaP256 => true
  | .classicalOnly, .mlDsa65 => false
  | .classicalOnly, .slhDsaShake128s => false
  | .classicalOnly, .hashMlDsaExternalMu => false
  | .pqcOnly, .ecdsaP256 => false
  | .pqcOnly, .mlDsa65 => true
  | .pqcOnly, .slhDsaShake128s => true
  | .pqcOnly, .hashMlDsaExternalMu => false

/-- Sigstore PQC hash-only transparency log leaf witness. -/
structure SigstorePqcLeaf where
  apiMode : VerifyApiMode
  alg : SigstoreAlg
  hashDigestBytes : Nat
  rawPiiBytes : Nat
  externalMuUsed : Bool
  deriving DecidableEq, Repr

/-- Fail-closed Sigstore PQC transparency leaf admission gate: enforces strict mode-algorithm
    separation, 32-byte hash digest, zero raw PII bytes (`rawPiiBytes = 0`), and rejection of
    HashML-DSA / external-`mu` paths. -/
def sigstorePqcAdmit (l : SigstorePqcLeaf) : Bool :=
  sigstoreAlgAllowedInMode l.apiMode l.alg &&
  Nat.beq l.hashDigestBytes 32 &&
  Nat.beq l.rawPiiBytes 0 &&
  (!l.externalMuUsed)

theorem sigstore_pqc_leaf_zero_raw_pii (l : SigstorePqcLeaf) (h : sigstorePqcAdmit l = true) :
    sigstoreAlgAllowedInMode l.apiMode l.alg = true ∧
    l.hashDigestBytes = 32 ∧
    l.rawPiiBytes = 0 ∧
    l.externalMuUsed = false := by
  unfold sigstorePqcAdmit at h
  have h1 := bool_and_elim h
  have h2 := bool_and_elim h1.1
  have h3 := bool_and_elim h2.1
  exact ⟨h3.1, Nat.eq_of_beq_eq_true h3.2, Nat.eq_of_beq_eq_true h2.2, bool_not_elim h1.2⟩

theorem sigstore_pqc_forbids_classical_downgrade (l : SigstorePqcLeaf)
    (hm : l.apiMode = .pqcOnly) (ha : l.alg = .ecdsaP256) :
    sigstorePqcAdmit l = false := by
  unfold sigstorePqcAdmit
  rw [hm, ha]
  rfl

theorem sigstore_classical_forbids_pqc_cross_mode (l : SigstorePqcLeaf)
    (hm : l.apiMode = .classicalOnly)
    (ha : l.alg = .mlDsa65 ∨ l.alg = .slhDsaShake128s) :
    sigstorePqcAdmit l = false := by
  unfold sigstorePqcAdmit
  rw [hm]
  cases ha with
  | inl h1 => rw [h1]; rfl
  | inr h2 => rw [h2]; rfl

theorem sigstore_pqc_rejects_hash_mldsa_external_mu (l : SigstorePqcLeaf)
    (h : l.alg = .hashMlDsaExternalMu ∨ l.externalMuUsed = true) :
    sigstorePqcAdmit l = false := by
  unfold sigstorePqcAdmit
  cases h with
  | inl halg =>
    rw [halg]
    cases l.apiMode <;> rfl
  | inr hmu =>
    rw [hmu]
    exact bool_and_false_right _

/-! ### 3. Cryptography Pillar — SPQR Chunked PQ-KEM Post-Compromise Security (`PQ-PCS`)
    Closing Table 1 Row 7 (`– / –`) in AlphaProof Code (`arXiv:2612.26424`) -/

/-- SPQR chunked post-quantum KEM epoch ratchet state modeling quantum-adversary recovery
    after total state compromise and classical Curve25519 DH secret disclosure. -/
structure SpqrRatchetState where
  epoch : Nat
  chunksRequired : Nat
  chunksVerified : Nat
  transcriptBound : Bool
  freshKdfMixed : Bool
  classicalDhLeaked : Bool
  stateStolenAtEpoch : Nat
  stolenRootKeyId : Nat
  activeRootKeyId : Nat
  deriving DecidableEq, Repr

/-- All authenticated PQ-KEM chunks reassembled, transcript-bound, and mixed into fresh KDF. -/
def spqrPqHealReady (s : SpqrRatchetState) : Bool :=
  Nat.ble 1 s.chunksRequired &&
  Nat.ble s.chunksRequired s.chunksVerified &&
  s.transcriptBound &&
  s.freshKdfMixed

/-- Deterministic SPQR healing step advancing epoch strictly past compromise epoch and
    installing a fresh root key ID distinct from the stolen root key. -/
def spqrStepHeal (s : SpqrRatchetState) (nextRootKeyId : Nat) : SpqrRatchetState :=
  if spqrPqHealReady s && (!Nat.beq nextRootKeyId s.stolenRootKeyId) then
    { s with epoch := s.epoch + 1, activeRootKeyId := nextRootKeyId }
  else s

/-- Fail-closed SPQR PQ-PCS healed-state predicate: complete PQ-KEM chunk reassembly,
    strictly post-compromise epoch (`stateStolenAtEpoch < epoch`), and non-reuse of stolen root key.
    Structurally invariant to `classicalDhLeaked` (quantum DH break). -/
def spqrPqPcsAdmit (s : SpqrRatchetState) : Bool :=
  spqrPqHealReady s &&
  Nat.blt s.stateStolenAtEpoch s.epoch &&
  (!Nat.beq s.activeRootKeyId s.stolenRootKeyId)

theorem spqr_partial_chunks_never_heal (s : SpqrRatchetState)
    (h : s.chunksVerified < s.chunksRequired) :
    spqrPqHealReady s = false ∧ spqrPqPcsAdmit s = false := by
  have hble : Nat.ble s.chunksRequired s.chunksVerified = false :=
    nat_ble_false_of_gt s.chunksRequired s.chunksVerified h
  have hready : spqrPqHealReady s = false := by
    unfold spqrPqHealReady
    rw [hble, bool_and_false_right]
    rfl
  have hadmit : spqrPqPcsAdmit s = false := by
    unfold spqrPqPcsAdmit
    rw [hready]
    rfl
  exact ⟨hready, hadmit⟩

theorem spqr_complete_unintercepted_kem_heals_under_quantum_dh_leak
    (s : SpqrRatchetState)
    (hreq : 1 ≤ s.chunksRequired)
    (hver : s.chunksRequired ≤ s.chunksVerified)
    (htr : s.transcriptBound = true)
    (hkdf : s.freshKdfMixed = true)
    (hepoch : s.stateStolenAtEpoch ≤ s.epoch)
    (nextKey : Nat)
    (hkey : nextKey ≠ s.stolenRootKeyId)
    (dhLeak : Bool) :
    spqrPqPcsAdmit (spqrStepHeal { s with classicalDhLeaked := dhLeak } nextKey) = true := by
  have hready : spqrPqHealReady { s with classicalDhLeaked := dhLeak } = true := by
    unfold spqrPqHealReady
    rw [nat_ble_true_of_le 1 s.chunksRequired hreq,
        nat_ble_true_of_le s.chunksRequired s.chunksVerified hver, htr, hkdf]
    rfl
  have hne : Nat.beq nextKey s.stolenRootKeyId = false :=
    nat_beq_false_of_ne nextKey s.stolenRootKeyId hkey
  have hlt : Nat.blt s.stateStolenAtEpoch (s.epoch + 1) = true :=
    nat_blt_true_of_lt s.stateStolenAtEpoch (s.epoch + 1) (Nat.lt_succ_of_le hepoch)
  unfold spqrStepHeal
  rw [hready, hne]
  unfold spqrPqPcsAdmit
  change spqrPqHealReady { s with classicalDhLeaked := dhLeak } &&
    Nat.blt s.stateStolenAtEpoch (s.epoch + 1) && (!Nat.beq nextKey s.stolenRootKeyId) = true
  rw [hready, hlt, hne]
  rfl

theorem spqr_healed_epoch_strictly_exceeds_compromise_epoch (s : SpqrRatchetState)
    (h : spqrPqPcsAdmit s = true) :
    s.stateStolenAtEpoch < s.epoch ∧
    1 ≤ s.chunksRequired ∧
    s.chunksRequired ≤ s.chunksVerified := by
  unfold spqrPqPcsAdmit at h
  have h1 := bool_and_elim h
  have h2 := bool_and_elim h1.1
  have hr := h2.1
  unfold spqrPqHealReady at hr
  have hr1 := bool_and_elim hr
  have hr2 := bool_and_elim hr1.1
  have hr3 := bool_and_elim hr2.1
  exact ⟨nat_lt_of_blt _ _ h2.2, Nat.le_of_ble_eq_true hr3.1, Nat.le_of_ble_eq_true hr3.2⟩

theorem spqr_never_reuses_stolen_root_key (s : SpqrRatchetState)
    (h : spqrPqPcsAdmit s = true) :
    s.activeRootKeyId ≠ s.stolenRootKeyId := by
  unfold spqrPqPcsAdmit at h
  have h1 := bool_and_elim h
  exact nat_ne_of_beq_false s.activeRootKeyId s.stolenRootKeyId (bool_not_elim h1.2)

theorem spqr_classical_dh_leak_invariant (s : SpqrRatchetState) (dhLeak : Bool) :
    spqrPqPcsAdmit { s with classicalDhLeaked := dhLeak } = spqrPqPcsAdmit s := rfl

/-! ### 4. Learning / Verifiable ML Pillar — `Jolt Atlas` (`arXiv:2602.17452`) -/

/-- Exact rank-2 prefix-suffix activation table decomposition `T = f1*g1 + f2*g2`. -/
def joltPrefixSuffixVal (f1 g1 f2 g2 : Int) : Int :=
  f1 * g1 + f2 * g2

/-- `Jolt Atlas` verifiable inference witness covering prefix-suffix lookup decomposition,
    small-space chunking, multilinear sumcheck round identity, Twist/Shout tensor memory
    timestamps, and BlindFold zero-knowledge witness hiding. -/
structure JoltAtlasWitness where
  tableVal : Int
  f1 : Int
  g1 : Int
  f2 : Int
  g2 : Int
  chunkK : Nat
  sumcheckG0 : Int
  sumcheckG1 : Int
  sumcheckClaim : Int
  writeTs : Nat
  readTs : Nat
  noInterveningWrite : Bool
  writtenVal : Int
  readVal : Int
  blindFoldMaskApplied : Bool
  rawWitnessExposedBytes : Nat
  deriving DecidableEq, Repr

/-- Prefix-suffix activation table exactness check (`tableVal == f1*g1 + f2*g2`). -/
def joltPrefixSuffixOk (w : JoltAtlasWitness) : Bool :=
  intEqB w.tableVal (joltPrefixSuffixVal w.f1 w.g1 w.f2 w.g2)

/-- Multilinear sumcheck round soundness check (`g0 + g1 == claim`). -/
def joltSumcheckRoundOk (g0 g1 claim : Int) : Bool :=
  intEqB (g0 + g1) claim

/-- Twist/Shout ONNX DAG tensor read/write timestamp consistency check. -/
def joltTwistShoutOk (writeTs readTs : Nat) (noIntervening : Bool)
    (writtenVal readVal : Int) : Bool :=
  Nat.blt writeTs readTs && noIntervening && intEqB readVal writtenVal

/-- BlindFold zero-knowledge witness hiding check (mask applied & `0` raw witness bytes exposed). -/
def joltBlindFoldOk (maskApplied : Bool) (rawExposedBytes : Nat) : Bool :=
  maskApplied && Nat.beq rawExposedBytes 0

/-- Fail-closed `Jolt Atlas` verifiable ML inference admission gate. -/
def joltAtlasAdmit (w : JoltAtlasWitness) : Bool :=
  joltPrefixSuffixOk w &&
  Nat.ble 4 w.chunkK &&
  joltSumcheckRoundOk w.sumcheckG0 w.sumcheckG1 w.sumcheckClaim &&
  joltTwistShoutOk w.writeTs w.readTs w.noInterveningWrite w.writtenVal w.readVal &&
  joltBlindFoldOk w.blindFoldMaskApplied w.rawWitnessExposedBytes

theorem jolt_prefix_suffix_exact_decomp (w : JoltAtlasWitness)
    (h : joltPrefixSuffixOk w = true) :
    w.tableVal = w.f1 * w.g1 + w.f2 * w.g2 :=
  intEqB_sound w.tableVal (joltPrefixSuffixVal w.f1 w.g1 w.f2 w.g2) h

theorem jolt_streaming_table_dominance (k : Nat) (hk : 4 ≤ k) :
    2 * k < k * k := by
  have h3le : 3 ≤ k := Nat.le_trans (Nat.le_succ 3) hk
  have hlt : 2 < k := Nat.lt_of_lt_of_le (Nat.lt_succ_self 2) h3le
  have hkpos : 0 < k := Nat.lt_of_lt_of_le (Nat.zero_lt_succ 3) hk
  exact Nat.mul_lt_mul_of_pos_right hlt hkpos

theorem jolt_sumcheck_round_soundness_rejects_cheated_poly (g0 g1 claim : Int)
    (h : g0 + g1 ≠ claim) :
    joltSumcheckRoundOk g0 g1 claim = false :=
  intEqB_false_of_ne (g0 + g1) claim h

theorem jolt_twist_shout_latest_write_consistency (writeTs readTs : Nat)
    (noIntervening : Bool) (writtenVal readVal : Int)
    (h : joltTwistShoutOk writeTs readTs noIntervening writtenVal readVal = true) :
    writeTs < readTs ∧ noIntervening = true ∧ readVal = writtenVal := by
  unfold joltTwistShoutOk at h
  have h1 := bool_and_elim h
  have h2 := bool_and_elim h1.1
  exact ⟨nat_lt_of_blt _ _ h2.1, h2.2, intEqB_sound readVal writtenVal h1.2⟩

theorem jolt_blindfold_zero_witness_leak (maskApplied : Bool) (rawExposedBytes : Nat)
    (h : joltBlindFoldOk maskApplied rawExposedBytes = true) :
    maskApplied = true ∧ rawExposedBytes = 0 := by
  unfold joltBlindFoldOk at h
  have hp := bool_and_elim h
  exact ⟨hp.1, Nat.eq_of_beq_eq_true hp.2⟩

theorem joltAtlasAdmit_sound (w : JoltAtlasWitness) (h : joltAtlasAdmit w = true) :
    w.tableVal = w.f1 * w.g1 + w.f2 * w.g2 ∧
    2 * w.chunkK < w.chunkK * w.chunkK ∧
    w.sumcheckG0 + w.sumcheckG1 = w.sumcheckClaim ∧
    w.writeTs < w.readTs ∧
    w.noInterveningWrite = true ∧
    w.readVal = w.writtenVal ∧
    w.blindFoldMaskApplied = true ∧
    w.rawWitnessExposedBytes = 0 := by
  unfold joltAtlasAdmit at h
  have h1 := bool_and_elim h
  have h2 := bool_and_elim h1.1
  have h3 := bool_and_elim h2.1
  have h4 := bool_and_elim h3.1
  have hdecomp := jolt_prefix_suffix_exact_decomp w h4.1
  have hdom := jolt_streaming_table_dominance w.chunkK (Nat.le_of_ble_eq_true h4.2)
  have hsum := intEqB_sound (w.sumcheckG0 + w.sumcheckG1) w.sumcheckClaim h3.2
  have hts := jolt_twist_shout_latest_write_consistency
    w.writeTs w.readTs w.noInterveningWrite w.writtenVal w.readVal h2.2
  have hbf := jolt_blindfold_zero_witness_leak
    w.blindFoldMaskApplied w.rawWitnessExposedBytes h1.2
  exact ⟨hdecomp, hdom, hsum, hts.1, hts.2.1, hts.2.2, hbf.1, hbf.2⟩

/-! ### 5. OS Pillar — `QED_LEAF` §5.6 Protected-First Landlock Sandbox Gate -/

/-- Protected-first sandbox execution receipt verifying pre/post specification digest equality
    and mandatory Linux kernel isolation primitives (`PR_SET_NO_NEW_PRIVS`, Landlock, Seccomp net
    block, and allowlisted env sanitization). -/
structure ProtectedSandboxReceipt where
  preSpecDigest : Nat
  postSpecDigest : Nat
  noNewPrivs : Bool
  landlockConfined : Bool
  netBlocked : Bool
  envSanitized : Bool
  deriving DecidableEq, Repr

/-- Fail-closed `QED_LEAF` §5.6 OS sandbox admission gate. -/
def osSandboxAdmit (r : ProtectedSandboxReceipt) : Bool :=
  Nat.blt 0 r.preSpecDigest &&
  Nat.beq r.preSpecDigest r.postSpecDigest &&
  r.noNewPrivs &&
  r.landlockConfined &&
  r.netBlocked &&
  r.envSanitized

theorem os_gate_spec_tamper_rejected (r : ProtectedSandboxReceipt)
    (h : r.preSpecDigest ≠ r.postSpecDigest) :
    osSandboxAdmit r = false := by
  unfold osSandboxAdmit
  rw [nat_beq_false_of_ne r.preSpecDigest r.postSpecDigest h, bool_and_false_right]
  rfl

theorem os_gate_requires_nnp_landlock_and_net_block (r : ProtectedSandboxReceipt)
    (h : osSandboxAdmit r = true) :
    0 < r.preSpecDigest ∧
    r.preSpecDigest = r.postSpecDigest ∧
    r.noNewPrivs = true ∧
    r.landlockConfined = true ∧
    r.netBlocked = true ∧
    r.envSanitized = true := by
  unfold osSandboxAdmit at h
  have h1 := bool_and_elim h
  have h2 := bool_and_elim h1.1
  have h3 := bool_and_elim h2.1
  have h4 := bool_and_elim h3.1
  have h5 := bool_and_elim h4.1
  exact ⟨nat_lt_of_blt _ _ h5.1, Nat.eq_of_beq_eq_true h5.2, h4.2, h3.2, h2.2, h1.2⟩

theorem os_gate_rejects_unconfined_or_net_open (r : ProtectedSandboxReceipt)
    (h : r.noNewPrivs = false ∨
         r.landlockConfined = false ∨
         r.netBlocked = false ∨
         r.envSanitized = false) :
    osSandboxAdmit r = false := by
  unfold osSandboxAdmit
  cases h with
  | inl h1 => rw [h1, bool_and_false_right]; rfl
  | inr hr1 =>
    cases hr1 with
    | inl h2 => rw [h2, bool_and_false_right]; rfl
    | inr hr2 =>
      cases hr2 with
      | inl h3 => rw [h3, bool_and_false_right]; rfl
      | inr h4 => rw [h4, bool_and_false_right]

/-! ### 6. Decentralized Pillar — RFC 9162 / C2SP Merkle Transparency Log & Witness Quorum -/

/-- RFC 9162 §2.1 leaf domain-separation prefix (`0x00`). -/
def rfc9162LeafPrefix : Nat := 0

/-- RFC 9162 §2.1 interior node domain-separation prefix (`0x01`). -/
def rfc9162NodePrefix : Nat := 1

/-- Domain-separated RFC 9162 Merkle leaf byte preimage (`0x00 || payload`). -/
def rfc9162TagLeaf (payload : List Nat) : List Nat :=
  rfc9162LeafPrefix :: payload

/-- Domain-separated RFC 9162 Merkle interior node byte preimage (`0x01 || payload`). -/
def rfc9162TagNode (payload : List Nat) : List Nat :=
  rfc9162NodePrefix :: payload

/-- RFC 9162 / C2SP append-only Merkle checkpoint & `k`-of-`n` witness cosigning state. -/
structure MerkleCheckpointWitness where
  prevTreeSize : Nat
  currTreeSize : Nat
  witnessTotalN : Nat
  quorumK : Nat
  byzantineB : Nat
  sigsViewA : Nat
  sigsViewB : Nat
  prefixProofValid : Bool
  deriving DecidableEq, Repr

/-- Fail-closed decentralized checkpoint gate enforcing append-only prefix monotonicity
    (`prevTreeSize <= currTreeSize`), valid consistency proof, strict majority witness quorum
    (`n < 2 * k`, `k <= n`), Byzantine tolerance (`b + 1 + n <= 2 * k`), and quorum signatures. -/
def merkleCheckpointAdmit (m : MerkleCheckpointWitness) : Bool :=
  Nat.ble m.prevTreeSize m.currTreeSize &&
  m.prefixProofValid &&
  Nat.blt m.witnessTotalN (2 * m.quorumK) &&
  Nat.ble m.quorumK m.witnessTotalN &&
  Nat.ble (m.byzantineB + 1 + m.witnessTotalN) (2 * m.quorumK) &&
  Nat.ble m.quorumK m.sigsViewA

theorem rfc9162_domain_sep_leaf_ne_node (p1 p2 : List Nat) :
    rfc9162TagLeaf p1 ≠ rfc9162TagNode p2 := by
  intro h
  cases h

theorem merkle_consistency_monotonic_prefix (m : MerkleCheckpointWitness)
    (h : merkleCheckpointAdmit m = true) :
    m.prevTreeSize ≤ m.currTreeSize ∧
    m.prefixProofValid = true ∧
    m.witnessTotalN < 2 * m.quorumK ∧
    m.byzantineB + 1 + m.witnessTotalN ≤ 2 * m.quorumK ∧
    m.quorumK ≤ m.sigsViewA := by
  unfold merkleCheckpointAdmit at h
  have h1 := bool_and_elim h
  have h2 := bool_and_elim h1.1
  have h3 := bool_and_elim h2.1
  have h4 := bool_and_elim h3.1
  have h5 := bool_and_elim h4.1
  exact ⟨Nat.le_of_ble_eq_true h5.1, h5.2, nat_lt_of_blt _ _ h4.2,
    Nat.le_of_ble_eq_true h2.2, Nat.le_of_ble_eq_true h1.2⟩

theorem witness_quorum_overlap_blocks_split_view (n k b qA qB : Nat)
    (hb : b + 1 + n ≤ 2 * k) (hA : k ≤ qA) (hB : k ≤ qB) :
    b < qA + qB - n ∧
    1 ≤ (qA + qB - n) - b := by
  have h2k : 2 * k = k + k := Nat.two_mul k
  have hsum : 2 * k ≤ qA + qB := by
    rw [h2k]
    exact Nat.add_le_add hA hB
  have htot : (b + 1) + n ≤ qA + qB := Nat.le_trans hb hsum
  have hover : b + 1 ≤ qA + qB - n := Nat.le_sub_of_add_le htot
  have hover' : 1 + b ≤ qA + qB - n := by
    rw [Nat.add_comm 1 b]
    exact hover
  have hhonest : 1 ≤ (qA + qB - n) - b := Nat.le_sub_of_add_le hover'
  exact ⟨hover, hhonest⟩

theorem merkleCheckpointAdmit_rejects_tree_rollback (m : MerkleCheckpointWitness)
    (h : m.currTreeSize < m.prevTreeSize) :
    merkleCheckpointAdmit m = false := by
  unfold merkleCheckpointAdmit
  rw [nat_ble_false_of_gt m.prevTreeSize m.currTreeSize h]
  rfl

/-! ### 7. Teaching Pillar — AlphaProof Code Spec-Audit & `QED_LEAF` Advisor-vs-Gate -/

/-- Spec-Audit pedagogical drill tracking commit-before-reveal ordering, verified mutant kill,
    bounded mastery gain, and untrusted advisor hint. -/
structure SpecAuditDrill where
  commitRound : Nat
  revealRound : Nat
  mutantKilled : Bool
  rawGain : Nat
  maxGain : Nat
  advisorHintPass : Bool
  deriving DecidableEq, Repr

/-- Clamped mastery gain: strictly `0` unless `commitRound < revealRound` AND `mutantKilled = true`,
    otherwise `min(rawGain, maxGain)` (invariant to untrusted `advisorHintPass`). -/
def specAuditMasteryGain (d : SpecAuditDrill) : Nat :=
  match Nat.blt d.commitRound d.revealRound && d.mutantKilled with
  | true =>
    match Nat.ble d.rawGain d.maxGain with
    | true => d.rawGain
    | false => d.maxGain
  | false => 0

/-- Fail-closed Spec-Audit pedagogical admission gate. -/
def specAuditAdmit (d : SpecAuditDrill) : Bool :=
  Nat.blt d.commitRound d.revealRound &&
  d.mutantKilled &&
  Nat.blt 0 d.rawGain &&
  Nat.blt 0 d.maxGain

theorem evalReleaseGate_invariant_advisor (c : QedLeafReleaseCase) (adv : Bool) :
    evalReleaseGate { c with advisorPassed := adv } = evalReleaseGate c := rfl

theorem advisor_hint_cannot_elevate_gate_to_passed (c : QedLeafReleaseCase)
    (h : evalReleaseGate c ≠ .passed) (adv : Bool) :
    evalReleaseGate { c with advisorPassed := adv } ≠ .passed :=
  h

theorem specAuditMasteryGain_le_max (d : SpecAuditDrill) :
    specAuditMasteryGain d ≤ d.maxGain := by
  unfold specAuditMasteryGain
  cases Nat.blt d.commitRound d.revealRound && d.mutantKilled with
  | false => exact Nat.zero_le d.maxGain
  | true =>
    cases hle : Nat.ble d.rawGain d.maxGain with
    | true => exact Nat.le_of_ble_eq_true hle
    | false => exact Nat.le_refl d.maxGain

theorem spec_audit_mastery_requires_commit_before_reveal_and_mutant_kill (d : SpecAuditDrill)
    (h : 0 < specAuditMasteryGain d) :
    d.commitRound < d.revealRound ∧
    d.mutantKilled = true ∧
    specAuditMasteryGain d ≤ d.maxGain := by
  have hcond : (Nat.blt d.commitRound d.revealRound && d.mutantKilled) = true := by
    cases hc : Nat.blt d.commitRound d.revealRound && d.mutantKilled with
    | true => rfl
    | false =>
      unfold specAuditMasteryGain at h
      rw [hc] at h
      exact nomatch h
  have hp := bool_and_elim hcond
  exact ⟨nat_lt_of_blt _ _ hp.1, hp.2, specAuditMasteryGain_le_max d⟩

theorem specAuditAdmit_sound (d : SpecAuditDrill) (h : specAuditAdmit d = true) :
    d.commitRound < d.revealRound ∧
    d.mutantKilled = true ∧
    0 < specAuditMasteryGain d ∧
    specAuditMasteryGain d ≤ d.maxGain := by
  unfold specAuditAdmit at h
  have h1 := bool_and_elim h
  have h2 := bool_and_elim h1.1
  have h3 := bool_and_elim h2.1
  have hRaw : 0 < d.rawGain := nat_lt_of_blt _ _ h2.2
  have hMax : 0 < d.maxGain := nat_lt_of_blt _ _ h1.2
  have hPos : 0 < specAuditMasteryGain d := by
    unfold specAuditMasteryGain
    rw [h3.1, h3.2]
    cases Nat.ble d.rawGain d.maxGain with
    | true => exact hRaw
    | false => exact hMax
  exact ⟨nat_lt_of_blt _ _ h3.1, h3.2, hPos, specAuditMasteryGain_le_max d⟩

/-! ### 8. End-to-End Six-Pillar `ProofLedger` Synthesis & Golden-Vector Evaluator -/

/-- Complete six-pillar `ProofLedger` verification bundle uniting `QED_LEAF` Dual-Ledger Release Gate,
    Sigstore PQC Hash-Only Leaves, SPQR PQ-PCS Ratchet, `Jolt Atlas` zkML Verification,
    `QED_LEAF` §5.6 Protected-First Landlock Sandbox, RFC 9162/C2SP Merkle Transparency Log,
    AlphaProof Code Spec-Audit Pedagogy, and Palomar Kernel #6 `#trusted_closure`. -/
structure ProofLedgerBundle where
  release : QedLeafReleaseCase
  sigstore : SigstorePqcLeaf
  spqr : SpqrRatchetState
  jolt : JoltAtlasWitness
  sandbox : ProtectedSandboxReceipt
  merkle : MerkleCheckpointWitness
  drill : SpecAuditDrill
  kernel6 : TrustedClosure.QedLeafInputs
  deriving DecidableEq, Repr

/-- Fail-closed end-to-end six-pillar `ProofLedger` admission gate. -/
def proofLedgerAdmit (b : ProofLedgerBundle) : Bool :=
  gateOutcomeEq (evalReleaseGate b.release) .passed &&
  sigstorePqcAdmit b.sigstore &&
  spqrPqPcsAdmit b.spqr &&
  joltAtlasAdmit b.jolt &&
  osSandboxAdmit b.sandbox &&
  merkleCheckpointAdmit b.merkle &&
  specAuditAdmit b.drill &&
  TrustedClosure.evalQedLeafGate b.kernel6

/-- Deterministic executable evaluation record used for Diffo Lean <-> Python golden-vector parity. -/
structure ProofLedgerEvalResult where
  gateOutcome : GateOutcome
  qedleafPassed : Bool
  sigstoreOk : Bool
  spqrOk : Bool
  joltOk : Bool
  osOk : Bool
  merkleOk : Bool
  teachingOk : Bool
  kernel6Ok : Bool
  masteryGain : Nat
  bundleOk : Bool
  deriving DecidableEq, Repr

/-- Deterministic golden-vector evaluator for a `ProofLedgerBundle`. -/
def proofLedgerEvalCase (b : ProofLedgerBundle) : ProofLedgerEvalResult :=
  let g := evalReleaseGate b.release
  let qOk := gateOutcomeEq g .passed
  let sOk := sigstorePqcAdmit b.sigstore
  let pOk := spqrPqPcsAdmit b.spqr
  let jOk := joltAtlasAdmit b.jolt
  let oOk := osSandboxAdmit b.sandbox
  let mOk := merkleCheckpointAdmit b.merkle
  let tOk := specAuditAdmit b.drill
  let kOk := TrustedClosure.evalQedLeafGate b.kernel6
  let gain := specAuditMasteryGain b.drill
  { gateOutcome := g
    qedleafPassed := qOk
    sigstoreOk := sOk
    spqrOk := pOk
    joltOk := jOk
    osOk := oOk
    merkleOk := mOk
    teachingOk := tOk
    kernel6Ok := kOk
    masteryGain := gain
    bundleOk := qOk && sOk && pOk && jOk && oOk && mOk && tOk && kOk }

theorem proofLedgerEvalCase_bundleOk_eq (b : ProofLedgerBundle) :
    (proofLedgerEvalCase b).bundleOk = proofLedgerAdmit b := rfl

/-- **Master Six-Pillar `ProofLedger` Synthesis Theorem**: any admitted `ProofLedgerBundle`
    simultaneously guarantees `QED_LEAF` Eq. (1) `passed` with zero unpermitted execution-boundary
    hooks, Sigstore PQC hash-only leaf (`0` raw PII, zero cross-mode downgrade, zero external-`mu`),
    SPQR PQ-PCS post-compromise epoch healing without stolen-root reuse, `Jolt Atlas` exact
    prefix-suffix decomposition + `2k < k^2` streaming dominance + sumcheck + Twist/Shout +
    BlindFold zero witness leak, Protected-First Landlock sandbox with matching pre/post spec digest,
    RFC 9162/C2SP monotonic witness-quorum checkpoint, Spec-Audit commit-before-reveal clamped
    mastery gain, and Palomar Kernel #6 zero-smuggle formal closure. -/
theorem proofLedgerAdmit_sound (b : ProofLedgerBundle)
    (h : proofLedgerAdmit b = true) :
    evalReleaseGate b.release = .passed ∧
    b.release.execLedger.unpermittedImplementedBy = 0 ∧
    b.release.execLedger.unpermittedExtern = 0 ∧
    b.release.execLedger.unpermittedUnsafe = 0 ∧
    b.release.execLedger.unpermittedPartial = 0 ∧
    b.release.execLedger.unpermittedInitialize = 0 ∧
    b.sigstore.rawPiiBytes = 0 ∧
    b.sigstore.externalMuUsed = false ∧
    b.spqr.stateStolenAtEpoch < b.spqr.epoch ∧
    b.spqr.activeRootKeyId ≠ b.spqr.stolenRootKeyId ∧
    b.jolt.tableVal = b.jolt.f1 * b.jolt.g1 + b.jolt.f2 * b.jolt.g2 ∧
    2 * b.jolt.chunkK < b.jolt.chunkK * b.jolt.chunkK ∧
    b.jolt.sumcheckG0 + b.jolt.sumcheckG1 = b.jolt.sumcheckClaim ∧
    b.jolt.rawWitnessExposedBytes = 0 ∧
    b.sandbox.preSpecDigest = b.sandbox.postSpecDigest ∧
    b.sandbox.noNewPrivs = true ∧
    b.sandbox.landlockConfined = true ∧
    b.sandbox.netBlocked = true ∧
    b.merkle.prevTreeSize ≤ b.merkle.currTreeSize ∧
    b.merkle.witnessTotalN < 2 * b.merkle.quorumK ∧
    b.drill.commitRound < b.drill.revealRound ∧
    0 < specAuditMasteryGain b.drill ∧
    specAuditMasteryGain b.drill ≤ b.drill.maxGain ∧
    b.kernel6.smuggledCount = 0 ∧
    b.kernel6.forbiddenAxioms = 0 ∧
    b.kernel6.axiomStubs = 0 := by
  unfold proofLedgerAdmit at h
  have h1 := bool_and_elim h
  have h2 := bool_and_elim h1.1
  have h3 := bool_and_elim h2.1
  have h4 := bool_and_elim h3.1
  have h5 := bool_and_elim h4.1
  have h6 := bool_and_elim h5.1
  have h7 := bool_and_elim h6.1
  have hGate : evalReleaseGate b.release = .passed := gateOutcomeEq_sound _ _ h7.1
  have hPass := (decideGate_passed_iff b.release.envOk b.release.allReqAcc
    (b.release.logicalAxiomsOk && execLedgerOk b.release.execLedger)
    b.release.attrReject b.release.disagree).mp hGate
  have hExec := execLedgerOk_sound b.release.execLedger (bool_and_elim hPass.2.2.1).2
  have hSig := sigstore_pqc_leaf_zero_raw_pii b.sigstore h7.2
  have hSpqrE := spqr_healed_epoch_strictly_exceeds_compromise_epoch b.spqr h6.2
  have hSpqrK := spqr_never_reuses_stolen_root_key b.spqr h6.2
  have hJolt := joltAtlasAdmit_sound b.jolt h5.2
  have hOs := os_gate_requires_nnp_landlock_and_net_block b.sandbox h4.2
  have hMerk := merkle_consistency_monotonic_prefix b.merkle h3.2
  have hDrill := specAuditAdmit_sound b.drill h2.2
  have hK6 := TrustedClosure.evalQedLeafGate_sound b.kernel6 h1.2
  exact ⟨hGate, hExec.1, hExec.2.1, hExec.2.2.1, hExec.2.2.2.1, hExec.2.2.2.2,
    hSig.2.2.1, hSig.2.2.2,
    hSpqrE.1, hSpqrK,
    hJolt.1, hJolt.2.1, hJolt.2.2.1, hJolt.2.2.2.2.2.2.2,
    hOs.2.1, hOs.2.2.1, hOs.2.2.2.1, hOs.2.2.2.2.1,
    hMerk.1, hMerk.2.2.1,
    hDrill.1, hDrill.2.2.1, hDrill.2.2.2,
    hK6.2.2.2.2.2.2.1, hK6.2.2.2.2.2.1, hK6.2.2.2.1⟩

/-- Concrete zero-axiom end-to-end witness certifying acceptance of a valid 6-pillar
    `ProofLedgerBundle` and deterministic fail-closed rejection of adversarial violations across
    all 6 mission pillars. -/
theorem proofLedger_concrete_witness :
    let validExec : ExecBoundaryLedger :=
      { unpermittedImplementedBy := 0
        unpermittedExtern := 0
        unpermittedUnsafe := 0
        unpermittedPartial := 0
        unpermittedInitialize := 0 }
    let validRel : QedLeafReleaseCase :=
      { envOk := true
        allReqAcc := true
        logicalAxiomsOk := true
        execLedger := validExec
        attrReject := false
        disagree := false
        advisorPassed := false }
    let validSig : SigstorePqcLeaf :=
      { apiMode := .pqcOnly
        alg := .mlDsa65
        hashDigestBytes := 32
        rawPiiBytes := 0
        externalMuUsed := false }
    let validSpqr : SpqrRatchetState :=
      { epoch := 5
        chunksRequired := 4
        chunksVerified := 4
        transcriptBound := true
        freshKdfMixed := true
        classicalDhLeaked := true
        stateStolenAtEpoch := 4
        stolenRootKeyId := 101
        activeRootKeyId := 202 }
    let validJolt : JoltAtlasWitness :=
      { tableVal := 47
        f1 := 5
        g1 := 7
        f2 := 3
        g2 := 4
        chunkK := 16
        sumcheckG0 := 19
        sumcheckG1 := 28
        sumcheckClaim := 47
        writeTs := 3
        readTs := 7
        noInterveningWrite := true
        writtenVal := 47
        readVal := 47
        blindFoldMaskApplied := true
        rawWitnessExposedBytes := 0 }
    let validOs : ProtectedSandboxReceipt :=
      { preSpecDigest := 8801
        postSpecDigest := 8801
        noNewPrivs := true
        landlockConfined := true
        netBlocked := true
        envSanitized := true }
    let validMerk : MerkleCheckpointWitness :=
      { prevTreeSize := 64
        currTreeSize := 96
        witnessTotalN := 5
        quorumK := 4
        byzantineB := 1
        sigsViewA := 4
        sigsViewB := 4
        prefixProofValid := true }
    let validDrill : SpecAuditDrill :=
      { commitRound := 1
        revealRound := 2
        mutantKilled := true
        rawGain := 15
        maxGain := 20
        advisorHintPass := false }
    let validK6 : TrustedClosure.QedLeafInputs :=
      ⟨36, 36, 0, 0, 0, 0, 0, 12, 100, 1, 1⟩
    let bundle : ProofLedgerBundle :=
      { release := validRel
        sigstore := validSig
        spqr := validSpqr
        jolt := validJolt
        sandbox := validOs
        merkle := validMerk
        drill := validDrill
        kernel6 := validK6 }
    proofLedgerAdmit bundle = true ∧
    proofLedgerAdmit { bundle with release := { validRel with execLedger := { validExec with unpermittedImplementedBy := 1 }, advisorPassed := true } } = false ∧
    proofLedgerAdmit { bundle with sigstore := { validSig with alg := .ecdsaP256 } } = false ∧
    proofLedgerAdmit { bundle with spqr := { validSpqr with chunksVerified := 3 } } = false ∧
    proofLedgerAdmit { bundle with jolt := { validJolt with sumcheckG1 := 29 } } = false ∧
    proofLedgerAdmit { bundle with sandbox := { validOs with postSpecDigest := 8802 } } = false ∧
    proofLedgerAdmit { bundle with merkle := { validMerk with currTreeSize := 63 } } = false ∧
    proofLedgerAdmit { bundle with drill := { validDrill with commitRound := 2, revealRound := 2 } } = false := by
  decide

end ConstellationCore.ProofLedger
