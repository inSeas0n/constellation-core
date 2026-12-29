/-
  ConstellationCore.GrandUnification — Pillar 37: Grand Six-Pillar Algebraic Unification Canon (v3.0.0)
  Unites all 6 North Star Mission Pillars across 37 Pure-Init Lean 4.37.0 modules:
    1. OS             : PeerLeadFabric capability attenuation + CertiTreeOS/VeriStepFabric tnum disjointness
                        + ProofChainRSI TideSand capacity & contention rollback
    2. Cryptography   : CertiTreeOS MLS TreeKEM zombie-free PCS + KeyTileFabric Keyhive transitive revocation
                        + ProofChainRSI KoalaBear GKR Sparse-Merkle + PeerLeadFabric secret refresh
    3. Decentralized  : PeerLeadFabric 3f+1 honest quorum overlap + anti-echo 2*det surplus
                        + ProofLedger RFC 9162 Merkle checkpoint & fail-closed QED_LEAF release gate
    4. Learning       : CertiTreeOS anytime-valid E-process + ProofChainRSI PESCO-RSI SAFFRON wealth
                        & truncation-illusion kill + VeriEpoch RLVR mutant-killed promotion
    5. Teaching       : CertiTreeOS Sweller-Kalyuga expertise reversal adaptive fading
                        + ProofChainRSI/VeriEpoch Mazur PLTL commit-before-reveal & ZPD
                        + PeerLeadFabric non-echo 2*det peer-discussion surplus
    6. Open Source    : Dual-TCB <= 5% ex-vendor (CertiTreeOS TUF/SLSA + ProofChainRSI SLSA)
                        + TrustedClosure Kernel #6 zero-smuggle QED_LEAF + ProofLedger execution ledger
  Pure-Init Lean 4.37.0 | 0 Mathlib | 0 Classical.choice | 0 Quot.sound | 0 sorryAx | <= {propext}
-/
import ConstellationCore.TrustedClosure
import ConstellationCore.ProofLedger
import ConstellationCore.CertiTreeOS
import ConstellationCore.KeyTileFabric
import ConstellationCore.ProofChainRSI
import ConstellationCore.PeerLeadFabric
import ConstellationCore.VeriEpoch
import ConstellationCore.VeriStepFabric

namespace ConstellationCore.GrandUnification

/-! ### Constructive Zero-Axiom Bool/Nat Helpers -/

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

private theorem gateOutcome_eq_passed_of_eq :
    ∀ (g : ProofLedger.GateOutcome), ProofLedger.gateOutcomeEq g .passed = true → g = .passed
  | .passed, _ => rfl
  | .failed, h => by cases h
  | .inconclusive, h => by cases h

/-! ### Pillar 1 (OS): Capability Attenuation + eBPF tnum Disjointness + TideSand Rollback (W91-1) -/

structure GrandOSState where
  parentCap : PeerLeadFabric.PeerCap
  policyCap : PeerLeadFabric.PeerCap
  effectiveCap : PeerLeadFabric.PeerCap
  tnumWidth : Nat
  tnumA : CertiTreeOS.Tnum
  tnumB : CertiTreeOS.Tnum
  ebpf : VeriStepFabric.EbpfRegCheck
  tidesand : ProofChainRSI.TideSandState
  deriving DecidableEq, Repr

def grandOSAdmit (s : GrandOSState) : Bool :=
  PeerLeadFabric.peerCapEq s.effectiveCap (PeerLeadFabric.attenuateCap s.parentCap s.policyCap) &&
  PeerLeadFabric.peerCapSafe s.effectiveCap &&
  CertiTreeOS.tnumValid s.tnumWidth s.tnumA &&
  CertiTreeOS.tnumValid s.tnumWidth s.tnumB &&
  VeriStepFabric.ebpfRegAdmit s.ebpf &&
  ProofChainRSI.tidesandAdmit s.tidesand &&
  ProofChainRSI.tidesandRollbackOk s.tidesand

theorem grand_os_safety (s : GrandOSState) (h : grandOSAdmit s = true) :
    s.effectiveCap = PeerLeadFabric.attenuateCap s.parentCap s.policyCap ∧
    s.effectiveCap.writeHost = false ∧
    s.effectiveCap.privEsc = false ∧
    CertiTreeOS.tnumValid s.tnumWidth (CertiTreeOS.tnumAdd s.tnumWidth s.tnumA s.tnumB) = true ∧
    VeriStepFabric.andBits s.ebpf.width s.ebpf.tnumV s.ebpf.tnumM = 0 ∧
    s.tidesand.activeLoad + s.tidesand.reqLoad ≤ s.tidesand.hostCap ∧
    s.tidesand.restoredDigest = s.tidesand.offloadedDigest ∧
    s.tidesand.activeLoad - s.tidesand.evictedLoad < s.tidesand.activeLoad := by
  unfold grandOSAdmit at h
  obtain ⟨h123456, h7⟩ := bool_and_elim h
  obtain ⟨h12345, h6⟩ := bool_and_elim h123456
  obtain ⟨h1234, h5⟩ := bool_and_elim h12345
  obtain ⟨h123, h4⟩ := bool_and_elim h1234
  obtain ⟨h12, h3⟩ := bool_and_elim h123
  obtain ⟨h1, h2⟩ := bool_and_elim h12
  have hCapEq := PeerLeadFabric.peerCapEq_sound _ _ h1
  unfold PeerLeadFabric.peerCapSafe at h2
  obtain ⟨hw, hp⟩ := bool_and_elim h2
  have hTnumAdd := CertiTreeOS.tnum_add_disjoint s.tnumWidth s.tnumA s.tnumB
  unfold VeriStepFabric.ebpfRegAdmit at h5
  obtain ⟨he123, _⟩ := bool_and_elim h5
  obtain ⟨he12, _⟩ := bool_and_elim he123
  obtain ⟨he1, _⟩ := bool_and_elim he12
  have hEbpfDisj := (VeriStepFabric.tnumIntersectsInterval_sound _ _ _ _ _ he1).1
  have hTide := ProofChainRSI.tidesand_admit_within_capacity s.tidesand h6
  have hRoll := ProofChainRSI.tidesand_rollback_restores_headroom s.tidesand h7
  exact ⟨hCapEq, bool_not_elim hw, bool_not_elim hp, hTnumAdd, hEbpfDisj,
         hTide.2.1, hTide.2.2.2, hRoll.1⟩

/-! ### Pillar 2 (Cryptography): MLS Zombie-Free PCS + Keyhive Revocation + KoalaBear GKR + Secret Refresh (W91-2) -/

structure GrandCryptoState where
  treeKem : CertiTreeOS.TreeKemCommit
  keyhive : KeyTileFabric.KeyhiveCgkaState
  gkr : ProofChainRSI.GkrSmtClaim
  oldSecret : Nat
  refreshDelta : Nat
  qMod : Nat
  refreshedSecret : Nat
  deriving DecidableEq, Repr

def grandCryptoAdmit (c : GrandCryptoState) : Bool :=
  CertiTreeOS.treeKemAdmit c.treeKem &&
  KeyTileFabric.keyhiveCgkaAdmit c.keyhive &&
  ProofChainRSI.gkrSmtAdmit c.gkr &&
  Nat.blt 1 c.qMod &&
  Nat.blt 0 (c.refreshDelta % c.qMod) &&
  Nat.beq c.refreshedSecret (PeerLeadFabric.refreshSecretMod c.oldSecret c.refreshDelta c.qMod)

theorem grand_crypto_pcs_safety (c : GrandCryptoState) (h : grandCryptoAdmit c = true) :
    c.treeKem.epochNext = c.treeKem.epoch + 1 ∧
    c.treeKem.regrownZombies = 0 ∧
    c.treeKem.oldKeyErased = true ∧
    c.treeKem.newSecret ≠ c.treeKem.oldSecret ∧
    KeyTileFabric.isRevokedTrans c.keyhive.revokedPeers c.keyhive.delegationEdges
      c.keyhive.revClosureFuel c.keyhive.peerId = false ∧
    c.keyhive.oldEpochKeyZeroized = true ∧
    c.keyhive.retainedOldKeys = 0 ∧
    c.gkr.chainCheck = true ∧
    (c.gkr.sOut + c.gkr.layerWireBudget) * c.gkr.securityFactor < ProofChainRSI.koalaBearExt4 ∧
    1 < c.qMod ∧
    0 < c.refreshDelta % c.qMod ∧
    c.refreshedSecret = PeerLeadFabric.refreshSecretMod c.oldSecret c.refreshDelta c.qMod := by
  unfold grandCryptoAdmit at h
  obtain ⟨h12345, h6⟩ := bool_and_elim h
  obtain ⟨h1234, h5⟩ := bool_and_elim h12345
  obtain ⟨h123, h4⟩ := bool_and_elim h1234
  obtain ⟨h12, h3⟩ := bool_and_elim h123
  obtain ⟨h1, h2⟩ := bool_and_elim h12
  have hKem := CertiTreeOS.treeKemAdmit_sound c.treeKem h1
  have hKh := KeyTileFabric.keyhiveCgkaAdmit_sound c.keyhive h2
  have hGkr := ProofChainRSI.gkr_soundness_admit_sound c.gkr h3
  exact ⟨hKem.2.2.1, hKem.2.2.2.2.2.2.2.1, hKem.2.2.2.2.2.2.1, hKem.2.2.2.2.2.1,
         hKh.1, hKh.2.2.2.2.2.2.2.1, hKh.2.2.2.2.2.2.2.2,
         hGkr.1, hGkr.2.2.2,
         Nat.le_of_ble_eq_true h4, Nat.le_of_ble_eq_true h5, Nat.eq_of_beq_eq_true h6⟩

/-! ### Pillar 3 (Decentralized): 3f+1 BFT Honest Quorum + Anti-Echo 2*det + ProofLedger Gate (W91-3) -/

structure GrandDecentralizedState where
  nNodes : Nat
  fByz : Nat
  q1 : Nat
  q2 : Nat
  c00 : Int
  c01 : Int
  c10 : Int
  c11 : Int
  merkle : ProofLedger.MerkleCheckpointWitness
  ledgerGate : ProofLedger.QedLeafReleaseCase
  deriving DecidableEq, Repr

def grandDecentralizedAdmit (d : GrandDecentralizedState) : Bool :=
  Nat.beq d.nNodes (3 * d.fByz + 1) &&
  Nat.ble (2 * d.fByz + 1) d.q1 &&
  Nat.ble (2 * d.fByz + 1) d.q2 &&
  PeerLeadFabric.intPosBool (PeerLeadFabric.caSurplusRaw d.c00 d.c01 d.c10 d.c11) &&
  ProofLedger.merkleCheckpointAdmit d.merkle &&
  ProofLedger.gateOutcomeEq (ProofLedger.evalReleaseGate d.ledgerGate) .passed

theorem grand_decentralized_bft_anti_echo_safety (d : GrandDecentralizedState)
    (h : grandDecentralizedAdmit d = true) :
    1 ≤ PeerLeadFabric.honestQuorumOverlap d.q1 d.q2 d.nNodes d.fByz ∧
    (0 : Int) < PeerLeadFabric.caSurplusDet d.c00 d.c01 d.c10 d.c11 ∧
    d.merkle.prevTreeSize ≤ d.merkle.currTreeSize ∧
    ProofLedger.evalReleaseGate d.ledgerGate = .passed := by
  unfold grandDecentralizedAdmit at h
  obtain ⟨h12345, h6⟩ := bool_and_elim h
  obtain ⟨h1234, h5⟩ := bool_and_elim h12345
  obtain ⟨h123, h4⟩ := bool_and_elim h1234
  obtain ⟨h12, h3⟩ := bool_and_elim h123
  obtain ⟨h1, h2⟩ := bool_and_elim h12
  have hOv := PeerLeadFabric.honestQuorumOverlap_ge_one d.q1 d.q2 d.nNodes d.fByz
    (Nat.eq_of_beq_eq_true h1) (Nat.le_of_ble_eq_true h2) (Nat.le_of_ble_eq_true h3)
  have hRaw := PeerLeadFabric.intPosBool_sound _ h4
  have hDet : (0 : Int) < PeerLeadFabric.caSurplusDet d.c00 d.c01 d.c10 d.c11 := by
    rw [← PeerLeadFabric.caSurplus_eq_two_det]
    exact hRaw
  have hMono := ProofLedger.merkle_consistency_monotonic_prefix d.merkle h5
  have hGate := gateOutcome_eq_passed_of_eq _ h6
  exact ⟨hOv, hDet, hMono.1, hGate⟩

/-! ### Pillar 4 (Learning): Anytime-Valid E-Process + PESCO-RSI SAFFRON + VeriEpoch RLVR (W91-4) -/

structure GrandLearningState where
  eproc : CertiTreeOS.EProcessStep
  pesco : ProofChainRSI.PescoGateState
  rlvr : VeriEpoch.RlvrEProcessState

def grandLearningAdmit (l : GrandLearningState) : Bool :=
  CertiTreeOS.eProcessAdmit l.eproc &&
  ProofChainRSI.pescoAdmit l.pesco &&
  VeriEpoch.rlvrEProcessAdmit l.rlvr

theorem grand_learning_eprocess_pesco_safety (l : GrandLearningState)
    (h : grandLearningAdmit l = true) :
    l.eproc.kernelReceiptOk = true ∧
    RatQ.le l.eproc.thresholdInvAlpha (CertiTreeOS.eProcessCredit l.eproc) ∧
    ProofChainRSI.saffronNextWealth l.pesco + l.pesco.alphaSpend =
      l.pesco.wealthCur + l.pesco.rejectGain ∧
    l.pesco.baseCompAccBp ≤ l.pesco.compAccBp ∧
    l.pesco.truncBp ≤ l.pesco.maxTruncBp ∧
    l.rlvr.mutantKilled = true ∧
    l.rlvr.kernel6Clean = true ∧
    l.rlvr.scale * l.rlvr.invAlpha ≤ VeriEpoch.rlvrWealthNext l.rlvr := by
  unfold grandLearningAdmit at h
  obtain ⟨h12, h3⟩ := bool_and_elim h
  obtain ⟨h1, h2⟩ := bool_and_elim h12
  have hEp := CertiTreeOS.eProcessAdmit_sound l.eproc h1
  have hPes := ProofChainRSI.pesco_admit_sound l.pesco h2
  have hSaf := ProofChainRSI.pesco_saffron_wealth_conservation l.pesco h2
  have hRlvr := VeriEpoch.rlvr_admit_implies_verified_threshold l.rlvr h3
  exact ⟨hEp.1, hEp.2.2.2.2.2.2, hSaf, hPes.2.2.2.2.1, hPes.2.2.2.2.2.1,
         hRlvr.2.1, hRlvr.2.2.1, hRlvr.2.2.2.2.2⟩

/-! ### Pillar 5 (Teaching): Sweller-Kalyuga Expertise Reversal + Mazur PLTL Commit-Before-Reveal + Non-Echo Det (W91-5) -/

structure GrandTeachingState where
  fading : CertiTreeOS.AdaptiveFadingCheck
  audit : ProofChainRSI.SpecAuditState
  zpd : VeriEpoch.TeachingZpdState
  c00 : Int
  c01 : Int
  c10 : Int
  c11 : Int
  deriving DecidableEq, Repr

def grandTeachingAdmit (t : GrandTeachingState) : Bool :=
  CertiTreeOS.adaptiveFadingAdmit t.fading &&
  ProofChainRSI.specAuditAdmit t.audit &&
  VeriEpoch.teachingZpdAdmit t.zpd &&
  PeerLeadFabric.intPosBool (PeerLeadFabric.caSurplusRaw t.c00 t.c01 t.c10 t.c11)

theorem grand_teaching_sweller_pltl_safety (t : GrandTeachingState)
    (h : grandTeachingAdmit t = true) :
    t.fading.expertS10 < t.fading.noviceS10 ∧
    CertiTreeOS.cltTransfer1000 t.fading.noviceE10 0 <
      CertiTreeOS.cltTransfer1000 t.fading.noviceE10 t.fading.noviceS10 ∧
    CertiTreeOS.cltTransfer1000 t.fading.expertE10 10 <
      CertiTreeOS.cltTransfer1000 t.fading.expertE10 t.fading.expertS10 ∧
    t.audit.commitRound < t.audit.revealRound ∧
    t.audit.mutantCaught = true ∧
    t.audit.smuggledCount = 0 ∧
    ProofChainRSI.specAuditMasteryGain t.audit ≤ t.audit.maxGain ∧
    VeriEpoch.missingPrereqMask t.zpd = 0 ∧
    t.zpd.mutantRepaired = true ∧
    t.zpd.answerNotLeaked = true ∧
    (0 : Int) < PeerLeadFabric.caSurplusDet t.c00 t.c01 t.c10 t.c11 := by
  unfold grandTeachingAdmit at h
  obtain ⟨h123, h4⟩ := bool_and_elim h
  obtain ⟨h12, h3⟩ := bool_and_elim h123
  obtain ⟨h1, h2⟩ := bool_and_elim h12
  have hFade := CertiTreeOS.adaptiveFadingAdmit_sound t.fading h1
  have hAud := ProofChainRSI.spec_audit_admit_sound t.audit h2
  have hClamp := ProofChainRSI.spec_audit_mastery_clamped t.audit
  have hZpd := VeriEpoch.teaching_admit_implies_prereq_and_zpd t.zpd h3
  have hRaw := PeerLeadFabric.intPosBool_sound _ h4
  have hDet : (0 : Int) < PeerLeadFabric.caSurplusDet t.c00 t.c01 t.c10 t.c11 := by
    rw [← PeerLeadFabric.caSurplus_eq_two_det]
    exact hRaw
  exact ⟨hFade.2.1, hFade.2.2.1, hFade.2.2.2,
         hAud.2.1, hAud.2.2.1, hAud.2.2.2, hClamp,
         hZpd.2.1, hZpd.2.2.2.2.1, hZpd.2.2.2.2.2, hDet⟩

/-! ### Pillar 6 (Open Source): Dual-TCB <= 5% Ex-Vendor + Kernel #6 Zero-Smuggle + TUF Anti-Rollback (W91-6) -/

structure GrandOpenSourceState where
  tufSlsa : CertiTreeOS.TufSlsaGate
  slsa : ProofChainRSI.SlsaProofClosure
  kernel6 : TrustedClosure.QedLeafInputs
  execLedger : ProofLedger.ExecBoundaryLedger
  deriving DecidableEq, Repr

def grandOpenSourceAdmit (o : GrandOpenSourceState) : Bool :=
  CertiTreeOS.tufSlsaAdmit o.tufSlsa &&
  ProofChainRSI.slsaProofAdmit o.slsa &&
  TrustedClosure.evalQedLeafGate o.kernel6 &&
  ProofLedger.execLedgerOk o.execLedger

theorem grand_opensource_tuf_kernel6_safety (o : GrandOpenSourceState)
    (h : grandOpenSourceAdmit o = true) :
    o.tufSlsa.prevVersion < o.tufSlsa.newVersion ∧
    o.tufSlsa.nowTs < o.tufSlsa.expiresTs ∧
    o.tufSlsa.tier1Loc * 20 ≤ o.tufSlsa.totalExVendorLoc ∧
    o.slsa.tier1Loc * 20 ≤ o.slsa.projLoc ∧
    o.kernel6.smuggledCount = 0 ∧
    o.kernel6.forbiddenAxioms = 0 ∧
    o.kernel6.axiomStubs = 0 ∧
    o.execLedger.unpermittedImplementedBy = 0 ∧
    o.execLedger.unpermittedExtern = 0 ∧
    o.execLedger.unpermittedUnsafe = 0 ∧
    o.execLedger.unpermittedPartial = 0 ∧
    o.execLedger.unpermittedInitialize = 0 := by
  unfold grandOpenSourceAdmit at h
  obtain ⟨h123, h4⟩ := bool_and_elim h
  obtain ⟨h12, h3⟩ := bool_and_elim h123
  obtain ⟨h1, h2⟩ := bool_and_elim h12
  have hTuf := CertiTreeOS.tufSlsaAdmit_sound o.tufSlsa h1
  have hSlsa := ProofChainRSI.slsa_proof_admit_sound o.slsa h2
  have hK6 := TrustedClosure.evalQedLeafGate_sound o.kernel6 h3
  have hEx := ProofLedger.execLedgerOk_sound o.execLedger h4
  exact ⟨hTuf.2.2.2.1, hTuf.2.2.2.2.1, hTuf.2.2.2.2.2.2.2.2.2, hSlsa.2.2.2.2,
         hK6.2.2.2.2.2.2.1, hK6.2.2.2.2.2.1, hK6.2.2.2.1,
         hEx.1, hEx.2.1, hEx.2.2.1, hEx.2.2.2.1, hEx.2.2.2.2⟩

/-! ### Grand Six-Pillar Capstone Composition & Single-Pillar Breach Rejection (W91-7) -/

structure GrandSixPillarBundle where
  os : GrandOSState
  crypto : GrandCryptoState
  decentralized : GrandDecentralizedState
  learning : GrandLearningState
  teaching : GrandTeachingState
  openSource : GrandOpenSourceState

def grandSixPillarAdmit (b : GrandSixPillarBundle) : Bool :=
  grandOSAdmit b.os &&
  grandCryptoAdmit b.crypto &&
  grandDecentralizedAdmit b.decentralized &&
  grandLearningAdmit b.learning &&
  grandTeachingAdmit b.teaching &&
  grandOpenSourceAdmit b.openSource

theorem grand_six_pillar_unified_admission_sound (b : GrandSixPillarBundle)
    (h : grandSixPillarAdmit b = true) :
    (b.os.effectiveCap.writeHost = false ∧ b.os.effectiveCap.privEsc = false ∧
     CertiTreeOS.tnumValid b.os.tnumWidth
       (CertiTreeOS.tnumAdd b.os.tnumWidth b.os.tnumA b.os.tnumB) = true ∧
     b.os.tidesand.activeLoad + b.os.tidesand.reqLoad ≤ b.os.tidesand.hostCap) ∧
    (b.crypto.treeKem.regrownZombies = 0 ∧
     KeyTileFabric.isRevokedTrans b.crypto.keyhive.revokedPeers b.crypto.keyhive.delegationEdges
       b.crypto.keyhive.revClosureFuel b.crypto.keyhive.peerId = false ∧
     (b.crypto.gkr.sOut + b.crypto.gkr.layerWireBudget) * b.crypto.gkr.securityFactor <
       ProofChainRSI.koalaBearExt4 ∧
     b.crypto.refreshedSecret =
       PeerLeadFabric.refreshSecretMod b.crypto.oldSecret b.crypto.refreshDelta b.crypto.qMod) ∧
    (1 ≤ PeerLeadFabric.honestQuorumOverlap b.decentralized.q1 b.decentralized.q2
       b.decentralized.nNodes b.decentralized.fByz ∧
     (0 : Int) < PeerLeadFabric.caSurplusDet b.decentralized.c00 b.decentralized.c01
       b.decentralized.c10 b.decentralized.c11 ∧
     ProofLedger.evalReleaseGate b.decentralized.ledgerGate = .passed) ∧
    (b.learning.eproc.kernelReceiptOk = true ∧
     ProofChainRSI.saffronNextWealth b.learning.pesco + b.learning.pesco.alphaSpend =
       b.learning.pesco.wealthCur + b.learning.pesco.rejectGain ∧
     b.learning.rlvr.mutantKilled = true) ∧
    (b.teaching.fading.expertS10 < b.teaching.fading.noviceS10 ∧
     b.teaching.audit.commitRound < b.teaching.audit.revealRound ∧
     b.teaching.zpd.answerNotLeaked = true ∧
     (0 : Int) < PeerLeadFabric.caSurplusDet b.teaching.c00 b.teaching.c01
       b.teaching.c10 b.teaching.c11) ∧
    (b.openSource.tufSlsa.prevVersion < b.openSource.tufSlsa.newVersion ∧
     b.openSource.tufSlsa.tier1Loc * 20 ≤ b.openSource.tufSlsa.totalExVendorLoc ∧
     b.openSource.kernel6.smuggledCount = 0 ∧
     b.openSource.kernel6.forbiddenAxioms = 0 ∧
     b.openSource.execLedger.unpermittedImplementedBy = 0) := by
  unfold grandSixPillarAdmit at h
  obtain ⟨h12345, h6⟩ := bool_and_elim h
  obtain ⟨h1234, h5⟩ := bool_and_elim h12345
  obtain ⟨h123, h4⟩ := bool_and_elim h1234
  obtain ⟨h12, h3⟩ := bool_and_elim h123
  obtain ⟨h1, h2⟩ := bool_and_elim h12
  have hos := grand_os_safety b.os h1
  have hcr := grand_crypto_pcs_safety b.crypto h2
  have hde := grand_decentralized_bft_anti_echo_safety b.decentralized h3
  have hle := grand_learning_eprocess_pesco_safety b.learning h4
  have hte := grand_teaching_sweller_pltl_safety b.teaching h5
  have hosrc := grand_opensource_tuf_kernel6_safety b.openSource h6
  exact ⟨⟨hos.2.1, hos.2.2.1, hos.2.2.2.1, hos.2.2.2.2.2.1⟩,
         ⟨hcr.2.1, hcr.2.2.2.2.1, hcr.2.2.2.2.2.2.2.2.1, hcr.2.2.2.2.2.2.2.2.2.2.2⟩,
         ⟨hde.1, hde.2.1, hde.2.2.2⟩,
         ⟨hle.1, hle.2.2.1, hle.2.2.2.2.2.1⟩,
         ⟨hte.1, hte.2.2.2.1, hte.2.2.2.2.2.2.2.2.2.1, hte.2.2.2.2.2.2.2.2.2.2⟩,
         ⟨hosrc.1, hosrc.2.2.1, hosrc.2.2.2.2.1, hosrc.2.2.2.2.2.1, hosrc.2.2.2.2.2.2.2.1⟩⟩

/-! ### Six Single-Pillar Breach Rejection Theorems -/

theorem grand_rejects_os_breach (b : GrandSixPillarBundle) (h : grandOSAdmit b.os = false) :
    grandSixPillarAdmit b = false := by
  unfold grandSixPillarAdmit
  rw [h]
  rfl

theorem grand_rejects_crypto_breach (b : GrandSixPillarBundle) (h : grandCryptoAdmit b.crypto = false) :
    grandSixPillarAdmit b = false := by
  unfold grandSixPillarAdmit
  rw [h, bool_and_false_right]
  rfl

theorem grand_rejects_decentralized_breach (b : GrandSixPillarBundle)
    (h : grandDecentralizedAdmit b.decentralized = false) :
    grandSixPillarAdmit b = false := by
  unfold grandSixPillarAdmit
  rw [h, bool_and_false_right]
  rfl

theorem grand_rejects_learning_breach (b : GrandSixPillarBundle)
    (h : grandLearningAdmit b.learning = false) :
    grandSixPillarAdmit b = false := by
  unfold grandSixPillarAdmit
  rw [h, bool_and_false_right]
  rfl

theorem grand_rejects_teaching_breach (b : GrandSixPillarBundle)
    (h : grandTeachingAdmit b.teaching = false) :
    grandSixPillarAdmit b = false := by
  unfold grandSixPillarAdmit
  rw [h, bool_and_false_right]
  rfl

theorem grand_rejects_opensource_breach (b : GrandSixPillarBundle)
    (h : grandOpenSourceAdmit b.openSource = false) :
    grandSixPillarAdmit b = false := by
  unfold grandSixPillarAdmit
  rw [h, bool_and_false_right]

/-! ### Targeted Cross-Pillar Adversarial Rejection Theorems -/

theorem grand_rejects_host_write_escape (b : GrandSixPillarBundle)
    (h : b.os.effectiveCap.writeHost = true) :
    grandSixPillarAdmit b = false := by
  apply grand_rejects_os_breach
  unfold grandOSAdmit PeerLeadFabric.peerCapSafe
  rw [h]
  change (PeerLeadFabric.peerCapEq b.os.effectiveCap
            (PeerLeadFabric.attenuateCap b.os.parentCap b.os.policyCap) &&
          (false && !b.os.effectiveCap.privEsc) &&
          CertiTreeOS.tnumValid b.os.tnumWidth b.os.tnumA &&
          CertiTreeOS.tnumValid b.os.tnumWidth b.os.tnumB &&
          VeriStepFabric.ebpfRegAdmit b.os.ebpf &&
          ProofChainRSI.tidesandAdmit b.os.tidesand &&
          ProofChainRSI.tidesandRollbackOk b.os.tidesand) = false
  rw [Bool.false_and, bool_and_false_right]
  rfl

theorem grand_rejects_zombie_regrowth (b : GrandSixPillarBundle)
    (h : 0 < b.crypto.treeKem.regrownZombies) :
    grandSixPillarAdmit b = false := by
  apply grand_rejects_crypto_breach
  unfold grandCryptoAdmit
  rw [CertiTreeOS.treeKemAdmit_rejects_zombie_regrowth b.crypto.treeKem h]
  rfl

theorem grand_rejects_const_echo_peer (b : GrandSixPillarBundle)
    (hc00 : b.decentralized.c00 = 0) (hc01 : b.decentralized.c01 = 0) :
    grandSixPillarAdmit b = false := by
  apply grand_rejects_decentralized_breach
  unfold grandDecentralizedAdmit
  rw [hc00, hc01, PeerLeadFabric.caSurplus_const_echo_zero]
  change (Nat.beq b.decentralized.nNodes (3 * b.decentralized.fByz + 1) &&
          Nat.ble (2 * b.decentralized.fByz + 1) b.decentralized.q1 &&
          Nat.ble (2 * b.decentralized.fByz + 1) b.decentralized.q2 &&
          false &&
          ProofLedger.merkleCheckpointAdmit b.decentralized.merkle &&
          ProofLedger.gateOutcomeEq (ProofLedger.evalReleaseGate b.decentralized.ledgerGate) .passed) = false
  rw [bool_and_false_right]
  rfl

theorem grand_rejects_rlvr_unkilled_mutant (b : GrandSixPillarBundle)
    (h : b.learning.rlvr.mutantKilled = false) :
    grandSixPillarAdmit b = false := by
  cases hAdm : grandSixPillarAdmit b with
  | false => rfl
  | true =>
    have hSound := grand_six_pillar_unified_admission_sound b hAdm
    have hKill := hSound.2.2.2.1.2.2
    rw [h] at hKill
    cases hKill

theorem grand_rejects_static_teaching_policy (b : GrandSixPillarBundle)
    (h : b.teaching.fading.noviceS10 ≤ b.teaching.fading.expertS10) :
    grandSixPillarAdmit b = false := by
  cases hAdm : grandSixPillarAdmit b with
  | false => rfl
  | true =>
    have hSound := grand_six_pillar_unified_admission_sound b hAdm
    exact False.elim (Int.not_lt.mpr h hSound.2.2.2.2.1.1)

theorem grand_rejects_kernel6_smuggle (b : GrandSixPillarBundle)
    (h : 1 ≤ b.openSource.kernel6.smuggledCount) :
    grandSixPillarAdmit b = false := by
  apply grand_rejects_opensource_breach
  unfold grandOpenSourceAdmit
  rw [TrustedClosure.evalQedLeafGate_rejects_smuggle b.openSource.kernel6 h, bool_and_false_right]
  rfl

theorem grand_rejects_tuf_rollback (b : GrandSixPillarBundle)
    (h : b.openSource.tufSlsa.newVersion ≤ b.openSource.tufSlsa.prevVersion) :
    grandSixPillarAdmit b = false := by
  apply grand_rejects_opensource_breach
  unfold grandOpenSourceAdmit
  rw [CertiTreeOS.tufSlsaAdmit_rejects_rollback b.openSource.tufSlsa h]
  rfl

/-! ### Canonical Valid Witness Builder & Zero-Axiom End-to-End Concrete Witness -/

def canonicalGrandOS : GrandOSState :=
  let parent : PeerLeadFabric.PeerCap :=
    { readSpec := true, execVerify := true, proposeClaim := true,
      delegateCap := true, writeHost := true, privEsc := false }
  { parentCap := parent
    policyCap := PeerLeadFabric.safePeerPolicy
    effectiveCap := PeerLeadFabric.attenuateCap parent PeerLeadFabric.safePeerPolicy
    tnumWidth := 8
    tnumA := ⟨4, 1⟩
    tnumB := ⟨2, 0⟩
    ebpf := { width := 8, tnumV := 9, tnumM := 130, lo := 130, hi := 138,
              i64Cnt := 2, subPerI64 := 3, i32Cnt := 2 }
    tidesand := { activeLoad := 4, reqLoad := 3, hostCap := 8, allocLoad := 3,
                  offloadedDigest := 42, restoredDigest := 42, evictedLoad := 1 } }

def canonicalGrandCrypto : GrandCryptoState :=
  { treeKem := { nLeaves := 4, treeNodes := 7, epoch := 10, epochNext := 11,
                 depth := 2, refreshedNodes := 3, oldSecret := 1001, newSecret := 2002,
                 oldKeyErased := true, regrownZombies := 0, msgRejected := true,
                 genBefore := 5, genAfter := 5, dhHighBitZero := true, dhNonZero := true }
    keyhive := { peerId := 3, revokedPeers := [7], delegationEdges := [(1, 2), (2, 3), (7, 8)],
                 revClosureFuel := 3, parentCap := .admin, attenuationCap := .edit,
                 grantedCap := .edit, requiredCap := .read, prevEpoch := 4, currEpoch := 5,
                 revokedMemberRemoved := true, freshEntropyInjected := true,
                 oldEpochKeyZeroized := true, retainedOldKeys := 0 }
    gkr := { sOut := 8, layerWireBudget := 64, securityFactor := 1024,
             chainCheck := true, poseidonSubcircuitOk := true }
    oldSecret := 42
    refreshDelta := 19
    qMod := 97
    refreshedSecret := 61 }

def canonicalGrandDecentralized : GrandDecentralizedState :=
  { nNodes := 7
    fByz := 2
    q1 := 5
    q2 := 5
    c00 := 8
    c01 := 2
    c10 := 1
    c11 := 9
    merkle := { prevTreeSize := 64, currTreeSize := 96, witnessTotalN := 5, quorumK := 4,
                byzantineB := 1, sigsViewA := 4, sigsViewB := 4, prefixProofValid := true }
    ledgerGate := { envOk := true, allReqAcc := true, logicalAxiomsOk := true,
                    execLedger := { unpermittedImplementedBy := 0, unpermittedExtern := 0,
                                    unpermittedUnsafe := 0, unpermittedPartial := 0,
                                    unpermittedInitialize := 0 },
                    attrReject := false, disagree := false, advisorPassed := false } }

def canonicalGrandLearning : GrandLearningState :=
  { eproc := { wealth := RatQ.mkQ 10 1, lam := RatQ.mkQ 1 2, p0 := RatQ.mkQ 1 2,
               passOutcome := true, kernelReceiptOk := true, thresholdInvAlpha := RatQ.mkQ 12 1 }
    pesco := { ring0DigestPre := 777, ring0DigestPost := 777,
               exposuresPre := 0, exposuresPost := 1,
               wealthCur := 500, alphaSpend := 50, rejectGain := 100,
               compAccBp := 8200, baseCompAccBp := 7000,
               truncBp := 200, maxTruncBp := 500,
               regressions := 1, rescues := 4 }
    rlvr := { verifierBacked := true, mutantKilled := true, kernel6Clean := true,
              scale := 1000000, invAlpha := 20, wealthPrev := 10000000, rawEValue := 5000000 } }

def canonicalGrandTeaching : GrandTeachingState :=
  { fading := { noviceE10 := 0, expertE10 := 10, noviceS10 := 10, expertS10 := 0 }
    audit := { nonVacuityWitness := true, commitRound := 1, revealRound := 2,
               mutantCaught := true, smuggledCount := 0, rawGain := 50, maxGain := 100 }
    zpd := { dagAcyclic := true, prereqMask := 7, masteredMask := 7,
             learnerTheta := 500, itemDifficulty := 510, zpdHalfWidth := 50,
             mutantRepaired := true, answerNotLeaked := true }
    c00 := 9
    c01 := 1
    c10 := 2
    c11 := 8 }

def canonicalGrandOpenSource : GrandOpenSourceState :=
  { tufSlsa := { tufSigs := 3, threshold := 2, prevVersion := 290, newVersion := 300,
                 nowTs := 1700000000, expiresTs := 1700086400, slsaDigestMatch := true,
                 smuggled := 0, forbiddenAxioms := 0, tier1Loc := 10, totalExVendorLoc := 400 }
    slsa := { slsaPinned := true, smuggledCount := 0, forbiddenAxioms := 0,
              tier1Loc := 10, projLoc := 250 }
    kernel6 := ⟨300, 300, 0, 0, 0, 0, 0, 12, 100, 1, 1⟩
    execLedger := { unpermittedImplementedBy := 0, unpermittedExtern := 0,
                    unpermittedUnsafe := 0, unpermittedPartial := 0,
                    unpermittedInitialize := 0 } }

def canonicalGrandBundle : GrandSixPillarBundle :=
  { os := canonicalGrandOS
    crypto := canonicalGrandCrypto
    decentralized := canonicalGrandDecentralized
    learning := canonicalGrandLearning
    teaching := canonicalGrandTeaching
    openSource := canonicalGrandOpenSource }

theorem grand_unification_concrete_witness :
    grandSixPillarAdmit canonicalGrandBundle = true ∧
    grandSixPillarAdmit { canonicalGrandBundle with
      os := { canonicalGrandOS with
        effectiveCap := { canonicalGrandOS.effectiveCap with writeHost := true } } } = false ∧
    grandSixPillarAdmit { canonicalGrandBundle with
      crypto := { canonicalGrandCrypto with
        treeKem := { canonicalGrandCrypto.treeKem with regrownZombies := 1 } } } = false ∧
    grandSixPillarAdmit { canonicalGrandBundle with
      decentralized := { canonicalGrandDecentralized with c00 := 0, c01 := 0 } } = false ∧
    grandSixPillarAdmit { canonicalGrandBundle with
      learning := { canonicalGrandLearning with
        rlvr := { canonicalGrandLearning.rlvr with mutantKilled := false } } } = false ∧
    grandSixPillarAdmit { canonicalGrandBundle with
      teaching := { canonicalGrandTeaching with
        fading := { canonicalGrandTeaching.fading with expertS10 := 10 } } } = false ∧
    grandSixPillarAdmit { canonicalGrandBundle with
      openSource := { canonicalGrandOpenSource with
        kernel6 := ⟨300, 300, 0, 0, 0, 0, 1, 12, 100, 1, 1⟩ } } = false :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end ConstellationCore.GrandUnification
