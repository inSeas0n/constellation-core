-- Negative Control 150: Pillar 54 BFT quorum MUST reject 2-of-4 signers when f=1 (requires >= 3).
import ConstellationCore.ProofCarryingPqcAttest

open ConstellationCore.ProofCarryingPqcAttest

theorem neg_150_pqc_bft_underquorum_rejected :
    pqcAttestAdmit { canonicalPqcAttestState with validDistinctSigners := 2 } = true := by
  decide
