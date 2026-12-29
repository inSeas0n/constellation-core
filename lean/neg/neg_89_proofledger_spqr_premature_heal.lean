-- Negative Control 89: SPQR PQ-PCS ratchet MUST reject premature healing when chunksVerified < chunksRequired.
import ConstellationCore.ProofLedger

open ConstellationCore.ProofLedger

theorem neg_89_proofledger_spqr_premature_heal :
    spqrPqPcsAdmit
      { epoch := 5
        chunksRequired := 4
        chunksVerified := 3
        transcriptBound := true
        freshKdfMixed := true
        classicalDhLeaked := true
        stateStolenAtEpoch := 4
        stolenRootKeyId := 101
        activeRootKeyId := 202 } = true := by
  decide
