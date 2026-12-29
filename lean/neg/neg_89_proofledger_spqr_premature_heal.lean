-- Negative Control 77: SPQR PQ-PCS ratchet MUST reject premature healing when chunksVerified < chunksRequired.
import ConstellationCore.ProofLedger

open ConstellationCore.ProofLedger

theorem neg_77_proofledger_spqr_premature_heal_admitted :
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
