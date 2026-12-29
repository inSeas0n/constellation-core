-- Negative Control: VeriWorldControl pqPcsTransitionAdmit MUST reject incomplete ML-KEM chunks
import ConstellationCore.VeriWorldControl

theorem neg_veriworld_pq_pcs_incomplete_chunks :
    ConstellationCore.VeriWorldControl.pqPcsTransitionAdmit
      { ConstellationCore.VeriWorldControl.canonicalBundle.crypto with chunksReceived := 2, chunksTotal := 4 } 8 = true := by
  decide
