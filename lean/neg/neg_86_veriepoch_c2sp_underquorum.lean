-- Negative Control 76: C2SP transparency log MUST reject under-quorum witness threshold (2t <= n + f).
import ConstellationCore.VeriEpoch

open ConstellationCore.VeriEpoch

theorem neg_76_veriepoch_c2sp_underquorum_admitted :
    c2spPeerDasAdmit
      { witnessCount := 4
        byzantineBound := 1
        quorumThreshold := 2
        cosigCount := 2
        leafPrefix := 0
        nodePrefix := 1
        prevTreeSize := 10
        nextTreeSize := 12
        consistencyValid := true
        dasDataCols := 64
        dasWithheldCols := 16
        dasSamples := 16
        dasMinSamples := 16 } = true := by
  decide
