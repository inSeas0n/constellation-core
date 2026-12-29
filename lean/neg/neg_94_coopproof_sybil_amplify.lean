-- Negative Control 77: CoopProof Sybil split MUST NOT amplify net credit under positive stake fee.
import ConstellationCore.CoopProof

open ConstellationCore.CoopProof

theorem neg_77_coopproof_sybil_amplify_admitted :
    let p : PoolSchedule :=
      { nEff := 25
        tSerial := 3000
        tPar := 600000
        tOverhead := 15000
        work1 := 600
        work2 := 400
        earned1 := 600
        earned2 := 400
        stakeFee := 5
        isoWork := 1000
        cacheHits := 250
        taintedEntries := 0 }
    sybilNetSingle p < sybilNetSplit p := by
  decide
