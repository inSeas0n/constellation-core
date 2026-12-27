-- Negative Control 77: LaTSEC NI-IA MUST reject partial signature whose norm exceeds B1.
import ConstellationCore.VeriStepFabric

open ConstellationCore.VeriStepFabric

theorem neg_77_latsec_norm_exceeded_admitted :
    latsecAdmit
      { aMat := 7, chal := 3, s1 := 2, s2 := -1, r1 := 5, r2 := 4,
        lam1 := 2, lam2 := -1, z1 := 11, z2 := 1, b1 := 10, lamL1 := 3,
        tCorrupt := 1, tUf := 2, tSig := 3, actSize := 4 } = true := by
  decide
