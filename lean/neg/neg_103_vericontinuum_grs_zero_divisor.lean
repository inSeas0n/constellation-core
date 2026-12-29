-- Negative Control 89: VeriContinuum Galois-Ring Folded RS MUST reject zero divisor (elemModP2 = 65537).
import ConstellationCore.VeriContinuum

open ConstellationCore.VeriContinuum

theorem neg_89_vericontinuum_grs_zero_divisor_admitted :
    galoisFoldedRsAdmit
      { elemModP2 := 65537
        foldParamS := 4
        dimK := 8
        blockLenN := 32
        errorsT := 0 } = true := by
  decide
