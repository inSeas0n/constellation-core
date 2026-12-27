-- Negative Control 78: KoalaBear GKR SMT MUST reject dropped chain constraint (`chainCheck := false`).
import ConstellationCore.ProofChainRSI

open ConstellationCore.ProofChainRSI

theorem neg_78_gkr_drop_chain_admitted :
    gkrSmtAdmit
      { sOut := 8, layerWireBudget := 64, securityFactor := 1024,
        chainCheck := false, poseidonSubcircuitOk := true } = true := by
  decide
