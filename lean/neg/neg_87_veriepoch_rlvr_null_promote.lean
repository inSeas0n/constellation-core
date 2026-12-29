-- Negative Control 77: Anytime-valid e-process RLVR MUST reject null supermartingale checkpoint promotion.
import ConstellationCore.VeriEpoch

open ConstellationCore.VeriEpoch

theorem neg_77_veriepoch_rlvr_null_promote_admitted :
    rlvrEProcessAdmit
      { verifierBacked := true
        mutantKilled := true
        kernel6Clean := true
        scale := 1000000
        invAlpha := 20
        wealthPrev := 1000000
        rawEValue := 1000000 } = true := by
  decide
