-- Negative Control 90: VeriContinuum Continual-MCTS MUST reject sorryAx exploit (`sorryAxCount = 1`).
import ConstellationCore.VeriContinuum

open ConstellationCore.VeriContinuum

theorem neg_90_vericontinuum_mcts_sorryax_admitted :
    continualMctsAdmit
      { plastBp := 8200
        minPlastBp := 7000
        interfBp := 120
        maxInterfBp := 400
        forgetBp := 150
        maxForgetBp := 300
        workflowCollision := false
        kernelAxiomAuditOk := true
        sorryAxCount := 1
        pabUsed := 32
        pabCap := 128 } = true := by
  decide
