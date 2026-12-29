-- Negative Control 76: QED_LEAF Dual-Ledger Gate MUST reject unpermitted @[implemented_by] even when advisor passes.
import ConstellationCore.ProofLedger

open ConstellationCore.ProofLedger

theorem neg_76_proofledger_exec_smuggle_admitted :
    evalReleaseGate
      { envOk := true
        allReqAcc := true
        logicalAxiomsOk := true
        execLedger :=
          { unpermittedImplementedBy := 1
            unpermittedExtern := 0
            unpermittedUnsafe := 0
            unpermittedPartial := 0
            unpermittedInitialize := 0 }
        attrReject := false
        disagree := false
        advisorPassed := true } = .passed := by
  decide
