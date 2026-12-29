-- Negative Control 76: CoopProof rational VRF audit MUST reject under-audited cheater regime.
import ConstellationCore.CoopProof

open ConstellationCore.CoopProof

theorem neg_76_coopproof_under_audit_admitted :
    vrfAuditAdmit
      { pNum := 1
        pDen := 20
        reward := 10
        workCost := 6
        slashStake := 54
        domainTag := tagReceipt
        commitRound := 2
        revealRound := 5
        digestBound := true } = true := by
  decide
