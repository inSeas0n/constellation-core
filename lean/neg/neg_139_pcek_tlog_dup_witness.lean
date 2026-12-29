-- Negative Control 139: Pillar 53 C2SP TLog Quorum MUST reject duplicate witness signature.
import ConstellationCore.ProofCarryingExecKernel

open ConstellationCore.ProofCarryingExecKernel

theorem neg_139_pcek_tlog_dup_witness :
    tlogQuorumAdmit { canonicalPcekBundle.tlog with duplicateWitnessCount := 1 } = true := by
  decide
