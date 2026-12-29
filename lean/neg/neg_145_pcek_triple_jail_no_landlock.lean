-- Negative Control 145: Pillar 53 OS Triple-Jail MUST reject missing Landlock FS restriction.
import ConstellationCore.ProofCarryingExecKernel

open ConstellationCore.ProofCarryingExecKernel

theorem neg_145_pcek_triple_jail_no_landlock :
    osTripleJailAdmit { canonicalPcekMaster.os with landlockFsRestricted := false } = true := by
  decide
