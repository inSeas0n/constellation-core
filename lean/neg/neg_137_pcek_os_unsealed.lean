-- Negative Control 137: Pillar 53 OS Sandbox MUST reject unsealed memfd (missing F_SEAL_WRITE).
import ConstellationCore.ProofCarryingExecKernel

open ConstellationCore.ProofCarryingExecKernel

theorem neg_137_pcek_os_unsealed :
    osSandboxAdmit { canonicalPcekBundle.os with seals := 7 } = true := by
  decide
