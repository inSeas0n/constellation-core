-- Negative Control 143: Pillar 53 ed25519StrictAdmit MUST reject malleable scalar s >= ED25519_L.
import ConstellationCore.ProofCarryingExecKernel

open ConstellationCore.ProofCarryingExecKernel

theorem neg_143_pcek_ed25519_malleable_s :
    ed25519StrictAdmit ED25519_BY ED25519_L = true := by
  decide
