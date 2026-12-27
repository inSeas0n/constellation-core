-- Negative Control 72: OS sandbox CANNOT admit a receipt with hostWrites > 0.
import ConstellationCore.ProofMesh

open ConstellationCore.ProofMesh

theorem neg_72_host_write_admitted :
    sandboxAdmit
      { parentRights := hermeticPolicy
        policyRights := hermeticPolicy
        effectiveRights := hermeticPolicy
        nnpEnabled := true
        seccompArchOk := true
        hostWrites := 1 } = true := by
  decide
