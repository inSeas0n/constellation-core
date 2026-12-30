-- Negative Control 147: Pillar 54 KyberSlash zero-div gate MUST reject elfDivInstructions > 0.
import ConstellationCore.ProofCarryingPqcAttest

open ConstellationCore.ProofCarryingPqcAttest

theorem neg_147_pqc_kyberslash_div_rejected :
    pqcMasterBundleAdmit
      { canonicalPqcMasterBundle with
        attest := { canonicalPqcAttestState with elfDivInstructions := 1 } } = true := by
  decide
