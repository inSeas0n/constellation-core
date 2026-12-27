import ConstellationCore.BugCert

open ConstellationCore
open ConstellationCore.BugCert

-- NEG-50 (v2.3.0): Claiming an AntiGoodhartDualTcbSpec with `buggySafe = true` passes MUST fail.
theorem neg_50_bugcert_antigoodhart_buggy_safe :
    BugCert.antiGoodhartDualTcbOk ⟨true, true, true, true, true⟩ = true := by
  decide
