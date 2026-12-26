/-
  Negative Control 35: CapFlow.policyAllows must reject untrusted capabilities even when readers match.
-/
import ConstellationCore.CapFlow

open ConstellationCore.CapFlow

theorem neg_35_capflow_untrusted_allowed :
    policyAllows (capUntrusted [true, true]) [true, false] = true := by
  decide
