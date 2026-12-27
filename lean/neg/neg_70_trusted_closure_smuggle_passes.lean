-- Negative Control 70: QED_LEAF gate CANNOT admit a report with statement-closure smuggling > 0.
import ConstellationCore.TrustedClosure

open ConstellationCore.TrustedClosure

theorem neg_70_trusted_closure_smuggle_passes :
    evalQedLeafGate ⟨74, 74, 0, 0, 0, 0, 1, 172, 519, 1, 1⟩ = true := by
  decide
