-- Negative Control 71: QED_LEAF gate CANNOT admit an axiom-stubbed theorem or beta_kernel exceeding cap.
import ConstellationCore.TrustedClosure

open ConstellationCore.TrustedClosure

theorem neg_71_trusted_closure_axiom_stub_passes :
    evalQedLeafGate ⟨30, 30, 0, 1, 0, 0, 0, 10, 100, 1, 1⟩ = true ∨
    evalQedLeafGate ⟨30, 30, 0, 0, 0, 0, 0, 51, 100, 1, 2⟩ = true := by
  decide
