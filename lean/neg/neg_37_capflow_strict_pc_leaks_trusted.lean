/-
  Negative Control 37: Under strictPc untrusted pc, emitted events cannot appear in filterTrustedEvents.
-/
import ConstellationCore.CapFlow

open ConstellationCore.CapFlow

theorem neg_37_capflow_strict_pc_leaks_trusted :
    (filterTrustedEvents [⟨modeCap .strictPc (capUntrusted [true]) (capTrusted [true]), (1 : Nat)⟩]).length = 1 := by
  decide
