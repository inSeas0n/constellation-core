-- Negative Control 86: VeriFence MUST reject Spectre-STL store bypass when STL fence is skipped.
import ConstellationCore.VeriStack

open ConstellationCore.VeriStack

theorem neg_86_veristack_verifence_skip_stl :
    verifenceAdmit
      { untrustedIdx := 1029
        indexMask := 255
        arrayBound := 256
        maskedIdx := 5
        phtFenceInserted := true
        stlStoreBypassed := true
        stlFenceInserted := false
        secretTaintLeaked := false } = true := by
  decide
