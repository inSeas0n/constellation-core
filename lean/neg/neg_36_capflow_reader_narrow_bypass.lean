/-
  Negative Control 36: CapFlow.capLeB must reject widening reader privileges (subset violation).
-/
import ConstellationCore.CapFlow

open ConstellationCore.CapFlow

theorem neg_36_capflow_reader_narrow_bypass :
    capLeB (capTrusted [true, false]) (capTrusted [true, true]) = true := by
  decide
