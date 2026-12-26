/-
  Negative Control 34: ByteSec.asciiLowerByte must fold uppercase 'A' (65) to 'a' (97), not 65.
-/
import ConstellationCore.ByteSec

open ConstellationCore.ByteSec

theorem neg_34_bytesec_ascii_lower_wrong :
    asciiLowerByte 65 = 65 := by
  decide
