/-
  Negative Control 17: Attempts to decode a truncated 3-byte buffer `[0x01, 0x02, 0x03]`
  via `ConstellationCore.WireJson.readBE32` as `some 66051`.
  Must exit rc = 1 on genuine Lean kernel refutation.
-/
import ConstellationCore

open ConstellationCore.WireJson

theorem neg_wirejson_be32_truncated :
    readBE32 [1, 2, 3] = some 66051 := by
  decide
