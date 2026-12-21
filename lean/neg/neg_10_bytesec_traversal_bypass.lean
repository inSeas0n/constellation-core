/-
  Negative Control 10: Attempts to certify a path slice containing a `..` traversal segment
  (`"/srv/../etc"`) as `pathNormalizedSafe = true`.
  Must exit rc = 1 on genuine Lean kernel refutation.
-/
import ConstellationCore

open ConstellationCore.ByteSec

theorem neg_bytesec_traversal_bypass :
    pathNormalizedSafe [47, 115, 114, 118, 47, 46, 46, 47, 101, 116, 99] = true := by
  decide
