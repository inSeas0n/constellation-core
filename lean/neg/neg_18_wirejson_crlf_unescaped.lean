/-
  Negative Control 18: Attempts to certify an unescaped character list containing raw CR (`0x0D`)
  as `noRawCrLfChars = true`.
  Must exit rc = 1 on genuine Lean kernel refutation.
-/
import ConstellationCore

open ConstellationCore.WireJson

theorem neg_wirejson_crlf_unescaped :
    noRawCrLfChars ['o', 'k', '\r', 'x'] = true := by
  decide
