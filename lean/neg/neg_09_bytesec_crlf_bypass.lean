/-
  Negative Control 09: Attempts to certify an HTTP header slice containing a raw CRLF
  injection (`[13, 10]`) as `noCrLfInject = true`.
  Must exit rc = 1 on genuine Lean kernel refutation.
-/
import ConstellationCore

open ConstellationCore.ByteSec

theorem neg_bytesec_crlf_bypass :
    noCrLfInject [72, 111, 115, 116, 58, 32, 111, 107, 13, 10, 88, 45, 69] = true := by
  decide
