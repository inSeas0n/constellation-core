/-
  Negative Control 58: Refutes a false round-trace length claim for `nist448States0`
  (`nist448States0.length = 63` instead of the exact 64 SHA-256 rounds).
  Must exit rc = 1 on genuine Lean kernel refutation.
-/
import ConstellationCore.CryptoPrim

open ConstellationCore.CryptoPrim

theorem neg_58_cryptoprim_nist448_wrong_len :
    nist448States0.length = 63 := by
  decide
