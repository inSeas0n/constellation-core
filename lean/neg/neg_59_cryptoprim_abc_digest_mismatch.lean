/-
  Negative Control 59: Refutes a single-block compression digest mismatch where
  NIST `"abc"` block-0 compression is falsely claimed equal to `nistEmptyDigest`.
  Must exit rc = 1 on genuine Lean kernel refutation.
-/
import ConstellationCore.CryptoPrim

open ConstellationCore.CryptoPrim

theorem neg_59_cryptoprim_abc_digest_mismatch :
    compressBlock sha256IV nistAbcBlock0 = nistEmptyDigest := by
  rw [nist256_abc_block_compress_exact]
  decide
