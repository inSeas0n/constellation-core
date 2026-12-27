/-
  Negative Control 57: Refutes a 1-bit corrupted intermediate state `H^(1)` after
  NIST FIPS 180-4 448-bit block-0 compression (`0x85e655d6` mutated to `0x85e655d7`).
  Must exit rc = 1 on genuine Lean kernel refutation.
-/
import ConstellationCore.CryptoPrim

open ConstellationCore.CryptoPrim

private def corruptNist448Mid0 : Digest256 :=
  ⟨0x85e655d7, 0x417a1795, 0x3363376a, 0x624cde5c,
   0x76e09589, 0xcac5f811, 0xcc4b32c1, 0xf20e533a⟩

theorem neg_57_cryptoprim_nist448_corrupt_state :
    compressBlock sha256IV nist448Block0 = corruptNist448Mid0 := by
  rw [nist448_block0_compress_exact]
  decide
