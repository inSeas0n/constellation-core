/-
  Negative Control 07: Refutes a 1-bit mutated SHA-256 digest of NIST vector `"abc"`.
  Must exit rc = 1 on genuine Lean kernel refutation.
-/
import ConstellationCore

open ConstellationCore.CryptoPrim

private def mutatedAbcDigest : Digest256 :=
  { h0 := 0xba7816be, h1 := 0x8f01cfea, h2 := 0x414140de, h3 := 0x5dae2223,
    h4 := 0xb00361a3, h5 := 0x96177a9c, h6 := 0xb410ff61, h7 := 0xf20015ad }

theorem neg_sha256_bad_digest : sha256Bytes nistAbcBytes = mutatedAbcDigest := by
  rw [sha256_abc_nist]
  decide
