/-
  ReplayBench 05 (Consumer using ConstellationCore.CryptoPrim):
  Proves checked UInt64 non-overflow, 2-limb radix-2^64 addition, and NIST SHA-256 commitment.
-/
import ConstellationCore.CryptoPrim

namespace ReplayBench.Bench05

open ConstellationCore.CryptoPrim

theorem consumer_crypto_commit (a b : UInt64) (h : addNoOverflowU64 a b = true)
    (lo1 hi1 lo2 hi2 : Nat) :
    (a + b).toNat = a.toNat + b.toNat ∧
    limbVal2 POW64 (limbAdd2 POW64 lo1 hi1 lo2 hi2).1 (limbAdd2 POW64 lo1 hi1 lo2 hi2).2 =
      limbVal2 POW64 lo1 hi1 + limbVal2 POW64 lo2 hi2 ∧
    sha256Bytes nistAbcBytes = nistAbcDigest :=
  ⟨addNoOverflowU64_sound a b h, limbVal2_u64_add lo1 hi1 lo2 hi2, sha256_abc_nist⟩

end ReplayBench.Bench05
