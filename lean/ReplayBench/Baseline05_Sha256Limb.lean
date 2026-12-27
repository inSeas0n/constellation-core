/-
  ReplayBench 05 Baseline (Inline Self-Contained Pure-Init, zero ConstellationCore import):
  Proves checked UInt64 non-overflow, 2-limb radix-2^64 addition, and SHA-256 K-table /
  primitive round-function verification inline without ConstellationCore.
-/

namespace ReplayBench.Baseline05

def POW64 : Nat := 18446744073709551616
def MOD32 : Nat := 4294967296

def addNoOverflowU64 (a b : UInt64) : Bool := decide (a.toNat + b.toNat < POW64)
def limbVal2 (radix lo hi : Nat) : Nat := lo + hi * radix
def limbAdd2 (radix lo1 hi1 lo2 hi2 : Nat) : Nat × Nat :=
  let s := lo1 + lo2
  (s % radix, hi1 + hi2 + s / radix)

def rotr32 (x n : Nat) : Nat :=
  let w := x % MOD32
  let k := n % 32
  (w / (2 ^ k)) + (w % (2 ^ k)) * (2 ^ (32 - k))

def xor3Nibble (x y z : Nat) : Nat :=
  let b0 := (x % 2 + y % 2 + z % 2) % 2
  let x1 := x / 2; let y1 := y / 2; let z1 := z / 2
  let b1 := (x1 % 2 + y1 % 2 + z1 % 2) % 2
  let x2 := x1 / 2; let y2 := y1 / 2; let z2 := z1 / 2
  let b2 := (x2 % 2 + y2 % 2 + z2 % 2) % 2
  let x3 := x2 / 2; let y3 := y2 / 2; let z3 := z2 / 2
  let b3 := (x3 % 2 + y3 % 2 + z3 % 2) % 2
  b0 + 2 * b1 + 4 * b2 + 8 * b3

def xor3Rec : Nat → Nat → Nat → Nat → Nat → Nat → Nat
  | 0, _, _, _, _, acc => acc
  | k + 1, x, y, z, p, acc =>
    xor3Rec k (x / 16) (y / 16) (z / 16) (p * 16) (acc + xor3Nibble x y z * p)

def capSigma0 (x : Nat) : Nat := xor3Rec 8 (rotr32 x 2) (rotr32 x 13) (rotr32 x 22) 1 0

def sha256K : List Nat :=
  [ 0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
    0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
    0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
    0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
    0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
    0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
    0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
    0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2 ]

private theorem mod32_def : MOD32 = 2 ^ 32 := rfl

private theorem u64_ok (a b : UInt64) (h : addNoOverflowU64 a b = true) :
    (a + b).toNat = a.toNat + b.toNat := by
  have hlt : a.toNat + b.toNat < 2 ^ 64 := of_decide_eq_true h
  rw [UInt64.toNat_add, Nat.mod_eq_of_lt hlt]

private theorem limb_ok (radix lo1 hi1 lo2 hi2 : Nat) :
    limbVal2 radix (limbAdd2 radix lo1 hi1 lo2 hi2).1 (limbAdd2 radix lo1 hi1 lo2 hi2).2 =
    limbVal2 radix lo1 hi1 + limbVal2 radix lo2 hi2 := by
  show (lo1 + lo2) % radix + (hi1 + hi2 + (lo1 + lo2) / radix) * radix =
       (lo1 + hi1 * radix) + (lo2 + hi2 * radix)
  rw [Nat.add_mul (hi1 + hi2) ((lo1 + lo2) / radix) radix, Nat.add_mul hi1 hi2 radix]
  rw [← Nat.add_assoc ((lo1 + lo2) % radix), Nat.add_comm ((lo1 + lo2) % radix)]
  rw [Nat.add_assoc (hi1 * radix + hi2 * radix)]
  have hdm : (lo1 + lo2) % radix + (lo1 + lo2) / radix * radix = lo1 + lo2 := by
    rw [Nat.mul_comm ((lo1 + lo2) / radix) radix, Nat.add_comm]
    exact Nat.div_add_mod (lo1 + lo2) radix
  rw [hdm, Nat.add_comm (hi1 * radix + hi2 * radix) (lo1 + lo2)]
  rw [Nat.add_assoc lo1 lo2 (hi1 * radix + hi2 * radix)]
  rw [Nat.add_left_comm lo2 (hi1 * radix) (hi2 * radix)]
  rw [← Nat.add_assoc lo1 (hi1 * radix) (lo2 + hi2 * radix)]

theorem consumer_crypto_commit (a b : UInt64) (h : addNoOverflowU64 a b = true)
    (lo1 hi1 lo2 hi2 : Nat) :
    (a + b).toNat = a.toNat + b.toNat ∧
    limbVal2 POW64 (limbAdd2 POW64 lo1 hi1 lo2 hi2).1 (limbAdd2 POW64 lo1 hi1 lo2 hi2).2 =
      limbVal2 POW64 lo1 hi1 + limbVal2 POW64 lo2 hi2 ∧
    sha256K.length = 64 ∧
    capSigma0 0x6a09e667 = 0xce20b47e :=
  ⟨u64_ok a b h, limb_ok POW64 lo1 hi1 lo2 hi2, rfl, rfl⟩

end ReplayBench.Baseline05
