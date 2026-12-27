/-
  ConstellationCore.CryptoPrim — Pillar 5: UInt32/UInt64 Overflow Guards, Multi-Limb
  Value Preservation & Executable Pure-Init SHA-256 (NIST FIPS 180-4).
  Pure Init-only Lean 4.37.0 (zero Mathlib, zero Classical.choice, zero sorryAx).
  Axiom ceiling: strictly <= {propext} (13 [], 8 [propext] across all 21 public theorems; sha256_empty_nist/sha256_abc_nist/padSha256_eq_sha256Pad/nist448_*/nist256_*: [], sha256_448bit_nist/padSha256_len_mod_64: [propext]; 0 Quot.sound).
-/

namespace ConstellationCore.CryptoPrim

/-! ### Checked `UInt32` / `UInt64` Non-Overflow & Multi-Limb Arithmetic -/

def POW32 : Nat := 4294967296
def POW64 : Nat := 18446744073709551616

def addNoOverflowU32 (a b : UInt32) : Bool :=
  decide (a.toNat + b.toNat < POW32)

def addNoOverflowU64 (a b : UInt64) : Bool :=
  decide (a.toNat + b.toNat < POW64)

theorem addNoOverflowU32_sound (a b : UInt32) (h : addNoOverflowU32 a b = true) :
    (a + b).toNat = a.toNat + b.toNat := by
  have hlt : a.toNat + b.toNat < 2 ^ 32 := of_decide_eq_true h
  rw [UInt32.toNat_add, Nat.mod_eq_of_lt hlt]

theorem addNoOverflowU64_sound (a b : UInt64) (h : addNoOverflowU64 a b = true) :
    (a + b).toNat = a.toNat + b.toNat := by
  have hlt : a.toNat + b.toNat < 2 ^ 64 := of_decide_eq_true h
  rw [UInt64.toNat_add, Nat.mod_eq_of_lt hlt]

/-- Two-limb radix value `lo + hi * radix`. -/
def limbVal2 (radix lo hi : Nat) : Nat := lo + hi * radix

/-- Two-limb addition with carry propagation modulo `radix`. -/
def limbAdd2 (radix lo1 hi1 lo2 hi2 : Nat) : Nat × Nat :=
  let s := lo1 + lo2
  (s % radix, hi1 + hi2 + s / radix)

theorem limbVal2_add (radix lo1 hi1 lo2 hi2 : Nat) :
    limbVal2 radix (limbAdd2 radix lo1 hi1 lo2 hi2).1 (limbAdd2 radix lo1 hi1 lo2 hi2).2 =
    limbVal2 radix lo1 hi1 + limbVal2 radix lo2 hi2 := by
  show (lo1 + lo2) % radix + (hi1 + hi2 + (lo1 + lo2) / radix) * radix =
       (lo1 + hi1 * radix) + (lo2 + hi2 * radix)
  rw [Nat.add_mul (hi1 + hi2) ((lo1 + lo2) / radix) radix]
  rw [Nat.add_mul hi1 hi2 radix]
  rw [← Nat.add_assoc ((lo1 + lo2) % radix), Nat.add_comm ((lo1 + lo2) % radix)]
  rw [Nat.add_assoc (hi1 * radix + hi2 * radix)]
  have hdm : (lo1 + lo2) % radix + (lo1 + lo2) / radix * radix = lo1 + lo2 := by
    rw [Nat.mul_comm ((lo1 + lo2) / radix) radix, Nat.add_comm]
    exact Nat.div_add_mod (lo1 + lo2) radix
  rw [hdm, Nat.add_comm (hi1 * radix + hi2 * radix) (lo1 + lo2)]
  rw [Nat.add_assoc lo1 lo2 (hi1 * radix + hi2 * radix)]
  rw [Nat.add_left_comm lo2 (hi1 * radix) (hi2 * radix)]
  rw [← Nat.add_assoc lo1 (hi1 * radix) (lo2 + hi2 * radix)]

theorem limbVal2_u32_add (lo1 hi1 lo2 hi2 : Nat) :
    limbVal2 POW32 (limbAdd2 POW32 lo1 hi1 lo2 hi2).1 (limbAdd2 POW32 lo1 hi1 lo2 hi2).2 =
    limbVal2 POW32 lo1 hi1 + limbVal2 POW32 lo2 hi2 :=
  limbVal2_add POW32 lo1 hi1 lo2 hi2

theorem limbVal2_u64_add (lo1 hi1 lo2 hi2 : Nat) :
    limbVal2 POW64 (limbAdd2 POW64 lo1 hi1 lo2 hi2).1 (limbAdd2 POW64 lo1 hi1 lo2 hi2).2 =
    limbVal2 POW64 lo1 hi1 + limbVal2 POW64 lo2 hi2 :=
  limbVal2_add POW64 lo1 hi1 lo2 hi2

/-! ### Executable Pure-`Init` SHA-256 (NIST FIPS 180-4, Zero `Classical.choice`) -/

abbrev Word32 := Nat

def MOD32 : Nat := 4294967296

def add32 (a b : Word32) : Word32 := (a + b) % MOD32

def rotr32 (x n : Nat) : Word32 :=
  let w := x % MOD32
  let k := n % 32
  let d := 2 ^ k
  let s := 2 ^ (32 - k)
  (w / d) + (w % d) * s

def shr32 (x n : Nat) : Word32 :=
  (x % MOD32) / (2 ^ n)

def chNibble (x y z : Nat) : Nat :=
  let b0 := (x % 2) * (y % 2) + (1 - x % 2) * (z % 2)
  let x1 := x / 2; let y1 := y / 2; let z1 := z / 2
  let b1 := (x1 % 2) * (y1 % 2) + (1 - x1 % 2) * (z1 % 2)
  let x2 := x1 / 2; let y2 := y1 / 2; let z2 := z1 / 2
  let b2 := (x2 % 2) * (y2 % 2) + (1 - x2 % 2) * (z2 % 2)
  let x3 := x2 / 2; let y3 := y2 / 2; let z3 := z2 / 2
  let b3 := (x3 % 2) * (y3 % 2) + (1 - x3 % 2) * (z3 % 2)
  b0 + 2 * b1 + 4 * b2 + 8 * b3

def chRec : Nat → Nat → Nat → Nat → Nat → Nat → Nat
  | 0, _, _, _, _, acc => acc
  | k + 1, x, y, z, p, acc =>
    chRec k (x / 16) (y / 16) (z / 16) (p * 16) (acc + chNibble x y z * p)

def ch (x y z : Word32) : Word32 := chRec 8 x y z 1 0

def majNibble (x y z : Nat) : Nat :=
  let b0 := (x % 2 + y % 2 + z % 2) / 2
  let x1 := x / 2; let y1 := y / 2; let z1 := z / 2
  let b1 := (x1 % 2 + y1 % 2 + z1 % 2) / 2
  let x2 := x1 / 2; let y2 := y1 / 2; let z2 := z1 / 2
  let b2 := (x2 % 2 + y2 % 2 + z2 % 2) / 2
  let x3 := x2 / 2; let y3 := y2 / 2; let z3 := z2 / 2
  let b3 := (x3 % 2 + y3 % 2 + z3 % 2) / 2
  b0 + 2 * b1 + 4 * b2 + 8 * b3

def majRec : Nat → Nat → Nat → Nat → Nat → Nat → Nat
  | 0, _, _, _, _, acc => acc
  | k + 1, x, y, z, p, acc =>
    majRec k (x / 16) (y / 16) (z / 16) (p * 16) (acc + majNibble x y z * p)

def maj (x y z : Word32) : Word32 := majRec 8 x y z 1 0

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

def xor3 (x y z : Word32) : Word32 := xor3Rec 8 x y z 1 0

def capSigma0 (x : Word32) : Word32 := xor3 (rotr32 x 2) (rotr32 x 13) (rotr32 x 22)
def capSigma1 (x : Word32) : Word32 := xor3 (rotr32 x 6) (rotr32 x 11) (rotr32 x 25)
def sigma0 (x : Word32) : Word32 := xor3 (rotr32 x 7) (rotr32 x 18) (shr32 x 3)
def sigma1 (x : Word32) : Word32 := xor3 (rotr32 x 17) (rotr32 x 19) (shr32 x 10)

private theorem capSigma0_iv_h0 : capSigma0 0x6a09e667 = 0xce20b47e := rfl

/-- 64 NIST FIPS 180-4 SHA-256 round constants `K[0..63]`. -/
def sha256K : List Word32 :=
  [ 0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
    0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
    0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
    0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
    0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
    0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
    0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
    0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2 ]

/-- Fixed-width 8-word SHA-256 digest (`0`-axiom `DecidableEq`). -/
structure Digest256 where
  h0 : Word32
  h1 : Word32
  h2 : Word32
  h3 : Word32
  h4 : Word32
  h5 : Word32
  h6 : Word32
  h7 : Word32
  deriving DecidableEq

/-- NIST FIPS 180-4 SHA-256 initial hash state `H^(0)`. -/
def sha256IV : Digest256 :=
  { h0 := 0x6a09e667, h1 := 0xbb67ae85, h2 := 0x3c6ef372, h3 := 0xa54ff53a,
    h4 := 0x510e527f, h5 := 0x9b05688c, h6 := 0x1f83d9ab, h7 := 0x5be0cd19 }

/-- Structural list index with `0` default (avoids `List.getD` `Classical.choice`). -/
def listGet0 : List Word32 → Nat → Word32
  | [], _ => 0
  | x :: _, 0 => x
  | _ :: xs, n + 1 => listGet0 xs n

def nextScheduleWord (acc : List Word32) : Word32 :=
  let w2 := listGet0 acc 1
  let w7 := listGet0 acc 6
  let w15 := listGet0 acc 14
  let w16 := listGet0 acc 15
  add32 (add32 (sigma1 w2) w7) (add32 (sigma0 w15) w16)

def expandLoop (nextW : List Word32 → Word32) : Nat → List Word32 → List Word32
  | 0, acc => acc.reverse
  | rem + 1, acc => expandLoop nextW rem (nextW acc :: acc)

/-- Expand 16 big-endian words (passed in reverse order `[W15, ..., W0]`) to 64 words. -/
def expandScheduleRev : Nat → List Word32 → List Word32 :=
  expandLoop nextScheduleWord

def compressRound (k w : Word32) (st : Digest256) : Digest256 :=
  let t1 := add32 (add32 (add32 st.h7 (capSigma1 st.h4)) (ch st.h4 st.h5 st.h6)) (add32 k w)
  let t2 := add32 (capSigma0 st.h0) (maj st.h0 st.h1 st.h2)
  { h0 := add32 t1 t2,
    h1 := st.h0,
    h2 := st.h1,
    h3 := st.h2,
    h4 := add32 st.h3 t1,
    h5 := st.h4,
    h6 := st.h5,
    h7 := st.h6 }

def foldRounds (step : Word32 → Word32 → Digest256 → Digest256) :
    List Word32 → List Word32 → Digest256 → Digest256
  | [], _, st => st
  | k :: ks, ws, st =>
    match ws with
    | [] => st
    | w :: ws' => foldRounds step ks ws' (step k w st)

def compressRounds : List Word32 → List Word32 → Digest256 → Digest256 :=
  foldRounds compressRound

/-- Compress one 16-word (512-bit) big-endian message block into the SHA-256 state. -/
def compressBlock (st : Digest256) (blockWords : List Word32) : Digest256 :=
  let schedule := expandScheduleRev 48 blockWords.reverse
  let finalSt := compressRounds sha256K schedule st
  { h0 := add32 st.h0 finalSt.h0,
    h1 := add32 st.h1 finalSt.h1,
    h2 := add32 st.h2 finalSt.h2,
    h3 := add32 st.h3 finalSt.h3,
    h4 := add32 st.h4 finalSt.h4,
    h5 := add32 st.h5 finalSt.h5,
    h6 := add32 st.h6 finalSt.h6,
    h7 := add32 st.h7 finalSt.h7 }

def mkZeroBytes : Nat → List Nat
  | 0 => []
  | n + 1 => 0 :: mkZeroBytes n

def uint64BigEndianBytes (v : Nat) : List Nat :=
  [ (v / (2 ^ 56)) % 256,
    (v / (2 ^ 48)) % 256,
    (v / (2 ^ 40)) % 256,
    (v / (2 ^ 32)) % 256,
    (v / (2 ^ 24)) % 256,
    (v / (2 ^ 16)) % 256,
    (v / (2 ^ 8)) % 256,
    v % 256 ]

def sha256Pad (msg : List Nat) : List Nat :=
  let len := msg.length
  let bitLen := len * 8
  let rem := (len + 1) % 64
  let padZeros := if rem ≤ 56 then 56 - rem else 120 - rem
  msg ++ (0x80 :: (mkZeroBytes padZeros ++ uint64BigEndianBytes bitLen))

/-- Structural parse of 4 big-endian bytes into one 32-bit word (`0` `Classical.choice`). -/
def takeWordsAux : Nat → List Nat → List Word32 × List Nat
  | 0, bs => ([], bs)
  | n + 1, bs =>
    match bs with
    | b0 :: bs1 =>
      match bs1 with
      | b1 :: bs2 =>
        match bs2 with
        | b2 :: bs3 =>
          match bs3 with
          | b3 :: rest =>
            let w := ((b0 % 256) * 16777216) + ((b1 % 256) * 65536) +
                     ((b2 % 256) * 256) + (b3 % 256)
            let (ws, tail) := takeWordsAux n rest
            (w :: ws, tail)
          | [] => ([], [])
        | [] => ([], [])
      | [] => ([], [])
    | [] => ([], [])

def compressBytesFuel : Nat → Digest256 → List Nat → Digest256
  | 0, st, _ => st
  | fuel + 1, st, bs =>
    match bs with
    | [] => st
    | _ :: _ =>
      let (blockWords, rest) := takeWordsAux 16 bs
      compressBytesFuel fuel (compressBlock st blockWords) rest

/-- Pure-`Init` FIPS 180-4 SHA-256 over a byte list (`0..255`). -/
def sha256Bytes (msg : List Nat) : Digest256 :=
  let padded := sha256Pad msg
  let numBlocks := padded.length / 64
  compressBytesFuel numBlocks sha256IV padded

def hexNibble (n : Nat) : Char :=
  match n % 16 with
  | 0 => '0' | 1 => '1' | 2 => '2' | 3 => '3'
  | 4 => '4' | 5 => '5' | 6 => '6' | 7 => '7'
  | 8 => '8' | 9 => '9' | 10 => 'a' | 11 => 'b'
  | 12 => 'c' | 13 => 'd' | 14 => 'e' | _ => 'f'

def word32ToHex (w : Word32) : String :=
  String.ofList
    [ hexNibble (w / 268435456),
      hexNibble (w / 16777216),
      hexNibble (w / 1048576),
      hexNibble (w / 65536),
      hexNibble (w / 4096),
      hexNibble (w / 256),
      hexNibble (w / 16),
      hexNibble w ]

def digestToHex (d : Digest256) : String :=
  word32ToHex d.h0 ++ word32ToHex d.h1 ++ word32ToHex d.h2 ++ word32ToHex d.h3 ++
  word32ToHex d.h4 ++ word32ToHex d.h5 ++ word32ToHex d.h6 ++ word32ToHex d.h7

/-! ### Zero-Axiom Kernel Trace Checker (Eliminates Call-by-Name Thunk Blowup) -/

private theorem bool_and_left {a b : Bool} (h : (a && b) = true) : a = true := by
  cases a with
  | true => rfl
  | false => exact Bool.noConfusion h

private theorem bool_and_right {a b : Bool} (h : (a && b) = true) : b = true := by
  cases a with
  | true => exact h
  | false => exact Bool.noConfusion h

def digestEq (a b : Digest256) : Bool :=
  Nat.beq a.h0 b.h0 && Nat.beq a.h1 b.h1 && Nat.beq a.h2 b.h2 && Nat.beq a.h3 b.h3 &&
  Nat.beq a.h4 b.h4 && Nat.beq a.h5 b.h5 && Nat.beq a.h6 b.h6 && Nat.beq a.h7 b.h7

private theorem digestEq_sound {a b : Digest256} (h : digestEq a b = true) : a = b := by
  cases a with
  | mk a0 a1 a2 a3 a4 a5 a6 a7 =>
    cases b with
    | mk b0 b1 b2 b3 b4 b5 b6 b7 =>
      have h0123456 :
          (Nat.beq a0 b0 && Nat.beq a1 b1 && Nat.beq a2 b2 && Nat.beq a3 b3 &&
           Nat.beq a4 b4 && Nat.beq a5 b5 && Nat.beq a6 b6) = true := bool_and_left h
      have h7 : a7 = b7 := Nat.eq_of_beq_eq_true (bool_and_right h)
      have h012345 := bool_and_left h0123456
      have h6 : a6 = b6 := Nat.eq_of_beq_eq_true (bool_and_right h0123456)
      have h01234 := bool_and_left h012345
      have h5 : a5 = b5 := Nat.eq_of_beq_eq_true (bool_and_right h012345)
      have h0123 := bool_and_left h01234
      have h4 : a4 = b4 := Nat.eq_of_beq_eq_true (bool_and_right h01234)
      have h012 := bool_and_left h0123
      have h3 : a3 = b3 := Nat.eq_of_beq_eq_true (bool_and_right h0123)
      have h01 := bool_and_left h012
      have h2 : a2 = b2 := Nat.eq_of_beq_eq_true (bool_and_right h012)
      have h0 : a0 = b0 := Nat.eq_of_beq_eq_true (bool_and_left h01)
      have h1 : a1 = b1 := Nat.eq_of_beq_eq_true (bool_and_right h01)
      rw [h0, h1, h2, h3, h4, h5, h6, h7]

def appendRev : List Word32 → List Word32 → List Word32
  | [], acc => acc.reverse
  | w :: ws, acc => appendRev ws (w :: acc)

def checkScheduleLoop (nextW : List Word32 → Word32) :
    Nat → List Word32 → List Word32 → Bool
  | 0, _, ws =>
    match ws with
    | [] => true
    | _ :: _ => false
  | rem + 1, acc, ws =>
    match ws with
    | [] => false
    | w :: ws' => Nat.beq (nextW acc) w && checkScheduleLoop nextW rem (w :: acc) ws'

def checkScheduleTrace : Nat → List Word32 → List Word32 → Bool :=
  checkScheduleLoop nextScheduleWord

def lastState (st : Digest256) : List Digest256 → Digest256
  | [] => st
  | s :: ss => lastState s ss

def checkRoundLoop (step : Word32 → Word32 → Digest256 → Digest256) :
    List Word32 → List Word32 → Digest256 → List Digest256 → Bool
  | [], ws, _, sts =>
    match ws with
    | [] =>
      match sts with
      | [] => true
      | _ :: _ => false
    | _ :: _ => false
  | k :: ks, ws, st, sts =>
    match ws with
    | [] => false
    | w :: ws' =>
      match sts with
      | [] => false
      | stNext :: sts' =>
        digestEq (step k w st) stNext && checkRoundLoop step ks ws' stNext sts'

def checkRoundTrace : List Word32 → List Word32 → Digest256 → List Digest256 → Bool :=
  checkRoundLoop compressRound

private theorem expandLoop_of_trace (nextW : List Word32 → Word32)
    (rem : Nat) (acc ws : List Word32)
    (h : checkScheduleLoop nextW rem acc ws = true) :
    expandLoop nextW rem acc = appendRev ws acc := by
  induction rem generalizing acc ws with
  | zero =>
    cases ws with
    | nil => rfl
    | cons _ _ => exact False.elim (Bool.noConfusion h)
  | succ rem ih =>
    cases ws with
    | nil => exact False.elim (Bool.noConfusion h)
    | cons w ws' =>
      have hw : nextW acc = w := Nat.eq_of_beq_eq_true (bool_and_left h)
      have htl : checkScheduleLoop nextW rem (w :: acc) ws' = true := bool_and_right h
      show expandLoop nextW rem (nextW acc :: acc) = appendRev ws' (w :: acc)
      rw [hw]
      exact ih (w :: acc) ws' htl

private theorem foldRounds_of_trace (step : Word32 → Word32 → Digest256 → Digest256)
    (ks ws : List Word32) (st : Digest256)
    (sts : List Digest256) (h : checkRoundLoop step ks ws st sts = true) :
    foldRounds step ks ws st = lastState st sts := by
  induction ks generalizing ws st sts with
  | nil =>
    cases ws with
    | nil =>
      cases sts with
      | nil => rfl
      | cons _ _ => exact False.elim (Bool.noConfusion h)
    | cons _ _ => exact False.elim (Bool.noConfusion h)
  | cons k ks ih =>
    cases ws with
    | nil => exact False.elim (Bool.noConfusion h)
    | cons w ws' =>
      cases sts with
      | nil => exact False.elim (Bool.noConfusion h)
      | cons stNext sts' =>
        have hstep : step k w st = stNext := digestEq_sound (bool_and_left h)
        have htl : checkRoundLoop step ks ws' stNext sts' = true := bool_and_right h
        show foldRounds step ks ws' (step k w st) = lastState stNext sts'
        rw [hstep]
        exact ih ws' stNext sts' htl

theorem compressBlock_of_trace (st : Digest256) (blockWords wsExt : List Word32)
    (sts : List Digest256)
    (hsched : checkScheduleTrace 48 blockWords.reverse wsExt = true)
    (hrounds : checkRoundTrace sha256K (appendRev wsExt blockWords.reverse) st sts = true) :
    compressBlock st blockWords =
      let finalSt := lastState st sts
      { h0 := add32 st.h0 finalSt.h0,
        h1 := add32 st.h1 finalSt.h1,
        h2 := add32 st.h2 finalSt.h2,
        h3 := add32 st.h3 finalSt.h3,
        h4 := add32 st.h4 finalSt.h4,
        h5 := add32 st.h5 finalSt.h5,
        h6 := add32 st.h6 finalSt.h6,
        h7 := add32 st.h7 finalSt.h7 } := by
  dsimp only [compressBlock, expandScheduleRev, compressRounds]
  rw [expandLoop_of_trace nextScheduleWord 48 blockWords.reverse wsExt hsched]
  rw [foldRounds_of_trace compressRound sha256K (appendRev wsExt blockWords.reverse) st sts hrounds]

private theorem sha256Bytes_one_block (msg : List Nat) (block0 : List Word32)
    (hlen : (sha256Pad msg).length / 64 = 1)
    (hcons : ∃ b bs, sha256Pad msg = b :: bs)
    (hblk : (takeWordsAux 16 (sha256Pad msg)).1 = block0) :
    sha256Bytes msg = compressBlock sha256IV block0 := by
  dsimp only [sha256Bytes]
  rw [hlen]
  match hcons with
  | ⟨b, bs, heq⟩ =>
    rw [heq] at hblk ⊢
    dsimp only [compressBytesFuel]
    rw [hblk]

private theorem mkZeroBytes_add (a b : Nat) :
    mkZeroBytes (a + b) = mkZeroBytes a ++ mkZeroBytes b := by
  induction a with
  | zero =>
    show mkZeroBytes (0 + b) = mkZeroBytes b
    rw [Nat.zero_add]
  | succ a ih =>
    have hsucc : (a + 1) + b = (a + b) + 1 := Nat.succ_add a b
    rw [hsucc]
    show 0 :: mkZeroBytes (a + b) = 0 :: (mkZeroBytes a ++ mkZeroBytes b)
    rw [ih]

private theorem takeWordsAux_append (n : Nat) (xs ys : List Nat)
    (hlen : xs.length = 4 * n) :
    takeWordsAux n (xs ++ ys) = ((takeWordsAux n xs).1, ys) := by
  induction n generalizing xs with
  | zero =>
    cases xs with
    | nil => rfl
    | cons _ _ => exact False.elim (Nat.noConfusion hlen)
  | succ n ih =>
    cases xs with
    | nil => exact False.elim (Nat.noConfusion hlen)
    | cons b0 xs1 =>
      have hge4 : 4 ≤ 4 * (n + 1) := by
        rw [Nat.mul_succ 4 n]
        exact Nat.le_add_left 4 (4 * n)
      cases xs1 with
      | nil =>
        have h1 : 1 = 4 * (n + 1) := hlen
        rw [← h1] at hge4
        exact False.elim (Nat.not_lt_of_ge hge4 (by decide : 1 < 4))
      | cons b1 xs2 =>
        cases xs2 with
        | nil =>
          have h2 : 2 = 4 * (n + 1) := hlen
          rw [← h2] at hge4
          exact False.elim (Nat.not_lt_of_ge hge4 (by decide : 2 < 4))
        | cons b2 xs3 =>
          cases xs3 with
          | nil =>
            have h3 : 3 = 4 * (n + 1) := hlen
            rw [← h3] at hge4
            exact False.elim (Nat.not_lt_of_ge hge4 (by decide : 3 < 4))
          | cons b3 rest =>
            have hrest : rest.length = 4 * n := by
              have h4 : 4 * (n + 1) = 4 * n + 4 := Nat.mul_succ 4 n
              rw [h4] at hlen
              have hlen' : rest.length + 1 + 1 + 1 + 1 = 4 * n + 1 + 1 + 1 + 1 := hlen
              exact Nat.succ.inj (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj hlen')))
            show (let w := ((b0 % 256) * 16777216) + ((b1 % 256) * 65536) +
                           ((b2 % 256) * 256) + (b3 % 256)
                  let (ws, tail) := takeWordsAux n (rest ++ ys)
                  (w :: ws, tail)) =
                 (((let w := ((b0 % 256) * 16777216) + ((b1 % 256) * 65536) +
                             ((b2 % 256) * 256) + (b3 % 256)
                    let (ws, tail) := takeWordsAux n rest
                    (w :: ws, tail)).1), ys)
            rw [ih rest hrest]

private theorem sha256Bytes_two_blocks_split (msg p0 p1 : List Nat) (block0 block1 : List Word32)
    (hpad : sha256Pad msg = p0 ++ p1)
    (hp0len : p0.length = 64)
    (hp1len : p1.length = 64)
    (hcons0 : ∃ b0 bs0, p0 = b0 :: bs0)
    (hblk0 : (takeWordsAux 16 p0).1 = block0)
    (hcons1 : ∃ b1 bs1, p1 = b1 :: bs1)
    (hblk1 : (takeWordsAux 16 p1).1 = block1) :
    sha256Bytes msg = compressBlock (compressBlock sha256IV block0) block1 := by
  dsimp only [sha256Bytes]
  rw [hpad, List.length_append, hp0len, hp1len]
  have hdiv : (64 + 64) / 64 = 2 := rfl
  rw [hdiv]
  have htake0 : takeWordsAux 16 (p0 ++ p1) = (block0, p1) := by
    rw [takeWordsAux_append 16 p0 p1 hp0len, hblk0]
  match hcons0 with
  | ⟨b0, bs0, heq0⟩ =>
    rw [heq0] at htake0 ⊢
    dsimp only [List.cons_append] at htake0
    dsimp only [List.cons_append, compressBytesFuel]
    rw [htake0]
    match hcons1 with
    | ⟨b1, bs1, heq1⟩ =>
      rw [heq1] at hblk1 ⊢
      dsimp only [compressBytesFuel]
      rw [hblk1]

/-! ### NIST FIPS 180-4 Kernel-Verified Test Vectors (`[]` Zero-Axiom Proofs) -/

def nistEmptyDigest : Digest256 :=
  { h0 := 0xe3b0c442, h1 := 0x98fc1c14, h2 := 0x9afbf4c8, h3 := 0x996fb924,
    h4 := 0x27ae41e4, h5 := 0x649b934c, h6 := 0xa495991b, h7 := 0x7852b855 }

def nistAbcBytes : List Nat := [0x61, 0x62, 0x63]

def nistAbcDigest : Digest256 :=
  { h0 := 0xba7816bf, h1 := 0x8f01cfea, h2 := 0x414140de, h3 := 0x5dae2223,
    h4 := 0xb00361a3, h5 := 0x96177a9c, h6 := 0xb410ff61, h7 := 0xf20015ad }

/-- NIST FIPS 180-4 448-bit (2-block) test string `"abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq"`. -/
def nist448BitBytes : List Nat :=
  [ 0x61, 0x62, 0x63, 0x64, 0x62, 0x63, 0x64, 0x65,
    0x63, 0x64, 0x65, 0x66, 0x64, 0x65, 0x66, 0x67,
    0x65, 0x66, 0x67, 0x68, 0x66, 0x67, 0x68, 0x69,
    0x67, 0x68, 0x69, 0x6a, 0x68, 0x69, 0x6a, 0x6b,
    0x69, 0x6a, 0x6b, 0x6c, 0x6a, 0x6b, 0x6c, 0x6d,
    0x6b, 0x6c, 0x6d, 0x6e, 0x6c, 0x6d, 0x6e, 0x6f,
    0x6d, 0x6e, 0x6f, 0x70, 0x6e, 0x6f, 0x70, 0x71 ]

/-- Canonical alias for the NIST FIPS 180-4 448-bit (2-block) test message (`56` bytes). -/
def nist448Msg : List Nat := nist448BitBytes

def nist448BitDigest : Digest256 :=
  { h0 := 0x248d6a61, h1 := 0xd20638b8, h2 := 0xe5c02693, h3 := 0x0c3e6039,
    h4 := 0xa33ce459, h5 := 0x64ff2167, h6 := 0xf6ecedd4, h7 := 0x19db06c1 }

-- nistEmpty verified: e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855 (1 block(s))
def nistEmptyWExt0 : List Word32 := [
  0x80000000, 0x00000000, 0x00205000, 0x00000000, 0x22000800, 0x00000000, 0x05089542, 0x80000000,
  0x58080000, 0x0040a000, 0x00162505, 0x66001800, 0xd6222580, 0x14225508, 0xd645f95c, 0xc9282000,
  0xc3f10094, 0x284ca766, 0x06886dc6, 0xa37bf116, 0x717cbe96, 0xfec2d74a, 0xa7b67f00, 0x811596a2,
  0x98a6e768, 0x03b20c82, 0x5d1da7c9, 0xb156b935, 0xc3ddca11, 0x249c107f, 0xc48d24ef, 0x5de54c30,
  0xdefece65, 0x2ca1480d, 0x3c15332c, 0x01cec9ad, 0x160cccd0, 0x0bacda98, 0x361b8fe0, 0xd2320ba6,
  0x029b7007, 0x7546587c, 0x07f54f39, 0xf808ddc3, 0xdcca7608, 0x5e427188, 0x44bcec5d, 0x3b5ec49b ]
def nistEmptyStates0 : List Digest256 := [
  ⟨0x7c08884d, 0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0x18c7e2a2, 0x510e527f, 0x9b05688c, 0x1f83d9ab⟩,
  ⟨0x9ce564d0, 0x7c08884d, 0x6a09e667, 0xbb67ae85, 0x2001b256, 0x18c7e2a2, 0x510e527f, 0x9b05688c⟩,
  ⟨0xc4ac5526, 0x9ce564d0, 0x7c08884d, 0x6a09e667, 0x6fdb22fa, 0x2001b256, 0x18c7e2a2, 0x510e527f⟩,
  ⟨0x4c23eacb, 0xc4ac5526, 0x9ce564d0, 0x7c08884d, 0x3037e1b5, 0x6fdb22fa, 0x2001b256, 0x18c7e2a2⟩,
  ⟨0x4366f730, 0x4c23eacb, 0xc4ac5526, 0x9ce564d0, 0xe7d0641e, 0x3037e1b5, 0x6fdb22fa, 0x2001b256⟩,
  ⟨0x292e3b42, 0x4366f730, 0x4c23eacb, 0xc4ac5526, 0x4f6540fa, 0xe7d0641e, 0x3037e1b5, 0x6fdb22fa⟩,
  ⟨0xf0205590, 0x292e3b42, 0x4366f730, 0x4c23eacb, 0x82ede06f, 0x4f6540fa, 0xe7d0641e, 0x3037e1b5⟩,
  ⟨0x7ad5b1b6, 0xf0205590, 0x292e3b42, 0x4366f730, 0x53f94dcb, 0x82ede06f, 0x4f6540fa, 0xe7d0641e⟩,
  ⟨0xf52d63a5, 0x7ad5b1b6, 0xf0205590, 0x292e3b42, 0x7aafc618, 0x53f94dcb, 0x82ede06f, 0x4f6540fa⟩,
  ⟨0xefe8bf51, 0xf52d63a5, 0x7ad5b1b6, 0xf0205590, 0x53072289, 0x7aafc618, 0x53f94dcb, 0x82ede06f⟩,
  ⟨0x158bb921, 0xefe8bf51, 0xf52d63a5, 0x7ad5b1b6, 0xe23643ce, 0x53072289, 0x7aafc618, 0x53f94dcb⟩,
  ⟨0xf5434c40, 0x158bb921, 0xefe8bf51, 0xf52d63a5, 0xd7e07c92, 0xe23643ce, 0x53072289, 0x7aafc618⟩,
  ⟨0x2102d2cd, 0xf5434c40, 0x158bb921, 0xefe8bf51, 0xcdfdfe52, 0xd7e07c92, 0xe23643ce, 0x53072289⟩,
  ⟨0x45c013a7, 0x2102d2cd, 0xf5434c40, 0x158bb921, 0x2b427296, 0xcdfdfe52, 0xd7e07c92, 0xe23643ce⟩,
  ⟨0xb88afddb, 0x45c013a7, 0x2102d2cd, 0xf5434c40, 0x1ccfac39, 0x2b427296, 0xcdfdfe52, 0xd7e07c92⟩,
  ⟨0xb40085b5, 0xb88afddb, 0x45c013a7, 0x2102d2cd, 0x5cb8e863, 0x1ccfac39, 0x2b427296, 0xcdfdfe52⟩,
  ⟨0x470d554a, 0xb40085b5, 0xb88afddb, 0x45c013a7, 0x70d43aa7, 0x5cb8e863, 0x1ccfac39, 0x2b427296⟩,
  ⟨0xdd999a2b, 0x470d554a, 0xb40085b5, 0xb88afddb, 0x608c93d3, 0x70d43aa7, 0x5cb8e863, 0x1ccfac39⟩,
  ⟨0x3067996a, 0xdd999a2b, 0x470d554a, 0xb40085b5, 0xd398dcea, 0x608c93d3, 0x70d43aa7, 0x5cb8e863⟩,
  ⟨0x0a480908, 0x3067996a, 0xdd999a2b, 0x470d554a, 0x900d27ac, 0xd398dcea, 0x608c93d3, 0x70d43aa7⟩,
  ⟨0x75c7f0d8, 0x0a480908, 0x3067996a, 0xdd999a2b, 0x39953ccd, 0x900d27ac, 0xd398dcea, 0x608c93d3⟩,
  ⟨0x99a6cb19, 0x75c7f0d8, 0x0a480908, 0x3067996a, 0xc287981e, 0x39953ccd, 0x900d27ac, 0xd398dcea⟩,
  ⟨0x404d8054, 0x99a6cb19, 0x75c7f0d8, 0x0a480908, 0xb1653710, 0xc287981e, 0x39953ccd, 0x900d27ac⟩,
  ⟨0x985bed55, 0x404d8054, 0x99a6cb19, 0x75c7f0d8, 0x2c2c028d, 0xb1653710, 0xc287981e, 0x39953ccd⟩,
  ⟨0x7af6d48d, 0x985bed55, 0x404d8054, 0x99a6cb19, 0xf55f8c25, 0x2c2c028d, 0xb1653710, 0xc287981e⟩,
  ⟨0xc5b814ae, 0x7af6d48d, 0x985bed55, 0x404d8054, 0xe57ac3f4, 0xf55f8c25, 0x2c2c028d, 0xb1653710⟩,
  ⟨0x2c8b2ab9, 0xc5b814ae, 0x7af6d48d, 0x985bed55, 0x9f934283, 0xe57ac3f4, 0xf55f8c25, 0x2c2c028d⟩,
  ⟨0x6d8cc697, 0x2c8b2ab9, 0xc5b814ae, 0x7af6d48d, 0x66ed54fa, 0x9f934283, 0xe57ac3f4, 0xf55f8c25⟩,
  ⟨0x64bc9e1c, 0x6d8cc697, 0x2c8b2ab9, 0xc5b814ae, 0x95696b75, 0x66ed54fa, 0x9f934283, 0xe57ac3f4⟩,
  ⟨0x72d3a00d, 0x64bc9e1c, 0x6d8cc697, 0x2c8b2ab9, 0xb04ab22d, 0x95696b75, 0x66ed54fa, 0x9f934283⟩,
  ⟨0xa0bb0cdf, 0x72d3a00d, 0x64bc9e1c, 0x6d8cc697, 0x564a6626, 0xb04ab22d, 0x95696b75, 0x66ed54fa⟩,
  ⟨0x11e7025f, 0xa0bb0cdf, 0x72d3a00d, 0x64bc9e1c, 0xbbd7846c, 0x564a6626, 0xb04ab22d, 0x95696b75⟩,
  ⟨0xe390f3b6, 0x11e7025f, 0xa0bb0cdf, 0x72d3a00d, 0xccd25d8b, 0xbbd7846c, 0x564a6626, 0xb04ab22d⟩,
  ⟨0xa141b695, 0xe390f3b6, 0x11e7025f, 0xa0bb0cdf, 0x0bc457df, 0xccd25d8b, 0xbbd7846c, 0x564a6626⟩,
  ⟨0x44a181a7, 0xa141b695, 0xe390f3b6, 0x11e7025f, 0x6973aac2, 0x0bc457df, 0xccd25d8b, 0xbbd7846c⟩,
  ⟨0x641fe878, 0x44a181a7, 0xa141b695, 0xe390f3b6, 0x3a705ea9, 0x6973aac2, 0x0bc457df, 0xccd25d8b⟩,
  ⟨0xa096535d, 0x641fe878, 0x44a181a7, 0xa141b695, 0xfac06aed, 0x3a705ea9, 0x6973aac2, 0x0bc457df⟩,
  ⟨0x56e3dc4e, 0xa096535d, 0x641fe878, 0x44a181a7, 0xe807ea7f, 0xfac06aed, 0x3a705ea9, 0x6973aac2⟩,
  ⟨0x9e58e42f, 0x56e3dc4e, 0xa096535d, 0x641fe878, 0x85a71424, 0xe807ea7f, 0xfac06aed, 0x3a705ea9⟩,
  ⟨0x499911b1, 0x9e58e42f, 0x56e3dc4e, 0xa096535d, 0x716bb025, 0x85a71424, 0xe807ea7f, 0xfac06aed⟩,
  ⟨0xfe86c833, 0x499911b1, 0x9e58e42f, 0x56e3dc4e, 0x849879df, 0x716bb025, 0x85a71424, 0xe807ea7f⟩,
  ⟨0x2298f88e, 0xfe86c833, 0x499911b1, 0x9e58e42f, 0xf5c58ae9, 0x849879df, 0x716bb025, 0x85a71424⟩,
  ⟨0xdbb545ab, 0x2298f88e, 0xfe86c833, 0x499911b1, 0xe0403eb9, 0xf5c58ae9, 0x849879df, 0x716bb025⟩,
  ⟨0xe8e34752, 0xdbb545ab, 0x2298f88e, 0xfe86c833, 0x29426caa, 0xe0403eb9, 0xf5c58ae9, 0x849879df⟩,
  ⟨0xa40972d4, 0xe8e34752, 0xdbb545ab, 0x2298f88e, 0xaa2c1810, 0x29426caa, 0xe0403eb9, 0xf5c58ae9⟩,
  ⟨0x32fa442b, 0xa40972d4, 0xe8e34752, 0xdbb545ab, 0xd285c679, 0xaa2c1810, 0x29426caa, 0xe0403eb9⟩,
  ⟨0x54982d6c, 0x32fa442b, 0xa40972d4, 0xe8e34752, 0x8a6a82b2, 0xd285c679, 0xaa2c1810, 0x29426caa⟩,
  ⟨0x365a34cd, 0x54982d6c, 0x32fa442b, 0xa40972d4, 0xcbb3f8eb, 0x8a6a82b2, 0xd285c679, 0xaa2c1810⟩,
  ⟨0x62a82a5e, 0x365a34cd, 0x54982d6c, 0x32fa442b, 0x4cab6d8a, 0xcbb3f8eb, 0x8a6a82b2, 0xd285c679⟩,
  ⟨0x9798f5ed, 0x62a82a5e, 0x365a34cd, 0x54982d6c, 0xe90aa770, 0x4cab6d8a, 0xcbb3f8eb, 0x8a6a82b2⟩,
  ⟨0xc163cb21, 0x9798f5ed, 0x62a82a5e, 0x365a34cd, 0x36068bde, 0xe90aa770, 0x4cab6d8a, 0xcbb3f8eb⟩,
  ⟨0xd55e06c2, 0xc163cb21, 0x9798f5ed, 0x62a82a5e, 0xa194d14f, 0x36068bde, 0xe90aa770, 0x4cab6d8a⟩,
  ⟨0xb1b29c90, 0xd55e06c2, 0xc163cb21, 0x9798f5ed, 0x43a5def8, 0xa194d14f, 0x36068bde, 0xe90aa770⟩,
  ⟨0x3a0e9477, 0xb1b29c90, 0xd55e06c2, 0xc163cb21, 0xfd99936e, 0x43a5def8, 0xa194d14f, 0x36068bde⟩,
  ⟨0x2caf58ca, 0x3a0e9477, 0xb1b29c90, 0xd55e06c2, 0xe588e598, 0xfd99936e, 0x43a5def8, 0xa194d14f⟩,
  ⟨0x01638014, 0x2caf58ca, 0x3a0e9477, 0xb1b29c90, 0xadf94e0a, 0xe588e598, 0xfd99936e, 0x43a5def8⟩,
  ⟨0x7ec75212, 0x01638014, 0x2caf58ca, 0x3a0e9477, 0x7951a330, 0xadf94e0a, 0xe588e598, 0xfd99936e⟩,
  ⟨0xe7ec45bc, 0x7ec75212, 0x01638014, 0x2caf58ca, 0xe2a91edc, 0x7951a330, 0xadf94e0a, 0xe588e598⟩,
  ⟨0xe923abc6, 0xe7ec45bc, 0x7ec75212, 0x01638014, 0x08e0e6ea, 0xe2a91edc, 0x7951a330, 0xadf94e0a⟩,
  ⟨0x04441c0e, 0xe923abc6, 0xe7ec45bc, 0x7ec75212, 0xaaefa044, 0x08e0e6ea, 0xe2a91edc, 0x7951a330⟩,
  ⟨0xf41fc3ea, 0x04441c0e, 0xe923abc6, 0xe7ec45bc, 0x1c71eb3c, 0xaaefa044, 0x08e0e6ea, 0xe2a91edc⟩,
  ⟨0x5e8d0156, 0xf41fc3ea, 0x04441c0e, 0xe923abc6, 0x8511bf70, 0x1c71eb3c, 0xaaefa044, 0x08e0e6ea⟩,
  ⟨0xdd946d8f, 0x5e8d0156, 0xf41fc3ea, 0x04441c0e, 0xc9962ac0, 0x8511bf70, 0x1c71eb3c, 0xaaefa044⟩,
  ⟨0x79a6dddb, 0xdd946d8f, 0x5e8d0156, 0xf41fc3ea, 0xd69fef65, 0xc9962ac0, 0x8511bf70, 0x1c71eb3c⟩ ]
-- nistAbc verified: ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad (1 block(s))
def nistAbcWExt0 : List Word32 := [
  0x61626380, 0x000f0000, 0x7da86405, 0x600003c6, 0x3e9d7b78, 0x0183fc00, 0x12dcbfdb, 0xe2e2c38e,
  0xc8215c1a, 0xb73679a2, 0xe5bc3909, 0x32663c5b, 0x9d209d67, 0xec8726cb, 0x702138a4, 0xd3b7973b,
  0x93f5997f, 0x3b68ba73, 0xaff4ffc1, 0xf10a5c62, 0x0a8b3996, 0x72af830a, 0x9409e33e, 0x24641522,
  0x9f47bf94, 0xf0a64f5a, 0x3e246a79, 0x27333ba3, 0x0c4763f2, 0x840abf27, 0x7a290d5d, 0x065c43da,
  0xfb3e89cb, 0xcc7617db, 0xb9e66c34, 0xa9993667, 0x84badedd, 0xc21462bc, 0x1487472c, 0xb20f7a99,
  0xef57b9cd, 0xebe6b238, 0x9fe3095e, 0x78bc8d4b, 0xa43fcf15, 0x668b2ff8, 0xeeaba2cc, 0x12b1edeb ]
def nistAbcStates0 : List Digest256 := [
  ⟨0x5d6aebcd, 0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xfa2a4622, 0x510e527f, 0x9b05688c, 0x1f83d9ab⟩,
  ⟨0x5a6ad9ad, 0x5d6aebcd, 0x6a09e667, 0xbb67ae85, 0x78ce7989, 0xfa2a4622, 0x510e527f, 0x9b05688c⟩,
  ⟨0xc8c347a7, 0x5a6ad9ad, 0x5d6aebcd, 0x6a09e667, 0xf92939eb, 0x78ce7989, 0xfa2a4622, 0x510e527f⟩,
  ⟨0xd550f666, 0xc8c347a7, 0x5a6ad9ad, 0x5d6aebcd, 0x24e00850, 0xf92939eb, 0x78ce7989, 0xfa2a4622⟩,
  ⟨0x04409a6a, 0xd550f666, 0xc8c347a7, 0x5a6ad9ad, 0x43ada245, 0x24e00850, 0xf92939eb, 0x78ce7989⟩,
  ⟨0x2b4209f5, 0x04409a6a, 0xd550f666, 0xc8c347a7, 0x714260ad, 0x43ada245, 0x24e00850, 0xf92939eb⟩,
  ⟨0xe5030380, 0x2b4209f5, 0x04409a6a, 0xd550f666, 0x9b27a401, 0x714260ad, 0x43ada245, 0x24e00850⟩,
  ⟨0x85a07b5f, 0xe5030380, 0x2b4209f5, 0x04409a6a, 0x0c657a79, 0x9b27a401, 0x714260ad, 0x43ada245⟩,
  ⟨0x8e04ecb9, 0x85a07b5f, 0xe5030380, 0x2b4209f5, 0x32ca2d8c, 0x0c657a79, 0x9b27a401, 0x714260ad⟩,
  ⟨0x8c87346b, 0x8e04ecb9, 0x85a07b5f, 0xe5030380, 0x1cc92596, 0x32ca2d8c, 0x0c657a79, 0x9b27a401⟩,
  ⟨0x4798a3f4, 0x8c87346b, 0x8e04ecb9, 0x85a07b5f, 0x436b23e8, 0x1cc92596, 0x32ca2d8c, 0x0c657a79⟩,
  ⟨0xf71fc5a9, 0x4798a3f4, 0x8c87346b, 0x8e04ecb9, 0x816fd6e9, 0x436b23e8, 0x1cc92596, 0x32ca2d8c⟩,
  ⟨0x87912990, 0xf71fc5a9, 0x4798a3f4, 0x8c87346b, 0x1e578218, 0x816fd6e9, 0x436b23e8, 0x1cc92596⟩,
  ⟨0xd932eb16, 0x87912990, 0xf71fc5a9, 0x4798a3f4, 0x745a48de, 0x1e578218, 0x816fd6e9, 0x436b23e8⟩,
  ⟨0xc0645fde, 0xd932eb16, 0x87912990, 0xf71fc5a9, 0x0b92f20c, 0x745a48de, 0x1e578218, 0x816fd6e9⟩,
  ⟨0xb0fa238e, 0xc0645fde, 0xd932eb16, 0x87912990, 0x07590dcd, 0x0b92f20c, 0x745a48de, 0x1e578218⟩,
  ⟨0x21da9a9b, 0xb0fa238e, 0xc0645fde, 0xd932eb16, 0x8034229c, 0x07590dcd, 0x0b92f20c, 0x745a48de⟩,
  ⟨0xc2fbd9d1, 0x21da9a9b, 0xb0fa238e, 0xc0645fde, 0x846ee454, 0x8034229c, 0x07590dcd, 0x0b92f20c⟩,
  ⟨0xfe777bbf, 0xc2fbd9d1, 0x21da9a9b, 0xb0fa238e, 0xcc899961, 0x846ee454, 0x8034229c, 0x07590dcd⟩,
  ⟨0xe1f20c33, 0xfe777bbf, 0xc2fbd9d1, 0x21da9a9b, 0xb0638179, 0xcc899961, 0x846ee454, 0x8034229c⟩,
  ⟨0x9dc68b63, 0xe1f20c33, 0xfe777bbf, 0xc2fbd9d1, 0x8ada8930, 0xb0638179, 0xcc899961, 0x846ee454⟩,
  ⟨0xc2606d6d, 0x9dc68b63, 0xe1f20c33, 0xfe777bbf, 0xe1257970, 0x8ada8930, 0xb0638179, 0xcc899961⟩,
  ⟨0xa7a3623f, 0xc2606d6d, 0x9dc68b63, 0xe1f20c33, 0x49f5114a, 0xe1257970, 0x8ada8930, 0xb0638179⟩,
  ⟨0xc5d53d8d, 0xa7a3623f, 0xc2606d6d, 0x9dc68b63, 0xaa47c347, 0x49f5114a, 0xe1257970, 0x8ada8930⟩,
  ⟨0x1c2c2838, 0xc5d53d8d, 0xa7a3623f, 0xc2606d6d, 0x2823ef91, 0xaa47c347, 0x49f5114a, 0xe1257970⟩,
  ⟨0xcde8037d, 0x1c2c2838, 0xc5d53d8d, 0xa7a3623f, 0x14383d8e, 0x2823ef91, 0xaa47c347, 0x49f5114a⟩,
  ⟨0xb62ec4bc, 0xcde8037d, 0x1c2c2838, 0xc5d53d8d, 0xc74c6516, 0x14383d8e, 0x2823ef91, 0xaa47c347⟩,
  ⟨0x77d37528, 0xb62ec4bc, 0xcde8037d, 0x1c2c2838, 0xedffbff8, 0xc74c6516, 0x14383d8e, 0x2823ef91⟩,
  ⟨0x363482c9, 0x77d37528, 0xb62ec4bc, 0xcde8037d, 0x6112a3b7, 0xedffbff8, 0xc74c6516, 0x14383d8e⟩,
  ⟨0xa0060b30, 0x363482c9, 0x77d37528, 0xb62ec4bc, 0xade79437, 0x6112a3b7, 0xedffbff8, 0xc74c6516⟩,
  ⟨0xea992a22, 0xa0060b30, 0x363482c9, 0x77d37528, 0x0109ab3a, 0xade79437, 0x6112a3b7, 0xedffbff8⟩,
  ⟨0x73b33bf5, 0xea992a22, 0xa0060b30, 0x363482c9, 0xba591112, 0x0109ab3a, 0xade79437, 0x6112a3b7⟩,
  ⟨0x98e12507, 0x73b33bf5, 0xea992a22, 0xa0060b30, 0x9cd9f5f6, 0xba591112, 0x0109ab3a, 0xade79437⟩,
  ⟨0xfe604df5, 0x98e12507, 0x73b33bf5, 0xea992a22, 0x59249dd3, 0x9cd9f5f6, 0xba591112, 0x0109ab3a⟩,
  ⟨0xa9a7738c, 0xfe604df5, 0x98e12507, 0x73b33bf5, 0x085f3833, 0x59249dd3, 0x9cd9f5f6, 0xba591112⟩,
  ⟨0x65a0cfe4, 0xa9a7738c, 0xfe604df5, 0x98e12507, 0xf4b002d6, 0x085f3833, 0x59249dd3, 0x9cd9f5f6⟩,
  ⟨0x41a65cb1, 0x65a0cfe4, 0xa9a7738c, 0xfe604df5, 0x0772a26b, 0xf4b002d6, 0x085f3833, 0x59249dd3⟩,
  ⟨0x34df1604, 0x41a65cb1, 0x65a0cfe4, 0xa9a7738c, 0xa507a53d, 0x0772a26b, 0xf4b002d6, 0x085f3833⟩,
  ⟨0x6dc57a8a, 0x34df1604, 0x41a65cb1, 0x65a0cfe4, 0xf0781bc8, 0xa507a53d, 0x0772a26b, 0xf4b002d6⟩,
  ⟨0x79ea687a, 0x6dc57a8a, 0x34df1604, 0x41a65cb1, 0x1efbc0a0, 0xf0781bc8, 0xa507a53d, 0x0772a26b⟩,
  ⟨0xd6670766, 0x79ea687a, 0x6dc57a8a, 0x34df1604, 0x26352d63, 0x1efbc0a0, 0xf0781bc8, 0xa507a53d⟩,
  ⟨0xdf46652f, 0xd6670766, 0x79ea687a, 0x6dc57a8a, 0x838b2711, 0x26352d63, 0x1efbc0a0, 0xf0781bc8⟩,
  ⟨0x17aa0dfe, 0xdf46652f, 0xd6670766, 0x79ea687a, 0xdecd4715, 0x838b2711, 0x26352d63, 0x1efbc0a0⟩,
  ⟨0x9d4baf93, 0x17aa0dfe, 0xdf46652f, 0xd6670766, 0xfda24c2e, 0xdecd4715, 0x838b2711, 0x26352d63⟩,
  ⟨0x26628815, 0x9d4baf93, 0x17aa0dfe, 0xdf46652f, 0xa80f11f0, 0xfda24c2e, 0xdecd4715, 0x838b2711⟩,
  ⟨0x72ab4b91, 0x26628815, 0x9d4baf93, 0x17aa0dfe, 0xb7755da1, 0xa80f11f0, 0xfda24c2e, 0xdecd4715⟩,
  ⟨0xa14c14b0, 0x72ab4b91, 0x26628815, 0x9d4baf93, 0xd57b94a9, 0xb7755da1, 0xa80f11f0, 0xfda24c2e⟩,
  ⟨0x4172328d, 0xa14c14b0, 0x72ab4b91, 0x26628815, 0xfecf0bc6, 0xd57b94a9, 0xb7755da1, 0xa80f11f0⟩,
  ⟨0x05757ceb, 0x4172328d, 0xa14c14b0, 0x72ab4b91, 0xbd714038, 0xfecf0bc6, 0xd57b94a9, 0xb7755da1⟩,
  ⟨0xf11bfaa8, 0x05757ceb, 0x4172328d, 0xa14c14b0, 0x6e5c390c, 0xbd714038, 0xfecf0bc6, 0xd57b94a9⟩,
  ⟨0x7a0508a1, 0xf11bfaa8, 0x05757ceb, 0x4172328d, 0x52f1ccf7, 0x6e5c390c, 0xbd714038, 0xfecf0bc6⟩,
  ⟨0x886e7a22, 0x7a0508a1, 0xf11bfaa8, 0x05757ceb, 0x49231c1e, 0x52f1ccf7, 0x6e5c390c, 0xbd714038⟩,
  ⟨0x101fd28f, 0x886e7a22, 0x7a0508a1, 0xf11bfaa8, 0x529e7d00, 0x49231c1e, 0x52f1ccf7, 0x6e5c390c⟩,
  ⟨0xf5702fdb, 0x101fd28f, 0x886e7a22, 0x7a0508a1, 0x9f4787c3, 0x529e7d00, 0x49231c1e, 0x52f1ccf7⟩,
  ⟨0x3ec45cdb, 0xf5702fdb, 0x101fd28f, 0x886e7a22, 0xe50e1b4f, 0x9f4787c3, 0x529e7d00, 0x49231c1e⟩,
  ⟨0x38cc9913, 0x3ec45cdb, 0xf5702fdb, 0x101fd28f, 0x54cb266b, 0xe50e1b4f, 0x9f4787c3, 0x529e7d00⟩,
  ⟨0xfcd1887b, 0x38cc9913, 0x3ec45cdb, 0xf5702fdb, 0x9b5e906c, 0x54cb266b, 0xe50e1b4f, 0x9f4787c3⟩,
  ⟨0xc062d46f, 0xfcd1887b, 0x38cc9913, 0x3ec45cdb, 0x7e44008e, 0x9b5e906c, 0x54cb266b, 0xe50e1b4f⟩,
  ⟨0xffb70472, 0xc062d46f, 0xfcd1887b, 0x38cc9913, 0x6d83bfc6, 0x7e44008e, 0x9b5e906c, 0x54cb266b⟩,
  ⟨0xb6ae8fff, 0xffb70472, 0xc062d46f, 0xfcd1887b, 0xb21bad3d, 0x6d83bfc6, 0x7e44008e, 0x9b5e906c⟩,
  ⟨0xb85e2ce9, 0xb6ae8fff, 0xffb70472, 0xc062d46f, 0x961f4894, 0xb21bad3d, 0x6d83bfc6, 0x7e44008e⟩,
  ⟨0x04d24d6c, 0xb85e2ce9, 0xb6ae8fff, 0xffb70472, 0x948d25b6, 0x961f4894, 0xb21bad3d, 0x6d83bfc6⟩,
  ⟨0xd39a2165, 0x04d24d6c, 0xb85e2ce9, 0xb6ae8fff, 0xfb121210, 0x948d25b6, 0x961f4894, 0xb21bad3d⟩,
  ⟨0x506e3058, 0xd39a2165, 0x04d24d6c, 0xb85e2ce9, 0x5ef50f24, 0xfb121210, 0x948d25b6, 0x961f4894⟩ ]
-- nist448 verified: 248d6a61d20638b8e5c026930c3e6039a33ce45964ff2167f6ecedd419db06c1 (2 block(s))
def nist448WExt0 : List Word32 := [
  0xeb8012ad, 0xa7c3ae92, 0x76e93ba2, 0xba42e743, 0x92a92204, 0xd847e75e, 0x9e160036, 0xb280a7cb,
  0xddeb1516, 0xf36586f4, 0x969cd048, 0xe959d99d, 0x6accc0ec, 0xf54cb098, 0x2af1b2da, 0xee59c4c9,
  0xa835e16a, 0x1dff4429, 0xd6e15959, 0xc397cd6e, 0x6f1801ca, 0x21574205, 0x35ff7a84, 0x9743ee78,
  0xe44183e7, 0x0d09f00d, 0x9c89af54, 0x042d5bef, 0x71f134d0, 0x0f94f463, 0x7e49dc63, 0x6f65c997,
  0x0b706583, 0x179312ca, 0x503054e9, 0xba125c39, 0x7e9392c9, 0xd5cbaa1e, 0x78e0585d, 0xf6e7611c,
  0x8ac830ce, 0x8b47a303, 0xfd6e627f, 0x8c6e2c6a, 0x4001adf1, 0x1a3dd097, 0xa9df6f62, 0x6aa60a39 ]
def nist448States0 : List Digest256 := [
  ⟨0x5d6aebb1, 0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xfa2a4606, 0x510e527f, 0x9b05688c, 0x1f83d9ab⟩,
  ⟨0x2f2d5fcf, 0x5d6aebb1, 0x6a09e667, 0xbb67ae85, 0x4eb1cfce, 0xfa2a4606, 0x510e527f, 0x9b05688c⟩,
  ⟨0x97651825, 0x2f2d5fcf, 0x5d6aebb1, 0x6a09e667, 0x62d5c49e, 0x4eb1cfce, 0xfa2a4606, 0x510e527f⟩,
  ⟨0x4a8d64d5, 0x97651825, 0x2f2d5fcf, 0x5d6aebb1, 0x6494841b, 0x62d5c49e, 0x4eb1cfce, 0xfa2a4606⟩,
  ⟨0xf921c212, 0x4a8d64d5, 0x97651825, 0x2f2d5fcf, 0x05c4f88a, 0x6494841b, 0x62d5c49e, 0x4eb1cfce⟩,
  ⟨0x55c8ef48, 0xf921c212, 0x4a8d64d5, 0x97651825, 0x7ff91c94, 0x05c4f88a, 0x6494841b, 0x62d5c49e⟩,
  ⟨0x485835b7, 0x55c8ef48, 0xf921c212, 0x4a8d64d5, 0x39a5b2ca, 0x7ff91c94, 0x05c4f88a, 0x6494841b⟩,
  ⟨0xd237e6db, 0x485835b7, 0x55c8ef48, 0xf921c212, 0xa401d211, 0x39a5b2ca, 0x7ff91c94, 0x05c4f88a⟩,
  ⟨0x359f2bce, 0xd237e6db, 0x485835b7, 0x55c8ef48, 0xc09ffec4, 0xa401d211, 0x39a5b2ca, 0x7ff91c94⟩,
  ⟨0x3a474b2b, 0x359f2bce, 0xd237e6db, 0x485835b7, 0x9037b3b8, 0xc09ffec4, 0xa401d211, 0x39a5b2ca⟩,
  ⟨0xb8e2b4cb, 0x3a474b2b, 0x359f2bce, 0xd237e6db, 0x443ed29e, 0x9037b3b8, 0xc09ffec4, 0xa401d211⟩,
  ⟨0x1762215c, 0xb8e2b4cb, 0x3a474b2b, 0x359f2bce, 0xee1c97a8, 0x443ed29e, 0x9037b3b8, 0xc09ffec4⟩,
  ⟨0x101a4861, 0x1762215c, 0xb8e2b4cb, 0x3a474b2b, 0x839a0fc9, 0xee1c97a8, 0x443ed29e, 0x9037b3b8⟩,
  ⟨0xd68e6457, 0x101a4861, 0x1762215c, 0xb8e2b4cb, 0x9243f8af, 0x839a0fc9, 0xee1c97a8, 0x443ed29e⟩,
  ⟨0xdd16cbb3, 0xd68e6457, 0x101a4861, 0x1762215c, 0x9162aded, 0x9243f8af, 0x839a0fc9, 0xee1c97a8⟩,
  ⟨0xc3486194, 0xdd16cbb3, 0xd68e6457, 0x101a4861, 0x1496a54f, 0x9162aded, 0x9243f8af, 0x839a0fc9⟩,
  ⟨0xb9dcacb1, 0xc3486194, 0xdd16cbb3, 0xd68e6457, 0xd4f64250, 0x1496a54f, 0x9162aded, 0x9243f8af⟩,
  ⟨0x046a193e, 0xb9dcacb1, 0xc3486194, 0xdd16cbb3, 0x885370b6, 0xd4f64250, 0x1496a54f, 0x9162aded⟩,
  ⟨0xf402f058, 0x046a193e, 0xb9dcacb1, 0xc3486194, 0x6f433549, 0x885370b6, 0xd4f64250, 0x1496a54f⟩,
  ⟨0x2139187b, 0xf402f058, 0x046a193e, 0xb9dcacb1, 0x7c304206, 0x6f433549, 0x885370b6, 0xd4f64250⟩,
  ⟨0xd70ac17d, 0x2139187b, 0xf402f058, 0x046a193e, 0x7cc6b262, 0x7c304206, 0x6f433549, 0x885370b6⟩,
  ⟨0x1b2b66b8, 0xd70ac17d, 0x2139187b, 0xf402f058, 0xd560b028, 0x7cc6b262, 0x7c304206, 0x6f433549⟩,
  ⟨0xae2e2d4f, 0x1b2b66b8, 0xd70ac17d, 0x2139187b, 0xf074fc95, 0xd560b028, 0x7cc6b262, 0x7c304206⟩,
  ⟨0x59fce6b9, 0xae2e2d4f, 0x1b2b66b8, 0xd70ac17d, 0xa2c7d51d, 0xf074fc95, 0xd560b028, 0x7cc6b262⟩,
  ⟨0x4a885065, 0x59fce6b9, 0xae2e2d4f, 0x1b2b66b8, 0x763597fb, 0xa2c7d51d, 0xf074fc95, 0xd560b028⟩,
  ⟨0x573221da, 0x4a885065, 0x59fce6b9, 0xae2e2d4f, 0x36e74eb4, 0x763597fb, 0xa2c7d51d, 0xf074fc95⟩,
  ⟨0x128661da, 0x573221da, 0x4a885065, 0x59fce6b9, 0x1162d575, 0x36e74eb4, 0x763597fb, 0xa2c7d51d⟩,
  ⟨0x73f858af, 0x128661da, 0x573221da, 0x4a885065, 0xe77c797f, 0x1162d575, 0x36e74eb4, 0x763597fb⟩,
  ⟨0x74bcf468, 0x73f858af, 0x128661da, 0x573221da, 0x72abaecd, 0xe77c797f, 0x1162d575, 0x36e74eb4⟩,
  ⟨0xdf7151a0, 0x74bcf468, 0x73f858af, 0x128661da, 0x7629c961, 0x72abaecd, 0xe77c797f, 0x1162d575⟩,
  ⟨0xeb43f3ed, 0xdf7151a0, 0x74bcf468, 0x73f858af, 0x0635d880, 0x7629c961, 0x72abaecd, 0xe77c797f⟩,
  ⟨0x5581ab07, 0xeb43f3ed, 0xdf7151a0, 0x74bcf468, 0xdf980085, 0x0635d880, 0x7629c961, 0x72abaecd⟩,
  ⟨0x9fc905c8, 0x5581ab07, 0xeb43f3ed, 0xdf7151a0, 0xa94d2af1, 0xdf980085, 0x0635d880, 0x7629c961⟩,
  ⟨0x9ce5a62f, 0x9fc905c8, 0x5581ab07, 0xeb43f3ed, 0x6ef3b6bd, 0xa94d2af1, 0xdf980085, 0x0635d880⟩,
  ⟨0x1df8e885, 0x9ce5a62f, 0x9fc905c8, 0x5581ab07, 0x2a9e048e, 0x6ef3b6bd, 0xa94d2af1, 0xdf980085⟩,
  ⟨0x0786dce8, 0x1df8e885, 0x9ce5a62f, 0x9fc905c8, 0xde2a21d1, 0x2a9e048e, 0x6ef3b6bd, 0xa94d2af1⟩,
  ⟨0x2c55d3a6, 0x0786dce8, 0x1df8e885, 0x9ce5a62f, 0xb067c1af, 0xde2a21d1, 0x2a9e048e, 0x6ef3b6bd⟩,
  ⟨0xa985b4be, 0x2c55d3a6, 0x0786dce8, 0x1df8e885, 0xf72bf353, 0xb067c1af, 0xde2a21d1, 0x2a9e048e⟩,
  ⟨0x91ac9d5d, 0xa985b4be, 0x2c55d3a6, 0x0786dce8, 0x68d8d590, 0xf72bf353, 0xb067c1af, 0xde2a21d1⟩,
  ⟨0x7e4d30b8, 0x91ac9d5d, 0xa985b4be, 0x2c55d3a6, 0x9f5b9b6d, 0x68d8d590, 0xf72bf353, 0xb067c1af⟩,
  ⟨0x7e056794, 0x7e4d30b8, 0x91ac9d5d, 0xa985b4be, 0x423b26c0, 0x9f5b9b6d, 0x68d8d590, 0xf72bf353⟩,
  ⟨0x508a16ab, 0x7e056794, 0x7e4d30b8, 0x91ac9d5d, 0x45459d97, 0x423b26c0, 0x9f5b9b6d, 0x68d8d590⟩,
  ⟨0xb62c7013, 0x508a16ab, 0x7e056794, 0x7e4d30b8, 0x80a92a00, 0x45459d97, 0x423b26c0, 0x9f5b9b6d⟩,
  ⟨0x167361de, 0xb62c7013, 0x508a16ab, 0x7e056794, 0x41dd3844, 0x80a92a00, 0x45459d97, 0x423b26c0⟩,
  ⟨0xde71e2f2, 0x167361de, 0xb62c7013, 0x508a16ab, 0xff61c636, 0x41dd3844, 0x80a92a00, 0x45459d97⟩,
  ⟨0x18f0d19d, 0xde71e2f2, 0x167361de, 0xb62c7013, 0x6b88472c, 0xff61c636, 0x41dd3844, 0x80a92a00⟩,
  ⟨0x165be9cd, 0x18f0d19d, 0xde71e2f2, 0x167361de, 0xa483f080, 0x6b88472c, 0xff61c636, 0x41dd3844⟩,
  ⟨0x13d82741, 0x165be9cd, 0x18f0d19d, 0xde71e2f2, 0xa7802a4d, 0xa483f080, 0x6b88472c, 0xff61c636⟩,
  ⟨0x017b9d99, 0x13d82741, 0x165be9cd, 0x18f0d19d, 0xaeb10b60, 0xa7802a4d, 0xa483f080, 0x6b88472c⟩,
  ⟨0x543c99a1, 0x017b9d99, 0x13d82741, 0x165be9cd, 0x16f134b6, 0xaeb10b60, 0xa7802a4d, 0xa483f080⟩,
  ⟨0x758ca97a, 0x543c99a1, 0x017b9d99, 0x13d82741, 0x100cf2ea, 0x16f134b6, 0xaeb10b60, 0xa7802a4d⟩,
  ⟨0x81c1cde0, 0x758ca97a, 0x543c99a1, 0x017b9d99, 0x5c47eb7b, 0x100cf2ea, 0x16f134b6, 0xaeb10b60⟩,
  ⟨0xb8d55619, 0x81c1cde0, 0x758ca97a, 0x543c99a1, 0x1c806a61, 0x5c47eb7b, 0x100cf2ea, 0x16f134b6⟩,
  ⟨0x1d6de87a, 0xb8d55619, 0x81c1cde0, 0x758ca97a, 0x3443bed4, 0x1c806a61, 0x5c47eb7b, 0x100cf2ea⟩,
  ⟨0xf907b313, 0x1d6de87a, 0xb8d55619, 0x81c1cde0, 0x61a41711, 0x3443bed4, 0x1c806a61, 0x5c47eb7b⟩,
  ⟨0x9e57c4a0, 0xf907b313, 0x1d6de87a, 0xb8d55619, 0xeec13548, 0x61a41711, 0x3443bed4, 0x1c806a61⟩,
  ⟨0x71629856, 0x9e57c4a0, 0xf907b313, 0x1d6de87a, 0x2f6c8c4e, 0xeec13548, 0x61a41711, 0x3443bed4⟩,
  ⟨0x7c015a2c, 0x71629856, 0x9e57c4a0, 0xf907b313, 0xcb9d3dd0, 0x2f6c8c4e, 0xeec13548, 0x61a41711⟩,
  ⟨0x921fccb6, 0x7c015a2c, 0x71629856, 0x9e57c4a0, 0x43d8a034, 0xcb9d3dd0, 0x2f6c8c4e, 0xeec13548⟩,
  ⟨0xe18f259a, 0x921fccb6, 0x7c015a2c, 0x71629856, 0x51e15869, 0x43d8a034, 0xcb9d3dd0, 0x2f6c8c4e⟩,
  ⟨0xbcfce922, 0xe18f259a, 0x921fccb6, 0x7c015a2c, 0x962d8621, 0x51e15869, 0x43d8a034, 0xcb9d3dd0⟩,
  ⟨0xf6f443f8, 0xbcfce922, 0xe18f259a, 0x921fccb6, 0xacc75916, 0x962d8621, 0x51e15869, 0x43d8a034⟩,
  ⟨0x86126910, 0xf6f443f8, 0xbcfce922, 0xe18f259a, 0x2fc08f85, 0xacc75916, 0x962d8621, 0x51e15869⟩,
  ⟨0x1bdc6f6f, 0x86126910, 0xf6f443f8, 0xbcfce922, 0x25d2430a, 0x2fc08f85, 0xacc75916, 0x962d8621⟩ ]
/-- Intermediate NIST FIPS 180-4 SHA-256 hash state `H^(1)` after compressing `nist448Block0`. -/
def nist448Mid0 : Digest256 := ⟨0x85e655d6, 0x417a1795, 0x3363376a, 0x624cde5c, 0x76e09589, 0xcac5f811, 0xcc4b32c1, 0xf20e533a⟩
def nist448WExt1 : List Word32 := [
  0x00000000, 0x00d80000, 0x00000000, 0x00003677, 0x00000000, 0x1df5600d, 0x000001c0, 0x1c00501c,
  0x01b00000, 0x220a8d94, 0x0000a365, 0x177017e7, 0x63d38035, 0x090ab713, 0x4c7539ca, 0x0f19a8c9,
  0x5df4b0c4, 0xe257036a, 0xc97bb6f1, 0xc5b46f4d, 0xf8253c4e, 0xa558d189, 0x78696285, 0xed07117f,
  0x107358f6, 0x390ae496, 0x565010a2, 0xc51d7d44, 0x9e74c972, 0x6614b561, 0x30fc129d, 0x9ac684a8,
  0x2b658dbd, 0xe290f793, 0x9eebb24c, 0x9713b5de, 0x41061ab7, 0xe022e23b, 0x0772079e, 0x7de22d9c,
  0xc8b83778, 0x75a79849, 0xd93dbddb, 0x0a036c9d, 0xcb4f6ac6, 0x823f97e2, 0xea2f2a7a, 0xb9018b52 ]
def nist448States1 : List Digest256 := [
  ⟨0x7c20c838, 0x85e655d6, 0x417a1795, 0x3363376a, 0x4670ae6e, 0x76e09589, 0xcac5f811, 0xcc4b32c1⟩,
  ⟨0x7c3c0f86, 0x7c20c838, 0x85e655d6, 0x417a1795, 0x8c51be64, 0x4670ae6e, 0x76e09589, 0xcac5f811⟩,
  ⟨0xfd1eebdc, 0x7c3c0f86, 0x7c20c838, 0x85e655d6, 0xaf71b9ea, 0x8c51be64, 0x4670ae6e, 0x76e09589⟩,
  ⟨0xf268faa9, 0xfd1eebdc, 0x7c3c0f86, 0x7c20c838, 0xe20362ef, 0xaf71b9ea, 0x8c51be64, 0x4670ae6e⟩,
  ⟨0x185a5d79, 0xf268faa9, 0xfd1eebdc, 0x7c3c0f86, 0x8dff3001, 0xe20362ef, 0xaf71b9ea, 0x8c51be64⟩,
  ⟨0x3eeb6c06, 0x185a5d79, 0xf268faa9, 0xfd1eebdc, 0xfe20cda6, 0x8dff3001, 0xe20362ef, 0xaf71b9ea⟩,
  ⟨0x89bba3f1, 0x3eeb6c06, 0x185a5d79, 0xf268faa9, 0x0a34df03, 0xfe20cda6, 0x8dff3001, 0xe20362ef⟩,
  ⟨0xbf9a93a0, 0x89bba3f1, 0x3eeb6c06, 0x185a5d79, 0x059abdd1, 0x0a34df03, 0xfe20cda6, 0x8dff3001⟩,
  ⟨0x2c096744, 0xbf9a93a0, 0x89bba3f1, 0x3eeb6c06, 0xabfa465b, 0x059abdd1, 0x0a34df03, 0xfe20cda6⟩,
  ⟨0x2d964e86, 0x2c096744, 0xbf9a93a0, 0x89bba3f1, 0xaa27ed82, 0xabfa465b, 0x059abdd1, 0x0a34df03⟩,
  ⟨0x5b35025b, 0x2d964e86, 0x2c096744, 0xbf9a93a0, 0x10e77723, 0xaa27ed82, 0xabfa465b, 0x059abdd1⟩,
  ⟨0x5eb4ec40, 0x5b35025b, 0x2d964e86, 0x2c096744, 0xe11b4548, 0x10e77723, 0xaa27ed82, 0xabfa465b⟩,
  ⟨0x35ee996d, 0x5eb4ec40, 0x5b35025b, 0x2d964e86, 0x5c24e2a2, 0xe11b4548, 0x10e77723, 0xaa27ed82⟩,
  ⟨0xd74080fa, 0x35ee996d, 0x5eb4ec40, 0x5b35025b, 0x68aa893f, 0x5c24e2a2, 0xe11b4548, 0x10e77723⟩,
  ⟨0x0cea5cbc, 0xd74080fa, 0x35ee996d, 0x5eb4ec40, 0x60356548, 0x68aa893f, 0x5c24e2a2, 0xe11b4548⟩,
  ⟨0x16a8cc79, 0x0cea5cbc, 0xd74080fa, 0x35ee996d, 0x0fcb1f6f, 0x60356548, 0x68aa893f, 0x5c24e2a2⟩,
  ⟨0xf16f634e, 0x16a8cc79, 0x0cea5cbc, 0xd74080fa, 0x8b21cdc1, 0x0fcb1f6f, 0x60356548, 0x68aa893f⟩,
  ⟨0x23dcb6c2, 0xf16f634e, 0x16a8cc79, 0x0cea5cbc, 0xca9182d3, 0x8b21cdc1, 0x0fcb1f6f, 0x60356548⟩,
  ⟨0xdcff40fd, 0x23dcb6c2, 0xf16f634e, 0x16a8cc79, 0x69bf7b95, 0xca9182d3, 0x8b21cdc1, 0x0fcb1f6f⟩,
  ⟨0x76f1a2bc, 0xdcff40fd, 0x23dcb6c2, 0xf16f634e, 0x0dc84bb1, 0x69bf7b95, 0xca9182d3, 0x8b21cdc1⟩,
  ⟨0x20aad899, 0x76f1a2bc, 0xdcff40fd, 0x23dcb6c2, 0xcc4769f2, 0x0dc84bb1, 0x69bf7b95, 0xca9182d3⟩,
  ⟨0xd44dc81a, 0x20aad899, 0x76f1a2bc, 0xdcff40fd, 0x5bace62d, 0xcc4769f2, 0x0dc84bb1, 0x69bf7b95⟩,
  ⟨0xf13ae55b, 0xd44dc81a, 0x20aad899, 0x76f1a2bc, 0x966aa287, 0x5bace62d, 0xcc4769f2, 0x0dc84bb1⟩,
  ⟨0xa4195b91, 0xf13ae55b, 0xd44dc81a, 0x20aad899, 0xeddbd6ed, 0x966aa287, 0x5bace62d, 0xcc4769f2⟩,
  ⟨0x4984fa79, 0xa4195b91, 0xf13ae55b, 0xd44dc81a, 0xa530d939, 0xeddbd6ed, 0x966aa287, 0x5bace62d⟩,
  ⟨0xaa6cb982, 0x4984fa79, 0xa4195b91, 0xf13ae55b, 0x0b5eeea4, 0xa530d939, 0xeddbd6ed, 0x966aa287⟩,
  ⟨0x9450fbbc, 0xaa6cb982, 0x4984fa79, 0xa4195b91, 0x09166dda, 0x0b5eeea4, 0xa530d939, 0xeddbd6ed⟩,
  ⟨0x0d936bab, 0x9450fbbc, 0xaa6cb982, 0x4984fa79, 0x6e495d4b, 0x09166dda, 0x0b5eeea4, 0xa530d939⟩,
  ⟨0xd958b529, 0x0d936bab, 0x9450fbbc, 0xaa6cb982, 0xc2fa99b1, 0x6e495d4b, 0x09166dda, 0x0b5eeea4⟩,
  ⟨0x1cfa5eb0, 0xd958b529, 0x0d936bab, 0x9450fbbc, 0x6c49db9f, 0xc2fa99b1, 0x6e495d4b, 0x09166dda⟩,
  ⟨0x02ef3a5f, 0x1cfa5eb0, 0xd958b529, 0x0d936bab, 0x5da10665, 0x6c49db9f, 0xc2fa99b1, 0x6e495d4b⟩,
  ⟨0xb0eab1c5, 0x02ef3a5f, 0x1cfa5eb0, 0xd958b529, 0xf6d93952, 0x5da10665, 0x6c49db9f, 0xc2fa99b1⟩,
  ⟨0x0bfba73c, 0xb0eab1c5, 0x02ef3a5f, 0x1cfa5eb0, 0x8b99e3a9, 0xf6d93952, 0x5da10665, 0x6c49db9f⟩,
  ⟨0x4bd1df96, 0x0bfba73c, 0xb0eab1c5, 0x02ef3a5f, 0x905e44ac, 0x8b99e3a9, 0xf6d93952, 0x5da10665⟩,
  ⟨0x9907f1b6, 0x4bd1df96, 0x0bfba73c, 0xb0eab1c5, 0x66c3043d, 0x905e44ac, 0x8b99e3a9, 0xf6d93952⟩,
  ⟨0xecde4e0d, 0x9907f1b6, 0x4bd1df96, 0x0bfba73c, 0x5dc119e6, 0x66c3043d, 0x905e44ac, 0x8b99e3a9⟩,
  ⟨0x2f11c939, 0xecde4e0d, 0x9907f1b6, 0x4bd1df96, 0xfed4ce1d, 0x5dc119e6, 0x66c3043d, 0x905e44ac⟩,
  ⟨0xd949682b, 0x2f11c939, 0xecde4e0d, 0x9907f1b6, 0x32d99008, 0xfed4ce1d, 0x5dc119e6, 0x66c3043d⟩,
  ⟨0xadca7a96, 0xd949682b, 0x2f11c939, 0xecde4e0d, 0xc6cce4ff, 0x32d99008, 0xfed4ce1d, 0x5dc119e6⟩,
  ⟨0x221b8a5a, 0xadca7a96, 0xd949682b, 0x2f11c939, 0x0b82c5eb, 0xc6cce4ff, 0x32d99008, 0xfed4ce1d⟩,
  ⟨0x12d97845, 0x221b8a5a, 0xadca7a96, 0xd949682b, 0xe4213ca2, 0x0b82c5eb, 0xc6cce4ff, 0x32d99008⟩,
  ⟨0x2c794876, 0x12d97845, 0x221b8a5a, 0xadca7a96, 0xff6759ba, 0xe4213ca2, 0x0b82c5eb, 0xc6cce4ff⟩,
  ⟨0x8300fca2, 0x2c794876, 0x12d97845, 0x221b8a5a, 0xe0e3457c, 0xff6759ba, 0xe4213ca2, 0x0b82c5eb⟩,
  ⟨0xf2ad6322, 0x8300fca2, 0x2c794876, 0x12d97845, 0xcc48c7f3, 0xe0e3457c, 0xff6759ba, 0xe4213ca2⟩,
  ⟨0x0f154e11, 0xf2ad6322, 0x8300fca2, 0x2c794876, 0x6f9517cb, 0xcc48c7f3, 0xe0e3457c, 0xff6759ba⟩,
  ⟨0x104a7db4, 0x0f154e11, 0xf2ad6322, 0x8300fca2, 0x5348e8f6, 0x6f9517cb, 0xcc48c7f3, 0xe0e3457c⟩,
  ⟨0x0b3303a7, 0x104a7db4, 0x0f154e11, 0xf2ad6322, 0xbbe1c39a, 0x5348e8f6, 0x6f9517cb, 0xcc48c7f3⟩,
  ⟨0xd7354d5b, 0x0b3303a7, 0x104a7db4, 0x0f154e11, 0xaad55b6b, 0xbbe1c39a, 0x5348e8f6, 0x6f9517cb⟩,
  ⟨0xb736d7a6, 0xd7354d5b, 0x0b3303a7, 0x104a7db4, 0x68f25260, 0xaad55b6b, 0xbbe1c39a, 0x5348e8f6⟩,
  ⟨0x2748e5ec, 0xb736d7a6, 0xd7354d5b, 0x0b3303a7, 0xd4b58576, 0x68f25260, 0xaad55b6b, 0xbbe1c39a⟩,
  ⟨0xd8aabcf9, 0x2748e5ec, 0xb736d7a6, 0xd7354d5b, 0x27844711, 0xd4b58576, 0x68f25260, 0xaad55b6b⟩,
  ⟨0x1a6bcf6a, 0xd8aabcf9, 0x2748e5ec, 0xb736d7a6, 0xff5e99d0, 0x27844711, 0xd4b58576, 0x68f25260⟩,
  ⟨0x4eca6fa0, 0x1a6bcf6a, 0xd8aabcf9, 0x2748e5ec, 0x989ed071, 0xff5e99d0, 0x27844711, 0xd4b58576⟩,
  ⟨0xec02560a, 0x4eca6fa0, 0x1a6bcf6a, 0xd8aabcf9, 0x7151df8e, 0x989ed071, 0xff5e99d0, 0x27844711⟩,
  ⟨0xd9f0c115, 0xec02560a, 0x4eca6fa0, 0x1a6bcf6a, 0x624150c4, 0x7151df8e, 0x989ed071, 0xff5e99d0⟩,
  ⟨0x92952710, 0xd9f0c115, 0xec02560a, 0x4eca6fa0, 0x226806d6, 0x624150c4, 0x7151df8e, 0x989ed071⟩,
  ⟨0x20d4d0e4, 0x92952710, 0xd9f0c115, 0xec02560a, 0x4e515a4d, 0x226806d6, 0x624150c4, 0x7151df8e⟩,
  ⟨0x4348eb1f, 0x20d4d0e4, 0x92952710, 0xd9f0c115, 0xc21eddf9, 0x4e515a4d, 0x226806d6, 0x624150c4⟩,
  ⟨0x286fe5f0, 0x4348eb1f, 0x20d4d0e4, 0x92952710, 0x54076664, 0xc21eddf9, 0x4e515a4d, 0x226806d6⟩,
  ⟨0x1c4cddd9, 0x286fe5f0, 0x4348eb1f, 0x20d4d0e4, 0xf487a853, 0x54076664, 0xc21eddf9, 0x4e515a4d⟩,
  ⟨0xa9f181dd, 0x1c4cddd9, 0x286fe5f0, 0x4348eb1f, 0x27ccb387, 0xf487a853, 0x54076664, 0xc21eddf9⟩,
  ⟨0xb25cef29, 0xa9f181dd, 0x1c4cddd9, 0x286fe5f0, 0x2aa1bb13, 0x27ccb387, 0xf487a853, 0x54076664⟩,
  ⟨0x908c2123, 0xb25cef29, 0xa9f181dd, 0x1c4cddd9, 0x9a392956, 0x2aa1bb13, 0x27ccb387, 0xf487a853⟩,
  ⟨0x9ea7148b, 0x908c2123, 0xb25cef29, 0xa9f181dd, 0x2c5c4ed0, 0x9a392956, 0x2aa1bb13, 0x27ccb387⟩ ]

theorem sha256K_length : sha256K.length = 64 := rfl

theorem add32_lt_mod32 (a b : Word32) : add32 a b < MOD32 :=
  Nat.mod_lt (a + b) (by decide : 0 < MOD32)

def nistEmptyBlock0 : List Word32 :=
  [0x80000000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

def nistAbcBlock0 : List Word32 :=
  [0x61626380, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 24]

def nist448Block0 : List Word32 :=
  [0x61626364, 0x62636465, 0x63646566, 0x64656667,
   0x65666768, 0x66676869, 0x6768696a, 0x68696a6b,
   0x696a6b6c, 0x6a6b6c6d, 0x6b6c6d6e, 0x6c6d6e6f,
   0x6d6e6f70, 0x6e6f7071, 0x80000000, 0]

def nist448Block1 : List Word32 :=
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 448]

theorem sha256_empty_nist : sha256Bytes [] = nistEmptyDigest := by
  have hblk : sha256Bytes [] = compressBlock sha256IV nistEmptyBlock0 :=
    sha256Bytes_one_block [] nistEmptyBlock0 rfl ⟨0x80, (sha256Pad []).tail, rfl⟩ rfl
  rw [hblk, compressBlock_of_trace sha256IV nistEmptyBlock0 nistEmptyWExt0 nistEmptyStates0 rfl rfl]
  rfl

theorem sha256_abc_nist : sha256Bytes nistAbcBytes = nistAbcDigest := by
  have hblk : sha256Bytes nistAbcBytes = compressBlock sha256IV nistAbcBlock0 :=
    sha256Bytes_one_block nistAbcBytes nistAbcBlock0 rfl ⟨0x61, (sha256Pad nistAbcBytes).tail, rfl⟩ rfl
  rw [hblk, compressBlock_of_trace sha256IV nistAbcBlock0 nistAbcWExt0 nistAbcStates0 rfl rfl]
  rfl

private def nist448P0 : List Nat :=
  nist448BitBytes ++ (0x80 :: mkZeroBytes 7)

private def nist448P1 : List Nat :=
  mkZeroBytes 56 ++ uint64BigEndianBytes 448

theorem sha256_448bit_nist : sha256Bytes nist448BitBytes = nist448BitDigest := by
  have hpad : sha256Pad nist448BitBytes = nist448P0 ++ nist448P1 := by
    have h0 : sha256Pad nist448BitBytes =
        nist448BitBytes ++ (0x80 :: (mkZeroBytes (7 + 56) ++ uint64BigEndianBytes 448)) := rfl
    rw [h0, mkZeroBytes_add 7 56, List.append_assoc, ← List.cons_append, ← List.append_assoc]
    rfl
  have hblk :
      sha256Bytes nist448BitBytes =
      compressBlock (compressBlock sha256IV nist448Block0) nist448Block1 :=
    sha256Bytes_two_blocks_split nist448BitBytes nist448P0 nist448P1 nist448Block0 nist448Block1
      hpad rfl rfl
      ⟨0x61, nist448P0.tail, rfl⟩ rfl
      ⟨0x00, nist448P1.tail, rfl⟩ rfl
  have hmid : compressBlock sha256IV nist448Block0 = nist448Mid0 := by
    rw [compressBlock_of_trace sha256IV nist448Block0 nist448WExt0 nist448States0 rfl rfl]
    rfl
  rw [hblk, hmid, compressBlock_of_trace nist448Mid0 nist448Block1 nist448WExt1 nist448States1 rfl rfl]
  rfl

/-! ### Cross-Repo `padSha256` Alias & Block-Alignment Theorems (`v1.9.0`) -/

/-- Canonical SHA-256 padding alias matching downstream `padSha256` proof motifs. -/
def padSha256 (msg : List Nat) : List Nat := sha256Pad msg

private theorem mkZeroBytes_length : ∀ n : Nat, (mkZeroBytes n).length = n
  | 0 => rfl
  | n + 1 => congrArg Nat.succ (mkZeroBytes_length n)

private theorem uint64BigEndianBytes_length (v : Nat) :
    (uint64BigEndianBytes v).length = 8 := rfl

theorem padSha256_eq_sha256Pad (msg : List Nat) : padSha256 msg = sha256Pad msg := rfl

theorem padSha256_nonempty (msg : List Nat) : 0 < (padSha256 msg).length := by
  unfold padSha256 sha256Pad
  rw [List.length_append, List.length_cons]
  exact Nat.add_pos_right _ (Nat.succ_pos _)

private theorem add_mod64_zero_of_eq {k m : Nat} (h : k = 64 * m) : k % 64 = 0 := by
  rw [h, Nat.mul_comm 64 m]
  exact Nat.mul_mod_left m 64

theorem padSha256_len_mod_64 (msg : List Nat) : (padSha256 msg).length % 64 = 0 := by
  unfold padSha256 sha256Pad
  rw [List.length_append, List.length_cons, List.length_append,
      mkZeroBytes_length, uint64BigEndianBytes_length]
  have hre : msg.length + ((if (msg.length + 1) % 64 ≤ 56 then 56 - (msg.length + 1) % 64 else 120 - (msg.length + 1) % 64) + 8 + 1) =
      (msg.length + 1) + (if (msg.length + 1) % 64 ≤ 56 then 56 - (msg.length + 1) % 64 else 120 - (msg.length + 1) % 64) + 8 := by
    rw [Nat.add_comm ((if (msg.length + 1) % 64 ≤ 56 then 56 - (msg.length + 1) % 64 else 120 - (msg.length + 1) % 64) + 8) 1,
        ← Nat.add_assoc msg.length 1, ← Nat.add_assoc]
  rw [hre]
  have hdiv : msg.length + 1 = 64 * ((msg.length + 1) / 64) + (msg.length + 1) % 64 :=
    (Nat.div_add_mod (msg.length + 1) 64).symm
  have hr : (msg.length + 1) % 64 < 64 := Nat.mod_lt _ (by decide)
  split
  · rename_i hle
    apply add_mod64_zero_of_eq (m := (msg.length + 1) / 64 + 1)
    calc
      msg.length + 1 + (56 - (msg.length + 1) % 64) + 8
          = (64 * ((msg.length + 1) / 64) + (msg.length + 1) % 64) +
              (56 - (msg.length + 1) % 64) + 8 := by
            exact congrArg (fun x => x + (56 - (msg.length + 1) % 64) + 8) hdiv
      _ = 64 * ((msg.length + 1) / 64) +
            ((msg.length + 1) % 64 + (56 - (msg.length + 1) % 64)) + 8 := by
            rw [Nat.add_assoc (64 * ((msg.length + 1) / 64))]
      _ = 64 * ((msg.length + 1) / 64) + 56 + 8 := by rw [Nat.add_sub_of_le hle]
      _ = 64 * ((msg.length + 1) / 64) + 64 := by rw [Nat.add_assoc]
      _ = 64 * ((msg.length + 1) / 64 + 1) := (Nat.mul_succ 64 ((msg.length + 1) / 64)).symm
  · have hr120 : (msg.length + 1) % 64 ≤ 120 := Nat.le_trans (Nat.le_of_lt hr) (by decide)
    apply add_mod64_zero_of_eq (m := (msg.length + 1) / 64 + 2)
    calc
      msg.length + 1 + (120 - (msg.length + 1) % 64) + 8
          = (64 * ((msg.length + 1) / 64) + (msg.length + 1) % 64) +
              (120 - (msg.length + 1) % 64) + 8 := by
            exact congrArg (fun x => x + (120 - (msg.length + 1) % 64) + 8) hdiv
      _ = 64 * ((msg.length + 1) / 64) +
            ((msg.length + 1) % 64 + (120 - (msg.length + 1) % 64)) + 8 := by
            rw [Nat.add_assoc (64 * ((msg.length + 1) / 64))]
      _ = 64 * ((msg.length + 1) / 64) + 120 + 8 := by rw [Nat.add_sub_of_le hr120]
      _ = 64 * ((msg.length + 1) / 64) + 64 * 2 := by rw [Nat.add_assoc]
      _ = 64 * ((msg.length + 1) / 64 + 2) := (Nat.mul_add 64 ((msg.length + 1) / 64) 2).symm

/-! ### `v2.4.0` Canonical NIST FIPS 180-4 448-Bit & Single-Block State Compression Motifs (`[]` Zero-Axiom) -/

/-- Exact NIST FIPS 180-4 448-bit block-0 compression produces intermediate state `H^(1) = nist448Mid0`. -/
theorem nist448_block0_compress_exact :
    compressBlock sha256IV nist448Block0 = nist448Mid0 := by
  rw [compressBlock_of_trace sha256IV nist448Block0 nist448WExt0 nist448States0 rfl rfl]
  rfl

/-- Exact NIST FIPS 180-4 448-bit two-block compression chain (`block0 -> block1`) produces
    digest `248d6a61d20638b8e5c026930c3e6039a33ce45964ff2167f6ecedd419db06c1`. -/
theorem nist448_two_block_chain_exact :
    compressBlock (compressBlock sha256IV nist448Block0) nist448Block1 = nist448BitDigest := by
  rw [nist448_block0_compress_exact,
      compressBlock_of_trace nist448Mid0 nist448Block1 nist448WExt1 nist448States1 rfl rfl]
  rfl

/-- Head of `nist448States0` matches round 0 applied to NIST initial state `sha256IV`,
    preserving all six shifted register lanes (`h1..h3`, `h5..h7`) from `sha256IV`. -/
theorem nist448States0_head_eq_init :
    nist448States0.head? =
      some (compressRound (listGet0 sha256K 0) (listGet0 nist448Block0 0) sha256IV) ∧
    (match nist448States0 with
     | s :: _ =>
         s.h1 = sha256IV.h0 ∧ s.h2 = sha256IV.h1 ∧ s.h3 = sha256IV.h2 ∧
         s.h5 = sha256IV.h4 ∧ s.h6 = sha256IV.h5 ∧ s.h7 = sha256IV.h6
     | [] => False) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Both canonical NIST FIPS 180-4 448-bit compression state traces have exact length 64 rounds. -/
theorem nist448States0_len_exact :
    nist448States0.length = 64 ∧ nist448States1.length = 64 :=
  ⟨rfl, rfl⟩

/-- Zero-axiom single-block golden state compression witness for NIST empty message `""`. -/
theorem nist256_empty_block_compress_exact :
    compressBlock sha256IV nistEmptyBlock0 = nistEmptyDigest := by
  rw [compressBlock_of_trace sha256IV nistEmptyBlock0 nistEmptyWExt0 nistEmptyStates0 rfl rfl]
  rfl

/-- Zero-axiom single-block golden state compression witness for NIST message `"abc"`. -/
theorem nist256_abc_block_compress_exact :
    compressBlock sha256IV nistAbcBlock0 = nistAbcDigest := by
  rw [compressBlock_of_trace sha256IV nistAbcBlock0 nistAbcWExt0 nistAbcStates0 rfl rfl]
  rfl

/-- Concrete zero-axiom (`[]`) non-vacuity witness (`ESC-05` cure) certifying message length,
    block widths, 64-round schedule/state trace verification, exact two-block chaining, and
    non-trivial state transitions `sha256IV ≠ nist448Mid0 ≠ nist448BitDigest`. -/
theorem nist448_golden_state_witness :
    nist448Msg.length = 56 ∧
    nist448Block0.length = 16 ∧
    nist448Block1.length = 16 ∧
    nist448States0.length = 64 ∧
    nist448States1.length = 64 ∧
    checkScheduleTrace 48 nist448Block0.reverse nist448WExt0 = true ∧
    checkRoundTrace sha256K (appendRev nist448WExt0 nist448Block0.reverse) sha256IV nist448States0 = true ∧
    checkScheduleTrace 48 nist448Block1.reverse nist448WExt1 = true ∧
    checkRoundTrace sha256K (appendRev nist448WExt1 nist448Block1.reverse) nist448Mid0 nist448States1 = true ∧
    digestEq (compressBlock sha256IV nist448Block0) nist448Mid0 = true ∧
    digestEq (compressBlock (compressBlock sha256IV nist448Block0) nist448Block1) nist448BitDigest = true ∧
    digestEq nist448Mid0 sha256IV = false ∧
    digestEq nist448BitDigest nist448Mid0 = false := by
  rw [nist448_two_block_chain_exact, nist448_block0_compress_exact]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end ConstellationCore.CryptoPrim
