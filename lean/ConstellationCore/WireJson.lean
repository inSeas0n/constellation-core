/-
  ConstellationCore.WireJson — Pillar 10: Canonical Big-Endian Wire Codecs,
  Lowercase Hex Encoders & Deterministic Escape-Safe Golden-Vector JSON Emitters.
  Pure Init-only Lean 4.37.0 (zero Mathlib, zero Classical.choice, zero Quot.sound, zero sorryAx).
  Axiom ceiling: strictly <= {propext} (72 [], 35 [propext] across all 107 public theorems; 0 Quot.sound).
-/
import ConstellationCore.RatQ
import ConstellationCore.CertComb
import ConstellationCore.CryptoPrim
import ConstellationCore.ByteSec

namespace ConstellationCore.WireJson

open ConstellationCore
open ConstellationCore.CertComb
open ConstellationCore.CryptoPrim
open ConstellationCore.ByteSec

/-! ### 1. Big-Endian Wire Codecs (`BE16`, `BE32`, `BE64`) & Bounded Slice Extraction -/

def POW16 : Nat := 65536

/-- Encode a natural number modulo `2^16` into 2 big-endian byte values. -/
def writeBE16 (v : Nat) : List Nat :=
  [(v / 256) % 256, v % 256]

/-- Decode 2 big-endian bytes from the head of a byte list (returns `none` if truncated). -/
def readBE16 : List Nat → Option Nat
  | [] => none
  | [_] => none
  | b0 :: b1 :: _ => some (b0 * 256 + b1)

/-- Encode a natural number modulo `2^32` into 4 big-endian byte values. -/
def writeBE32 (v : Nat) : List Nat :=
  [(v / 16777216) % 256, (v / 65536) % 256, (v / 256) % 256, v % 256]

/-- Decode 4 big-endian bytes from the head of a byte list (returns `none` if truncated). -/
def readBE32 : List Nat → Option Nat
  | [] => none
  | [_] => none
  | [_, _] => none
  | [_, _, _] => none
  | b0 :: b1 :: b2 :: b3 :: _ => some (((b0 * 256 + b1) * 256 + b2) * 256 + b3)

/-- Encode a natural number modulo `2^64` into 8 big-endian byte values. -/
def writeBE64 (v : Nat) : List Nat :=
  writeBE32 (v / POW32) ++ writeBE32 (v % POW32)

/-- Decode 8 big-endian bytes from the head of a byte list (returns `none` if truncated). -/
def readBE64 : List Nat → Option Nat
  | b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: _ =>
    let hi := ((b0 * 256 + b1) * 256 + b2) * 256 + b3
    let lo := ((b4 * 256 + b5) * 256 + b6) * 256 + b7
    some (hi * POW32 + lo)
  | [] => none
  | [_] => none
  | [_, _] => none
  | [_, _, _] => none
  | [_, _, _, _] => none
  | [_, _, _, _, _] => none
  | [_, _, _, _, _, _] => none
  | [_, _, _, _, _, _, _] => none

/-- Executable bounds gate for reading a 4-byte BE32 field at offset `off` inside `cap`. -/
def wireSliceBE32Valid (off cap : Nat) : Bool :=
  sliceInBounds off 4 cap

private theorem div_mod_256 (x : Nat) : (x / 256) * 256 + x % 256 = x := by
  rw [Nat.mul_comm]
  exact Nat.div_add_mod x 256

private theorem div_lt_of_lt_mul_nochoice {a b c : Nat} (h : a < b * c) : a / b < c := by
  cases Nat.lt_or_ge (a / b) c with
  | inl hlt => exact hlt
  | inr hge =>
    have hmul : c * b ≤ (a / b) * b := Nat.mul_le_mul_right b hge
    have hle : (a / b) * b ≤ a := Nat.div_mul_le_self a b
    have hcb : b * c ≤ a := by
      rw [Nat.mul_comm]
      exact Nat.le_trans hmul hle
    exact False.elim (Nat.not_lt_of_ge hcb h)

private theorem mod_256_isByte (x : Nat) : isByte (x % 256) = true :=
  decide_eq_true (Nat.le_of_lt_succ (Nat.mod_lt x (by decide : 0 < 256)))

private theorem allBytes_append (xs ys : List Nat)
    (hx : allBytes xs = true) (hy : allBytes ys = true) :
    allBytes (xs ++ ys) = true := by
  induction xs with
  | nil => exact hy
  | cons b tl ih =>
    show (isByte b && allBytes (tl ++ ys)) = true
    have hb : isByte b = true := CertComb.bool_and_left hx
    have htl : allBytes tl = true := CertComb.bool_and_right hx
    rw [hb, ih htl]
    rfl

theorem writeBE16_length (v : Nat) : (writeBE16 v).length = 2 := rfl

theorem writeBE32_length (v : Nat) : (writeBE32 v).length = 4 := rfl

theorem writeBE64_length (v : Nat) : (writeBE64 v).length = 8 := rfl

theorem writeBE16_allBytes (v : Nat) : allBytes (writeBE16 v) = true := by
  show (isByte ((v / 256) % 256) && (isByte (v % 256) && true)) = true
  rw [mod_256_isByte, mod_256_isByte]
  rfl

theorem writeBE32_allBytes (v : Nat) : allBytes (writeBE32 v) = true := by
  show (isByte ((v / 16777216) % 256) &&
       (isByte ((v / 65536) % 256) &&
       (isByte ((v / 256) % 256) &&
       (isByte (v % 256) && true)))) = true
  rw [mod_256_isByte, mod_256_isByte, mod_256_isByte, mod_256_isByte]
  rfl

theorem writeBE64_allBytes (v : Nat) : allBytes (writeBE64 v) = true :=
  allBytes_append (writeBE32 (v / POW32)) (writeBE32 (v % POW32))
    (writeBE32_allBytes (v / POW32)) (writeBE32_allBytes (v % POW32))

theorem readBE16_writeBE16_roundtrip (v : Nat) (hv : v < POW16) :
    readBE16 (writeBE16 v) = some v := by
  have hq : v / 256 < 256 := div_lt_of_lt_mul_nochoice hv
  show some (((v / 256) % 256) * 256 + v % 256) = some v
  rw [Nat.mod_eq_of_lt hq, div_mod_256 v]

theorem readBE32_writeBE32_roundtrip (v : Nat) (hv : v < POW32) :
    readBE32 (writeBE32 v) = some v := by
  have h1 : v / 16777216 < 256 := div_lt_of_lt_mul_nochoice hv
  have hd1 : v / 16777216 = (v / 65536) / 256 := by
    rw [Nat.div_div_eq_div_mul]
  have hd2 : v / 65536 = (v / 256) / 256 := by
    rw [Nat.div_div_eq_div_mul]
  show some (((((v / 16777216) % 256) * 256 + (v / 65536) % 256) * 256 +
        (v / 256) % 256) * 256 + v % 256) = some v
  rw [Nat.mod_eq_of_lt h1, hd1, div_mod_256 (v / 65536), hd2,
      div_mod_256 (v / 256), div_mod_256 v]

theorem readBE64_writeBE64_roundtrip (v : Nat) (hv : v < POW64) :
    readBE64 (writeBE64 v) = some v := by
  have hhi_lt : v / POW32 < POW32 := div_lt_of_lt_mul_nochoice hv
  have hlo_lt : v % POW32 < POW32 := Nat.mod_lt v (by decide : 0 < POW32)
  have hhi_eq : readBE32 (writeBE32 (v / POW32)) = some (v / POW32) :=
    readBE32_writeBE32_roundtrip (v / POW32) hhi_lt
  have hlo_eq : readBE32 (writeBE32 (v % POW32)) = some (v % POW32) :=
    readBE32_writeBE32_roundtrip (v % POW32) hlo_lt
  have hhi :
      ((((v / POW32 / 16777216) % 256) * 256 + (v / POW32 / 65536) % 256) * 256 +
        (v / POW32 / 256) % 256) * 256 + (v / POW32) % 256 = v / POW32 :=
    Option.some.inj hhi_eq
  have hlo :
      ((((v % POW32 / 16777216) % 256) * 256 + (v % POW32 / 65536) % 256) * 256 +
        (v % POW32 / 256) % 256) * 256 + (v % POW32) % 256 = v % POW32 :=
    Option.some.inj hlo_eq
  show some (
      (((((v / POW32 / 16777216) % 256) * 256 + (v / POW32 / 65536) % 256) * 256 +
        (v / POW32 / 256) % 256) * 256 + (v / POW32) % 256) * POW32 +
      (((((v % POW32 / 16777216) % 256) * 256 + (v % POW32 / 65536) % 256) * 256 +
        (v % POW32 / 256) % 256) * 256 + (v % POW32) % 256)) = some v
  rw [hhi, hlo, Nat.mul_comm (v / POW32) POW32, Nat.div_add_mod v POW32]

theorem readBE16_lt_pow16 (b0 b1 : Nat) (h0 : b0 < 256) (h1 : b1 < 256) :
    b0 * 256 + b1 < POW16 := by
  have h0le : b0 ≤ 255 := Nat.le_of_lt_succ h0
  have h1le : b1 ≤ 255 := Nat.le_of_lt_succ h1
  have hmul : b0 * 256 ≤ 255 * 256 := Nat.mul_le_mul_right 256 h0le
  have hsum : b0 * 256 + b1 ≤ 255 * 256 + 255 := Nat.add_le_add hmul h1le
  exact Nat.lt_of_le_of_lt hsum (by decide)

theorem readBE32_lt_pow32 (b0 b1 b2 b3 : Nat)
    (h0 : b0 < 256) (h1 : b1 < 256) (h2 : b2 < 256) (h3 : b3 < 256) :
    ((b0 * 256 + b1) * 256 + b2) * 256 + b3 < POW32 := by
  have hi : b0 * 256 + b1 < 65536 := readBE16_lt_pow16 b0 b1 h0 h1
  have lo : b2 * 256 + b3 < 65536 := readBE16_lt_pow16 b2 b3 h2 h3
  have hile : b0 * 256 + b1 ≤ 65535 := Nat.le_of_lt_succ hi
  have hlole : b2 * 256 + b3 ≤ 65535 := Nat.le_of_lt_succ lo
  have hdist : ((b0 * 256 + b1) * 256 + b2) * 256 + b3 =
      (b0 * 256 + b1) * 65536 + (b2 * 256 + b3) := by
    rw [Nat.add_mul, Nat.mul_assoc, Nat.add_assoc]
  rw [hdist]
  have hmul : (b0 * 256 + b1) * 65536 ≤ 65535 * 65536 := Nat.mul_le_mul_right 65536 hile
  have hsum : (b0 * 256 + b1) * 65536 + (b2 * 256 + b3) ≤ 65535 * 65536 + 65535 :=
    Nat.add_le_add hmul hlole
  exact Nat.lt_of_le_of_lt hsum (by decide)

theorem readBE16_short_none (bs : List Nat) (h : bs.length < 2) :
    readBE16 bs = none := by
  cases bs with
  | nil => rfl
  | cons b0 tl =>
    cases tl with
    | nil => rfl
    | cons b1 rest =>
      exact False.elim (Nat.not_lt_of_ge (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le rest.length))) h)

theorem readBE32_short_none (bs : List Nat) (h : bs.length < 4) :
    readBE32 bs = none := by
  cases bs with
  | nil => rfl
  | cons b0 tl0 =>
    cases tl0 with
    | nil => rfl
    | cons b1 tl1 =>
      cases tl1 with
      | nil => rfl
      | cons b2 tl2 =>
        cases tl2 with
        | nil => rfl
        | cons b3 rest =>
          have hge : 4 ≤ (b0 :: b1 :: b2 :: b3 :: rest).length :=
            Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le rest.length))))
          exact False.elim (Nat.not_lt_of_ge hge h)

theorem wireSliceBE32Valid_sound (off cap : Nat) (h : wireSliceBE32Valid off cap = true) :
    off + 4 ≤ cap :=
  (sliceInBounds_sound off 4 cap h).2.2

/-! ### 2. Canonical Lowercase Hex Encoders (`hexDigit`, `byteToHex`, `u32ToHex`, `bytesToHex`) -/

/-- Lowercase hexadecimal character for `n % 16`. -/
def hexDigit (n : Nat) : Char :=
  match n % 16 with
  | 0 => '0'
  | 1 => '1'
  | 2 => '2'
  | 3 => '3'
  | 4 => '4'
  | 5 => '5'
  | 6 => '6'
  | 7 => '7'
  | 8 => '8'
  | 9 => '9'
  | 10 => 'a'
  | 11 => 'b'
  | 12 => 'c'
  | 13 => 'd'
  | 14 => 'e'
  | _ + 15 => 'f'

/-- Predicate checking that `c` is a canonical lowercase ASCII hex character (`0-9`, `a-f`). -/
def isLowerHexChar (c : Char) : Bool :=
  (decide (48 ≤ c.val.toNat) && decide (c.val.toNat ≤ 57)) ||
  (decide (97 ≤ c.val.toNat) && decide (c.val.toNat ≤ 102))

/-- Check that every character in a list is a canonical lowercase hex digit. -/
def allLowerHex : List Char → Bool
  | [] => true
  | c :: rest => isLowerHexChar c && allLowerHex rest

/-- Encode one byte (`b % 256`) as 2 lowercase hex characters. -/
def byteToHexChars (b : Nat) : List Char :=
  [hexDigit (b / 16), hexDigit b]

/-- Encode one 32-bit word (`w % 2^32`) as 8 big-endian lowercase hex characters. -/
def u32ToHexChars (w : Nat) : List Char :=
  [ hexDigit (w / 268435456),
    hexDigit (w / 16777216),
    hexDigit (w / 1048576),
    hexDigit (w / 65536),
    hexDigit (w / 4096),
    hexDigit (w / 256),
    hexDigit (w / 16),
    hexDigit w ]

/-- Encode a list of bytes as lowercase hex characters (2 chars per byte). -/
def bytesToHexChars : List Nat → List Char
  | [] => []
  | b :: rest => hexDigit (b / 16) :: hexDigit b :: bytesToHexChars rest

/-- String wrappers for golden-vector & digest serialization. -/
def byteToHex (b : Nat) : String := String.ofList (byteToHexChars b)
def u32ToHex (w : Nat) : String := String.ofList (u32ToHexChars w)
def bytesToHex (bs : List Nat) : String := String.ofList (bytesToHexChars bs)

private theorem hexDigit_inj_fin :
    ∀ a b : Fin 16, hexDigit a.val = hexDigit b.val → a = b := by
  decide

theorem hexDigit_injective {a b : Nat} (ha : a < 16) (hb : b < 16)
    (h : hexDigit a = hexDigit b) : a = b :=
  congrArg Fin.val (hexDigit_inj_fin ⟨a, ha⟩ ⟨b, hb⟩ h)

private theorem isLowerHexChar_hexDigit_fin :
    ∀ x : Fin 16, isLowerHexChar (hexDigit x.val) = true := by
  decide

theorem isLowerHexChar_hexDigit (n : Nat) : isLowerHexChar (hexDigit n) = true := by
  have hmod : hexDigit n = hexDigit (n % 16) := by
    unfold hexDigit
    rw [Nat.mod_mod]
  rw [hmod]
  exact isLowerHexChar_hexDigit_fin ⟨n % 16, Nat.mod_lt n (by decide : 0 < 16)⟩

theorem byteToHexChars_length (b : Nat) : (byteToHexChars b).length = 2 := rfl

theorem u32ToHexChars_length (w : Nat) : (u32ToHexChars w).length = 8 := rfl

theorem bytesToHexChars_length (bs : List Nat) :
    (bytesToHexChars bs).length = 2 * bs.length := by
  induction bs with
  | nil => rfl
  | cons _ tl ih =>
    show (bytesToHexChars tl).length + 2 = 2 * (tl.length + 1)
    rw [ih, Nat.mul_succ]

theorem bytesToHexChars_append (xs ys : List Nat) :
    bytesToHexChars (xs ++ ys) = bytesToHexChars xs ++ bytesToHexChars ys := by
  induction xs with
  | nil => rfl
  | cons b tl ih =>
    show hexDigit (b / 16) :: hexDigit b :: bytesToHexChars (tl ++ ys) =
         hexDigit (b / 16) :: hexDigit b :: (bytesToHexChars tl ++ bytesToHexChars ys)
    rw [ih]

theorem bytesToHexChars_allLowerHex (bs : List Nat) :
    allLowerHex (bytesToHexChars bs) = true := by
  induction bs with
  | nil => rfl
  | cons b tl ih =>
    show (isLowerHexChar (hexDigit (b / 16)) &&
         (isLowerHexChar (hexDigit b) && allLowerHex (bytesToHexChars tl))) = true
    rw [isLowerHexChar_hexDigit, isLowerHexChar_hexDigit, ih]
    rfl

/-! ### 2b. Canonical SHA-256 Lowercase Hex Bridge (`digest256ToHexChars`, `sha256Hex`) -/

private theorem allLowerHex_append (xs ys : List Char)
    (hx : allLowerHex xs = true) (hy : allLowerHex ys = true) :
    allLowerHex (xs ++ ys) = true := by
  induction xs with
  | nil => exact hy
  | cons c tl ih =>
    show (isLowerHexChar c && allLowerHex (tl ++ ys)) = true
    have hc : isLowerHexChar c = true := CertComb.bool_and_left hx
    have htl : allLowerHex tl = true := CertComb.bool_and_right hx
    rw [hc, ih htl]
    rfl

/-- Encode a 256-bit SHA-256 digest (`8 × Word32`) as 64 big-endian lowercase hex characters. -/
def digest256ToHexChars (d : Digest256) : List Char :=
  u32ToHexChars d.h0 ++ u32ToHexChars d.h1 ++ u32ToHexChars d.h2 ++ u32ToHexChars d.h3 ++
  u32ToHexChars d.h4 ++ u32ToHexChars d.h5 ++ u32ToHexChars d.h6 ++ u32ToHexChars d.h7

/-- Canonical 64-character lowercase hex string for a `Digest256`. -/
def digest256ToHex (d : Digest256) : String :=
  String.ofList (digest256ToHexChars d)

/-- Compute the 64 canonical lowercase hex characters of `SHA-256(bs)`. -/
def sha256HexChars (bs : List Nat) : List Char :=
  digest256ToHexChars (sha256Bytes bs)

/-- Compute the canonical 64-character lowercase SHA-256 hex digest of a byte list. -/
def sha256Hex (bs : List Nat) : String :=
  digest256ToHex (sha256Bytes bs)

theorem u32ToHexChars_allLowerHex (w : Nat) :
    allLowerHex (u32ToHexChars w) = true := by
  show (isLowerHexChar (hexDigit (w / 268435456)) &&
       (isLowerHexChar (hexDigit (w / 16777216)) &&
       (isLowerHexChar (hexDigit (w / 1048576)) &&
       (isLowerHexChar (hexDigit (w / 65536)) &&
       (isLowerHexChar (hexDigit (w / 4096)) &&
       (isLowerHexChar (hexDigit (w / 256)) &&
       (isLowerHexChar (hexDigit (w / 16)) &&
       (isLowerHexChar (hexDigit w) && true)))))))) = true
  rw [isLowerHexChar_hexDigit, isLowerHexChar_hexDigit, isLowerHexChar_hexDigit,
      isLowerHexChar_hexDigit, isLowerHexChar_hexDigit, isLowerHexChar_hexDigit,
      isLowerHexChar_hexDigit, isLowerHexChar_hexDigit]
  rfl

theorem digest256ToHexChars_length (d : Digest256) :
    (digest256ToHexChars d).length = 64 := rfl

theorem digest256ToHexChars_allLowerHex (d : Digest256) :
    allLowerHex (digest256ToHexChars d) = true :=
  allLowerHex_append _ _
    (allLowerHex_append _ _
      (allLowerHex_append _ _
        (allLowerHex_append _ _
          (allLowerHex_append _ _
            (allLowerHex_append _ _
              (allLowerHex_append _ _
                (u32ToHexChars_allLowerHex d.h0)
                (u32ToHexChars_allLowerHex d.h1))
              (u32ToHexChars_allLowerHex d.h2))
            (u32ToHexChars_allLowerHex d.h3))
          (u32ToHexChars_allLowerHex d.h4))
        (u32ToHexChars_allLowerHex d.h5))
      (u32ToHexChars_allLowerHex d.h6))
    (u32ToHexChars_allLowerHex d.h7)

theorem sha256HexChars_length (bs : List Nat) :
    (sha256HexChars bs).length = 64 :=
  digest256ToHexChars_length (sha256Bytes bs)

theorem sha256HexChars_allLowerHex (bs : List Nat) :
    allLowerHex (sha256HexChars bs) = true :=
  digest256ToHexChars_allLowerHex (sha256Bytes bs)

theorem sha256Hex_empty_nist :
    sha256Hex [] = "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855" := by
  unfold sha256Hex
  rw [sha256_empty_nist]
  rfl

theorem sha256Hex_abc_nist :
    sha256Hex nistAbcBytes = "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad" := by
  unfold sha256Hex
  rw [sha256_abc_nist]
  rfl

/-! ### 3. Deterministic LF-Safe Golden-Vector JSON Emitters (`jBool`, `jNat`, `jStr`, `jNatList`) -/

/-- Character-level Bool JSON token (`"true"` / `"false"`). -/
def jBoolChars : Bool → List Char
  | true => ['t', 'r', 'u', 'e']
  | false => ['f', 'a', 'l', 's', 'e']

/-- Escape a single character for safe single-line LF-clean JSON strings (never emits raw CR/LF/`"`/`\`). -/
def escapeJsonChar (c : Char) : List Char :=
  if decide (c.val.toNat = 34) then ['\\', '"']
  else if decide (c.val.toNat = 92) then ['\\', '\\']
  else if decide (c.val.toNat = 10) then ['\\', 'n']
  else if decide (c.val.toNat = 13) then ['\\', 'r']
  else if decide (c.val.toNat = 9) then ['\\', 't']
  else [c]

/-- Escape a list of characters for deterministic JSON string emission. -/
def escapeJsonChars : List Char → List Char
  | [] => []
  | c :: rest => escapeJsonChar c ++ escapeJsonChars rest

/-- Predicate verifying a character list contains zero raw CR (`0x0D`) or LF (`0x0A`) bytes. -/
def noRawCrLfChars : List Char → Bool
  | [] => true
  | c :: rest =>
    (!decide (c.val.toNat = 13)) && (!decide (c.val.toNat = 10)) && noRawCrLfChars rest

def jBool (b : Bool) : String :=
  match b with
  | true => "true"
  | false => "false"

def jNat (n : Nat) : String := toString n

def jInt (z : Int) : String := toString z

def jStr (s : String) : String :=
  "\"" ++ String.ofList (escapeJsonChars s.toList) ++ "\""

def jNatList (xs : List Nat) : String :=
  "[" ++ String.intercalate ", " (xs.map toString) ++ "]"

def jField (k v : String) : String :=
  jStr k ++ ": " ++ v

def jObj (fields : List String) : String :=
  "{" ++ String.intercalate ", " fields ++ "}"

def jArr (items : List String) : String :=
  "[" ++ String.intercalate ", " items ++ "]"

private theorem noRawCrLfChars_append (xs ys : List Char)
    (hx : noRawCrLfChars xs = true) (hy : noRawCrLfChars ys = true) :
    noRawCrLfChars (xs ++ ys) = true := by
  induction xs with
  | nil => exact hy
  | cons c tl ih =>
    show ((!decide (c.val.toNat = 13)) && (!decide (c.val.toNat = 10)) &&
          noRawCrLfChars (tl ++ ys)) = true
    have h1 : ((!decide (c.val.toNat = 13)) && (!decide (c.val.toNat = 10))) = true :=
      CertComb.bool_and_left hx
    have h2 : noRawCrLfChars tl = true := CertComb.bool_and_right hx
    rw [h1, ih h2]
    rfl

private theorem escapeJsonChar_noRawCrLf (c : Char) :
    noRawCrLfChars (escapeJsonChar c) = true := by
  unfold escapeJsonChar
  cases h34 : decide (c.val.toNat = 34) with
  | true => rfl
  | false =>
    cases h92 : decide (c.val.toNat = 92) with
    | true => rfl
    | false =>
      cases h10 : decide (c.val.toNat = 10) with
      | true => rfl
      | false =>
        cases h13 : decide (c.val.toNat = 13) with
        | true => rfl
        | false =>
          cases h9 : decide (c.val.toNat = 9) with
          | true => rfl
          | false =>
            show ((!decide (c.val.toNat = 13)) && (!decide (c.val.toNat = 10)) && true) = true
            rw [h13, h10]
            rfl

theorem jBool_true : jBool true = "true" := rfl

theorem jBool_false : jBool false = "false" := rfl

private theorem jBoolChars_tf_ne : jBoolChars true ≠ jBoolChars false := by decide

theorem jBoolChars_injective {a b : Bool} (h : jBoolChars a = jBoolChars b) : a = b := by
  cases a with
  | true =>
    cases b with
    | true => rfl
    | false => exact False.elim (jBoolChars_tf_ne h)
  | false =>
    cases b with
    | true => exact False.elim (jBoolChars_tf_ne h.symm)
    | false => rfl

theorem escapeJsonChars_noRawCrLf (cs : List Char) :
    noRawCrLfChars (escapeJsonChars cs) = true := by
  induction cs with
  | nil => rfl
  | cons c tl ih =>
    exact noRawCrLfChars_append (escapeJsonChar c) (escapeJsonChars tl)
      (escapeJsonChar_noRawCrLf c) ih

theorem jNatList_nil : jNatList [] = "[]" := rfl

/-! ### 4. Cross-Repo Canonical JSON Aliases & Golden-Vector Row Emitters (`v1.7.0`) -/

/-- Canonical alias matching downstream `boolJson` golden-vector emitters. -/
def boolJson (b : Bool) : String := jBool b

/-- Canonical alias matching downstream `natListJson` golden-vector emitters. -/
def natListJson (xs : List Nat) : String := jNatList xs

/-- Deterministic single-line JSON golden-vector row emitter unifying downstream `mkRow` helpers. -/
def jRow (id label : String) (expected : Bool) (paramsJson : String) : String :=
  jObj [
    jField "id" (jStr id),
    jField "label" (jStr label),
    jField "expected" (boolJson expected),
    jField "params" paramsJson
  ]

/-- Deterministic multi-line LF JSON array emitter for golden-vector artifacts. -/
def renderJsonArray (rows : List String) : String :=
  "[\n" ++ String.intercalate ",\n" rows ++ "\n]"

theorem boolJson_eq_jBool (b : Bool) : boolJson b = jBool b := rfl

theorem boolJson_true : boolJson true = "true" := rfl

theorem boolJson_false : boolJson false = "false" := rfl

theorem natListJson_eq_jNatList (xs : List Nat) : natListJson xs = jNatList xs := rfl

/-! ### 5. Cross-Repo `GoldenVector`, `mkRow`, `jsonIntList`, `renderJson` & Safe-Byte Guards (`v1.9.0`) -/

-- Scoped sub-namespace avoiding identifier collisions in consumers that `open ConstellationCore.WireJson`.
namespace Golden

/-- Canonical structured golden-vector record unifying cross-repo `GoldenVector` motifs. -/
structure GoldenVector where
  id : String
  label : String
  expected : Bool
  payload : String
  deriving Repr, DecidableEq

/-- Canonical integer-list JSON array serializer matching downstream `jsonIntList`. -/
def jsonIntList (xs : List Int) : String :=
  "[" ++ String.intercalate "," (xs.map jInt) ++ "]"

/-- Canonical golden-vector row constructor unifying downstream `mkRow` helpers. -/
def mkRow (id label : String) (expected : Bool) (payload : String) : GoldenVector :=
  ⟨id, label, expected, payload⟩

/-- IO/emitter-only single-row `String` JSON serializer matching cross-repo `renderJson`
    (calls `jStr` -> `String.toList`; for zero-axiom `[]` proofs use `renderRowChars`). -/
def renderJson (row : GoldenVector) : String :=
  jRow row.id row.label row.expected row.payload

/-- IO/emitter-only multi-row `String` JSON array serializer matching `renderGoldenVectorsJson`
    (calls `jStr` -> `String.toList`; for zero-axiom `[]` proofs use `renderRowChars`). -/
def renderGoldenVectorsJson (rows : List GoldenVector) : String :=
  renderJsonArray (rows.map renderJson)

/-- Zero-axiom ASCII JSON-safe byte predicate (printable ASCII excluding `"` and `\`). -/
def checkJsonSafeBytes : List Nat → Bool
  | [] => true
  | b :: bs =>
    decide (32 ≤ b) && decide (b ≤ 126) && decide (b ≠ 34) && decide (b ≠ 92) &&
      checkJsonSafeBytes bs

theorem jsonIntList_nil : jsonIntList [] = "[]" := rfl

theorem mkRow_id (id label : String) (expected : Bool) (payload : String) :
    (mkRow id label expected payload).id = id := rfl

theorem mkRow_label (id label : String) (expected : Bool) (payload : String) :
    (mkRow id label expected payload).label = label := rfl

theorem mkRow_expected (id label : String) (expected : Bool) (payload : String) :
    (mkRow id label expected payload).expected = expected := rfl

theorem mkRow_payload (id label : String) (expected : Bool) (payload : String) :
    (mkRow id label expected payload).payload = payload := rfl

private def jRowCharsPrefix1 : List Char :=
  ['{', '"', 'i', 'd', '"', ':', ' ', '"']

private def jRowCharsMid1 : List Char :=
  ['"', ',', ' ', '"', 'l', 'a', 'b', 'e', 'l', '"', ':', ' ', '"']

private def jRowCharsMid2 : List Char :=
  ['"', ',', ' ', '"', 'e', 'x', 'p', 'e', 'c', 't', 'e', 'd', '"', ':', ' ']

private def jRowCharsMid3 : List Char :=
  [',', ' ', '"', 'p', 'a', 'r', 'a', 'm', 's', '"', ':', ' ']

private def jRowCharsSuffix : List Char := ['}']

/-- Zero-axiom character-level golden-vector JSON object serializer matching `jRow`/`renderJson`
    byte-for-byte: `{"id": "...", "label": "...", "expected": true/false, "params": ...}`. -/
def renderRowChars (idChars labelChars : List Char) (expected : Bool)
    (payloadChars : List Char) : List Char :=
  jRowCharsPrefix1 ++ escapeJsonChars idChars ++
    jRowCharsMid1 ++ escapeJsonChars labelChars ++
    jRowCharsMid2 ++ jBoolChars expected ++
    jRowCharsMid3 ++ payloadChars ++ jRowCharsSuffix

private theorem jBoolChars_noRawCrLf (b : Bool) : noRawCrLfChars (jBoolChars b) = true := by
  cases b <;> rfl

theorem renderRowChars_noRawCrLf (idChars labelChars : List Char) (expected : Bool)
    (payloadChars : List Char) (hp : noRawCrLfChars payloadChars = true) :
    noRawCrLfChars (renderRowChars idChars labelChars expected payloadChars) = true := by
  unfold renderRowChars
  exact noRawCrLfChars_append _ _
    (noRawCrLfChars_append _ _
      (noRawCrLfChars_append _ _
        (noRawCrLfChars_append _ _
          (noRawCrLfChars_append _ _
            (noRawCrLfChars_append _ _
              (noRawCrLfChars_append _ _
                (noRawCrLfChars_append _ _ rfl (escapeJsonChars_noRawCrLf idChars))
                rfl)
              (escapeJsonChars_noRawCrLf labelChars))
            rfl)
          (jBoolChars_noRawCrLf expected))
        rfl)
      hp)
    rfl

theorem checkJsonSafeBytes_nil : checkJsonSafeBytes [] = true := rfl

theorem checkJsonSafeBytes_append (xs ys : List Nat) :
    checkJsonSafeBytes (xs ++ ys) = (checkJsonSafeBytes xs && checkJsonSafeBytes ys) := by
  induction xs with
  | nil => rfl
  | cons b bs ih =>
    show (decide (32 ≤ b) && decide (b ≤ 126) && decide (b ≠ 34) && decide (b ≠ 92) &&
          checkJsonSafeBytes (bs ++ ys)) =
         ((decide (32 ≤ b) && decide (b ≤ 126) && decide (b ≠ 34) && decide (b ≠ 92) &&
          checkJsonSafeBytes bs) && checkJsonSafeBytes ys)
    rw [ih]
    cases decide (32 ≤ b) <;> cases decide (b ≤ 126) <;>
      cases decide (b ≠ 34) <;> cases decide (b ≠ 92) <;>
      cases checkJsonSafeBytes bs <;> cases checkJsonSafeBytes ys <;> rfl

private theorem bool_and_true_elim {a b : Bool} (h : (a && b) = true) :
    a = true ∧ b = true := by
  cases a with
  | false => exact Bool.noConfusion h
  | true =>
    cases b with
    | false => exact Bool.noConfusion h
    | true => exact ⟨rfl, rfl⟩

theorem checkJsonSafeBytes_sound {bs : List Nat} (h : checkJsonSafeBytes bs = true) :
    ∀ b, b ∈ bs → 32 ≤ b ∧ b ≤ 126 ∧ b ≠ 34 ∧ b ≠ 92 := by
  induction bs with
  | nil =>
    intro _ hb
    cases hb
  | cons x xs ih =>
    have h1 := bool_and_true_elim h
    have h2 := bool_and_true_elim h1.1
    have h3 := bool_and_true_elim h2.1
    have h4 := bool_and_true_elim h3.1
    intro b hb
    cases hb with
    | head =>
      exact ⟨of_decide_eq_true h4.1, of_decide_eq_true h4.2,
        of_decide_eq_true h3.2, of_decide_eq_true h2.2⟩
    | tail _ hmem =>
      exact ih h1.2 b hmem

/-! ### 6. Cross-Repo `v2.0.0` `jsonEscape`, `buildGoldenJson` & Character-Level Array Bridges -/

/-- IO/emitter-only JSON string content escaper matching cross-repo `jsonEscape`
    (calls `String.toList`/`String.ofList`; for zero-axiom `[]` proofs use `jsonEscapeChars`). -/
def jsonEscape (s : String) : String :=
  String.ofList (escapeJsonChars s.toList)

/-- Zero-axiom character-level JSON escaper matching `jsonEscape` byte-for-byte. -/
def jsonEscapeChars (cs : List Char) : List Char :=
  escapeJsonChars cs

/-- IO/emitter-only multi-row golden-vector JSON array builder matching cross-repo `buildGoldenJson`. -/
def buildGoldenJson (rows : List GoldenVector) : String :=
  renderGoldenVectorsJson rows

private def joinRowChars : List (List Char) → List Char
  | [] => []
  | r :: [] => r
  | r :: r2 :: rs => r ++ [',', ' '] ++ joinRowChars (r2 :: rs)

private def renderRowsList : List (List Char × List Char × Bool × List Char) → List (List Char)
  | [] => []
  | r :: rs => renderRowChars r.1 r.2.1 r.2.2.1 r.2.2.2 :: renderRowsList rs

/-- Zero-axiom single-line LF-free JSON-equivalent character-level counterpart to multi-line `buildGoldenJson`. -/
def buildGoldenRowsChars (rows : List (List Char × List Char × Bool × List Char)) : List Char :=
  ['['] ++ joinRowChars (renderRowsList rows) ++ [']']

theorem jsonEscapeChars_eq_escapeJsonChars (cs : List Char) :
    jsonEscapeChars cs = escapeJsonChars cs := rfl

theorem jsonEscapeChars_nil : jsonEscapeChars [] = [] := rfl

theorem jsonEscapeChars_noRawCrLf (cs : List Char) :
    noRawCrLfChars (jsonEscapeChars cs) = true :=
  escapeJsonChars_noRawCrLf cs

theorem buildGoldenRowsChars_nil : buildGoldenRowsChars [] = ['[', ']'] := rfl

private theorem joinRowChars_noRawCrLf :
    ∀ rs : List (List Char), (∀ r, r ∈ rs → noRawCrLfChars r = true) →
      noRawCrLfChars (joinRowChars rs) = true
  | [], _ => rfl
  | r :: [], hr => hr r (List.Mem.head [])
  | r :: r2 :: rs, hr => by
    show noRawCrLfChars (r ++ [',', ' '] ++ joinRowChars (r2 :: rs)) = true
    exact noRawCrLfChars_append _ _
      (noRawCrLfChars_append _ _ (hr r (List.Mem.head _)) rfl)
      (joinRowChars_noRawCrLf (r2 :: rs) (fun x hx => hr x (List.Mem.tail _ hx)))

private theorem renderRowsList_noRawCrLf :
    ∀ rows : List (List Char × List Char × Bool × List Char),
      (∀ r, r ∈ rows → noRawCrLfChars r.2.2.2 = true) →
      ∀ s, s ∈ renderRowsList rows → noRawCrLfChars s = true
  | [], _, _, hs => by cases hs
  | r :: rs, hr, s, hs => by
    cases hs with
    | head =>
      exact renderRowChars_noRawCrLf r.1 r.2.1 r.2.2.1 r.2.2.2 (hr r (List.Mem.head _))
    | tail _ hmem =>
      exact renderRowsList_noRawCrLf rs (fun x hx => hr x (List.Mem.tail _ hx)) s hmem

theorem buildGoldenRowsChars_noRawCrLf
    (rows : List (List Char × List Char × Bool × List Char))
    (h : ∀ r, r ∈ rows → noRawCrLfChars r.2.2.2 = true) :
    noRawCrLfChars (buildGoldenRowsChars rows) = true := by
  unfold buildGoldenRowsChars
  exact noRawCrLfChars_append _ _
    (noRawCrLfChars_append _ _ rfl
      (joinRowChars_noRawCrLf _ (renderRowsList_noRawCrLf rows h)))
    rfl

/-! ### 7. Cross-Repo `v2.2.0` Canonical Rational JSON Serializer (`jRat`, Exact Sign/Den & Roundtrip Soundness) -/

/-- Canonical ASCII decimal digit (`'0'`..`'9'`) for `n % 10`. -/
def decDigit (n : Nat) : Char :=
  match n % 10 with
  | 0 => '0'
  | 1 => '1'
  | 2 => '2'
  | 3 => '3'
  | 4 => '4'
  | 5 => '5'
  | 6 => '6'
  | 7 => '7'
  | 8 => '8'
  | _ + 9 => '9'

/-- Predicate checking that `c` is an ASCII decimal digit (`'0'`..`'9'`). -/
def isDecDigitChar (c : Char) : Bool :=
  decide (48 ≤ c.val.toNat) && decide (c.val.toNat ≤ 57)

/-- Predicate checking that every character in a list is an ASCII decimal digit. -/
def allDecDigits : List Char → Bool
  | [] => true
  | c :: rest => isDecDigitChar c && allDecDigits rest

/-- Numeric value of an ASCII decimal digit character. -/
def decDigitVal (c : Char) : Nat := c.val.toNat - 48

/-- Base-10 digit accumulator parser for verifying exact decimal formatting roundtrip. -/
def evalDecCharsAcc (acc : Nat) : List Char → Nat
  | [] => acc
  | c :: cs => evalDecCharsAcc (acc * 10 + decDigitVal c) cs

/-- Exact base-10 natural-number evaluator for decimal character lists. -/
def evalDecChars (cs : List Char) : Nat :=
  evalDecCharsAcc 0 cs

/-- Exact signed base-10 integer evaluator (`'-'` prefix negates unsigned digits). -/
def evalIntChars : List Char → Int
  | [] => 0
  | c :: cs =>
    match decide (c.val.toNat = 45) with
    | true => -(evalDecChars cs : Int)
    | false => (evalDecChars (c :: cs) : Int)

/-- Structural-fuel base-10 character accumulator (most-significant first, zero `Classical.choice`). -/
def natToDecAcc : Nat → Nat → List Char → List Char
  | 0, n, acc => decDigit n :: acc
  | fuel + 1, n, acc =>
    match Nat.blt n 10 with
    | true => decDigit n :: acc
    | false => natToDecAcc fuel (n / 10) (decDigit (n % 10) :: acc)

/-- Pure-`Init` structural-fuel base-10 decimal character encoder for `Nat`. -/
def natToDecChars (n : Nat) : List Char :=
  natToDecAcc n n []

/-- Pure-`Init` exact signed base-10 decimal character encoder for `Int`. -/
def intToDecChars : Int → List Char
  | Int.ofNat n => natToDecChars n
  | Int.negSucc k => '-' :: natToDecChars (k + 1)

private def jRatCharsPrefix : List Char :=
  ['{', '"', 'n', 'u', 'm', '"', ':', ' ']

private def jRatCharsMid : List Char :=
  [',', ' ', '"', 'd', 'e', 'n', '"', ':', ' ']

private def jRatCharsSuffix : List Char := ['}']

/-- Zero-axiom character-level canonical rational JSON object serializer:
    `{"num": <num>, "den": <den>}` (guaranteed positive `den`, exact sign, zero raw CR/LF). -/
def jRatChars (r : RatQ) : List Char :=
  jRatCharsPrefix ++ intToDecChars r.num ++ jRatCharsMid ++ natToDecChars r.den ++ jRatCharsSuffix

/-- Canonical rational JSON object serializer `{"num": <num>, "den": <den>}` matching
    cross-repo `jRat` / `jsonRat` golden-vector emitters. -/
def jRat (r : RatQ) : String :=
  String.ofList (jRatChars r)

/-- Canonical reduced rational JSON object serializer (`RatQ.reduce` before formatting). -/
def jRatNorm (r : RatQ) : String :=
  jRat (RatQ.reduce r)

/-- Zero-axiom character-level rational JSON pair serializer `[<num>, <den>]`. -/
def jRatPairChars (r : RatQ) : List Char :=
  ['['] ++ intToDecChars r.num ++ [',', ' '] ++ natToDecChars r.den ++ [']']

/-- Canonical rational JSON array-pair serializer `[<num>, <den>]`. -/
def jRatPair (r : RatQ) : String :=
  String.ofList (jRatPairChars r)

private theorem isDecDigitChar_decDigit_fin :
    ∀ x : Fin 10, isDecDigitChar (decDigit x.val) = true := by
  decide

private theorem decDigitVal_decDigit_fin :
    ∀ x : Fin 10, decDigitVal (decDigit x.val) = x.val := by
  decide

theorem isDecDigitChar_decDigit (n : Nat) : isDecDigitChar (decDigit n) = true := by
  have hmod : decDigit n = decDigit (n % 10) := by
    unfold decDigit
    rw [Nat.mod_mod]
  rw [hmod]
  exact isDecDigitChar_decDigit_fin ⟨n % 10, Nat.mod_lt n (by decide : 0 < 10)⟩

private theorem decDigitVal_decDigit_lt (n : Nat) (h : n < 10) :
    decDigitVal (decDigit n) = n :=
  decDigitVal_decDigit_fin ⟨n, h⟩

private theorem natToDecAcc_allDecDigits :
    ∀ (fuel n : Nat) (acc : List Char),
      allDecDigits acc = true → allDecDigits (natToDecAcc fuel n acc) = true
  | 0, n, acc, hacc => by
    show (isDecDigitChar (decDigit n) && allDecDigits acc) = true
    rw [isDecDigitChar_decDigit, hacc]
    rfl
  | fuel + 1, n, acc, hacc => by
    unfold natToDecAcc
    cases Nat.blt n 10 with
    | true =>
      show (isDecDigitChar (decDigit n) && allDecDigits acc) = true
      rw [isDecDigitChar_decDigit, hacc]
      rfl
    | false =>
      apply natToDecAcc_allDecDigits fuel (n / 10) (decDigit (n % 10) :: acc)
      show (isDecDigitChar (decDigit (n % 10)) && allDecDigits acc) = true
      rw [isDecDigitChar_decDigit, hacc]
      rfl

theorem natToDecChars_allDecDigits (n : Nat) :
    allDecDigits (natToDecChars n) = true :=
  natToDecAcc_allDecDigits n n [] rfl

private theorem allDecDigits_mem {cs : List Char} (h : allDecDigits cs = true) :
    ∀ c, c ∈ cs → isDecDigitChar c = true := by
  induction cs with
  | nil =>
    intro _ hc
    cases hc
  | cons x xs ih =>
    intro c hc
    cases hc with
    | head => exact CertComb.bool_and_left h
    | tail _ hmem => exact ih (CertComb.bool_and_right h) c hmem

private theorem isDecDigitChar_noRawCrLf (c : Char) (h : isDecDigitChar c = true) :
    ((!decide (c.val.toNat = 13)) && (!decide (c.val.toNat = 10))) = true := by
  have hge48 : 48 ≤ c.val.toNat := of_decide_eq_true (CertComb.bool_and_left h)
  have hne13 : decide (c.val.toNat = 13) = false :=
    CertComb.bool_eq_false_of_not_true (fun ht => by
      have heq : c.val.toNat = 13 := of_decide_eq_true ht
      rw [heq] at hge48
      exact absurd hge48 (by decide))
  have hne10 : decide (c.val.toNat = 10) = false :=
    CertComb.bool_eq_false_of_not_true (fun ht => by
      have heq : c.val.toNat = 10 := of_decide_eq_true ht
      rw [heq] at hge48
      exact absurd hge48 (by decide))
  rw [hne13, hne10]
  rfl

private theorem allDecDigits_noRawCrLf :
    ∀ (cs : List Char), allDecDigits cs = true → noRawCrLfChars cs = true
  | [], _ => rfl
  | c :: cs, h => by
    show ((!decide (c.val.toNat = 13)) && (!decide (c.val.toNat = 10)) && noRawCrLfChars cs) = true
    rw [isDecDigitChar_noRawCrLf c (CertComb.bool_and_left h),
        allDecDigits_noRawCrLf cs (CertComb.bool_and_right h)]
    rfl

theorem natToDecChars_noRawCrLf (n : Nat) :
    noRawCrLfChars (natToDecChars n) = true :=
  allDecDigits_noRawCrLf (natToDecChars n) (natToDecChars_allDecDigits n)

theorem intToDecChars_noRawCrLf (z : Int) :
    noRawCrLfChars (intToDecChars z) = true := by
  cases z with
  | ofNat n => exact natToDecChars_noRawCrLf n
  | negSucc k =>
    show ((!decide (('-').val.toNat = 13)) && (!decide (('-').val.toNat = 10)) &&
          noRawCrLfChars (natToDecChars (k + 1))) = true
    rw [natToDecChars_noRawCrLf (k + 1)]
    rfl

private theorem nat_ge_10_of_blt_false {n : Nat} (h : Nat.blt n 10 = false) : 10 ≤ n := by
  cases Nat.lt_or_ge n 10 with
  | inl hlt =>
    have ht : Nat.blt n 10 = true := Nat.ble_eq_true_of_le hlt
    rw [h] at ht
    exact Bool.noConfusion ht
  | inr hge => exact hge

private theorem nat_div_10_lt_self_nochoice {n : Nat} (hpos : 0 < n) : n / 10 < n := by
  cases Nat.lt_or_ge (n / 10) n with
  | inl hlt => exact hlt
  | inr hge =>
    have hmul : n * 10 ≤ (n / 10) * 10 := Nat.mul_le_mul_right 10 hge
    have hle : (n / 10) * 10 ≤ n := Nat.div_mul_le_self n 10
    have hn10 : n * 10 ≤ n := Nat.le_trans hmul hle
    have h2 : n + n ≤ n * 10 := by
      have h2le10 : 2 ≤ 10 := by decide
      have hm := Nat.mul_le_mul_left n h2le10
      rw [Nat.mul_two] at hm
      exact hm
    have hnn : n + n ≤ n := Nat.le_trans h2 hn10
    have hlt : n < n + n := by
      have h0 := Nat.add_lt_add_left hpos n
      rw [Nat.add_zero] at h0
      exact h0
    exact False.elim (Nat.not_lt_of_ge hnn hlt)

private theorem evalDecCharsAcc_natToDecAcc :
    ∀ (fuel n : Nat) (acc : List Char), n ≤ fuel →
      evalDecCharsAcc 0 (natToDecAcc fuel n acc) = evalDecCharsAcc n acc
  | 0, n, acc, hle => by
    have hn0 : n = 0 := Nat.le_zero.mp hle
    subst hn0
    rfl
  | fuel + 1, n, acc, hle => by
    unfold natToDecAcc
    cases hblt : Nat.blt n 10 with
    | true =>
      have hlt : n < 10 := Nat.le_of_ble_eq_true hblt
      show evalDecCharsAcc (0 * 10 + decDigitVal (decDigit n)) acc = evalDecCharsAcc n acc
      rw [Nat.zero_mul, Nat.zero_add, decDigitVal_decDigit_lt n hlt]
    | false =>
      have hge10 : 10 ≤ n := nat_ge_10_of_blt_false hblt
      have hpos : 0 < n := Nat.lt_of_lt_of_le (by decide : 0 < 10) hge10
      have hdiv_lt : n / 10 < n := nat_div_10_lt_self_nochoice hpos
      have hdiv_le : n / 10 ≤ fuel := Nat.le_of_lt_succ (Nat.lt_of_lt_of_le hdiv_lt hle)
      have ih := evalDecCharsAcc_natToDecAcc fuel (n / 10) (decDigit (n % 10) :: acc) hdiv_le
      rw [ih]
      show evalDecCharsAcc ((n / 10) * 10 + decDigitVal (decDigit (n % 10))) acc =
           evalDecCharsAcc n acc
      rw [decDigitVal_decDigit_lt (n % 10) (Nat.mod_lt n (by decide : 0 < 10)),
          Nat.mul_comm (n / 10) 10, Nat.div_add_mod n 10]

theorem evalDecChars_natToDecChars (n : Nat) :
    evalDecChars (natToDecChars n) = n :=
  evalDecCharsAcc_natToDecAcc n n [] (Nat.le_refl n)

theorem evalIntChars_intToDecChars (z : Int) :
    evalIntChars (intToDecChars z) = z := by
  cases z with
  | ofNat n =>
    have hall : allDecDigits (natToDecChars n) = true := natToDecChars_allDecDigits n
    have hev : evalDecChars (natToDecChars n) = n := evalDecChars_natToDecChars n
    show evalIntChars (natToDecChars n) = (n : Int)
    cases hcs : natToDecChars n with
    | nil =>
      rw [hcs] at hev
      show (0 : Int) = (n : Int)
      rw [← hev]
      rfl
    | cons c rest =>
      rw [hcs] at hall
      have hge48 : 48 ≤ c.val.toNat := of_decide_eq_true (CertComb.bool_and_left (CertComb.bool_and_left hall))
      have hne45 : decide (c.val.toNat = 45) = false :=
        CertComb.bool_eq_false_of_not_true (fun ht => by
          have heq : c.val.toNat = 45 := of_decide_eq_true ht
          rw [heq] at hge48
          exact absurd hge48 (by decide))
      show (match decide (c.val.toNat = 45) with
            | true => -(evalDecChars rest : Int)
            | false => (evalDecChars (c :: rest) : Int)) = (n : Int)
      rw [hne45, ← hcs, hev]
  | negSucc k =>
    show -(evalDecChars (natToDecChars (k + 1)) : Int) = Int.negSucc k
    rw [evalDecChars_natToDecChars (k + 1)]
    rfl

theorem jRatChars_noRawCrLf (r : RatQ) :
    noRawCrLfChars (jRatChars r) = true := by
  unfold jRatChars
  exact noRawCrLfChars_append _ _
    (noRawCrLfChars_append _ _
      (noRawCrLfChars_append _ _
        (noRawCrLfChars_append _ _ rfl (intToDecChars_noRawCrLf r.num))
        rfl)
      (natToDecChars_noRawCrLf r.den))
    rfl

theorem jRatPairChars_noRawCrLf (r : RatQ) :
    noRawCrLfChars (jRatPairChars r) = true := by
  unfold jRatPairChars
  exact noRawCrLfChars_append _ _
    (noRawCrLfChars_append _ _
      (noRawCrLfChars_append _ _
        (noRawCrLfChars_append _ _ rfl (intToDecChars_noRawCrLf r.num))
        rfl)
      (natToDecChars_noRawCrLf r.den))
    rfl

theorem jRatChars_exact_format (r : RatQ) :
    jRatChars r =
      ['{', '"', 'n', 'u', 'm', '"', ':', ' '] ++ intToDecChars r.num ++
      [',', ' ', '"', 'd', 'e', 'n', '"', ':', ' '] ++ natToDecChars r.den ++ ['}'] :=
  rfl

theorem jRatChars_sign_den_sound (r : RatQ) :
    evalIntChars (intToDecChars r.num) = r.num ∧
    evalDecChars (natToDecChars r.den) = r.den ∧
    0 < evalDecChars (natToDecChars r.den) ∧
    allDecDigits (natToDecChars r.den) = true ∧
    (r.num < 0 → intToDecChars r.num = '-' :: natToDecChars r.num.natAbs) ∧
    ((0 : Int) ≤ r.num → allDecDigits (intToDecChars r.num) = true) ∧
    noRawCrLfChars (jRatChars r) = true := by
  refine ⟨evalIntChars_intToDecChars r.num,
    evalDecChars_natToDecChars r.den,
    by rw [evalDecChars_natToDecChars r.den]; exact r.den_pos,
    natToDecChars_allDecDigits r.den, ?_, ?_, jRatChars_noRawCrLf r⟩
  · intro hneg
    cases h : r.num with
    | ofNat n =>
      rw [h] at hneg
      exact False.elim (Int.not_lt.mpr (Int.natCast_nonneg n) hneg)
    | negSucc k => rfl
  · intro hnn
    cases h : r.num with
    | ofNat n => exact natToDecChars_allDecDigits n
    | negSucc k =>
      rw [h] at hnn
      exact False.elim (Int.not_le.mpr (Int.negSucc_lt_zero k) hnn)

private theorem list_append_cancel_left {α : Type u} :
    ∀ {pfx xs ys : List α}, pfx ++ xs = pfx ++ ys → xs = ys
  | [], _, _, h => h
  | _ :: pfx, _, _, h => list_append_cancel_left (pfx := pfx) (List.cons.inj h).2

private theorem list_append_eq_of_sep_not_mem {α : Type u} {sep : α} :
    ∀ {xs1 xs2 ys1 ys2 : List α},
    (∀ x, x ∈ xs1 → x ≠ sep) → (∀ x, x ∈ xs2 → x ≠ sep) →
    xs1 ++ sep :: ys1 = xs2 ++ sep :: ys2 → xs1 = xs2 ∧ ys1 = ys2
  | [], [], _, _, _, _, h => ⟨rfl, (List.cons.inj h).2⟩
  | [], x :: _, _, _, _, h2, h =>
    False.elim (h2 x (List.Mem.head _) (List.cons.inj h).1.symm)
  | x :: _, [], _, _, h1, _, h =>
    False.elim (h1 x (List.Mem.head _) (List.cons.inj h).1)
  | x1 :: xs1, x2 :: xs2, ys1, ys2, h1, h2, h => by
    have hhd : x1 = x2 := (List.cons.inj h).1
    have htl : xs1 ++ sep :: ys1 = xs2 ++ sep :: ys2 := (List.cons.inj h).2
    have ⟨hxs, hys⟩ := list_append_eq_of_sep_not_mem
      (fun x hx => h1 x (List.Mem.tail _ hx))
      (fun x hx => h2 x (List.Mem.tail _ hx)) htl
    exact ⟨by rw [hhd, hxs], hys⟩

private theorem intToDecChars_no_comma (z : Int) :
    ∀ c, c ∈ intToDecChars z → c ≠ ',' := by
  cases z with
  | ofNat n =>
    intro c hc hcomma
    have hd := allDecDigits_mem (natToDecChars_allDecDigits n) c hc
    rw [hcomma] at hd
    exact Bool.noConfusion hd
  | negSucc k =>
    intro c hc hcomma
    cases hc with
    | head => exact absurd hcomma (by decide : '-' ≠ ',')
    | tail _ hmem =>
      have hd := allDecDigits_mem (natToDecChars_allDecDigits (k + 1)) c hmem
      rw [hcomma] at hd
      exact Bool.noConfusion hd

private theorem natToDecChars_no_rbrace (n : Nat) :
    ∀ c, c ∈ natToDecChars n → c ≠ '}' := by
  intro c hc hrbrace
  have hd := allDecDigits_mem (natToDecChars_allDecDigits n) c hc
  rw [hrbrace] at hd
  exact Bool.noConfusion hd

theorem jRatChars_injective {r1 r2 : RatQ} (h : jRatChars r1 = jRatChars r2) :
    r1.num = r2.num ∧ r1.den = r2.den := by
  unfold jRatChars at h
  simp only [List.append_assoc] at h
  have h1 := list_append_cancel_left (pfx := jRatCharsPrefix) h
  have ⟨hnum_cs, hrest⟩ := list_append_eq_of_sep_not_mem (sep := ',')
    (intToDecChars_no_comma r1.num) (intToDecChars_no_comma r2.num) h1
  have h2 := list_append_cancel_left
    (pfx := [' ', '"', 'd', 'e', 'n', '"', ':', ' ']) hrest
  have ⟨hden_cs, _⟩ := list_append_eq_of_sep_not_mem (sep := '}')
    (natToDecChars_no_rbrace r1.den) (natToDecChars_no_rbrace r2.den) h2
  have hnum : r1.num = r2.num := by
    rw [← evalIntChars_intToDecChars r1.num, ← evalIntChars_intToDecChars r2.num, hnum_cs]
  have hden : r1.den = r2.den := by
    rw [← evalDecChars_natToDecChars r1.den, ← evalDecChars_natToDecChars r2.den, hden_cs]
  exact ⟨hnum, hden⟩

theorem jRat_zero : jRat RatQ.zero = "{\"num\": 0, \"den\": 1}" := rfl

theorem jRat_neg_half : jRat (RatQ.mkQ (-1) 2) = "{\"num\": -1, \"den\": 2}" := rfl

theorem jRatPair_neg_half : jRatPair (RatQ.mkQ (-1) 2) = "[-1, 2]" := rfl

/-! ### 8. Cross-Repo `v2.4.0` Canonical Golden-Vector & Rational-Array Motifs
    (`jsonStr`, `jRatList`, `renderGoldenJson`, `renderGoldenArray`, `buildJson`,
     `allGoldenVectorsCount`, `goldenVectorsNonEmpty`) -/

private theorem char_eq_of_toNat_eq {a b : Char} (h : a.val.toNat = b.val.toNat) : a = b := by
  cases a with
  | mk va _ =>
    cases b with
    | mk vb _ =>
      have hv : va = vb := UInt32.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h)
      subst hv
      rfl

private theorem list_getLast?_append_singleton {α : Type u} :
    ∀ (xs : List α) (x : α), (xs ++ [x]).getLast? = some x
  | [], _ => rfl
  | _ :: [], _ => rfl
  | _ :: y :: ys, x => list_getLast?_append_singleton (y :: ys) x

/-- Zero-axiom character-level JSON string serializer wrapping `escapeJsonChars` in ASCII `"`. -/
def jsonStrChars (cs : List Char) : List Char :=
  ['"'] ++ escapeJsonChars cs ++ ['"']

/-- IO/emitter-only canonical JSON string escaping wrapper matching cross-repo `jsonStr`
    (calls `jStr` -> `String.toList`; for zero-axiom `[]` proofs use `jsonStrChars`). -/
def jsonStr (s : String) : String :=
  jStr s

/-- Exact inverse character-level decoder for `escapeJsonChars`. -/
def unescapeJsonChars : List Char → Option (List Char)
  | [] => some []
  | c :: rest =>
    if decide (c.val.toNat = 92) then
      match rest with
      | [] => none
      | d :: tl =>
        if decide (d.val.toNat = 34) then (unescapeJsonChars tl).map (fun xs => '"' :: xs)
        else if decide (d.val.toNat = 92) then (unescapeJsonChars tl).map (fun xs => '\\' :: xs)
        else if decide (d.val.toNat = 110) then (unescapeJsonChars tl).map (fun xs => '\n' :: xs)
        else if decide (d.val.toNat = 114) then (unescapeJsonChars tl).map (fun xs => '\r' :: xs)
        else if decide (d.val.toNat = 116) then (unescapeJsonChars tl).map (fun xs => '\t' :: xs)
        else none
    else if decide (c.val.toNat = 34) then
      none
    else
      (unescapeJsonChars rest).map (fun xs => c :: xs)

private def dropLastQuote : List Char → Option (List Char)
  | [] => none
  | [c] => if decide (c.val.toNat = 34) then some [] else none
  | c :: c2 :: rest =>
    match dropLastQuote (c2 :: rest) with
    | none => none
    | some mid => some (c :: mid)

private theorem dropLastQuote_append_quote :
    ∀ (xs : List Char), dropLastQuote (xs ++ ['"']) = some xs
  | [] => rfl
  | [_] => rfl
  | x :: y :: ys => by
    show (match dropLastQuote ((y :: ys) ++ ['"']) with
          | none => none
          | some mid => some (x :: mid)) = some (x :: y :: ys)
    rw [dropLastQuote_append_quote (y :: ys)]

/-- Strip matching outer ASCII `"` delimiters from a character list (`none` if unquoted). -/
def stripOuterQuotes : List Char → Option (List Char)
  | [] => none
  | c :: rest =>
    if decide (c.val.toNat = 34) then dropLastQuote rest else none

/-- Exact inverse decoder for `jsonStrChars`: strips outer `"` and unescapes JSON sequences. -/
def decodeJsonStrChars (cs : List Char) : Option (List Char) :=
  match stripOuterQuotes cs with
  | none => none
  | some body => unescapeJsonChars body

private theorem escapeJsonChar_length_bounds (c : Char) :
    1 ≤ (escapeJsonChar c).length ∧ (escapeJsonChar c).length ≤ 2 := by
  unfold escapeJsonChar
  cases decide (c.val.toNat = 34) with
  | true => exact ⟨Nat.le_succ 1, Nat.le_refl 2⟩
  | false =>
    cases decide (c.val.toNat = 92) with
    | true => exact ⟨Nat.le_succ 1, Nat.le_refl 2⟩
    | false =>
      cases decide (c.val.toNat = 10) with
      | true => exact ⟨Nat.le_succ 1, Nat.le_refl 2⟩
      | false =>
        cases decide (c.val.toNat = 13) with
        | true => exact ⟨Nat.le_succ 1, Nat.le_refl 2⟩
        | false =>
          cases decide (c.val.toNat = 9) with
          | true => exact ⟨Nat.le_succ 1, Nat.le_refl 2⟩
          | false => exact ⟨Nat.le_refl 1, Nat.le_succ 1⟩

private theorem escapeJsonChars_length_ge :
    ∀ (cs : List Char), cs.length ≤ (escapeJsonChars cs).length
  | [] => Nat.le_refl 0
  | c :: tl => by
    show tl.length + 1 ≤ (escapeJsonChar c ++ escapeJsonChars tl).length
    rw [List.length_append]
    have h1 := (escapeJsonChar_length_bounds c).1
    have ih := escapeJsonChars_length_ge tl
    rw [Nat.add_comm tl.length 1]
    exact Nat.add_le_add h1 ih

private theorem escapeJsonChars_length_le :
    ∀ (cs : List Char), (escapeJsonChars cs).length ≤ 2 * cs.length
  | [] => Nat.le_refl 0
  | c :: tl => by
    show (escapeJsonChar c ++ escapeJsonChars tl).length ≤ 2 * (tl.length + 1)
    rw [List.length_append, Nat.mul_succ, Nat.add_comm (2 * tl.length) 2]
    exact Nat.add_le_add (escapeJsonChar_length_bounds c).2 (escapeJsonChars_length_le tl)

theorem jsonStrChars_nil : jsonStrChars [] = ['"', '"'] := rfl

theorem jsonStrChars_escapes_crlf :
    jsonStrChars ['a', '\r', '\n', 'b'] = ['"', 'a', '\\', 'r', '\\', 'n', 'b', '"'] := rfl

theorem jsonStrChars_escapes_quote_bslash :
    jsonStrChars ['x', '"', 'y', '\\', 'z'] = ['"', 'x', '\\', '"', 'y', '\\', '\\', 'z', '"'] := rfl

theorem jsonStrChars_head (cs : List Char) :
    (jsonStrChars cs).head? = some '"' := rfl

theorem jsonStrChars_getLast (cs : List Char) :
    (jsonStrChars cs).getLast? = some '"' :=
  list_getLast?_append_singleton (['"'] ++ escapeJsonChars cs) '"'

theorem jsonStrChars_bounded (cs : List Char) :
    (jsonStrChars cs).head? = some '"' ∧ (jsonStrChars cs).getLast? = some '"' :=
  ⟨jsonStrChars_head cs, jsonStrChars_getLast cs⟩

theorem jsonStrChars_length_ge (cs : List Char) :
    cs.length + 2 ≤ (jsonStrChars cs).length := by
  unfold jsonStrChars
  rw [List.length_append, List.length_append]
  show cs.length + 2 ≤ 1 + (escapeJsonChars cs).length + 1
  have hge := escapeJsonChars_length_ge cs
  have h1 : 1 + cs.length + 1 = cs.length + 2 := by
    rw [Nat.add_comm 1 cs.length, Nat.add_assoc]
  rw [← h1]
  exact Nat.add_le_add_right (Nat.add_le_add_left hge 1) 1

theorem jsonStrChars_length_le (cs : List Char) :
    (jsonStrChars cs).length ≤ 2 * cs.length + 2 := by
  unfold jsonStrChars
  rw [List.length_append, List.length_append]
  show 1 + (escapeJsonChars cs).length + 1 ≤ 2 * cs.length + 2
  have hle := escapeJsonChars_length_le cs
  have h1 : 1 + 2 * cs.length + 1 = 2 * cs.length + 2 := by
    rw [Nat.add_comm 1 (2 * cs.length), Nat.add_assoc]
  rw [← h1]
  exact Nat.add_le_add_right (Nat.add_le_add_left hle 1) 1

theorem jsonStrChars_length_bounds (cs : List Char) :
    cs.length + 2 ≤ (jsonStrChars cs).length ∧ (jsonStrChars cs).length ≤ 2 * cs.length + 2 :=
  ⟨jsonStrChars_length_ge cs, jsonStrChars_length_le cs⟩

theorem jsonStrChars_noRawCrLf (cs : List Char) :
    noRawCrLfChars (jsonStrChars cs) = true := by
  unfold jsonStrChars
  exact noRawCrLfChars_append _ _
    (noRawCrLfChars_append _ _ rfl (escapeJsonChars_noRawCrLf cs))
    rfl

theorem unescapeJsonChars_escapeJsonChars :
    ∀ (cs : List Char), unescapeJsonChars (escapeJsonChars cs) = some cs
  | [] => rfl
  | c :: tl => by
    have ih := unescapeJsonChars_escapeJsonChars tl
    show unescapeJsonChars (escapeJsonChar c ++ escapeJsonChars tl) = some (c :: tl)
    unfold escapeJsonChar
    cases h34 : decide (c.val.toNat = 34) with
    | true =>
      have hc : c = '"' := char_eq_of_toNat_eq (of_decide_eq_true h34)
      subst hc
      show (unescapeJsonChars (escapeJsonChars tl)).map (fun xs => '"' :: xs) = some ('"' :: tl)
      rw [ih]
      rfl
    | false =>
      cases h92 : decide (c.val.toNat = 92) with
      | true =>
        have hc : c = '\\' := char_eq_of_toNat_eq (of_decide_eq_true h92)
        subst hc
        show (unescapeJsonChars (escapeJsonChars tl)).map (fun xs => '\\' :: xs) = some ('\\' :: tl)
        rw [ih]
        rfl
      | false =>
        cases h10 : decide (c.val.toNat = 10) with
        | true =>
          have hc : c = '\n' := char_eq_of_toNat_eq (of_decide_eq_true h10)
          subst hc
          show (unescapeJsonChars (escapeJsonChars tl)).map (fun xs => '\n' :: xs) = some ('\n' :: tl)
          rw [ih]
          rfl
        | false =>
          cases h13 : decide (c.val.toNat = 13) with
          | true =>
            have hc : c = '\r' := char_eq_of_toNat_eq (of_decide_eq_true h13)
            subst hc
            show (unescapeJsonChars (escapeJsonChars tl)).map (fun xs => '\r' :: xs) = some ('\r' :: tl)
            rw [ih]
            rfl
          | false =>
            cases h9 : decide (c.val.toNat = 9) with
            | true =>
              have hc : c = '\t' := char_eq_of_toNat_eq (of_decide_eq_true h9)
              subst hc
              show (unescapeJsonChars (escapeJsonChars tl)).map (fun xs => '\t' :: xs) = some ('\t' :: tl)
              rw [ih]
              rfl
            | false =>
              show unescapeJsonChars (c :: escapeJsonChars tl) = some (c :: tl)
              unfold unescapeJsonChars
              rw [h92, h34]
              show (unescapeJsonChars (escapeJsonChars tl)).map (fun xs => c :: xs) = some (c :: tl)
              rw [ih]
              rfl

theorem decodeJsonStrChars_jsonStrChars (cs : List Char) :
    decodeJsonStrChars (jsonStrChars cs) = some cs := by
  unfold decodeJsonStrChars stripOuterQuotes jsonStrChars
  show (match dropLastQuote (escapeJsonChars cs ++ ['"']) with
        | none => none
        | some body => unescapeJsonChars body) = some cs
  rw [dropLastQuote_append_quote (escapeJsonChars cs)]
  exact unescapeJsonChars_escapeJsonChars cs

theorem jsonStrChars_injective {cs1 cs2 : List Char}
    (h : jsonStrChars cs1 = jsonStrChars cs2) : cs1 = cs2 := by
  have hdec := congrArg decodeJsonStrChars h
  rw [decodeJsonStrChars_jsonStrChars cs1, decodeJsonStrChars_jsonStrChars cs2] at hdec
  exact Option.some.inj hdec

/-- Comma-space separated inner character sequence of canonical rational JSON objects. -/
def jRatListInnerChars : List RatQ → List Char
  | [] => []
  | [r] => jRatChars r
  | r :: r2 :: rs => jRatChars r ++ [',', ' '] ++ jRatListInnerChars (r2 :: rs)

/-- Zero-axiom character-level JSON array serializer for `List RatQ`:
    `[{"num": <n>, "den": <d>}, ...]`. -/
def jRatListChars (rs : List RatQ) : List Char :=
  ['['] ++ jRatListInnerChars rs ++ [']']

/-- Canonical JSON array serializer for `List RatQ` matching cross-repo `jRatList` emitters. -/
def jRatList (rs : List RatQ) : String :=
  String.ofList (jRatListChars rs)

private theorem jRatListInnerChars_noRawCrLf :
    ∀ (rs : List RatQ), noRawCrLfChars (jRatListInnerChars rs) = true
  | [] => rfl
  | [r] => jRatChars_noRawCrLf r
  | r :: r2 :: rs =>
    noRawCrLfChars_append _ _
      (noRawCrLfChars_append _ _ (jRatChars_noRawCrLf r) rfl)
      (jRatListInnerChars_noRawCrLf (r2 :: rs))

theorem jRatListChars_nil : jRatListChars [] = ['[', ']'] := rfl

theorem jRatList_nil : jRatList [] = "[]" := rfl

theorem jRatListChars_singleton (r : RatQ) :
    jRatListChars [r] = ['['] ++ jRatChars r ++ [']'] := rfl

theorem jRatListChars_cons_cons (r1 r2 : RatQ) (rs : List RatQ) :
    jRatListChars (r1 :: r2 :: rs) =
      ['['] ++ jRatChars r1 ++ [',', ' '] ++ jRatListInnerChars (r2 :: rs) ++ [']'] := by
  show ['['] ++ (jRatChars r1 ++ [',', ' '] ++ jRatListInnerChars (r2 :: rs)) ++ [']'] =
       ['['] ++ jRatChars r1 ++ [',', ' '] ++ jRatListInnerChars (r2 :: rs) ++ [']']
  simp only [List.append_assoc]

theorem jRatListChars_cons_nonempty (r : RatQ) (rs : List RatQ) :
    jRatListChars (r :: rs) ≠ ['[', ']'] := by
  cases rs with
  | nil =>
    intro h
    have htl := (List.cons.inj h).2
    have hch := (List.cons.inj htl).1
    exact absurd hch (by decide : '{' ≠ ']')
  | cons r2 rest =>
    intro h
    have htl := (List.cons.inj h).2
    have hch := (List.cons.inj htl).1
    exact absurd hch (by decide : '{' ≠ ']')

theorem jRatListChars_brackets (rs : List RatQ) :
    (jRatListChars rs).head? = some '[' ∧ (jRatListChars rs).getLast? = some ']' :=
  ⟨rfl, list_getLast?_append_singleton (['['] ++ jRatListInnerChars rs) ']'⟩

theorem jRatListChars_noRawCrLf (rs : List RatQ) :
    noRawCrLfChars (jRatListChars rs) = true := by
  unfold jRatListChars
  exact noRawCrLfChars_append _ _
    (noRawCrLfChars_append _ _ rfl (jRatListInnerChars_noRawCrLf rs))
    rfl

theorem jRatList_singleton_zero :
    jRatList [RatQ.zero] = "[{\"num\": 0, \"den\": 1}]" := rfl

/-- IO/emitter-only canonical deterministic multi-vector golden-record JSON array serializer
    (calls `renderGoldenVectorsJson`; for zero-axiom `[]` proofs use `renderGoldenArrayChars`). -/
def renderGoldenArray (rows : List GoldenVector) : String :=
  renderGoldenVectorsJson rows

/-- IO/emitter-only canonical deterministic multi-vector golden-record serializer matching
    cross-repo `renderGoldenJson` (for zero-axiom `[]` proofs use `renderGoldenJsonChars`). -/
def renderGoldenJson (rows : List GoldenVector) : String :=
  renderGoldenArray rows

/-- IO/emitter-only canonical deterministic golden-record JSON builder alias matching `buildJson`. -/
def buildJson (rows : List GoldenVector) : String :=
  renderGoldenArray rows

/-- Zero-axiom single-line LF-free character-level multi-vector golden-record array serializer. -/
def renderGoldenArrayChars (rows : List (List Char × List Char × Bool × List Char)) : List Char :=
  buildGoldenRowsChars rows

private def joinRowCharsLf : List (List Char) → List Char
  | [] => []
  | r :: [] => r
  | r :: r2 :: rs => r ++ [',', '\n'] ++ joinRowCharsLf (r2 :: rs)

/-- Zero-axiom multi-line LF character-level golden-record serializer matching `renderGoldenJson`. -/
def renderGoldenJsonChars (rows : List (List Char × List Char × Bool × List Char)) : List Char :=
  ['[', '\n'] ++ joinRowCharsLf (renderRowsList rows) ++ ['\n', ']']

theorem renderGoldenArrayChars_eq_buildGoldenRowsChars
    (rows : List (List Char × List Char × Bool × List Char)) :
    renderGoldenArrayChars rows = buildGoldenRowsChars rows := rfl

theorem renderGoldenArrayChars_singleton (i l p : List Char) (e : Bool) :
    renderGoldenArrayChars [(i, l, e, p)] = ['['] ++ renderRowChars i l e p ++ [']'] := rfl

theorem renderGoldenJsonChars_nil : renderGoldenJsonChars [] = ['[', '\n', '\n', ']'] := rfl

theorem renderGoldenJsonChars_length_ge
    (rows : List (List Char × List Char × Bool × List Char)) :
    4 ≤ (renderGoldenJsonChars rows).length := by
  unfold renderGoldenJsonChars
  rw [List.length_append, List.length_append]
  show 4 ≤ 2 + (joinRowCharsLf (renderRowsList rows)).length + 2
  have h1 : 2 + 0 + 2 = 4 := rfl
  rw [← h1]
  exact Nat.add_le_add_right (Nat.add_le_add_left (Nat.zero_le _) 2) 2

theorem renderGoldenArrayChars_nil : renderGoldenArrayChars [] = ['[', ']'] := rfl

theorem renderGoldenArrayChars_nonempty
    (rows : List (List Char × List Char × Bool × List Char)) :
    renderGoldenArrayChars rows ≠ [] := by
  intro h
  cases h

theorem renderGoldenArrayChars_length_ge
    (rows : List (List Char × List Char × Bool × List Char)) :
    2 ≤ (renderGoldenArrayChars rows).length := by
  unfold renderGoldenArrayChars buildGoldenRowsChars
  rw [List.length_append, List.length_append]
  show 2 ≤ 1 + (joinRowChars (renderRowsList rows)).length + 1
  have h1 : 1 + 0 + 1 = 2 := rfl
  rw [← h1]
  exact Nat.add_le_add_right (Nat.add_le_add_left (Nat.zero_le _) 1) 1

theorem renderGoldenArrayChars_brackets
    (rows : List (List Char × List Char × Bool × List Char)) :
    (renderGoldenArrayChars rows).head? = some '[' ∧
    (renderGoldenArrayChars rows).getLast? = some ']' :=
  ⟨rfl, list_getLast?_append_singleton (['['] ++ joinRowChars (renderRowsList rows)) ']'⟩

theorem renderGoldenArrayChars_noRawCrLf
    (rows : List (List Char × List Char × Bool × List Char))
    (h : ∀ r, r ∈ rows → noRawCrLfChars r.2.2.2 = true) :
    noRawCrLfChars (renderGoldenArrayChars rows) = true :=
  buildGoldenRowsChars_noRawCrLf rows h

theorem renderGoldenJsonChars_nonempty
    (rows : List (List Char × List Char × Bool × List Char)) :
    renderGoldenJsonChars rows ≠ [] := by
  intro h
  cases h

theorem renderGoldenJsonChars_brackets
    (rows : List (List Char × List Char × Bool × List Char)) :
    (renderGoldenJsonChars rows).head? = some '[' ∧
    (renderGoldenJsonChars rows).getLast? = some ']' := by
  refine ⟨rfl, ?_⟩
  unfold renderGoldenJsonChars
  have hre :
      ['[', '\n'] ++ joinRowCharsLf (renderRowsList rows) ++ ['\n', ']'] =
      (['[', '\n'] ++ joinRowCharsLf (renderRowsList rows) ++ ['\n']) ++ [']'] := by
    simp only [List.append_assoc]
    rfl
  rw [hre]
  exact list_getLast?_append_singleton _ ']'

theorem renderGoldenArrayChars_cons_ne_empty_array
    (r : List Char × List Char × Bool × List Char)
    (rs : List (List Char × List Char × Bool × List Char)) :
    renderGoldenArrayChars (r :: rs) ≠ ['[', ']'] := by
  cases rs with
  | nil =>
    intro h
    have htl := (List.cons.inj h).2
    have hch := (List.cons.inj htl).1
    exact absurd hch (by decide : '{' ≠ ']')
  | cons r2 rest =>
    intro h
    have htl := (List.cons.inj h).2
    have hch := (List.cons.inj htl).1
    exact absurd hch (by decide : '{' ≠ ']')

/-- Canonical count of golden vectors in a fixture list (`allGoldenVectors.length`). -/
def allGoldenVectorsCount {α : Type u} (rows : List α) : Nat :=
  rows.length

/-- Executable boolean gate certifying a golden-vector fixture list is non-empty. -/
def goldenVectorsNonEmpty {α : Type u} (rows : List α) : Bool :=
  !rows.isEmpty

theorem allGoldenVectorsCount_nil {α : Type u} :
    allGoldenVectorsCount ([] : List α) = 0 := rfl

theorem allGoldenVectorsCount_cons {α : Type u} (r : α) (rs : List α) :
    allGoldenVectorsCount (r :: rs) = allGoldenVectorsCount rs + 1 := rfl

theorem allGoldenVectorsCount_append {α : Type u} (xs ys : List α) :
    allGoldenVectorsCount (xs ++ ys) =
      allGoldenVectorsCount xs + allGoldenVectorsCount ys :=
  List.length_append

theorem allGoldenVectorsCount_map {α : Type u} {β : Type v} (f : α → β) (rows : List α) :
    allGoldenVectorsCount (rows.map f) = allGoldenVectorsCount rows :=
  List.length_map f

theorem goldenVectorsNonEmpty_iff_pos {α : Type u} (rows : List α) :
    goldenVectorsNonEmpty rows = true ↔ 0 < allGoldenVectorsCount rows := by
  cases rows with
  | nil =>
    constructor
    · intro h; exact Bool.noConfusion h
    · intro h; exact False.elim (Nat.lt_irrefl 0 h)
  | cons _ tl =>
    constructor
    · intro _; exact Nat.succ_pos tl.length
    · intro _; rfl

theorem goldenVectorsNonEmpty_sound {α : Type u} {rows : List α}
    (h : goldenVectorsNonEmpty rows = true) :
    0 < allGoldenVectorsCount rows :=
  (goldenVectorsNonEmpty_iff_pos rows).mp h

theorem goldenVectorsNonEmpty_cons {α : Type u} (r : α) (rs : List α) :
    goldenVectorsNonEmpty (r :: rs) = true := rfl

theorem goldenVectorsNonEmpty_of_pos {α : Type u} {rows : List α}
    (h : 0 < allGoldenVectorsCount rows) :
    goldenVectorsNonEmpty rows = true :=
  (goldenVectorsNonEmpty_iff_pos rows).mpr h

theorem renderGoldenArrayChars_ne_empty_of_nonEmpty
    {rows : List (List Char × List Char × Bool × List Char)}
    (h : goldenVectorsNonEmpty rows = true) :
    renderGoldenArrayChars rows ≠ ['[', ']'] := by
  cases rows with
  | nil => exact Bool.noConfusion h
  | cons r rs => exact renderGoldenArrayChars_cons_ne_empty_array r rs

end Golden

end ConstellationCore.WireJson
