/-
  ConstellationCore.WireJson — Pillar 10: Canonical Big-Endian Wire Codecs,
  Lowercase Hex Encoders & Deterministic Escape-Safe Golden-Vector JSON Emitters.
  Pure Init-only Lean 4.37.0 (zero Mathlib, zero Classical.choice, zero Quot.sound, zero sorryAx).
  Axiom ceiling: strictly <= {propext} (39 [], 12 [propext] across all 51 public theorems; 0 Quot.sound).
-/
import ConstellationCore.CertComb
import ConstellationCore.CryptoPrim
import ConstellationCore.ByteSec

namespace ConstellationCore.WireJson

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

end Golden

end ConstellationCore.WireJson
