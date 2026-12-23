/-
  Baseline 10 (Inline Pure-Init proof without ConstellationCore.WireJson):
  Re-implements BE16/BE32/BE64 wire encoding/decoding, byte-range proofs, round-trip
  proofs, truncated-buffer rejection, bounded slice checks, lowercase hex encoders with
  length & alphabet proofs, and LF-safe JSON string escaping inline.
-/
namespace ReplayBench.Baseline10

private def POW16 : Nat := 65536
private def POW32 : Nat := 4294967296
private def POW64 : Nat := 18446744073709551616

private theorem bool_and_left {a b : Bool} (h : (a && b) = true) : a = true := by
  cases a with
  | true => rfl
  | false => exact Bool.noConfusion h

private theorem bool_and_right {a b : Bool} (h : (a && b) = true) : b = true := by
  cases a with
  | true => exact h
  | false => exact Bool.noConfusion h

private def isByte (b : Nat) : Bool := decide (b < 256)

private def allBytes : List Nat → Bool
  | [] => true
  | b :: rest => isByte b && allBytes rest

private def sliceInBounds (off len cap : Nat) : Bool := decide (off + len ≤ cap)

private def writeBE16 (v : Nat) : List Nat := [(v / 256) % 256, v % 256]

private def readBE16 : List Nat → Option Nat
  | [] => none
  | [_] => none
  | b0 :: b1 :: _ => some (b0 * 256 + b1)

private def writeBE32 (v : Nat) : List Nat :=
  [(v / 16777216) % 256, (v / 65536) % 256, (v / 256) % 256, v % 256]

private def readBE32 : List Nat → Option Nat
  | [] => none
  | [_] => none
  | [_, _] => none
  | [_, _, _] => none
  | b0 :: b1 :: b2 :: b3 :: _ => some (((b0 * 256 + b1) * 256 + b2) * 256 + b3)

private def writeBE64 (v : Nat) : List Nat :=
  writeBE32 (v / POW32) ++ writeBE32 (v % POW32)

private def readBE64 : List Nat → Option Nat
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

private def hexDigit (n : Nat) : Char :=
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

private def isLowerHexChar (c : Char) : Bool :=
  (decide (48 ≤ c.val.toNat) && decide (c.val.toNat ≤ 57)) ||
  (decide (97 ≤ c.val.toNat) && decide (c.val.toNat ≤ 102))

private def allLowerHex : List Char → Bool
  | [] => true
  | c :: rest => isLowerHexChar c && allLowerHex rest

private def bytesToHexChars : List Nat → List Char
  | [] => []
  | b :: rest => hexDigit (b / 16) :: hexDigit b :: bytesToHexChars rest

private def escapeJsonChar (c : Char) : List Char :=
  if decide (c.val.toNat = 34) then ['\\', '"']
  else if decide (c.val.toNat = 92) then ['\\', '\\']
  else if decide (c.val.toNat = 10) then ['\\', 'n']
  else if decide (c.val.toNat = 13) then ['\\', 'r']
  else if decide (c.val.toNat = 9) then ['\\', 't']
  else [c]

private def escapeJsonChars : List Char → List Char
  | [] => []
  | c :: rest => escapeJsonChar c ++ escapeJsonChars rest

private def noRawCrLfChars : List Char → Bool
  | [] => true
  | c :: rest =>
    (!decide (c.val.toNat = 13)) && (!decide (c.val.toNat = 10)) && noRawCrLfChars rest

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
  decide_eq_true (Nat.mod_lt x (by decide : 0 < 256))

private theorem allBytes_append (xs ys : List Nat)
    (hx : allBytes xs = true) (hy : allBytes ys = true) :
    allBytes (xs ++ ys) = true := by
  induction xs with
  | nil => exact hy
  | cons b tl ih =>
    show (isByte b && allBytes (tl ++ ys)) = true
    rw [bool_and_left hx, ih (bool_and_right hx)]
    rfl

private theorem isLowerHexChar_hexDigit_fin :
    ∀ x : Fin 16, isLowerHexChar (hexDigit x.val) = true := by
  decide

private theorem isLowerHexChar_hexDigit (n : Nat) : isLowerHexChar (hexDigit n) = true := by
  have hmod : hexDigit n = hexDigit (n % 16) := by
    unfold hexDigit
    rw [Nat.mod_mod]
  rw [hmod]
  exact isLowerHexChar_hexDigit_fin ⟨n % 16, Nat.mod_lt n (by decide : 0 < 16)⟩

private theorem noRawCrLfChars_append (xs ys : List Char)
    (hx : noRawCrLfChars xs = true) (hy : noRawCrLfChars ys = true) :
    noRawCrLfChars (xs ++ ys) = true := by
  induction xs with
  | nil => exact hy
  | cons c tl ih =>
    show ((!decide (c.val.toNat = 13)) && (!decide (c.val.toNat = 10)) &&
          noRawCrLfChars (tl ++ ys)) = true
    rw [bool_and_left hx, ih (bool_and_right hx)]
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

theorem baseline_wire_json_codec_guard
    (v16 v32 v64 off cap : Nat)
    (hv16 : v16 < POW16) (hv32 : v32 < POW32) (hv64 : v64 < POW64)
    (hslice : sliceInBounds off 4 cap = true)
    (short3 : List Nat) (hshort : short3.length < 4)
    (bs : List Nat) (cs : List Char) :
    readBE16 (writeBE16 v16) = some v16 ∧
    readBE32 (writeBE32 v32) = some v32 ∧
    readBE64 (writeBE64 v64) = some v64 ∧
    allBytes (writeBE64 v64) = true ∧
    off + 4 ≤ cap ∧
    readBE32 short3 = none ∧
    (bytesToHexChars bs).length = 2 * bs.length ∧
    allLowerHex (bytesToHexChars bs) = true ∧
    noRawCrLfChars (escapeJsonChars cs) = true := by
  have hbe16 : readBE16 (writeBE16 v16) = some v16 := by
    have hq : v16 / 256 < 256 := div_lt_of_lt_mul_nochoice hv16
    show some (((v16 / 256) % 256) * 256 + v16 % 256) = some v16
    rw [Nat.mod_eq_of_lt hq, div_mod_256 v16]
  have hbe32_fn : ∀ x : Nat, x < POW32 → readBE32 (writeBE32 x) = some x := by
    intro x hx
    have h1 : x / 16777216 < 256 := div_lt_of_lt_mul_nochoice hx
    have hd1 : x / 16777216 = (x / 65536) / 256 := by rw [Nat.div_div_eq_div_mul]
    have hd2 : x / 65536 = (x / 256) / 256 := by rw [Nat.div_div_eq_div_mul]
    show some (((((x / 16777216) % 256) * 256 + (x / 65536) % 256) * 256 +
          (x / 256) % 256) * 256 + x % 256) = some x
    rw [Nat.mod_eq_of_lt h1, hd1, div_mod_256 (x / 65536), hd2,
        div_mod_256 (x / 256), div_mod_256 x]
  have hbe64 : readBE64 (writeBE64 v64) = some v64 := by
    have hhi := Option.some.inj (hbe32_fn (v64 / POW32) (div_lt_of_lt_mul_nochoice hv64))
    have hlo := Option.some.inj (hbe32_fn (v64 % POW32) (Nat.mod_lt v64 (by decide : 0 < POW32)))
    show some (
        (((((v64 / POW32 / 16777216) % 256) * 256 + (v64 / POW32 / 65536) % 256) * 256 +
          (v64 / POW32 / 256) % 256) * 256 + (v64 / POW32) % 256) * POW32 +
        (((((v64 % POW32 / 16777216) % 256) * 256 + (v64 % POW32 / 65536) % 256) * 256 +
          (v64 % POW32 / 256) % 256) * 256 + (v64 % POW32) % 256)) = some v64
    rw [hhi, hlo, Nat.mul_comm (v64 / POW32) POW32, Nat.div_add_mod v64 POW32]
  have hall32 : ∀ x : Nat, allBytes (writeBE32 x) = true := by
    intro x
    show (isByte ((x / 16777216) % 256) &&
         (isByte ((x / 65536) % 256) &&
         (isByte ((x / 256) % 256) &&
         (isByte (x % 256) && true)))) = true
    rw [mod_256_isByte, mod_256_isByte, mod_256_isByte, mod_256_isByte]
    rfl
  have hall64 : allBytes (writeBE64 v64) = true :=
    allBytes_append _ _ (hall32 (v64 / POW32)) (hall32 (v64 % POW32))
  have hshort_none : readBE32 short3 = none := by
    cases short3 with
    | nil => rfl
    | cons a tl0 =>
      cases tl0 with
      | nil => rfl
      | cons b tl1 =>
        cases tl1 with
        | nil => rfl
        | cons c tl2 =>
          cases tl2 with
          | nil => rfl
          | cons d rest =>
            have hge : 4 ≤ (a :: b :: c :: d :: rest).length :=
              Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le rest.length))))
            exact False.elim (Nat.not_lt_of_ge hge hshort)
  have hhex_len : (bytesToHexChars bs).length = 2 * bs.length := by
    induction bs with
    | nil => rfl
    | cons _ tl ih =>
      show (bytesToHexChars tl).length + 2 = 2 * (tl.length + 1)
      rw [ih, Nat.mul_succ]
  have hhex_all_fn : ∀ xs : List Nat, allLowerHex (bytesToHexChars xs) = true := by
    intro xs
    induction xs with
    | nil => rfl
    | cons b tl ih =>
      show (isLowerHexChar (hexDigit (b / 16)) &&
           (isLowerHexChar (hexDigit b) && allLowerHex (bytesToHexChars tl))) = true
      rw [isLowerHexChar_hexDigit, isLowerHexChar_hexDigit, ih]
      rfl
  have hhex_all : allLowerHex (bytesToHexChars bs) = true := hhex_all_fn bs
  have hjson : noRawCrLfChars (escapeJsonChars cs) = true := by
    induction cs with
    | nil => rfl
    | cons c tl ih =>
      exact noRawCrLfChars_append (escapeJsonChar c) (escapeJsonChars tl)
        (escapeJsonChar_noRawCrLf c) ih
  exact ⟨hbe16, hbe32_fn v32 hv32, hbe64, hall64, of_decide_eq_true hslice, hshort_none, hhex_len, hhex_all, hjson⟩

end ReplayBench.Baseline10
