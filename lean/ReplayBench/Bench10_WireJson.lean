/-
  ReplayBench 10 (Consumer using ConstellationCore.WireJson):
  Proves BE16/BE32/BE64 wire round-trip & all-bytes invariants, short-buffer rejection,
  bounded BE32 slice safety, lowercase hex length & canonical alphabet invariants, and
  LF-safe JSON string escaping in one compact consumer proof.
-/
import ConstellationCore.WireJson

namespace ReplayBench.Bench10

open ConstellationCore.CryptoPrim
open ConstellationCore.ByteSec
open ConstellationCore.WireJson

theorem consumer_wire_json_codec_guard
    (v16 v32 v64 off cap : Nat)
    (hv16 : v16 < POW16) (hv32 : v32 < POW32) (hv64 : v64 < POW64)
    (hslice : wireSliceBE32Valid off cap = true)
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
    noRawCrLfChars (escapeJsonChars cs) = true :=
  ⟨readBE16_writeBE16_roundtrip v16 hv16,
   readBE32_writeBE32_roundtrip v32 hv32,
   readBE64_writeBE64_roundtrip v64 hv64,
   writeBE64_allBytes v64,
   wireSliceBE32Valid_sound off cap hslice,
   readBE32_short_none short3 hshort,
   bytesToHexChars_length bs,
   bytesToHexChars_allLowerHex bs,
   escapeJsonChars_noRawCrLf cs⟩

end ReplayBench.Bench10
