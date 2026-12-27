/-
  ConstellationCore — Differential Refinement Golden Vector Emitter.
  Run strictly from the `lean/` directory via:
    lake env lean -D warningAsError=true -D warn.sorry=true --run EmitGoldenVectors.lean
  Emits deterministic LF JSON to `../artifacts/golden_vectors.json` verified bit-for-bit
  against independent Python `fractions.Fraction` and NIST FIPS 180-4 `hashlib.sha256` oracles.
-/
import ConstellationCore

open ConstellationCore
open ConstellationCore.RatQ
open ConstellationCore.LinAlg
open ConstellationCore.FinSum
open ConstellationCore.CertComb
open ConstellationCore.Protocol
open ConstellationCore.CryptoPrim
open ConstellationCore.ByteSec
open ConstellationCore.AbstractEqSat
open ConstellationCore.MemLayout
open ConstellationCore.Consensus
open ConstellationCore.WireJson
open ConstellationCore.PairwiseWitness
open ConstellationCore.BugCert
open ConstellationCore.RatInterval
open ConstellationCore.CapFlow
open ConstellationCore.PinnedRegistry
open ConstellationCore.GaloisControl
open ConstellationCore.FenchelDual
open ConstellationCore.BiomeCalculus
open ConstellationCore.PedagogyDSR
open ConstellationCore.OSKernel
open ConstellationCore.DecentralizedCRDT
open ConstellationCore.PQThreshold

private def jsonBool (b : Bool) : String :=
  if b then "true" else "false"

private def jsonRat (r : RatQ) : String :=
  "{\"num\": " ++ toString r.num ++ ", \"den\": " ++ toString r.den ++ "}"

private def emitIntList (xs : List Int) : String :=
  "[" ++ String.intercalate ", " (xs.map toString) ++ "]"

private def jsonNatList (xs : List Nat) : String :=
  "[" ++ String.intercalate ", " (xs.map toString) ++ "]"

private def asciiBytes (s : String) : List Nat :=
  s.toUTF8.toList.map (fun b => b.toNat)

private def jsonRatInterval (iv : QInterval) : String :=
  "{\"lo\": " ++ jsonRat iv.lo ++ ", \"hi\": " ++ jsonRat iv.hi ++ "}"

private def jsonRatIntervalCase (name : String) (iv1 iv2 : QInterval)
    (pad x : RatQ) (hpad : RatQ.le RatQ.zero pad) : String :=
  let sumIv := RatInterval.add iv1 iv2
  let diffIv := RatInterval.sub iv1 iv2
  let negIv := RatInterval.neg iv1
  let wideIv := RatInterval.widenPad iv1 pad hpad
  let hullIv := RatInterval.hull iv1 iv2
  let w1 := RatInterval.width iv1
  let c1 := RatInterval.checkContains iv1 x
  let cWide := RatInterval.checkContains wideIv x
  let sub12 := RatInterval.checkSubset iv1 iv2
  let sub1Hull := RatInterval.checkSubset iv1 hullIv
  "    {\n" ++
  "      \"name\": \"" ++ name ++ "\",\n" ++
  "      \"iv1\": " ++ jsonRatInterval iv1 ++ ",\n" ++
  "      \"iv2\": " ++ jsonRatInterval iv2 ++ ",\n" ++
  "      \"pad\": " ++ jsonRat pad ++ ",\n" ++
  "      \"x\": " ++ jsonRat x ++ ",\n" ++
  "      \"add\": " ++ jsonRatInterval sumIv ++ ",\n" ++
  "      \"sub\": " ++ jsonRatInterval diffIv ++ ",\n" ++
  "      \"neg\": " ++ jsonRatInterval negIv ++ ",\n" ++
  "      \"widen\": " ++ jsonRatInterval wideIv ++ ",\n" ++
  "      \"hull\": " ++ jsonRatInterval hullIv ++ ",\n" ++
  "      \"width\": " ++ jsonRat w1 ++ ",\n" ++
  "      \"contains_iv1\": " ++ jsonBool c1 ++ ",\n" ++
  "      \"contains_widen\": " ++ jsonBool cWide ++ ",\n" ++
  "      \"subset_1_2\": " ++ jsonBool sub12 ++ ",\n" ++
  "      \"subset_1_hull\": " ++ jsonBool sub1Hull ++ "\n" ++
  "    }"

private def jsonRatV18Case (name : String) (x lo hi : RatQ) (n : Nat) : String :=
  let red := RatQ.reduce x
  let hlf := RatQ.half x
  let clp := RatQ.clip x lo hi
  let isq := RatQ.isqrtNat n
  "    {\n" ++
  "      \"name\": \"" ++ name ++ "\",\n" ++
  "      \"x\": " ++ jsonRat x ++ ",\n" ++
  "      \"lo\": " ++ jsonRat lo ++ ",\n" ++
  "      \"hi\": " ++ jsonRat hi ++ ",\n" ++
  "      \"n\": " ++ toString n ++ ",\n" ++
  "      \"reduce\": " ++ jsonRat red ++ ",\n" ++
  "      \"half\": " ++ jsonRat hlf ++ ",\n" ++
  "      \"clip\": " ++ jsonRat clp ++ ",\n" ++
  "      \"isqrt\": " ++ toString isq ++ "\n" ++
  "    }"

private def jsonRatCase (name : String) (a b : RatQ) : String :=
  let sumR := RatQ.add a b
  let diffR := RatQ.sub a b
  let prodR := RatQ.mul a b
  let sqA := RatQ.sq a
  let absA := RatQ.abs a
  let leAB := RatQ.bleRat a b
  let ltAB := RatQ.bltRat a b
  let eqvAB := RatQ.beqRat a b
  "    {\n" ++
  "      \"name\": \"" ++ name ++ "\",\n" ++
  "      \"a\": " ++ jsonRat a ++ ",\n" ++
  "      \"b\": " ++ jsonRat b ++ ",\n" ++
  "      \"add\": " ++ jsonRat sumR ++ ",\n" ++
  "      \"sub\": " ++ jsonRat diffR ++ ",\n" ++
  "      \"mul\": " ++ jsonRat prodR ++ ",\n" ++
  "      \"sq_a\": " ++ jsonRat sqA ++ ",\n" ++
  "      \"abs_a\": " ++ jsonRat absA ++ ",\n" ++
  "      \"le\": " ++ jsonBool leAB ++ ",\n" ++
  "      \"lt\": " ++ jsonBool ltAB ++ ",\n" ++
  "      \"eqv\": " ++ jsonBool eqvAB ++ "\n" ++
  "    }"

private def jsonLinAlgCase (name : String) (u v : List Int) : String :=
  let d := dotIntList u v
  let nu := normSqIntList u
  let nv := normSqIntList v
  let va := vecAddList u v
  let csMargin := nu * nv - d * d
  "    {\n" ++
  "      \"name\": \"" ++ name ++ "\",\n" ++
  "      \"u\": " ++ emitIntList u ++ ",\n" ++
  "      \"v\": " ++ emitIntList v ++ ",\n" ++
  "      \"vec_add\": " ++ emitIntList va ++ ",\n" ++
  "      \"dot\": " ++ toString d ++ ",\n" ++
  "      \"norm_sq_u\": " ++ toString nu ++ ",\n" ++
  "      \"norm_sq_v\": " ++ toString nv ++ ",\n" ++
  "      \"cauchy_margin\": " ++ toString csMargin ++ "\n" ++
  "    }"

private def jsonShaCase (name msg : String) : String :=
  let dig := sha256Bytes (asciiBytes msg)
  let hex := digestToHex dig
  "    {\n" ++
  "      \"name\": \"" ++ name ++ "\",\n" ++
  "      \"message\": \"" ++ msg ++ "\",\n" ++
  "      \"digest_hex\": \"" ++ hex ++ "\",\n" ++
  "      \"words\": [" ++
    toString dig.h0 ++ ", " ++ toString dig.h1 ++ ", " ++
    toString dig.h2 ++ ", " ++ toString dig.h3 ++ ", " ++
    toString dig.h4 ++ ", " ++ toString dig.h5 ++ ", " ++
    toString dig.h6 ++ ", " ++ toString dig.h7 ++ "]\n" ++
  "    }"

private def jsonProtocolCase (name : String) (x : RatQ) : String :=
  let lo := logLowerNonneg x
  let pade := padeLogNonneg x
  "    {\n" ++
  "      \"name\": \"" ++ name ++ "\",\n" ++
  "      \"x\": " ++ jsonRat x ++ ",\n" ++
  "      \"log_lower\": " ++ jsonRat lo ++ ",\n" ++
  "      \"pade_log\": " ++ jsonRat pade ++ ",\n" ++
  "      \"bracket_ok\": " ++ jsonBool (RatQ.bleRat lo pade && RatQ.bleRat pade x) ++ "\n" ++
  "    }"

private def jsonByteSecCase (name : String) (off len cap : Nat)
    (hdr root rel : List Nat) (hasCL hasTE : Bool)
    (declared payload maxFrame : Nat) : String :=
  let joined := joinPath root rel
  "    {\n" ++
  "      \"name\": \"" ++ name ++ "\",\n" ++
  "      \"off\": " ++ toString off ++ ",\n" ++
  "      \"len\": " ++ toString len ++ ",\n" ++
  "      \"cap\": " ++ toString cap ++ ",\n" ++
  "      \"slice_in_bounds\": " ++ jsonBool (sliceInBounds off len cap) ++ ",\n" ++
  "      \"header_bytes\": " ++ jsonNatList hdr ++ ",\n" ++
  "      \"no_crlf\": " ++ jsonBool (noCrLfInject hdr) ++ ",\n" ++
  "      \"no_ctl_header\": " ++ jsonBool (noCtlHeader hdr) ++ ",\n" ++
  "      \"header_sanitized\": " ++ jsonBool (headerSanitized hdr) ++ ",\n" ++
  "      \"root_bytes\": " ++ jsonNatList root ++ ",\n" ++
  "      \"rel_bytes\": " ++ jsonNatList rel ++ ",\n" ++
  "      \"has_dotdot_rel\": " ++ jsonBool (hasDotDotSeg rel) ++ ",\n" ++
  "      \"path_safe_rel\": " ++ jsonBool (pathNormalizedSafe rel) ++ ",\n" ++
  "      \"confined_under_root\": " ++ jsonBool (confinedUnderRoot root rel) ++ ",\n" ++
  "      \"joined_safe\": " ++ jsonBool (pathNormalizedSafe joined) ++ ",\n" ++
  "      \"has_cl\": " ++ jsonBool hasCL ++ ",\n" ++
  "      \"has_te\": " ++ jsonBool hasTE ++ ",\n" ++
  "      \"cl_te_exclusive\": " ++ jsonBool (clTeExclusive hasCL hasTE) ++ ",\n" ++
  "      \"declared\": " ++ toString declared ++ ",\n" ++
  "      \"payload\": " ++ toString payload ++ ",\n" ++
  "      \"max_frame\": " ++ toString maxFrame ++ ",\n" ++
  "      \"frame_bound_ok\": " ++ jsonBool (frameBoundOk declared payload maxFrame) ++ "\n" ++
  "    }"

private def signStr : Sign → String
  | .pos => "pos"
  | .nonNeg => "nonNeg"
  | .unknown => "unknown"

private def jsonAbstractEqSatCase (name : String) (s0 s1 : Sign) (v0 v1 : Int)
    (start : ATerm) (steps : List ATerm) : String :=
  let ctx : Nat → Sign := fun i => if i == 0 then s0 else if i == 1 then s1 else .unknown
  let env : Nat → Int := fun i => if i == 0 then v0 else if i == 1 then v1 else 0
  let sStart := evalSign ctx start
  let vStart := evalTerm env start
  let lastT := lastTerm start steps
  let vLast := evalTerm env lastT
  let chainOk := checkLeChain ctx start steps
  "    {\n" ++
  "      \"name\": \"" ++ name ++ "\",\n" ++
  "      \"s0\": \"" ++ signStr s0 ++ "\",\n" ++
  "      \"s1\": \"" ++ signStr s1 ++ "\",\n" ++
  "      \"v0\": " ++ toString v0 ++ ",\n" ++
  "      \"v1\": " ++ toString v1 ++ ",\n" ++
  "      \"eval_sign_start\": \"" ++ signStr sStart ++ "\",\n" ++
  "      \"eval_val_start\": " ++ toString vStart ++ ",\n" ++
  "      \"eval_val_last\": " ++ toString vLast ++ ",\n" ++
  "      \"chain_ok\": " ++ jsonBool chainOk ++ ",\n" ++
  "      \"le_holds\": " ++ jsonBool (decide (vStart ≤ vLast)) ++ "\n" ++
  "    }"

private def jsonMemLayoutCase (name : String)
    (nbytes align cap d0 d1 d2 d3 elems blck baseOff subOff subLen totalCap : Nat) : String :=
  let padded := alignPad nbytes align
  "    {\n" ++
  "      \"name\": \"" ++ name ++ "\",\n" ++
  "      \"nbytes\": " ++ toString nbytes ++ ",\n" ++
  "      \"align\": " ++ toString align ++ ",\n" ++
  "      \"cap\": " ++ toString cap ++ ",\n" ++
  "      \"d0\": " ++ toString d0 ++ ",\n" ++
  "      \"d1\": " ++ toString d1 ++ ",\n" ++
  "      \"d2\": " ++ toString d2 ++ ",\n" ++
  "      \"d3\": " ++ toString d3 ++ ",\n" ++
  "      \"elems\": " ++ toString elems ++ ",\n" ++
  "      \"blck\": " ++ toString blck ++ ",\n" ++
  "      \"base_off\": " ++ toString baseOff ++ ",\n" ++
  "      \"sub_off\": " ++ toString subOff ++ ",\n" ++
  "      \"sub_len\": " ++ toString subLen ++ ",\n" ++
  "      \"total_cap\": " ++ toString totalCap ++ ",\n" ++
  "      \"is_pow2\": " ++ jsonBool (isPow2Nat align) ++ ",\n" ++
  "      \"align_pad\": " ++ toString padded ++ ",\n" ++
  "      \"align_pad_fits\": " ++ jsonBool (alignPadFits nbytes align cap) ++ ",\n" ++
  "      \"shape4d_fits\": " ++ jsonBool (shape4dFitsBound d0 d1 d2 d3 cap) ++ ",\n" ++
  "      \"block_divisible\": " ++ jsonBool (blockDivisible elems blck) ++ ",\n" ++
  "      \"mmap_subrange_safe\": " ++ jsonBool (mmapSubrangeSafe baseOff subOff subLen totalCap align) ++ "\n" ++
  "    }"

private def mkVoteRecord5 (v0 v1 v2 v3 v4 : Option Nat) : VoteRecord 5 :=
  { term := 5,
    votedFor := fun i =>
      match i.val with
      | 0 => v0
      | 1 => v1
      | 2 => v2
      | 3 => v3
      | _ => v4 }

private def jsonOptNat : Option Nat → String
  | none => "null"
  | some n => toString n

private def jsonConsensusCase (name : String)
    (votes : List (Option Nat)) (cand q : Nat)
    (voterPos candPos : LogPos)
    (compacted rev : RevPair)
    (ls : LeaseState) (nowTick : Nat)
    (outer inner : KeyRange) (probeKey : Nat) : String :=
  let v0 := votes[0]?.join
  let v1 := votes[1]?.join
  let v2 := votes[2]?.join
  let v3 := votes[3]?.join
  let v4 := votes[4]?.join
  let vr := mkVoteRecord5 v0 v1 v2 v3 v4
  "    {\n" ++
  "      \"name\": \"" ++ name ++ "\",\n" ++
  "      \"votes\": [" ++ String.intercalate ", " ([v0, v1, v2, v3, v4].map jsonOptNat) ++ "],\n" ++
  "      \"cand\": " ++ toString cand ++ ",\n" ++
  "      \"q\": " ++ toString q ++ ",\n" ++
  "      \"quorum_votes\": " ++ toString (quorumVotes vr cand) ++ ",\n" ++
  "      \"quorum_check\": " ++ jsonBool (quorumCheck vr cand q) ++ ",\n" ++
  "      \"voter_pos\": [" ++ toString voterPos.lastTerm ++ ", " ++ toString voterPos.lastIndex ++ "],\n" ++
  "      \"cand_pos\": [" ++ toString candPos.lastTerm ++ ", " ++ toString candPos.lastIndex ++ "],\n" ++
  "      \"log_up_to_date\": " ++ jsonBool (logUpToDate voterPos candPos) ++ ",\n" ++
  "      \"compacted\": [" ++ toString compacted.main ++ ", " ++ toString compacted.sub ++ "],\n" ++
  "      \"rev\": [" ++ toString rev.main ++ ", " ++ toString rev.sub ++ "],\n" ++
  "      \"compaction_admit\": " ++ jsonBool (compactionAdmit compacted rev) ++ ",\n" ++
  "      \"lease_grant\": " ++ toString ls.grantTick ++ ",\n" ++
  "      \"lease_ttl\": " ++ toString ls.ttl ++ ",\n" ++
  "      \"lease_revoked\": " ++ jsonBool ls.revoked ++ ",\n" ++
  "      \"now_tick\": " ++ toString nowTick ++ ",\n" ++
  "      \"lease_active\": " ++ jsonBool (leaseActive ls nowTick) ++ ",\n" ++
  "      \"outer_range\": [" ++ toString outer.lo ++ ", " ++ toString outer.hi ++ "],\n" ++
  "      \"inner_range\": [" ++ toString inner.lo ++ ", " ++ toString inner.hi ++ "],\n" ++
  "      \"probe_key\": " ++ toString probeKey ++ ",\n" ++
  "      \"key_in_inner\": " ++ jsonBool (keyInRangeBool inner probeKey) ++ ",\n" ++
  "      \"key_in_outer\": " ++ jsonBool (keyInRangeBool outer probeKey) ++ ",\n" ++
  "      \"range_subsumes\": " ++ jsonBool (rangeSubsumes outer inner) ++ "\n" ++
  "    }"

private def jsonWireJsonCase (name : String)
    (v16 v32 v64 off cap : Nat) (rawBytes : List Nat) (rawText : String) : String :=
  let be16 := writeBE16 v16
  let be32 := writeBE32 v32
  let be64 := writeBE64 v64
  let escChars := escapeJsonChars rawText.toList
  "    {\n" ++
  "      \"name\": \"" ++ name ++ "\",\n" ++
  "      \"v16\": " ++ toString v16 ++ ",\n" ++
  "      \"v32\": " ++ toString v32 ++ ",\n" ++
  "      \"v64\": " ++ toString v64 ++ ",\n" ++
  "      \"off\": " ++ toString off ++ ",\n" ++
  "      \"cap\": " ++ toString cap ++ ",\n" ++
  "      \"raw_bytes\": " ++ jNatList rawBytes ++ ",\n" ++
  "      \"be16_bytes\": " ++ jNatList be16 ++ ",\n" ++
  "      \"be32_bytes\": " ++ jNatList be32 ++ ",\n" ++
  "      \"be64_bytes\": " ++ jNatList be64 ++ ",\n" ++
  "      \"read_be16\": " ++ jsonOptNat (readBE16 be16) ++ ",\n" ++
  "      \"read_be32\": " ++ jsonOptNat (readBE32 be32) ++ ",\n" ++
  "      \"read_be64\": " ++ jsonOptNat (readBE64 be64) ++ ",\n" ++
  "      \"read_raw_be32\": " ++ jsonOptNat (readBE32 rawBytes) ++ ",\n" ++
  "      \"wire_slice_be32_valid\": " ++ jsonBool (wireSliceBE32Valid off cap) ++ ",\n" ++
  "      \"u32_hex\": \"" ++ u32ToHex v32 ++ "\",\n" ++
  "      \"bytes_hex\": \"" ++ bytesToHex rawBytes ++ "\",\n" ++
  "      \"sha256_hex\": \"" ++ sha256Hex rawBytes ++ "\",\n" ++
  "      \"all_lower_hex\": " ++ jsonBool (allLowerHex (bytesToHexChars rawBytes) && allLowerHex (sha256HexChars rawBytes)) ++ ",\n" ++
  "      \"escaped_json\": " ++ jStr rawText ++ ",\n" ++
  "      \"no_raw_crlf\": " ++ jsonBool (noRawCrLfChars escChars) ++ "\n" ++
  "    }"

private def jsonIntMat (xs : List (List Int)) : String :=
  "[" ++ String.intercalate ", " (xs.map emitIntList) ++ "]"

private def jsonNatMat (xs : List (List Nat)) : String :=
  "[" ++ String.intercalate ", " (xs.map jsonNatList) ++ "]"

private def jsonPairwiseWitnessCase (name : String)
    (shiftA shiftB qScale pBound qSq rhsBound : Nat)
    (frames : List (List Int)) (shifted : List (List Nat))
    (probeX probeY : List Nat) : String :=
  let validFn : List Int → List Nat → Bool := fun f s =>
    decide (f = s.map (fun (x : Nat) => (x : Int) - (shiftA : Int)))
  let pairFn : List Nat → List Nat → Bool := fun u v =>
    checkShiftedSqLt qSq rhsBound
      (dotListNat u v + u.length * (shiftA * shiftA))
      (shiftA * (sumListNat u + sumListNat v))
  let rawSym := dotListNat probeX probeY + probeX.length * (shiftA * shiftA)
  let shSym := shiftA * (sumListNat probeX + sumListNat probeY)
  let rawAsym := dotListNat probeX probeY + probeX.length * (shiftA * shiftB)
  let shAsym := shiftB * sumListNat probeX + shiftA * sumListNat probeY
  "    {\n" ++
  "      \"name\": \"" ++ name ++ "\",\n" ++
  "      \"shift_a\": " ++ toString shiftA ++ ",\n" ++
  "      \"shift_b\": " ++ toString shiftB ++ ",\n" ++
  "      \"q_scale\": " ++ toString qScale ++ ",\n" ++
  "      \"p_bound\": " ++ toString pBound ++ ",\n" ++
  "      \"q_sq\": " ++ toString qSq ++ ",\n" ++
  "      \"rhs_bound\": " ++ toString rhsBound ++ ",\n" ++
  "      \"frames\": " ++ jsonIntMat frames ++ ",\n" ++
  "      \"shifted\": " ++ jsonNatMat shifted ++ ",\n" ++
  "      \"probe_x\": " ++ jsonNatList probeX ++ ",\n" ++
  "      \"probe_y\": " ++ jsonNatList probeY ++ ",\n" ++
  "      \"check_all_valid\": " ++ jsonBool (checkAllValid validFn frames shifted) ++ ",\n" ++
  "      \"check_all_nat_pairs\": " ++ jsonBool (checkAllNatPairs pairFn shifted) ++ ",\n" ++
  "      \"check_witness_cert\": " ++ jsonBool (checkWitnessCert validFn pairFn frames shifted) ++ ",\n" ++
  "      \"dot_shifted_sym\": " ++ toString (dotShiftedInt (shiftA : Int) (shiftA : Int) probeX probeY) ++ ",\n" ++
  "      \"dot_shifted_asym\": " ++ toString (dotShiftedInt (shiftA : Int) (shiftB : Int) probeX probeY) ++ ",\n" ++
  "      \"check_shifted_sq_lt\": " ++ jsonBool (checkShiftedSqLt qSq rhsBound rawSym shSym) ++ ",\n" ++
  "      \"check_shifted_linear_lt\": " ++ jsonBool (checkShiftedLinearLt qScale pBound rawAsym shAsym) ++ "\n" ++
  "    }"

private def jsonClause (c : ClauseResult) : String :=
  match c with
  | .pass => "null"
  | .fail code => toString code

private def jsonSlot (s : SlotSummary) : String :=
  "{\"slot_id\": " ++ toString s.slotId ++ ", \"clause_codes\": [" ++
    String.intercalate ", " (s.clauses.map jsonClause) ++ "]}"

private def jsonParityRow (r : ParityRow) : String :=
  "{\"row_id\": " ++ toString r.rowId ++ ", \"lean_accept\": " ++ jsonBool r.leanAccept ++
    ", \"impl_accept\": " ++ jsonBool r.implAccept ++ "}"

private def jsonBugCertCase (name : String)
    (clauses : List ClauseResult) (slots : List SlotSummary) (rows : List ParityRow) : String :=
  "    {\n" ++
  "      \"name\": \"" ++ name ++ "\",\n" ++
  "      \"clause_codes\": [" ++ String.intercalate ", " (clauses.map jsonClause) ++ "],\n" ++
  "      \"slots\": [" ++ String.intercalate ", " (slots.map jsonSlot) ++ "],\n" ++
  "      \"parity_rows\": [" ++ String.intercalate ", " (rows.map jsonParityRow) ++ "],\n" ++
  "      \"all_clauses_pass\": " ++ jsonBool (allClausesPass clauses) ++ ",\n" ++
  "      \"first_fail_code\": " ++ jsonOptNat (firstFailCode clauses) ++ ",\n" ++
  "      \"all_slots_pass\": " ++ jsonBool (allSlotsPass slots) ++ ",\n" ++
  "      \"all_parity_match\": " ++ jsonBool (allParityMatch rows) ++ ",\n" ++
  "      \"count_parity_matches\": " ++ toString (countParityMatches rows) ++ "\n" ++
  "    }"

private def buildPayload : String :=
  let r1 : RatQ := ⟨3, 7, by decide⟩
  let r2 : RatQ := ⟨-5, 11, by decide⟩
  let r3 : RatQ := ⟨6, 14, by decide⟩
  let r4 : RatQ := ⟨13, 4, by decide⟩
  let r5 : RatQ := ⟨0, 5, by decide⟩
  let r6 : RatQ := ⟨-19, 8, by decide⟩
  let ratCases := String.intercalate ",\n" [
    jsonRatCase "pos_neg_primes" r1 r2,
    jsonRatCase "equiv_fractions" r1 r3,
    jsonRatCase "improper_vs_zero" r4 r5,
    jsonRatCase "neg_vs_pos" r6 r4,
    jsonRatCase "zero_vs_neg" r5 r2
  ]
  let linalgCases := String.intercalate ",\n" [
    jsonLinAlgCase "ortho_2d" [3, 4] [-4, 3],
    jsonLinAlgCase "collinear_3d" [2, -6, 4] [-3, 9, -6],
    jsonLinAlgCase "general_4d" [5, -2, 7, -11] [3, 8, -4, 6],
    jsonLinAlgCase "mixed_5d" [1, 2, 3, 4, 5] [5, -4, 3, -2, 1]
  ]
  let marginGap : RatQ := ⟨1, 4, by decide⟩
  let marginOk := checkMargin r1 r4 marginGap
  let marginFail := checkMargin r4 r1 marginGap
  let nonzeroOk := witnessAllNonzero [3, -7, 42, -1]
  let nonzeroFail := witnessAllNonzero [3, 0, -1]
  let zipOk := checkAllZip (fun a b => decide (a ≤ b)) [1, 4, 9] [2, 4, 15]
  let zipFail := checkAllZip (fun a b => decide (a ≤ b)) [1, 5] [2, 4]
  let protoCases := String.intercalate ",\n" [
    jsonProtocolCase "zero" RatQ.zero,
    jsonProtocolCase "half" ⟨1, 2, by decide⟩,
    jsonProtocolCase "unity" RatQ.one,
    jsonProtocolCase "seven_thirds" ⟨7, 3, by decide⟩
  ]
  let shaCases := String.intercalate ",\n" [
    jsonShaCase "nist_empty" "",
    jsonShaCase "nist_abc" "abc",
    jsonShaCase "nist_448bit" "abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq",
    jsonShaCase "constellation_core" "ConstellationCore",
    jsonShaCase "fox_sentence" "The quick brown fox jumps over the lazy dog"
  ]
  let limbRes := limbAdd2 POW32 4294967290 7 20 13
  let u64NoOv := addNoOverflowU64 1000000 2000000
  let u64Ov := addNoOverflowU64 18446744073709551610 10
  let bytesecCases := String.intercalate ",\n" [
    jsonByteSecCase "safe_http_route" 4 12 64
      (asciiBytes "X-Trace-Id: abc-123" ++ [9, 57])
      (asciiBytes "/srv/www") (asciiBytes "static/app.js")
      true false 128 96 1024,
    jsonByteSecCase "crlf_smuggling_header" 0 16 16
      (asciiBytes "Host: ok" ++ [13, 10] ++ asciiBytes "X-Evil: 1")
      (asciiBytes "/srv/www") (asciiBytes "index.html")
      true true 64 64 64,
    jsonByteSecCase "traversal_dotdot_escape" 60 10 64
      (asciiBytes "User-Agent: curl/8")
      (asciiBytes "/srv/www") (asciiBytes "a/../../etc/passwd")
      false true 200 205 1024,
    jsonByteSecCase "null_and_backslash_path" 10 0 10
      (asciiBytes "Accept: */*")
      (asciiBytes "/var/data") (asciiBytes "sub" ++ [92] ++ asciiBytes "file" ++ [0] ++ asciiBytes ".txt")
      false false 2048 100 1024,
    jsonByteSecCase "benign_double_dots_filename" 8 24 32
      (asciiBytes "Content-Type: text/plain")
      (asciiBytes "/opt/app") (asciiBytes "v1..2/..hidden/ok.txt")
      true false 512 512 1024
  ]
  let eqsatCases := String.intercalate ",\n" [
    jsonAbstractEqSatCase "pos_sq_add_chain" .pos .nonNeg 3 2
      (.num 0) [.add (.sq (.var 0)) (.var 1), .abs (.add (.sq (.var 0)) (.var 1))],
    jsonAbstractEqSatCase "mul_nonneg_lift_chain" .nonNeg .unknown 4 (-5)
      (.mul (.var 0) (.var 1)) [.mul (.var 0) (.abs (.var 1))],
    jsonAbstractEqSatCase "add_mono_left_chain" .pos .unknown 2 (-7)
      (.add (.var 0) (.var 1)) [.add (.var 0) (.abs (.var 1))],
    jsonAbstractEqSatCase "unknown_var_rejected" .unknown .unknown (-3) 1
      (.num 0) [.var 0],
    jsonAbstractEqSatCase "neg_mul_lift_rejected" .unknown .pos (-2) 5
      (.mul (.num (-2)) (.num 1)) [.mul (.num (-2)) (.num 3)],
    jsonAbstractEqSatCase "sq_nonneg_from_unknown" .unknown .unknown (-9) 0
      (.num 0) [.sq (.var 0), .abs (.sq (.var 0))]
  ]
  let memlayoutCases := String.intercalate ",\n" [
    jsonMemLayoutCase "gguf_align32_q4k_ok" 100 32 1048576 256 64 4 1 4096 256 4096 1024 2048 16384,
    jsonMemLayoutCase "page4k_already_aligned" 8192 4096 1048576 32 32 16 1 1024 32 4096 4096 4096 16384,
    jsonMemLayoutCase "non_pow2_align_rejected" 100 24 1048576 16 16 4 2 256 32 48 24 16 1024,
    jsonMemLayoutCase "shape4d_overflow_rejected" 64 64 1000 100 100 10 1 256 32 64 64 64 1000,
    jsonMemLayoutCase "quant_block_unaligned" 300 32 65536 300 4 1 1 300 256 32 32 300 4096,
    jsonMemLayoutCase "mmap_subrange_oob" 512 64 65536 8 8 8 2 512 32 4096 2048 4096 8192
  ]
  let consensusCases := String.intercalate ",\n" [
    jsonConsensusCase "raft_quorum_admit_active_rbac"
      [some 1, some 1, some 1, some 2, none] 1 3
      ⟨4, 10⟩ ⟨5, 2⟩ ⟨10, 0⟩ ⟨10, 3⟩ ⟨100, 30, false⟩ 129 ⟨10, 100⟩ ⟨20, 50⟩ 35,
    jsonConsensusCase "split_brain_non_majority"
      [some 1, some 1, some 2, some 2, none] 1 3
      ⟨5, 12⟩ ⟨5, 12⟩ ⟨10, 5⟩ ⟨10, 5⟩ ⟨100, 30, false⟩ 130 ⟨10, 100⟩ ⟨10, 100⟩ 10,
    jsonConsensusCase "stale_pre_compaction_sub_rejected"
      [some 2, some 2, some 2, some 2, some 1] 2 3
      ⟨6, 20⟩ ⟨6, 15⟩ ⟨10, 5⟩ ⟨10, 4⟩ ⟨50, 10, true⟩ 55 ⟨0, 50⟩ ⟨10, 60⟩ 55,
    jsonConsensusCase "stale_pre_compaction_main_rejected"
      [some 1, some 1, some 1, some 1, some 1] 1 4
      ⟨7, 1⟩ ⟨6, 99⟩ ⟨10, 0⟩ ⟨9, 99⟩ ⟨200, 50, false⟩ 250 ⟨100, 200⟩ ⟨120, 180⟩ 180,
    jsonConsensusCase "empty_rbac_range_rejected"
      [some 3, some 3, some 3, none, none] 3 3
      ⟨3, 5⟩ ⟨3, 8⟩ ⟨0, 0⟩ ⟨0, 0⟩ ⟨0, 1, false⟩ 0 ⟨10, 50⟩ ⟨30, 30⟩ 30,
    jsonConsensusCase "inverted_rbac_range_rejected"
      [some 1, some 2, none, none, none] 1 2
      ⟨2, 10⟩ ⟨3, 0⟩ ⟨42, 7⟩ ⟨43, 0⟩ ⟨10, 0, false⟩ 10 ⟨0, 100⟩ ⟨40, 20⟩ 30
  ]
  let wirejsonCases := String.intercalate ",\n" [
    jsonWireJsonCase "be_roundtrip_standard" 51966 3735928559 81985529216486895 4 16
      [0xde, 0xad, 0xbe, 0xef] "hello",
    jsonWireJsonCase "be_zero_boundary" 0 0 0 0 4
      [0x00, 0x00, 0x00, 0x00] "",
    jsonWireJsonCase "be_max_boundary" 65535 4294967295 18446744073709551615 12 16
      [0xff, 0xff, 0xff, 0xff] "max",
    jsonWireJsonCase "truncated_3bytes_rejected" 258 66051 66051 13 16
      [0x01, 0x02, 0x03] "short",
    jsonWireJsonCase "crlf_json_escaped" 1024 16909060 72623859790382856 8 12
      [0x01, 0x02, 0x03, 0x04] "line1\r\nline2",
    jsonWireJsonCase "quotes_backslash_tab_escaped" 443 8080 1234567890123 16 16
      [0xab, 0xcd] "a\"b\\c\td"
  ]
  let pairwiseWitnessCases := String.intercalate ",\n" [
    jsonPairwiseWitnessCase "spherical_valid_all_pass" 10 10 4 100 10 1000
      [[3, 4], [-4, 3], [0, -5]]
      [[13, 14], [6, 13], [10, 5]]
      [13, 14] [12, 12],
    jsonPairwiseWitnessCase "grassmannian_linear_pass" 7 11 5 250 4 500
      [[2, -3, 1], [-1, 2, -2]]
      [[9, 4, 8], [6, 9, 5]]
      [9, 4, 8] [13, 14, 9],
    jsonPairwiseWitnessCase "nonpos_dot_fast_pass" 10 10 3 10 100 1
      [[5, 0], [-5, 0], [0, 5]]
      [[15, 10], [5, 10], [10, 15]]
      [15, 10] [5, 10],
    jsonPairwiseWitnessCase "pair_bound_violated_rejected" 10 10 4 20 10 500
      [[4, 3], [3, 4]]
      [[14, 13], [13, 14]]
      [14, 13] [13, 14],
    jsonPairwiseWitnessCase "length_mismatch_rejected" 10 10 2 50 4 1000
      [[1, 0], [0, 1]]
      [[11, 10]]
      [11, 10] [10, 11],
    jsonPairwiseWitnessCase "frame_witness_mismatch_rejected" 10 10 2 50 4 1000
      [[1, 0], [0, 2]]
      [[11, 10], [10, 11]]
      [11, 10] [10, 11]
  ]
  let bugcertCases := String.intercalate ",\n" [
    jsonBugCertCase "all_slots_and_parity_pass"
      [.pass, .pass, .pass]
      [⟨1, [.pass, .pass]⟩, ⟨2, [.pass]⟩]
      [⟨0, true, true⟩, ⟨1, false, false⟩, ⟨2, true, true⟩],
    jsonBugCertCase "single_clause_fail_403"
      [.pass, .fail 403, .pass]
      [⟨1, [.pass, .fail 403]⟩, ⟨2, [.pass]⟩]
      [⟨0, true, true⟩, ⟨1, false, false⟩],
    jsonBugCertCase "first_fail_extracts_earliest"
      [.pass, .fail 101, .fail 202]
      [⟨1, [.pass]⟩, ⟨2, [.fail 101, .fail 202]⟩]
      [⟨0, true, false⟩, ⟨1, false, false⟩],
    jsonBugCertCase "parity_mismatch_detected"
      [.pass, .pass]
      [⟨1, [.pass, .pass]⟩]
      [⟨0, true, true⟩, ⟨1, true, false⟩, ⟨2, false, true⟩],
    jsonBugCertCase "empty_clauses_slots_parity_pass"
      [] [] [],
    jsonBugCertCase "multi_slot_tail_fail_999"
      [.pass, .pass, .pass, .fail 999]
      [⟨1, [.pass]⟩, ⟨2, [.pass, .pass]⟩, ⟨3, [.pass, .fail 999]⟩]
      [⟨0, false, false⟩, ⟨1, true, true⟩]
  ]
  let ratIntervalCases := String.intercalate ",\n" [
    jsonRatIntervalCase "unit_sum_inside"
      ⟨mkQ 1 2, mkQ 3 2, by decide⟩ ⟨mkQ (-1) 4, mkQ 5 4, by decide⟩
      (mkQ 1 8) (mkQ 1 1) (by decide),
    jsonRatIntervalCase "negative_range_sub"
      ⟨mkQ (-7) 3, mkQ (-1) 3, by decide⟩ ⟨mkQ (-5) 2, mkQ (-1) 2, by decide⟩
      (mkQ 1 6) (mkQ (-2) 1) (by decide),
    jsonRatIntervalCase "zero_pad_singleton"
      (RatInterval.singleton (mkQ 5 7)) ⟨mkQ 0 1, mkQ 1 1, by decide⟩
      RatQ.zero (mkQ 10 14) (by decide),
    jsonRatIntervalCase "disjoint_hull_bridge"
      ⟨mkQ (-3) 1, mkQ (-2) 1, by decide⟩ ⟨mkQ 4 1, mkQ 5 1, by decide⟩
      (mkQ 1 2) (mkQ 0 1) (by decide),
    jsonRatIntervalCase "outside_captured_by_pad"
      ⟨mkQ 1 4, mkQ 3 4, by decide⟩ ⟨mkQ 0 1, mkQ 1 1, by decide⟩
      (mkQ 1 4) (mkQ 1 1) (by decide),
    jsonRatIntervalCase "strict_nested_subset"
      ⟨mkQ 1 3, mkQ 2 3, by decide⟩ ⟨mkQ 0 1, mkQ 1 1, by decide⟩
      (mkQ 1 12) (mkQ 5 6) (by decide)
  ]
  let ratV18Cases := String.intercalate ",\n" [
    jsonRatV18Case "reduce_and_clip_high" (mkQ 18 24) (mkQ (-1) 2) (mkQ 1 2) 15,
    jsonRatV18Case "reduce_negative_and_clip_low" (mkQ (-36) 12) (mkQ (-1) 1) (mkQ 1 1) 64,
    jsonRatV18Case "interior_unchanged_and_zero_sqrt" (mkQ 6 15) (mkQ 0 1) (mkQ 1 1) 0,
    jsonRatV18Case "zero_reduce_and_large_sqrt" (mkQ 0 42) (mkQ (-5) 2) (mkQ 5 2) 255
  ]
  let mkFinSumV19Case (name : String) (xs : List Int) (scale : Int)
      (a b c : RatQ) (gvId gvLabel : String) (gvExp : Bool) (safeBytes msgBytes : List Nat) : String :=
    let row := WireJson.Golden.mkRow gvId gvLabel gvExp (WireJson.Golden.jsonIntList xs)
    let fRange : Nat → Int := fun i => (xs.getD i 0) * scale
    let fFin : Fin xs.length → Int := fun i => xs[i]
    let padLen := (CryptoPrim.padSha256 msgBytes).length
    "    {\n" ++
    "      \"name\": \"" ++ name ++ "\",\n" ++
    "      \"xs\": " ++ emitIntList xs ++ ",\n" ++
    "      \"scale\": " ++ toString scale ++ ",\n" ++
    "      \"list_sum\": " ++ toString (FinSum.listSum xs) ++ ",\n" ++
    "      \"list_sum_scaled\": " ++ toString (FinSum.listSum (xs.map (fun x => scale * x))) ++ ",\n" ++
    "      \"fin_sum\": " ++ toString (FinSum.finSum xs.length fFin) ++ ",\n" ++
    "      \"sum_range_scaled\": " ++ toString (FinSum.sumRange xs.length fRange) ++ ",\n" ++
    "      \"a\": " ++ jsonRat a ++ ",\n" ++
    "      \"b\": " ++ jsonRat b ++ ",\n" ++
    "      \"c\": " ++ jsonRat c ++ ",\n" ++
    "      \"mul_add_lhs\": " ++ jsonRat (RatQ.mul a (RatQ.add b c)) ++ ",\n" ++
    "      \"mul_add_rhs\": " ++ jsonRat (RatQ.add (RatQ.mul a b) (RatQ.mul a c)) ++ ",\n" ++
    "      \"evalue_half_avg\": " ++ jsonRat (RatQ.half (RatQ.add b c)) ++ ",\n" ++
    "      \"gv_id\": \"" ++ gvId ++ "\",\n" ++
    "      \"gv_label\": \"" ++ gvLabel ++ "\",\n" ++
    "      \"gv_expected\": " ++ jsonBool gvExp ++ ",\n" ++
    "      \"wire_json_int_list\": " ++ WireJson.jStr (WireJson.Golden.jsonIntList xs) ++ ",\n" ++
    "      \"rendered_row\": " ++ WireJson.jStr (WireJson.Golden.renderJson row) ++ ",\n" ++
    "      \"safe_bytes\": " ++ jsonNatList safeBytes ++ ",\n" ++
    "      \"check_json_safe_bytes\": " ++ jsonBool (WireJson.Golden.checkJsonSafeBytes safeBytes) ++ ",\n" ++
    "      \"msg_len\": " ++ toString msgBytes.length ++ ",\n" ++
    "      \"pad_sha256_len\": " ++ toString padLen ++ ",\n" ++
    "      \"pad_sha256_mod64\": " ++ toString (padLen % 64) ++ "\n" ++
    "    }"
  let finsumV19Cases := String.intercalate ",\n" [
    mkFinSumV19Case "positive_scaled_safe_short" [3, 5, 7, 11] 4
      (mkQ 2 3) (mkQ 1 4) (mkQ 3 4) "gv-01" "accept_sum" true [65, 66, 95, 48] [97, 98, 99],
    mkFinSumV19Case "mixed_signed_quote_rejected" [-8, 12, -4, 9, -3] (-2)
      (mkQ (-3) 5) (mkQ 7 2) (mkQ (-1) 6) "gv-02" "quote_guard" false [65, 34, 66] (List.replicate 55 0x61),
    mkFinSumV19Case "empty_list_56byte_boundary" [] 7
      (mkQ 5 7) (mkQ 0 1) (mkQ 1 1) "gv-03" "empty_56b" true [] (List.replicate 56 0x62),
    mkFinSumV19Case "backslash_rejected_64byte_msg" [10, -10, 25] 3
      (mkQ 1 2) (mkQ 2 5) (mkQ 3 5) "gv-04" "bslash_64b" false [97, 92, 98] (List.replicate 64 0x63),
    mkFinSumV19Case "ctrl_char_rejected_empty_msg" [100, -40, 20, -15] 5
      (mkQ 4 9) (mkQ 1 3) (mkQ 5 6) "gv-05" "ctrl_0b" false [65, 10, 66] [],
    mkFinSumV19Case "singleton_large_120byte_msg" [42] (-3)
      (mkQ 7 8) (mkQ (-2) 3) (mkQ 4 3) "gv-06" "single_120b" true [32, 126, 45] (List.replicate 120 0x7a)
  ]
  let mkShiftedV20Case (name : String) (shift : Nat) (vecs : List (List Nat)) (bound : Int)
      (a b : RatQ) (rawEsc : String) : String :=
    let projs := vecs.map (PairwiseWitness.mkVec shift)
    let p0 := projs.getD 0 (PairwiseWitness.mkVec shift [])
    let p1 := projs.getD 1 p0
    let rows := [
      WireJson.Golden.mkRow name "v2_proj" (PairwiseWitness.checkAllShiftedProjPairs bound projs)
        (WireJson.Golden.jsonIntList [PairwiseWitness.shiftedProjDot p0 p1])
    ]
    let pDiffShift := PairwiseWitness.mkVec (shift + 1) p0.coords
    let pDiffLen := PairwiseWitness.mkVec shift (p0.coords ++ [shift])
    let rowsChars := WireJson.Golden.buildGoldenRowsChars
      [(name.toList, "v2_proj".toList, PairwiseWitness.checkAllShiftedProjPairs bound projs,
        (WireJson.Golden.jsonIntList [PairwiseWitness.shiftedProjDot p0 p1]).toList)]
    "    {\n" ++
    "      \"name\": \"" ++ name ++ "\",\n" ++
    "      \"shift\": " ++ toString shift ++ ",\n" ++
    "      \"vecs\": [" ++ String.intercalate ", " (vecs.map jsonNatList) ++ "],\n" ++
    "      \"bound\": " ++ toString bound ++ ",\n" ++
    "      \"dot_01\": " ++ toString (PairwiseWitness.shiftedProjDot p0 p1) ++ ",\n" ++
    "      \"dot_10\": " ++ toString (PairwiseWitness.shiftedProjDot p1 p0) ++ ",\n" ++
    "      \"dot_00\": " ++ toString (PairwiseWitness.shiftedProjDot p0 p0) ++ ",\n" ++
    "      \"check_bound_01\": " ++ jsonBool (PairwiseWitness.checkShiftedProjBound bound p0 p1) ++ ",\n" ++
    "      \"check_all_pairs\": " ++ jsonBool (PairwiseWitness.checkAllShiftedProjPairs bound projs) ++ ",\n" ++
    "      \"check_shift_mismatch_reject\": " ++ jsonBool (PairwiseWitness.checkShiftedProjBound bound p0 pDiffShift) ++ ",\n" ++
    "      \"check_len_mismatch_reject\": " ++ jsonBool (PairwiseWitness.checkShiftedProjBound bound p0 pDiffLen) ++ ",\n" ++
    "      \"a\": " ++ jsonRat a ++ ",\n" ++
    "      \"b\": " ++ jsonRat b ++ ",\n" ++
    "      \"mul_ab\": " ++ jsonRat (RatQ.mul a b) ++ ",\n" ++
    "      \"sq_a\": " ++ jsonRat (RatQ.sq a) ++ ",\n" ++
    "      \"mul_pos_ok\": " ++ jsonBool (decide (RatQ.lt RatQ.zero (RatQ.mul a b))) ++ ",\n" ++
    "      \"raw_escape_input\": " ++ WireJson.jStr rawEsc ++ ",\n" ++
    "      \"json_escape_out\": " ++ WireJson.jStr (WireJson.Golden.jsonEscape rawEsc) ++ ",\n" ++
    "      \"built_golden_json\": " ++ WireJson.jStr (WireJson.Golden.buildGoldenJson rows) ++ ",\n" ++
    "      \"built_golden_rows_chars\": " ++ WireJson.jStr (String.ofList rowsChars) ++ "\n" ++
    "    }"
  let shiftedV20Cases := String.intercalate ",\n" [
    mkShiftedV20Case "v20_accept_orthogonal_pair" 5 [[6, 4], [7, 7], [5, 5]] 4 (mkQ 3 4) (mkQ 2 5) "ok_plain",
    mkShiftedV20Case "v20_reject_bound_exceeded" 5 [[6, 4], [7, 3]] 3 (mkQ 2 3) (mkQ 5 7) "line1\nline2",
    mkShiftedV20Case "v20_negative_operand_mul" 10 [[12, 8, 10], [9, 13, 10]] 0 (mkQ (-3) 5) (mkQ 4 7) "a\"b\\c",
    mkShiftedV20Case "v20_zero_shift_positive_quad" 0 [[3, 4], [1, 2], [2, 1]] 12 (mkQ 5 6) (mkQ 7 8) "tab\tcr\r",
    mkShiftedV20Case "v20_three_way_tight_bound" 4 [[5, 3, 4], [3, 5, 4], [4, 4, 5]] 0 (mkQ 1 9) (mkQ 9 1) "",
    mkShiftedV20Case "v20_neg_times_neg_pos" 2 [[4, 0], [0, 4]] (-4) (mkQ (-2) 3) (mkQ (-3) 4) "quote\"end"
  ]
  -- v2.1.0: Pillar 15 CapFlow (4 cases)
  let mkCapFlowCase (name : String) (t1 t2 : Bool) (m1 m2 req : Nat) : String :=
    let c1 : CapFlow.Cap := ⟨if t1 then .trusted else .untrusted, CapFlow.maskOfNat 4 m1⟩
    let c2 : CapFlow.Cap := ⟨if t2 then .trusted else .untrusted, CapFlow.maskOfNat 4 m2⟩
    let reqM := CapFlow.maskOfNat 4 req
    let cj := CapFlow.capJoin c1 c2
    let evStrict : CapFlow.TaggedEvent Nat := ⟨CapFlow.modeCap .strictPc c1 c2, 42⟩
    let evBase : CapFlow.TaggedEvent Nat := ⟨CapFlow.modeCap .base c1 c2, 42⟩
    "    {\n" ++
    "      \"name\": \"" ++ name ++ "\",\n" ++
    "      \"t1_trusted\": " ++ jsonBool t1 ++ ",\n" ++
    "      \"t2_trusted\": " ++ jsonBool t2 ++ ",\n" ++
    "      \"mask1\": " ++ toString m1 ++ ",\n" ++
    "      \"mask2\": " ++ toString m2 ++ ",\n" ++
    "      \"req_mask\": " ++ toString req ++ ",\n" ++
    "      \"join_trusted\": " ++ jsonBool (cj.taint == .trusted) ++ ",\n" ++
    "      \"policy_c1\": " ++ jsonBool (CapFlow.policyAllows c1 reqM) ++ ",\n" ++
    "      \"policy_c2\": " ++ jsonBool (CapFlow.policyAllows c2 reqM) ++ ",\n" ++
    "      \"policy_join\": " ++ jsonBool (CapFlow.policyAllows cj reqM) ++ ",\n" ++
    "      \"cap_le_c1_join\": " ++ jsonBool (CapFlow.capLeB c1 cj) ++ ",\n" ++
    "      \"strict_filtered_len\": " ++ toString (CapFlow.filterTrustedEvents [evStrict]).length ++ ",\n" ++
    "      \"base_filtered_len\": " ++ toString (CapFlow.filterTrustedEvents [evBase]).length ++ "\n" ++
    "    }"
  let capflowV21Cases := String.intercalate ",\n" [
    mkCapFlowCase "cf_trusted_allow" true true 15 7 5,
    mkCapFlowCase "cf_reader_narrow_deny" true true 6 3 6,
    mkCapFlowCase "cf_untrusted_pc_strict_silence" false true 15 15 1,
    mkCapFlowCase "cf_untrusted_val_deny" true false 15 15 1
  ]
  -- v2.1.0: Pillar 16 PinnedRegistry (4 cases)
  let mkPinCase (name : String) (payload : String) (tamper : Bool)
      (atkScope : Nat) (dupKey : Bool) : String :=
    let bs := asciiBytes payload
    let goodDig := CryptoPrim.sha256Bytes bs
    let pinDig := if tamper then CryptoPrim.sha256IV else goodDig
    let eMain : PinnedRegistry.PinnedEntry := ⟨1, 10, bs, pinDig⟩
    let eAtk : PinnedRegistry.PinnedEntry := ⟨atkScope, 10, asciiBytes "atk", CryptoPrim.sha256Bytes (asciiBytes "atk")⟩
    let reg := if dupKey then [eMain, eMain] else [eAtk, eMain]
    let disp := PinnedRegistry.dispatchPinned reg 1 10
    "    {\n" ++
    "      \"name\": \"" ++ name ++ "\",\n" ++
    "      \"payload\": " ++ WireJson.jStr payload ++ ",\n" ++
    "      \"tamper\": " ++ jsonBool tamper ++ ",\n" ++
    "      \"atk_scope\": " ++ toString atkScope ++ ",\n" ++
    "      \"dup_key\": " ++ jsonBool dupKey ++ ",\n" ++
    "      \"hygiene_ok\": " ++ jsonBool (PinnedRegistry.entryHygieneOk bs) ++ ",\n" ++
    "      \"pin_ok\": " ++ jsonBool (PinnedRegistry.checkEntryPin eMain) ++ ",\n" ++
    "      \"no_shadowing\": " ++ jsonBool (PinnedRegistry.registryNoShadowing reg) ++ ",\n" ++
    "      \"registry_valid\": " ++ jsonBool (PinnedRegistry.registryValid reg) ++ ",\n" ++
    "      \"dispatched_ok\": " ++ jsonBool disp.isSome ++ ",\n" ++
    "      \"sha256_hex\": " ++ WireJson.jStr (WireJson.sha256Hex bs) ++ "\n" ++
    "    }"
  let pinnedV21Cases := String.intercalate ",\n" [
    mkPinCase "pin_valid_cross_scope_immune" "mcp:fs:read_file:v1" false 2 false,
    mkPinCase "pin_rug_pull_digest_mismatch" "mcp:fs:read_file:v2" true 2 false,
    mkPinCase "pin_duplicate_shadow_reject" "pkg:core:v2.1.0" false 2 true,
    mkPinCase "pin_crlf_hygiene_reject" "bad\r\nheader" false 2 false
  ]
  -- v2.1.0: Pillar 17 GaloisControl (4 cases)
  let mkGaloisCase (name : String) (cMask tMask : Nat) (init alpha : RatQ)
      (factors : List RatQ) (pi tpr tnrBad tnrGood : RatQ) : String :=
    let rel : Fin 4 → Fin 4 → Bool := fun c t =>
      decide (c.val = t.val) || (decide (c.val = 0) && decide (t.val = 1))
    let C : GaloisControl.Mask 4 := fun i => decide ((cMask / (2 ^ i.val)) % 2 = 1)
    let T : GaloisControl.Mask 4 := fun i => decide ((tMask / (2 ^ i.val)) % 2 = 1)
    let ws : Fin 4 → Int := fun i => (i.val + 1 : Int) * 10
    let cov := GaloisControl.galoisAlpha rel C
    let gam := GaloisControl.galoisGamma rel T
    let covS := GaloisControl.coveredSurface 4 ws cov
    let resS := GaloisControl.residualSurface 4 ws cov
    let totS := FinSum.finSum 4 ws
    let ep := GaloisControl.eProcessValue init factors
    let ville := GaloisControl.checkVilleThreshold init alpha factors
    let dBad := GaloisControl.ppvDen pi tpr tnrBad
    let dGood := GaloisControl.ppvDen pi tpr tnrGood
    "    {\n" ++
    "      \"name\": \"" ++ name ++ "\",\n" ++
    "      \"c_mask\": " ++ toString cMask ++ ",\n" ++
    "      \"t_mask\": " ++ toString tMask ++ ",\n" ++
    "      \"alpha_le_t\": " ++ jsonBool (GaloisControl.maskLeBool cov T) ++ ",\n" ++
    "      \"c_le_gamma_t\": " ++ jsonBool (GaloisControl.maskLeBool C gam) ++ ",\n" ++
    "      \"covered_surface\": " ++ toString covS ++ ",\n" ++
    "      \"residual_surface\": " ++ toString resS ++ ",\n" ++
    "      \"total_surface\": " ++ toString totS ++ ",\n" ++
    "      \"init\": " ++ jsonRat init ++ ",\n" ++
    "      \"alpha\": " ++ jsonRat alpha ++ ",\n" ++
    "      \"factors\": [" ++ String.intercalate ", " (factors.map jsonRat) ++ "],\n" ++
    "      \"eprocess_val\": " ++ jsonRat ep ++ ",\n" ++
    "      \"ville_ok\": " ++ jsonBool ville ++ ",\n" ++
    "      \"pi\": " ++ jsonRat pi ++ ",\n" ++
    "      \"tpr\": " ++ jsonRat tpr ++ ",\n" ++
    "      \"tnr_bad\": " ++ jsonRat tnrBad ++ ",\n" ++
    "      \"tnr_good\": " ++ jsonRat tnrGood ++ ",\n" ++
    "      \"ppv_den_bad\": " ++ jsonRat dBad ++ ",\n" ++
    "      \"ppv_den_good\": " ++ jsonRat dGood ++ ",\n" ++
    "      \"tnr_lift_shrinks_den\": " ++ jsonBool (RatQ.bltRat dGood dBad) ++ "\n" ++
    "    }"
  let galoisV21Cases := String.intercalate ",\n" [
    mkGaloisCase "gc_full_cover_ville_accept" 15 15 (mkQ 5 1) (mkQ 1 20) [mkQ 2 1, mkQ 5 2] (mkQ 1 10) (mkQ 9 10) (mkQ 7 10) (mkQ 19 20),
    mkGaloisCase "gc_partial_adjunction_match" 1 3 (mkQ 1 1) (mkQ 1 10) [mkQ 1 2, mkQ 3 4] (mkQ 1 5) (mkQ 4 5) (mkQ 1 2) (mkQ 9 10),
    mkGaloisCase "gc_adjunction_uncovered_reject" 5 3 (mkQ 2 1) (mkQ 1 10) [mkQ 5 1] (mkQ 1 4) (mkQ 3 4) (mkQ 3 5) (mkQ 4 5),
    mkGaloisCase "gc_empty_controls_supermartingale" 0 0 (mkQ 1 1) (mkQ 1 5) [mkQ 1 2, mkQ 1 2] (mkQ 1 2) (mkQ 1 1) (mkQ 1 4) (mkQ 3 4)
  ]
  -- v2.1.0: ByteSec.asciiLowerByte (4 cases)
  let mkAsciiCase (name : String) (a b : String) : String :=
    let ba := asciiBytes a
    let bb := asciiBytes b
    "    {\n" ++
    "      \"name\": \"" ++ name ++ "\",\n" ++
    "      \"a_bytes\": " ++ jsonNatList ba ++ ",\n" ++
    "      \"b_bytes\": " ++ jsonNatList bb ++ ",\n" ++
    "      \"lower_a\": " ++ jsonNatList (ByteSec.asciiLowerBytes ba) ++ ",\n" ++
    "      \"lower_lower_a\": " ++ jsonNatList (ByteSec.asciiLowerBytes (ByteSec.asciiLowerBytes ba)) ++ ",\n" ++
    "      \"eq_ignore_case\": " ++ jsonBool (ByteSec.asciiBytesEqIgnoreCase ba bb) ++ "\n" ++
    "    }"
  let bytesecAsciiV21Cases := String.intercalate ",\n" [
    mkAsciiCase "ascii_http_header_match" "Content-Type" "content-type",
    mkAsciiCase "ascii_boundary_64_65_90_91" "@AZ[" "@az[",
    mkAsciiCase "ascii_mismatch_reject" "Host" "X-Host",
    mkAsciiCase "ascii_empty_idempotent" "" ""
  ]
  -- v2.2.0: WireJson.Golden.jRat, PairwiseWitness.normSq & RatQ mul_zero/mul_lt_mul_of_pos (6 cases)
  let mkV22Case (name : String) (a b c : RatQ) (xs : List Int) (sh : Nat) (coords : List Nat) : String :=
    let p : PairwiseWitness.ShiftedProj := PairwiseWitness.mkVec sh coords
    let jratS := WireJson.Golden.jRat a
    let jratNormS := WireJson.Golden.jRatNorm a
    let jratPairS := WireJson.Golden.jRatPair a
    let noCrLf := WireJson.noRawCrLfChars (WireJson.Golden.jRatChars a)
    let evalNum := WireJson.Golden.evalIntChars (WireJson.Golden.intToDecChars a.num)
    let evalDen := WireJson.Golden.evalDecChars (WireJson.Golden.natToDecChars a.den)
    let nsq := PairwiseWitness.normSq xs
    let spNsq := PairwiseWitness.shiftedProjNormSq p
    let mulZeroOk := RatQ.beqRat (RatQ.mul a RatQ.zero) RatQ.zero
    let zeroMulOk := RatQ.beqRat (RatQ.mul RatQ.zero a) RatQ.zero
    let ltRightOk := RatQ.bltRat (RatQ.mul a c) (RatQ.mul b c)
    let ltLeftOk := RatQ.bltRat (RatQ.mul c a) (RatQ.mul c b)
    let leRightOk := RatQ.bleRat (RatQ.mul a c) (RatQ.mul b c)
    let leLeftOk := RatQ.bleRat (RatQ.mul c a) (RatQ.mul c b)
    "    {\n" ++
    "      \"name\": \"" ++ name ++ "\",\n" ++
    "      \"a\": " ++ jsonRat a ++ ",\n" ++
    "      \"b\": " ++ jsonRat b ++ ",\n" ++
    "      \"c\": " ++ jsonRat c ++ ",\n" ++
    "      \"xs\": " ++ emitIntList xs ++ ",\n" ++
    "      \"shift\": " ++ toString sh ++ ",\n" ++
    "      \"coords\": " ++ jsonNatList coords ++ ",\n" ++
    "      \"jrat\": " ++ jStr jratS ++ ",\n" ++
    "      \"jrat_norm\": " ++ jStr jratNormS ++ ",\n" ++
    "      \"jrat_pair\": " ++ jStr jratPairS ++ ",\n" ++
    "      \"jrat_no_crlf\": " ++ jsonBool noCrLf ++ ",\n" ++
    "      \"eval_num\": " ++ toString evalNum ++ ",\n" ++
    "      \"eval_den\": " ++ toString evalDen ++ ",\n" ++
    "      \"norm_sq\": " ++ toString nsq ++ ",\n" ++
    "      \"shifted_proj_norm_sq\": " ++ toString spNsq ++ ",\n" ++
    "      \"mul_zero_eqv\": " ++ jsonBool mulZeroOk ++ ",\n" ++
    "      \"zero_mul_eqv\": " ++ jsonBool zeroMulOk ++ ",\n" ++
    "      \"mul_lt_right\": " ++ jsonBool ltRightOk ++ ",\n" ++
    "      \"mul_lt_left\": " ++ jsonBool ltLeftOk ++ ",\n" ++
    "      \"mul_le_right\": " ++ jsonBool leRightOk ++ ",\n" ++
    "      \"mul_le_left\": " ++ jsonBool leLeftOk ++ "\n" ++
    "    }"
  let canonV22Cases := String.intercalate ",\n" [
    mkV22Case "v22_pos_mult_strict" (RatQ.mkQ 1 2) (RatQ.mkQ 3 4) (RatQ.mkQ 2 5) [3, -4, 0] 2 [5, 0, 2],
    mkV22Case "v22_neg_rat_reducible" (RatQ.mkQ (-6) 8) (RatQ.mkQ 1 3) (RatQ.mkQ 7 2) [0, 0, 0] 4 [4, 4, 4],
    mkV22Case "v22_zero_mult_rejects_lt" (RatQ.mkQ 1 2) (RatQ.mkQ 3 4) RatQ.zero [] 0 [],
    mkV22Case "v22_neg_mult_reverses" (RatQ.mkQ 1 2) (RatQ.mkQ 3 4) (RatQ.mkQ (-1) 3) [-5, 12] 10 [5, 22],
    mkV22Case "v22_eq_operands_nonstrict" (RatQ.mkQ 2 4) (RatQ.mkQ 1 2) (RatQ.mkQ 9 7) [1, -1, 1, -1] 1 [2, 0, 2, 0],
    mkV22Case "v22_large_dec_roundtrip" (RatQ.mkQ (-1048576) 99991) (RatQ.mkQ 1048576 99991) (RatQ.mkQ 101 17) [100, -200, 300] 5 [105, 0, 15]
  ]
  -- v2.3.0: reduceRatQ, not_le_of_lt, sumFinRatQ_le_sum, containsNat & AntiGoodhartDualTcbSpec (6 cases)
  let mkV23Case (name : String) (a b : RatQ) (probe : Nat) (xs ys : List Nat)
      (spec : BugCert.AntiGoodhartDualTcbSpec) : String :=
    let ra := RatQ.reduceRatQ a
    let ltAB := RatQ.bltRat a b
    let leBA := RatQ.bleRat b a
    let sum2 := LinAlg.sumFinRatQ (n := 2) (fun i => if i.val == 0 then a else b)
    let inXs := CertComb.containsNat probe xs
    let inApp := CertComb.containsNat probe (xs ++ ys)
    let tcbOk := BugCert.antiGoodhartDualTcbOk spec
    "    {\n" ++
    "      \"name\": \"" ++ name ++ "\",\n" ++
    "      \"a\": " ++ jsonRat a ++ ",\n" ++
    "      \"b\": " ++ jsonRat b ++ ",\n" ++
    "      \"reduce_a\": " ++ jsonRat ra ++ ",\n" ++
    "      \"lt_ab\": " ++ jsonBool ltAB ++ ",\n" ++
    "      \"le_ba\": " ++ jsonBool leBA ++ ",\n" ++
    "      \"sum_fin_ab\": " ++ jsonRat sum2 ++ ",\n" ++
    "      \"probe\": " ++ toString probe ++ ",\n" ++
    "      \"xs\": " ++ jsonNatList xs ++ ",\n" ++
    "      \"ys\": " ++ jsonNatList ys ++ ",\n" ++
    "      \"contains_xs\": " ++ jsonBool inXs ++ ",\n" ++
    "      \"contains_app\": " ++ jsonBool inApp ++ ",\n" ++
    "      \"lean_safe\": " ++ jsonBool spec.leanSafe ++ ",\n" ++
    "      \"impl_safe\": " ++ jsonBool spec.implSafe ++ ",\n" ++
    "      \"buggy_safe\": " ++ jsonBool spec.buggySafe ++ ",\n" ++
    "      \"has_mutant_witness\": " ++ jsonBool spec.hasMutantWitness ++ ",\n" ++
    "      \"tcb_parity_ok\": " ++ jsonBool spec.tcbParityOk ++ ",\n" ++
    "      \"dual_tcb_ok\": " ++ jsonBool tcbOk ++ "\n" ++
    "    }"
  let canonV23Cases := String.intercalate ",\n" [
    mkV23Case "v23_pass_strict_and_tcb" (RatQ.mkQ 6 12) (RatQ.mkQ 3 4) 7 [2, 7, 11] [13, 17] ⟨true, true, false, true, true⟩,
    mkV23Case "v23_neg_reduce_and_tail_mem" (RatQ.mkQ (-15) 25) (RatQ.mkQ (-1) 5) 19 [1, 3] [19, 23] ⟨true, true, false, true, true⟩,
    mkV23Case "v23_buggy_safe_rejected" (RatQ.mkQ 0 9) (RatQ.mkQ 1 2) 5 [1, 2] [3, 4] ⟨true, true, true, true, true⟩,
    mkV23Case "v23_missing_mutant_rejected" (RatQ.mkQ 4 8) (RatQ.mkQ 1 2) 0 [] [0] ⟨true, true, false, false, true⟩,
    mkV23Case "v23_parity_fail_rejected" (RatQ.mkQ 9 6) (RatQ.mkQ 2 1) 42 [42] [] ⟨true, true, false, true, false⟩,
    mkV23Case "v23_reverse_order_and_empty" (RatQ.mkQ 5 3) (RatQ.mkQ 4 3) 99 [] [] ⟨false, true, false, true, true⟩
  ]
  -- v2.4.0: WireJson.Golden jsonStr, jRatList, renderGoldenJson/Array, buildJson & allGoldenVectorsCount (6 cases)
  let mkV24RowJson (row : WireJson.Golden.GoldenVector) : String :=
    "{\"id\": " ++ jStr row.id ++ ", \"label\": " ++ jStr row.label ++
    ", \"expected\": " ++ jsonBool row.expected ++ ", \"payload\": " ++ jStr row.payload ++ "}"
  let mkV24Case (name : String) (rawStr : String) (rats : List RatQ)
      (rows : List WireJson.Golden.GoldenVector) : String :=
    let jstrS := WireJson.Golden.jsonStr rawStr
    let jstrCs := WireJson.Golden.jsonStrChars rawStr.toList
    let decOk := decide (WireJson.Golden.decodeJsonStrChars jstrCs = some rawStr.toList)
    let jrlS := WireJson.Golden.jRatList rats
    let jrlNoCrLf := WireJson.noRawCrLfChars (WireJson.Golden.jRatListChars rats)
    let rowTuples := rows.map (fun r => (r.id.toList, r.label.toList, r.expected, r.payload.toList))
    let arrChars := WireJson.Golden.renderGoldenArrayChars rowTuples
    let jsonChars := WireJson.Golden.renderGoldenJsonChars rowTuples
    "    {\n" ++
    "      \"name\": \"" ++ name ++ "\",\n" ++
    "      \"raw_str\": " ++ jStr rawStr ++ ",\n" ++
    "      \"json_str\": " ++ jStr jstrS ++ ",\n" ++
    "      \"json_str_chars_len\": " ++ toString jstrCs.length ++ ",\n" ++
    "      \"decode_roundtrip_ok\": " ++ jsonBool decOk ++ ",\n" ++
    "      \"rats\": [" ++ String.intercalate ", " (rats.map jsonRat) ++ "],\n" ++
    "      \"jrat_list\": " ++ jStr jrlS ++ ",\n" ++
    "      \"jrat_list_no_crlf\": " ++ jsonBool jrlNoCrLf ++ ",\n" ++
    "      \"gv_rows\": [" ++ String.intercalate ", " (rows.map mkV24RowJson) ++ "],\n" ++
    "      \"gv_count\": " ++ toString (WireJson.Golden.allGoldenVectorsCount rows) ++ ",\n" ++
    "      \"gv_nonempty\": " ++ jsonBool (WireJson.Golden.goldenVectorsNonEmpty rows) ++ ",\n" ++
    "      \"render_golden_json\": " ++ jStr (WireJson.Golden.renderGoldenJson rows) ++ ",\n" ++
    "      \"render_golden_array\": " ++ jStr (WireJson.Golden.renderGoldenArray rows) ++ ",\n" ++
    "      \"build_json\": " ++ jStr (WireJson.Golden.buildJson rows) ++ ",\n" ++
    "      \"render_golden_array_chars\": " ++ jStr (String.ofList arrChars) ++ ",\n" ++
    "      \"render_golden_json_chars\": " ++ jStr (String.ofList jsonChars) ++ ",\n" ++
    "      \"render_golden_array_chars_no_crlf\": " ++ jsonBool (WireJson.noRawCrLfChars arrChars) ++ "\n" ++
    "    }"
  let canonV24Cases := String.intercalate ",\n" [
    mkV24Case "v24_plain_two_rats_two_rows" "hello_v24"
      [RatQ.mkQ 1 2, RatQ.mkQ (-3) 4]
      [WireJson.Golden.mkRow "gv-01" "accept" true "[1,2]",
       WireJson.Golden.mkRow "gv-02" "reject" false "[-3,4]"],
    mkV24Case "v24_empty_str_empty_rats_empty_rows" ""
      []
      [],
    mkV24Case "v24_crlf_quotes_bslash_tab" "a\"b\\c\r\nd\te"
      [RatQ.zero]
      [WireJson.Golden.mkRow "gv-\"03\"" "line1\nline2" true "0"],
    mkV24Case "v24_singleton_neg_rat_three_rows" "alpha"
      [RatQ.mkQ (-7) 3]
      [WireJson.Golden.mkRow "r1" "first" true "true",
       WireJson.Golden.mkRow "r2" "second" false "false",
       WireJson.Golden.mkRow "r3" "third" true "{\"k\": 1}"],
    mkV24Case "v24_large_rat_list_four_items" "wire_json_v24"
      [RatQ.mkQ 1048576 99991, RatQ.mkQ (-1) 1, RatQ.mkQ 42 7, RatQ.mkQ 0 5]
      [WireJson.Golden.mkRow "big-1" "large" true "[1048576, 99991]",
       WireJson.Golden.mkRow "big-2" "zero" false "[]"],
    mkV24Case "v24_escape_only_chars_single_row" "\"\\\n\r\t"
      [RatQ.mkQ 9 4, RatQ.mkQ (-9) 4]
      [WireJson.Golden.mkRow "esc-1" "tab\tbackslash\\" true "null"]
  ]
  -- v2.4.0: Pillar 18 FenchelDual (4 cases: accept & reject polarity)
  let mkFenchelEntryJson (e : FenchelDual.FenchelLagEntry) : String :=
    "[" ++ String.intercalate ", " ([e.w, e.K, e.lin, e.quad, e.L, e.q].map toString) ++ "]"
  let mkFenchelV24Case (name : String) (M target : Int)
      (entries : List FenchelDual.FenchelLagEntry)
      (xs ys : List Int) (nxs nys : List Nat)
      (kU16 kHatU16 : UInt16) (eVal uVal : Nat) : String :=
    let primal := FenchelDual.fenchelPrimalEnergy M entries
    let dual := FenchelDual.fenchelDualSum M entries
    let boundsOk := CertComb.checkAll FenchelDual.FenchelLagEntry.checkBounds entries
    let certOk := FenchelDual.fenchelCheckListCert M target entries
    let dotI := LinAlg.dotIntList xs ys
    let nsqX := LinAlg.normSqIntList xs
    let nsqY := LinAlg.normSqIntList ys
    let lagSum := FenchelDual.lagrangePairsSum xs ys
    let dotN := FenchelDual.dotNatList nxs nys
    let nsqNX := FenchelDual.normSqNatList nxs
    let nsqNY := FenchelDual.normSqNatList nys
    let xored := FenchelDual.xorU16 kU16 kHatU16
    let xRt := FenchelDual.xorU16 xored kHatU16
    let sp := FenchelDual.splitU16 kU16
    let jRt := FenchelDual.joinU16 sp.1 sp.2
    let step8Ok := decide (eVal < uVal ∧ eVal % 8 = uVal % 8 ∧ eVal ≤ uVal - 8)
    "    {\n" ++
    "      \"name\": \"" ++ name ++ "\",\n" ++
    "      \"M\": " ++ toString M ++ ",\n" ++
    "      \"target\": " ++ toString target ++ ",\n" ++
    "      \"entries\": [" ++ String.intercalate ", " (entries.map mkFenchelEntryJson) ++ "],\n" ++
    "      \"primal_energy\": " ++ toString primal ++ ",\n" ++
    "      \"dual_sum\": " ++ toString dual ++ ",\n" ++
    "      \"all_bounds_ok\": " ++ jsonBool boundsOk ++ ",\n" ++
    "      \"cert_ok\": " ++ jsonBool certOk ++ ",\n" ++
    "      \"xs\": " ++ emitIntList xs ++ ",\n" ++
    "      \"ys\": " ++ emitIntList ys ++ ",\n" ++
    "      \"dot_int\": " ++ toString dotI ++ ",\n" ++
    "      \"norm_sq_xs\": " ++ toString nsqX ++ ",\n" ++
    "      \"norm_sq_ys\": " ++ toString nsqY ++ ",\n" ++
    "      \"lagrange_pairs_sum\": " ++ toString lagSum ++ ",\n" ++
    "      \"nxs\": " ++ jsonNatList nxs ++ ",\n" ++
    "      \"nys\": " ++ jsonNatList nys ++ ",\n" ++
    "      \"dot_nat\": " ++ toString dotN ++ ",\n" ++
    "      \"norm_sq_nxs\": " ++ toString nsqNX ++ ",\n" ++
    "      \"norm_sq_nys\": " ++ toString nsqNY ++ ",\n" ++
    "      \"k_u16\": " ++ toString kU16.toNat ++ ",\n" ++
    "      \"k_hat_u16\": " ++ toString kHatU16.toNat ++ ",\n" ++
    "      \"xor_u16\": " ++ toString xored.toNat ++ ",\n" ++
    "      \"xor_roundtrip_u16\": " ++ toString xRt.toNat ++ ",\n" ++
    "      \"split_hi\": " ++ toString sp.1.toNat ++ ",\n" ++
    "      \"split_lo\": " ++ toString sp.2.toNat ++ ",\n" ++
    "      \"join_roundtrip_u16\": " ++ toString jRt.toNat ++ ",\n" ++
    "      \"e_val\": " ++ toString eVal ++ ",\n" ++
    "      \"u_val\": " ++ toString uVal ++ ",\n" ++
    "      \"step8_holds\": " ++ jsonBool step8Ok ++ "\n" ++
    "    }"
  let fenchelDualV24Cases := String.intercalate ",\n" [
    mkFenchelV24Case "fenchel_accept_dual_cert_and_xor" 2 50
      [⟨3, 5, -1, -1, 1, 1⟩, ⟨-2, -7, 1, 0, 1, 1⟩]
      [3, -4, 5] [2, 1, -2] [3, 4, 5] [2, 1, 6] 0xCAFE 0xBEEF 19 35,
    mkFenchelV24Case "fenchel_reject_envelope_exceeded" 2 0
      [⟨3, 5, -3, -1, 1, 1⟩]
      [-5, 12] [4, -3] [7, 11] [2, 9] 0x0000 0xFFFF 20 35,
    mkFenchelV24Case "fenchel_reject_target_too_high" 2 200
      [⟨3, 5, -1, -1, 1, 1⟩, ⟨-2, -7, 1, 0, 1, 1⟩]
      [1, 2, 3] [2, 4, 6] [1, 2, 3] [2, 4, 6] 0x1234 0x1234 27 35,
    mkFenchelV24Case "fenchel_reject_negative_scale" (-1) 0
      [⟨1, 2, 0, 0, 0, 0⟩]
      [] [] [] [] 0xA55A 0x5AA5 35 35
  ]
  -- v2.4.0: CryptoPrim NIST-448 58-repo debt cure (nist448States0/1 & single-block compression traces, 2 cases)
  let nist448MidCalc := CryptoPrim.compressBlock CryptoPrim.sha256IV CryptoPrim.nist448Block0
  let nist448FinalCalc := CryptoPrim.compressBlock nist448MidCalc CryptoPrim.nist448Block1
  let nist448Head0 := CryptoPrim.nist448States0.headD CryptoPrim.sha256IV
  let nistEmptyCalc := CryptoPrim.compressBlock CryptoPrim.sha256IV CryptoPrim.nistEmptyBlock0
  let nistAbcCalc := CryptoPrim.compressBlock CryptoPrim.sha256IV CryptoPrim.nistAbcBlock0
  let nist448Case0 :=
    "    {\n" ++
    "      \"name\": \"nist448_two_block_trace_accept\",\n" ++
    "      \"msg_len\": " ++ toString CryptoPrim.nist448Msg.length ++ ",\n" ++
    "      \"block0_len\": " ++ toString CryptoPrim.nist448Block0.length ++ ",\n" ++
    "      \"block1_len\": " ++ toString CryptoPrim.nist448Block1.length ++ ",\n" ++
    "      \"states0_len\": " ++ toString CryptoPrim.nist448States0.length ++ ",\n" ++
    "      \"states1_len\": " ++ toString CryptoPrim.nist448States1.length ++ ",\n" ++
    "      \"block0_schedule_ok\": " ++ jsonBool (CryptoPrim.checkScheduleTrace 48 CryptoPrim.nist448Block0.reverse CryptoPrim.nist448WExt0) ++ ",\n" ++
    "      \"block0_round_trace_ok\": " ++ jsonBool (CryptoPrim.checkRoundTrace CryptoPrim.sha256K (CryptoPrim.appendRev CryptoPrim.nist448WExt0 CryptoPrim.nist448Block0.reverse) CryptoPrim.sha256IV CryptoPrim.nist448States0) ++ ",\n" ++
    "      \"block1_schedule_ok\": " ++ jsonBool (CryptoPrim.checkScheduleTrace 48 CryptoPrim.nist448Block1.reverse CryptoPrim.nist448WExt1) ++ ",\n" ++
    "      \"block1_round_trace_ok\": " ++ jsonBool (CryptoPrim.checkRoundTrace CryptoPrim.sha256K (CryptoPrim.appendRev CryptoPrim.nist448WExt1 CryptoPrim.nist448Block1.reverse) CryptoPrim.nist448Mid0 CryptoPrim.nist448States1) ++ ",\n" ++
    "      \"head0_words\": " ++ jsonNatList [nist448Head0.h0, nist448Head0.h1, nist448Head0.h2, nist448Head0.h3, nist448Head0.h4, nist448Head0.h5, nist448Head0.h6, nist448Head0.h7] ++ ",\n" ++
    "      \"mid0_hex\": \"" ++ CryptoPrim.digestToHex nist448MidCalc ++ "\",\n" ++
    "      \"final_hex\": \"" ++ CryptoPrim.digestToHex nist448FinalCalc ++ "\",\n" ++
    "      \"mid0_eq_expected\": " ++ jsonBool (CryptoPrim.digestEq nist448MidCalc CryptoPrim.nist448Mid0) ++ ",\n" ++
    "      \"final_eq_expected\": " ++ jsonBool (CryptoPrim.digestEq nist448FinalCalc CryptoPrim.nist448BitDigest) ++ ",\n" ++
    "      \"mid0_eq_iv_reject\": " ++ jsonBool (CryptoPrim.digestEq CryptoPrim.nist448Mid0 CryptoPrim.sha256IV) ++ ",\n" ++
    "      \"final_eq_mid0_reject\": " ++ jsonBool (CryptoPrim.digestEq CryptoPrim.nist448BitDigest CryptoPrim.nist448Mid0) ++ "\n" ++
    "    }"
  let nist448Case1 :=
    "    {\n" ++
    "      \"name\": \"nist256_single_block_empty_and_abc\",\n" ++
    "      \"empty_states_len\": " ++ toString CryptoPrim.nistEmptyStates0.length ++ ",\n" ++
    "      \"abc_states_len\": " ++ toString CryptoPrim.nistAbcStates0.length ++ ",\n" ++
    "      \"empty_hex\": \"" ++ CryptoPrim.digestToHex nistEmptyCalc ++ "\",\n" ++
    "      \"abc_hex\": \"" ++ CryptoPrim.digestToHex nistAbcCalc ++ "\",\n" ++
    "      \"empty_eq_expected\": " ++ jsonBool (CryptoPrim.digestEq nistEmptyCalc CryptoPrim.nistEmptyDigest) ++ ",\n" ++
    "      \"abc_eq_expected\": " ++ jsonBool (CryptoPrim.digestEq nistAbcCalc CryptoPrim.nistAbcDigest) ++ ",\n" ++
    "      \"empty_eq_abc_reject\": " ++ jsonBool (CryptoPrim.digestEq CryptoPrim.nistEmptyDigest CryptoPrim.nistAbcDigest) ++ "\n" ++
    "    }"
  let nist448V24Cases := String.intercalate ",\n" [nist448Case0, nist448Case1]
  -- v2.5.0: Six-Pillar Canon (Pillars 19-23: 20 accept/reject golden vectors)
  let mkBiomeV25Case := fun (name : String) (d : BiomeCalculus.DetritusRecord)
      (eVal : RatQ) (freezeImmut prot : Bool) (bA bB : Nat) =>
    let adm := BiomeCalculus.admitNutrient d
    let eg := BiomeCalculus.egComplexity eVal
    let egLe1 := RatQ.bleRat eg RatQ.one
    let burnOk := BiomeCalculus.panarchyBurnAllowed freezeImmut prot
    let eco := BiomeCalculus.ecotoneScore bA bB (RatQ.mkQ 7 10) (RatQ.mkQ 4 5)
    "    {\n" ++
    "      \"name\": \"" ++ name ++ "\",\n" ++
    "      \"dead\": " ++ toString d.deadBiomass ++ ",\n" ++
    "      \"recycled\": " ++ toString d.recycled ++ ",\n" ++
    "      \"leached\": " ++ toString d.leached ++ ",\n" ++
    "      \"redacted\": " ++ jsonBool d.redacted ++ ",\n" ++
    "      \"toxic\": " ++ jsonBool d.toxicFlag ++ ",\n" ++
    "      \"admit\": " ++ jsonBool adm ++ ",\n" ++
    "      \"e_val\": " ++ jsonRat eVal ++ ",\n" ++
    "      \"eg_complexity\": " ++ jsonRat eg ++ ",\n" ++
    "      \"eg_le_one\": " ++ jsonBool egLe1 ++ ",\n" ++
    "      \"freeze_immutable\": " ++ jsonBool freezeImmut ++ ",\n" ++
    "      \"protected\": " ++ jsonBool prot ++ ",\n" ++
    "      \"burn_allowed\": " ++ jsonBool burnOk ++ ",\n" ++
    "      \"biome_a\": " ++ toString bA ++ ",\n" ++
    "      \"biome_b\": " ++ toString bB ++ ",\n" ++
    "      \"ecotone_score\": " ++ jsonRat eco ++ "\n" ++
    "    }"
  let biomeV25Cases := String.intercalate ",\n" [
    mkBiomeV25Case "biome_accept_clean_detritus_peak" ⟨310, 34, 276, true, false⟩ (RatQ.mkQ 1 2) false false 1 2,
    mkBiomeV25Case "biome_reject_toxic_detritus" ⟨100, 30, 70, true, true⟩ (RatQ.mkQ 3 5) true false 1 1,
    mkBiomeV25Case "biome_reject_unredacted_detritus" ⟨50, 10, 40, false, false⟩ (RatQ.mkQ 1 4) false true 2 3,
    mkBiomeV25Case "biome_reject_unbalanced_mass" ⟨100, 40, 50, true, false⟩ (RatQ.mkQ 4 5) true true 3 3
  ]
  let mkPedagogyV25Case := fun (name : String) (t1 t2 s f gain sRaw : RatQ) (k : Nat)
      (ci ce cg cap pL pSlip pGuess tau : RatQ) (prereqVals : List RatQ) =>
    let r1 := PedagogyDSR.fsrsRetrievabilityExec t1 s f k
    let r2 := PedagogyDSR.fsrsRetrievabilityExec t2 s f k
    let rec1 := PedagogyDSR.fsrsRecallStability s gain r1
    let rec2 := PedagogyDSR.fsrsRecallStability s gain r2
    let clamped := PedagogyDSR.fsrsPostLapseStability s sRaw
    let cltOk := PedagogyDSR.cltBudgetOk ci ce cg cap
    let cNum := PedagogyDSR.bktCorrectNum pL pSlip
    let cDen := PedagogyDSR.bktCorrectDen pL pSlip pGuess
    let liftOk := RatQ.bltRat (RatQ.mul pL cDen) cNum
    let idxList := List.range prereqVals.length
    let masteryFn := fun i => prereqVals.getD i RatQ.zero
    let unlockOk := PedagogyDSR.canUnlockConcept idxList masteryFn tau
    let prereqJson := "[" ++ String.intercalate ", " (prereqVals.map jsonRat) ++ "]"
    "    {\n" ++
    "      \"name\": \"" ++ name ++ "\",\n" ++
    "      \"t1\": " ++ jsonRat t1 ++ ",\n" ++
    "      \"t2\": " ++ jsonRat t2 ++ ",\n" ++
    "      \"stability\": " ++ jsonRat s ++ ",\n" ++
    "      \"factor\": " ++ jsonRat f ++ ",\n" ++
    "      \"decay_exp\": " ++ toString k ++ ",\n" ++
    "      \"r1\": " ++ jsonRat r1 ++ ",\n" ++
    "      \"r2\": " ++ jsonRat r2 ++ ",\n" ++
    "      \"gain_coeff\": " ++ jsonRat gain ++ ",\n" ++
    "      \"recall_at_r1\": " ++ jsonRat rec1 ++ ",\n" ++
    "      \"recall_at_r2\": " ++ jsonRat rec2 ++ ",\n" ++
    "      \"s_raw_lapse\": " ++ jsonRat sRaw ++ ",\n" ++
    "      \"post_lapse_clamped\": " ++ jsonRat clamped ++ ",\n" ++
    "      \"clt_intrinsic\": " ++ jsonRat ci ++ ",\n" ++
    "      \"clt_extraneous\": " ++ jsonRat ce ++ ",\n" ++
    "      \"clt_germane\": " ++ jsonRat cg ++ ",\n" ++
    "      \"clt_cap\": " ++ jsonRat cap ++ ",\n" ++
    "      \"clt_ok\": " ++ jsonBool cltOk ++ ",\n" ++
    "      \"bkt_pl\": " ++ jsonRat pL ++ ",\n" ++
    "      \"bkt_slip\": " ++ jsonRat pSlip ++ ",\n" ++
    "      \"bkt_guess\": " ++ jsonRat pGuess ++ ",\n" ++
    "      \"bkt_corr_num\": " ++ jsonRat cNum ++ ",\n" ++
    "      \"bkt_corr_den\": " ++ jsonRat cDen ++ ",\n" ++
    "      \"bkt_lift_ok\": " ++ jsonBool liftOk ++ ",\n" ++
    "      \"unlock_tau\": " ++ jsonRat tau ++ ",\n" ++
    "      \"prereq_masteries\": " ++ prereqJson ++ ",\n" ++
    "      \"unlock_ok\": " ++ jsonBool unlockOk ++ "\n" ++
    "    }"
  let pedagogyDsrV25Cases := String.intercalate ",\n" [
    mkPedagogyV25Case "pedagogy_accept_fsrs_bkt_clt" (RatQ.ofInt 5) (RatQ.ofInt 15) (RatQ.ofInt 20)
      (RatQ.mkQ 19 81) (RatQ.mkQ 3 2) (RatQ.mkQ 7 2) 1
      (RatQ.ofInt 4) (RatQ.ofInt 2) (RatQ.ofInt 3) (RatQ.ofInt 9)
      (RatQ.mkQ 1 2) (RatQ.mkQ 1 10) (RatQ.mkQ 1 5) (RatQ.mkQ 4 5) [RatQ.mkQ 9 10, RatQ.mkQ 4 5],
    mkPedagogyV25Case "pedagogy_boundary_unclamped_lapse_clamped" (RatQ.ofInt 0) (RatQ.ofInt 4) (RatQ.ofInt 2)
      (RatQ.mkQ 1 4) (RatQ.ofInt 1) (RatQ.mkQ 27 10) 2
      (RatQ.ofInt 3) (RatQ.ofInt 1) (RatQ.ofInt 2) (RatQ.ofInt 7)
      (RatQ.mkQ 2 5) (RatQ.mkQ 1 20) (RatQ.mkQ 1 4) (RatQ.mkQ 4 5) [RatQ.mkQ 4 5],
    mkPedagogyV25Case "pedagogy_reject_clt_overbudget_and_unlock" (RatQ.ofInt 2) (RatQ.ofInt 8) (RatQ.ofInt 10)
      (RatQ.mkQ 1 5) (RatQ.mkQ 1 2) (RatQ.ofInt 4) 1
      (RatQ.ofInt 5) (RatQ.ofInt 3) (RatQ.ofInt 2) (RatQ.ofInt 9)
      (RatQ.mkQ 1 2) (RatQ.mkQ 1 10) (RatQ.mkQ 1 5) (RatQ.mkQ 4 5) [RatQ.mkQ 9 10, RatQ.mkQ 3 5],
    mkPedagogyV25Case "pedagogy_reject_bkt_degenerate" (RatQ.ofInt 1) (RatQ.ofInt 3) (RatQ.ofInt 5)
      (RatQ.mkQ 1 2) (RatQ.ofInt 2) (RatQ.ofInt 6) 1
      (RatQ.ofInt 2) (RatQ.ofInt 2) (RatQ.ofInt 2) (RatQ.ofInt 6)
      (RatQ.mkQ 1 2) (RatQ.mkQ 1 2) (RatQ.mkQ 1 2) (RatQ.mkQ 4 5) [RatQ.mkQ 1 1]
  ]
  let mkOsKernelV25Case := fun (name : String) (ts : List OSKernel.EevdfTask)
      (base : OSKernel.RightsMask) (layers : List OSKernel.RightsMask) (req : OSKernel.RightsMask)
      (root path : List Nat) =>
    let W := OSKernel.totalWeight ts
    let M := OSKernel.weightedVruntime ts
    let lagSum := OSKernel.sumWeightedLag W M ts
    let winnerTid := match OSKernel.pickEevdf ts with | some t => t.tid | none => 0
    let llAllow := OSKernel.landlockAllowAccess base layers req root path
    "    {\n" ++
    "      \"name\": \"" ++ name ++ "\",\n" ++
    "      \"total_weight\": " ++ toString W ++ ",\n" ++
    "      \"weighted_vruntime\": " ++ toString M ++ ",\n" ++
    "      \"sum_weighted_lag\": " ++ toString lagSum ++ ",\n" ++
    "      \"winner_tid\": " ++ toString winnerTid ++ ",\n" ++
    "      \"landlock_allow\": " ++ jsonBool llAllow ++ "\n" ++
    "    }"
  let oskernelV25Cases := String.intercalate ",\n" [
    mkOsKernelV25Case "os_accept_hippo_eevdf_and_landlock"
      [⟨1, 1024, 9, 12⟩, ⟨2, 1024, 10, 2⟩, ⟨3, 1024, 11, 1⟩]
      [true, true, false] [[true, false, true]] [true, false, false]
      [47, 97] [47, 97, 47, 98],
    mkOsKernelV25Case "os_reject_landlock_stripped_right"
      [⟨1, 1024, 9, 12⟩, ⟨2, 1024, 10, 2⟩, ⟨3, 1024, 11, 1⟩]
      [true, true, false] [[true, false, true]] [true, true, false]
      [47, 97] [47, 97, 47, 98],
    mkOsKernelV25Case "os_reject_landlock_path_escape"
      [⟨10, 2048, 5, 4⟩, ⟨20, 1024, 5, 1⟩]
      [true, true, true] [[true, true, false]] [true, false, false]
      [47, 97] [46, 46, 47, 101, 116, 99],
    mkOsKernelV25Case "os_accept_weighted_eevdf_short_slice"
      [⟨10, 1024, 10, 20⟩, ⟨20, 2048, 10, 4⟩]
      [true, true] [[true, true]] [true, true]
      [47, 118, 97, 114] [47, 118, 97, 114, 47, 108, 111, 103]
  ]
  let mkDecentralizedV25Case := fun (name : String) (gc1 gc2 : DecentralizedCRDT.GCounter)
      (l1 l2 : DecentralizedCRDT.LWWReg) (blocks : List DecentralizedCRDT.BlockItem)
      (r1 r2 : Nat) (honInterCnt : Nat) =>
    let gcj := DecentralizedCRDT.gcJoin gc1 gc2
    let lww := DecentralizedCRDT.lwwJoin l1 l2
    let noInt := DecentralizedCRDT.noInterleave r1 r2 false blocks
    "    {\n" ++
    "      \"name\": \"" ++ name ++ "\",\n" ++
    "      \"gc1\": " ++ jsonNatList gc1 ++ ",\n" ++
    "      \"gc2\": " ++ jsonNatList gc2 ++ ",\n" ++
    "      \"gc_join\": " ++ jsonNatList gcj ++ ",\n" ++
    "      \"lww_winner_val\": " ++ toString lww.val ++ ",\n" ++
    "      \"no_interleave\": " ++ jsonBool noInt ++ ",\n" ++
    "      \"honest_intersection_count\": " ++ toString honInterCnt ++ "\n" ++
    "    }"
  let honInter4 := DecentralizedCRDT.countFin (n := 4)
    (fun i => decide (i.val < 3) && decide (0 < i.val) && decide (i.val ≠ 1))
  let honInter3Split := DecentralizedCRDT.countFin (n := 3)
    (fun i => decide (i.val < 2) && decide (0 < i.val) && decide (i.val ≠ 1))
  let decentralizedV25Cases := String.intercalate ",\n" [
    mkDecentralizedV25Case "decent_accept_sec_fugue_bullshark4"
      [2, 5, 1] [3, 4, 1] ⟨⟨4, 1⟩, 10⟩ ⟨⟨4, 2⟩, 20⟩
      (DecentralizedCRDT.linearizeConcurrentBlocks 1 2 [⟨1, 0⟩, ⟨1, 1⟩] [⟨2, 0⟩, ⟨2, 1⟩]) 1 2 honInter4,
    mkDecentralizedV25Case "decent_reject_interleaved_blocks"
      [1, 0] [0, 2] ⟨⟨5, 1⟩, 99⟩ ⟨⟨4, 9⟩, 11⟩
      [⟨1, 0⟩, ⟨2, 0⟩, ⟨1, 1⟩, ⟨2, 1⟩] 1 2 honInter4,
    mkDecentralizedV25Case "decent_reject_3f_splitbrain_zero_honest"
      [7, 7] [7, 7] ⟨⟨2, 3⟩, 42⟩ ⟨⟨2, 3⟩, 42⟩
      [⟨2, 0⟩, ⟨1, 0⟩] 2 1 honInter3Split,
    mkDecentralizedV25Case "decent_accept_reverse_replica_order"
      [0, 3, 9] [4, 1, 2] ⟨⟨1, 5⟩, 7⟩ ⟨⟨2, 1⟩, 8⟩
      (DecentralizedCRDT.linearizeConcurrentBlocks 5 2 [⟨5, 0⟩] [⟨2, 0⟩, ⟨2, 1⟩]) 2 5 honInter4
  ]
  let mkPqThresholdV25Case := fun (name : String) (shares : List PQThreshold.PartialSig)
      (commits : List CryptoPrim.Digest256) (thr sB aB : Nat)
      (r s : List Int) (c1 c2 : Int) =>
    let aggOk := PQThreshold.verifyThresholdAgg shares commits thr sB aB
    let z1 := LinAlg.vecAddList r (PQThreshold.vecScaleList c1 s)
    let z2 := LinAlg.vecAddList r (PQThreshold.vecScaleList c2 s)
    let diff := PQThreshold.vecSubList z1 z2
    let diffNorm := PQThreshold.vecInfNorm diff
    "    {\n" ++
    "      \"name\": \"" ++ name ++ "\",\n" ++
    "      \"verify_agg_ok\": " ++ jsonBool aggOk ++ ",\n" ++
    "      \"z1\": " ++ emitIntList z1 ++ ",\n" ++
    "      \"z2\": " ++ emitIntList z2 ++ ",\n" ++
    "      \"diff\": " ++ emitIntList diff ++ ",\n" ++
    "      \"diff_inf_norm\": " ++ toString diffNorm ++ ",\n" ++
    "      \"c_diff\": " ++ toString (c1 - c2) ++ "\n" ++
    "    }"
  let pqthresholdV25Cases := String.intercalate ",\n" [
    mkPqThresholdV25Case "pq_accept_2of2_and_fswa_rewind"
      [⟨1, [3, -2, 4], CryptoPrim.sha256IV⟩, ⟨2, [-1, 5, -2], CryptoPrim.sha256IV⟩]
      [CryptoPrim.sha256IV, CryptoPrim.sha256IV] 2 6 8 [10, -4, 7] [2, -1, 5] 3 (-1),
    mkPqThresholdV25Case "pq_reject_tampered_commit"
      [⟨1, [3, -2, 4], CryptoPrim.nistEmptyDigest⟩, ⟨2, [-1, 5, -2], CryptoPrim.sha256IV⟩]
      [CryptoPrim.sha256IV, CryptoPrim.sha256IV] 2 6 8 [1, 2] [3, -1] 2 1,
    mkPqThresholdV25Case "pq_reject_abort_bound_exceeded"
      [⟨1, [5, -2, 4], CryptoPrim.sha256IV⟩, ⟨2, [5, 5, -2], CryptoPrim.sha256IV⟩]
      [CryptoPrim.sha256IV, CryptoPrim.sha256IV] 2 6 8 [0, 0] [4, -4] 1 (-1),
    mkPqThresholdV25Case "pq_reject_below_threshold"
      [⟨1, [2, 1], CryptoPrim.sha256IV⟩]
      [CryptoPrim.sha256IV] 2 6 8 [5, -5] [1, 2] 4 2
  ]
  let mkTrustedClosureV26Case := fun (name : String) (inBugInj : Bool)
      (env : List TrustedClosure.DeclNode) (hoistId : Nat) (roots : List Nat) (fuel : Nat)
      (inp : TrustedClosure.QedLeafInputs) =>
    let closBefore := TrustedClosure.stmtClosure env roots fuel
    let envHoist := TrustedClosure.hoistDeclToTier1 hoistId env
    let closAfter := TrustedClosure.stmtClosure envHoist roots fuel
    let smugBefore := TrustedClosure.countSmuggled env inBugInj closBefore
    let smugAfter := TrustedClosure.countSmuggled envHoist inBugInj closAfter
    let gateOk := TrustedClosure.evalQedLeafGate inp
    let gateAfter := TrustedClosure.evalQedLeafGate { inp with smuggledCount := smugAfter }
    "    {\n" ++
    "      \"name\": \"" ++ name ++ "\",\n" ++
    "      \"closure_preserved\": " ++ jsonBool (closBefore == closAfter) ++ ",\n" ++
    "      \"smuggled_before\": " ++ toString smugBefore ++ ",\n" ++
    "      \"smuggled_after_hoist\": " ++ toString smugAfter ++ ",\n" ++
    "      \"gate_ok\": " ++ jsonBool gateOk ++ ",\n" ++
    "      \"gate_after_hoist\": " ++ jsonBool gateAfter ++ "\n" ++
    "    }"
  let tcEnvSmug : List TrustedClosure.DeclNode :=
    [ { id := 1, stratum := .tier1Spec, typeDeps := [2], proofDeps := [99] }
    , { id := 2, stratum := .smuggled,  typeDeps := [3], proofDeps := [88] }
    , { id := 3, stratum := .initKernel, typeDeps := [], proofDeps := [] } ]
  let tcEnvBug : List TrustedClosure.DeclNode :=
    [ { id := 1, stratum := .tier1Spec, typeDeps := [2], proofDeps := [77] }
    , { id := 2, stratum := .bugInjection, typeDeps := [3], proofDeps := [] }
    , { id := 3, stratum := .vendoredCanon, typeDeps := [], proofDeps := [] } ]
  let trustedClosureV26Cases := String.intercalate ",\n" [
    mkTrustedClosureV26Case "tc_accept_clean_spec_closure" false
      [ { id := 1, stratum := .tier1Spec, typeDeps := [2], proofDeps := [99] }
      , { id := 2, stratum := .vendoredCanon, typeDeps := [], proofDeps := [] } ]
      2 [1] 3 ⟨222, 222, 0, 0, 0, 0, 0, 0, 1, 1, 1⟩,
    mkTrustedClosureV26Case "tc_reject_mbedtls_smuggle_cured_by_hoist" false
      tcEnvSmug 2 [1] 3 ⟨74, 74, 0, 0, 0, 0, 1, 172, 519, 1, 1⟩,
    mkTrustedClosureV26Case "tc_reject_buginj_leaked_into_spec" false
      tcEnvBug 2 [1] 3 ⟨30, 30, 0, 0, 0, 0, 1, 39, 100, 1, 1⟩,
    mkTrustedClosureV26Case "tc_reject_axiom_stub_even_zero_smuggle" true
      tcEnvBug 2 [1] 3 ⟨30, 30, 0, 1, 0, 0, 0, 10, 100, 1, 1⟩
  ]
  let pmValidSb : ProofMesh.SandboxReceipt :=
    { parentRights := { readSpec := true, execMutant := true, emitReceipt := true,
                        writeHost := true, netAccess := true, privEsc := false }
      policyRights := ProofMesh.hermeticPolicy
      effectiveRights := ProofMesh.hermeticPolicy
      nnpEnabled := true
      seccompArchOk := true
      hostWrites := 0 }
  let pmValidPq : ProofMesh.PqCredential :=
    { commitTag := .commitTag
      revealTag := .receiptTag
      commitRound := 1
      revealRound := 2
      preCommitLeak := 0
      commitDigest := 4201
      expectedCommitDigest := 4201
      wotsChainLen := 16
      wotsStepsVerified := 16
      merkleRoot := 9901
      expectedMerkleRoot := 9901 }
  let pmValidBlk : ProofMesh.CrdtBlock :=
    { nodeId := 102
      parentId := 101
      isGenesis := false
      blockTag := .crdtNodeTag
      contentHash := 7711
      expectedHash := 7711 }
  let pmValidBundle : ProofMesh.ProofMeshBundle :=
    { sandbox := pmValidSb
      pq := pmValidPq
      crdtLog := [100, 101]
      crdtBlock := pmValidBlk
      mutantCaught := true
      rawMasteryGain := 15
      maxMasteryCap := 20
      detritivore := { failedAttempts := 5, recycledNegControls := 5, leachedFailures := 0, toxicAdmitted := 0 }
      kernel6 := ⟨28, 28, 0, 0, 0, 0, 0, 12, 100, 1, 1⟩ }
  let mkProofMeshV27Case := fun (name : String) (b : ProofMesh.ProofMeshBundle) =>
    let sbOk := ProofMesh.sandboxAdmit b.sandbox
    let pqOk := ProofMesh.verifyPqCredential b.pq
    let crdtOk := ProofMesh.admitCrdtBlock b.crdtLog b.crdtBlock
    let gain := ProofMesh.boundedMasteryGain b.mutantCaught b.rawMasteryGain b.maxMasteryCap
    let e2eOk := ProofMesh.verifyProofMeshBundle b
    "    {\n" ++
    "      \"name\": \"" ++ name ++ "\",\n" ++
    "      \"sandbox_ok\": " ++ jsonBool sbOk ++ ",\n" ++
    "      \"pq_ok\": " ++ jsonBool pqOk ++ ",\n" ++
    "      \"crdt_ok\": " ++ jsonBool crdtOk ++ ",\n" ++
    "      \"mastery_gain\": " ++ toString gain ++ ",\n" ++
    "      \"bundle_ok\": " ++ jsonBool e2eOk ++ "\n" ++
    "    }"
  let proofMeshV27Cases := String.intercalate ",\n" [
    mkProofMeshV27Case "pm_accept_six_pillar_bundle" pmValidBundle,
    mkProofMeshV27Case "pm_reject_os_host_write_escape"
      { pmValidBundle with sandbox := { pmValidSb with hostWrites := 1 } },
    mkProofMeshV27Case "pm_reject_pq_precommit_peek"
      { pmValidBundle with pq := { pmValidPq with preCommitLeak := 1 } },
    mkProofMeshV27Case "pm_reject_no_mutant_illusion"
      { pmValidBundle with mutantCaught := false }
  ]
  let vtValidSeL4 : VeriTapFabric.SeL4CapState :=
    { capParent := 15, capMask := 5, capChild := 5, cnodeUserMapped := false,
      ipcGrant := false, badge := 77, expectedBadge := 77, cspaceRootValid := true }
  let vtValidTap : VeriTapFabric.TapToolCall :=
    { sopCompliant := true, callerContextId := 42, ownerContextId := 42,
      taskCancelled := false, guardVerified := true, promptInjected := true }
  let vtKemX25519 : VeriTapFabric.HybridKemTranscript :=
    { suite := .x25519MLKEM768, concatOrder := .pqFirst, pqShareBytes := 32,
      clShareBytes := 32, outputBytes := 64, clAllZero := false,
      transcriptBoundHkdf := true, pqUnbroken := true, clUnbroken := false }
  let vtKemP256 : VeriTapFabric.HybridKemTranscript :=
    { suite := .secP256r1MLKEM768, concatOrder := .classicalFirst, pqShareBytes := 32,
      clShareBytes := 32, outputBytes := 64, clAllZero := false,
      transcriptBoundHkdf := true, pqUnbroken := false, clUnbroken := true }
  let vtKemP384 : VeriTapFabric.HybridKemTranscript :=
    { suite := .secP384r1MLKEM1024, concatOrder := .classicalFirst, pqShareBytes := 32,
      clShareBytes := 48, outputBytes := 80, clAllZero := false,
      transcriptBoundHkdf := true, pqUnbroken := true, clUnbroken := true }
  let vtKemSsh : VeriTapFabric.HybridKemTranscript :=
    { suite := .sshMlkem768X25519Sha256, concatOrder := .pqFirst, pqShareBytes := 32,
      clShareBytes := 32, outputBytes := 32, clAllZero := false,
      transcriptBoundHkdf := true, pqUnbroken := true, clUnbroken := true }
  let vtDagDirect : VeriTapFabric.MysticetiRound :=
    { f := 1, n := 4, byz := 1, certBlocks := 3, skipPatterns := 1,
      indirectAnchorCommitted := false, certifiedLinkFromAnchor := false }
  let vtDagIndirect : VeriTapFabric.MysticetiRound :=
    { f := 1, n := 4, byz := 1, certBlocks := 2, skipPatterns := 1,
      indirectAnchorCommitted := true, certifiedLinkFromAnchor := true }
  let vtValidRepro : VeriTapFabric.ReproBuildReceipt :=
    { undeclaredHostInputs := 0, toolchainDigest := 4370, pinnedToolchainDigest := 4370,
      sourceDigest := 8601, pinnedSourceDigest := 8601, rebuildDigestA := 9942,
      rebuildDigestB := 9942 }
  let vtValidSoc : VeriTapFabric.SocraticRepairSession :=
    { commitRound := 1, revealRound := 2, preCommitPeek := 0, mutantCaught := true,
      rawGain := 18, maxGain := 25, failedAttempts := 4, recycledNegControls := 4 }
  let vtValidK6 : TrustedClosure.QedLeafInputs :=
    ⟨32, 32, 0, 0, 0, 0, 0, 12, 100, 1, 1⟩
  let vtBase : VeriTapFabric.VeriTapFabricBundle :=
    { sel4 := vtValidSeL4, tap := vtValidTap, kem := vtKemX25519, dag := vtDagDirect,
      repro := vtValidRepro, socratic := vtValidSoc, kernel6 := vtValidK6 }
  let mkVeriTapV28Case := fun (name : String) (b : VeriTapFabric.VeriTapFabricBundle) =>
    let sel4Ok := VeriTapFabric.seL4Admit b.sel4
    let tapOk := VeriTapFabric.tapAdmit b.tap
    let kemOk := VeriTapFabric.verifyHybridKem b.kem
    let dagOk := VeriTapFabric.mysticetiAdmit b.dag
    let reproOk := VeriTapFabric.reproBuildAdmit b.repro
    let socOk := VeriTapFabric.socraticRepairAdmit b.socratic
    let gain := VeriTapFabric.socraticMasteryGain b.socratic
    let bundleOk := VeriTapFabric.veritapFabricAdmit b
    "    {\n" ++
    "      \"name\": \"" ++ name ++ "\",\n" ++
    "      \"sel4_ok\": " ++ jsonBool sel4Ok ++ ",\n" ++
    "      \"tap_ok\": " ++ jsonBool tapOk ++ ",\n" ++
    "      \"kem_ok\": " ++ jsonBool kemOk ++ ",\n" ++
    "      \"dag_ok\": " ++ jsonBool dagOk ++ ",\n" ++
    "      \"repro_ok\": " ++ jsonBool reproOk ++ ",\n" ++
    "      \"socratic_ok\": " ++ jsonBool socOk ++ ",\n" ++
    "      \"mastery_gain\": " ++ toString gain ++ ",\n" ++
    "      \"bundle_ok\": " ++ jsonBool bundleOk ++ "\n" ++
    "    }"
  let veritapV28Cases := String.intercalate ",\n" [
    mkVeriTapV28Case "vt_accept_x25519_direct" vtBase,
    mkVeriTapV28Case "vt_accept_secp256r1_direct" { vtBase with kem := vtKemP256 },
    mkVeriTapV28Case "vt_accept_secp384r1_indirect" { vtBase with kem := vtKemP384, dag := vtDagIndirect },
    mkVeriTapV28Case "vt_accept_ssh_mlkem768" { vtBase with kem := vtKemSsh },
    mkVeriTapV28Case "vt_reject_sel4_cap_amplify"
      { vtBase with sel4 := { vtValidSeL4 with capChild := 15 } },
    mkVeriTapV28Case "vt_reject_tap_cancelled"
      { vtBase with tap := { vtValidTap with taskCancelled := true } },
    mkVeriTapV28Case "vt_reject_rfc10024_order_swap"
      { vtBase with kem := { vtKemX25519 with concatOrder := .classicalFirst } },
    mkVeriTapV28Case "vt_reject_mysticeti_underquorum"
      { vtBase with dag := { vtDagDirect with certBlocks := 2 } }
  ]
  let vsValidEbpf : VeriStepFabric.EbpfRegCheck :=
    { width := 8, tnumV := 9, tnumM := 130, lo := 130, hi := 138,
      i64Cnt := 2, subPerI64 := 3, i32Cnt := 2 }
  let vsValidEbpfFig2b : VeriStepFabric.EbpfRegCheck :=
    { width := 8, tnumV := 16, tnumM := 202, lo := 158, hi := 208,
      i64Cnt := 1, subPerI64 := 3, i32Cnt := 2 }
  let vsValidLatsec : VeriStepFabric.LaTsecState :=
    { aMat := 7, chal := 3, s1 := 2, s2 := -1, r1 := 5, r2 := 4,
      lam1 := 2, lam2 := -1, z1 := 11, z2 := 1, b1 := 12, lamL1 := 3,
      tCorrupt := 1, tUf := 2, tSig := 3, actSize := 4 }
  let vsValidFrost : VeriStepFabric.FrostState :=
    { d1 := 5, d2 := 9, e1 := 3, e2 := 4, alpha := 2, beta := 1,
      rho1 := 7, rho2 := 11, rhoStar := 13, nonceReused := false }
  let vsValidTreeKem : VeriStepFabric.TreeKemEpoch :=
    { epochPrev := 4, epochNext := 5, leafOld := 101, leafNew := 209,
      copathEnc := 3, treeDepth := 3, oldZeroized := true }
  let vsValidMerkle : VeriStepFabric.MerkleLogState :=
    { leafPrefix := 0, nodePrefix := 1, leafIdx := 3, oldSize := 8, newSize := 12,
      sthVerified := true, unsafeBlocks := 0, extCrates := 0 }
  let vsValidMerLean : VeriStepFabric.MerLeanRepairState :=
    { tokensSpent := 4200, budgetCap := 8000, kernelRc := 0, sorryCount := 0,
      forbiddenAxioms := 0, smuggledDecls := 0, verifiedBefore := 30, verifiedAfter := 36 }
  let vsValidSocratic : VeriStepFabric.SocraticStepState :=
    { commitRound := 1, revealRound := 2, preCommitPeek := 0,
      mutantKilled := true, rawGain := 20, maxGain := 25 }
  let vsValidK6 : TrustedClosure.QedLeafInputs :=
    ⟨36, 36, 0, 0, 0, 0, 0, 12, 100, 1, 1⟩
  let vsBase : VeriStepFabric.VeriStepBundle :=
    { ebpf := vsValidEbpf, latsec := vsValidLatsec, frost := vsValidFrost,
      treekem := vsValidTreeKem, merkle := vsValidMerkle, merlean := vsValidMerLean,
      socratic := vsValidSocratic, kernel6 := vsValidK6 }
  let mkVeriStepV29Case := fun (name : String) (b : VeriStepFabric.VeriStepBundle) =>
    let stepVal := VeriStepFabric.tnumStep b.ebpf.width b.ebpf.tnumV b.ebpf.tnumM b.ebpf.lo
    let ebpfOk := VeriStepFabric.ebpfRegAdmit b.ebpf
    let latsecOk := VeriStepFabric.latsecAdmit b.latsec
    let frostOk := VeriStepFabric.frostAdmit b.frost
    let treekemOk := VeriStepFabric.treeKemAdmit b.treekem
    let merkleOk := VeriStepFabric.merkleLogAdmit b.merkle
    let merleanOk := VeriStepFabric.merLeanAdmit b.merlean
    let socOk := VeriStepFabric.socraticStepAdmit b.socratic
    let gain := VeriStepFabric.socraticStepGain b.socratic
    let bundleOk := VeriStepFabric.veristepAdmit b
    "    {\n" ++
    "      \"name\": \"" ++ name ++ "\",\n" ++
    "      \"tnum_step\": " ++ toString stepVal ++ ",\n" ++
    "      \"ebpf_ok\": " ++ jsonBool ebpfOk ++ ",\n" ++
    "      \"latsec_ok\": " ++ jsonBool latsecOk ++ ",\n" ++
    "      \"frost_ok\": " ++ jsonBool frostOk ++ ",\n" ++
    "      \"treekem_ok\": " ++ jsonBool treekemOk ++ ",\n" ++
    "      \"merkle_ok\": " ++ jsonBool merkleOk ++ ",\n" ++
    "      \"merlean_ok\": " ++ jsonBool merleanOk ++ ",\n" ++
    "      \"socratic_ok\": " ++ jsonBool socOk ++ ",\n" ++
    "      \"mastery_gain\": " ++ toString gain ++ ",\n" ++
    "      \"bundle_ok\": " ++ jsonBool bundleOk ++ "\n" ++
    "    }"
  let veristepV29Cases := String.intercalate ",\n" [
    mkVeriStepV29Case "vs_accept_fig2a_bundle" vsBase,
    mkVeriStepV29Case "vs_accept_fig2b_carry_bridge" { vsBase with ebpf := vsValidEbpfFig2b },
    mkVeriStepV29Case "vs_reject_ebpf_above_tmax"
      { vsBase with ebpf := { vsValidEbpf with lo := 140, hi := 200 } },
    mkVeriStepV29Case "vs_reject_latsec_norm_exceeded"
      { vsBase with latsec := { vsValidLatsec with b1 := 10 } },
    mkVeriStepV29Case "vs_reject_frost_nonce_reuse"
      { vsBase with frost := { vsValidFrost with nonceReused := true } },
    mkVeriStepV29Case "vs_reject_treekem_unzeroized"
      { vsBase with treekem := { vsValidTreeKem with oldZeroized := false } },
    mkVeriStepV29Case "vs_reject_merkle_prefix_collapse"
      { vsBase with merkle := { vsValidMerkle with nodePrefix := 0 } },
    mkVeriStepV29Case "vs_reject_merlean_sorry_admit"
      { vsBase with merlean := { vsValidMerLean with sorryCount := 1 } }
  ]
  let pcValidOs : ProofChainRSI.TideSandState :=
    { activeLoad := 4, reqLoad := 3, hostCap := 8, allocLoad := 3,
      offloadedDigest := 42, restoredDigest := 42, evictedLoad := 1 }
  let pcValidGkr : ProofChainRSI.GkrSmtClaim :=
    { sOut := 8, layerWireBudget := 64, securityFactor := 1024,
      chainCheck := true, poseidonSubcircuitOk := true }
  let pcValidSig : ProofChainRSI.SignalRatchetStep :=
    { exitCode := 0, epochPre := 5, epochPost := 6,
      nonceReused := false, freshPqDh := true }
  let pcValidRekor : ProofChainRSI.RekorTransition :=
    { sizeOld := 100, sizeNew := 120, prefixVerified := true,
      quorum := 2, distinctWitnesses := 3, operatorInWitnesses := false }
  let pcValidPesco : ProofChainRSI.PescoGateState :=
    { ring0DigestPre := 777, ring0DigestPost := 777,
      exposuresPre := 0, exposuresPost := 1,
      wealthCur := 500, alphaSpend := 50, rejectGain := 100,
      compAccBp := 8200, baseCompAccBp := 7000,
      truncBp := 200, maxTruncBp := 500,
      regressions := 1, rescues := 4 }
  let pcValidAudit : ProofChainRSI.SpecAuditState :=
    { nonVacuityWitness := true, commitRound := 1, revealRound := 2,
      mutantCaught := true, smuggledCount := 0, rawGain := 50, maxGain := 100 }
  let pcValidSlsa : ProofChainRSI.SlsaProofClosure :=
    { slsaPinned := true, smuggledCount := 0, forbiddenAxioms := 0,
      tier1Loc := 10, projLoc := 250 }
  let pcBase : ProofChainRSI.ProofChainState :=
    { os := pcValidOs, gkr := pcValidGkr, sig := pcValidSig,
      rekor := pcValidRekor, pesco := pcValidPesco,
      audit := pcValidAudit, slsa := pcValidSlsa }
  let mkProofChainV210Case := fun (name : String) (st : ProofChainRSI.ProofChainState) =>
    let osOk := ProofChainRSI.tidesandAdmit st.os
    let gkrOk := ProofChainRSI.gkrSmtAdmit st.gkr
    let sigOk := ProofChainRSI.signalStepAdmit st.sig
    let rekorOk := ProofChainRSI.rekorTransitionAdmit st.rekor
    let pescoOk := ProofChainRSI.pescoAdmit st.pesco
    let auditOk := ProofChainRSI.specAuditAdmit st.audit
    let slsaOk := ProofChainRSI.slsaProofAdmit st.slsa
    let saffronNext := ProofChainRSI.saffronNextWealth st.pesco
    let gain := ProofChainRSI.specAuditMasteryGain st.audit
    let bundleOk := ProofChainRSI.proofChainAdmit st
    "    {\n" ++
    "      \"name\": \"" ++ name ++ "\",\n" ++
    "      \"tidesand_ok\": " ++ jsonBool osOk ++ ",\n" ++
    "      \"gkr_ok\": " ++ jsonBool gkrOk ++ ",\n" ++
    "      \"sig_ok\": " ++ jsonBool sigOk ++ ",\n" ++
    "      \"rekor_ok\": " ++ jsonBool rekorOk ++ ",\n" ++
    "      \"pesco_ok\": " ++ jsonBool pescoOk ++ ",\n" ++
    "      \"audit_ok\": " ++ jsonBool auditOk ++ ",\n" ++
    "      \"slsa_ok\": " ++ jsonBool slsaOk ++ ",\n" ++
    "      \"saffron_next\": " ++ toString saffronNext ++ ",\n" ++
    "      \"mastery_gain\": " ++ toString gain ++ ",\n" ++
    "      \"bundle_ok\": " ++ jsonBool bundleOk ++ "\n" ++
    "    }"
  let proofchainV210Cases := String.intercalate ",\n" [
    mkProofChainV210Case "pc_accept_six_pillar_bundle" pcBase,
    mkProofChainV210Case "pc_accept_clamped_mastery_bundle"
      { pcBase with audit := { pcValidAudit with rawGain := 150, maxGain := 100 } },
    mkProofChainV210Case "pc_reject_tidesand_overcommit"
      { pcBase with os := { pcValidOs with activeLoad := 7, reqLoad := 4, allocLoad := 4 } },
    mkProofChainV210Case "pc_reject_gkr_drop_chain"
      { pcBase with gkr := { pcValidGkr with chainCheck := false } },
    mkProofChainV210Case "pc_reject_signal_stale_pcs"
      { pcBase with sig := { pcValidSig with freshPqDh := false } },
    mkProofChainV210Case "pc_reject_rekor_self_witness"
      { pcBase with rekor := { pcValidRekor with operatorInWitnesses := true } },
    mkProofChainV210Case "pc_reject_pesco_truncation_illusion"
      { pcBase with pesco := { pcValidPesco with compAccBp := 4538, truncBp := 6562 } },
    mkProofChainV210Case "pc_reject_audit_vacuous_spec"
      { pcBase with audit := { pcValidAudit with nonVacuityWitness := false } }
  ]
  "{\n" ++
  "  \"schema\": \"constellation_core.golden_vectors.v1\",\n" ++
  "  \"lean_toolchain\": \"leanprover/lean4:v4.37.0\",\n" ++
  "  \"ratq_cases\": [\n" ++ ratCases ++ "\n  ],\n" ++
  "  \"linalg_cases\": [\n" ++ linalgCases ++ "\n  ],\n" ++
  "  \"certcomb_cases\": {\n" ++
  "    \"check_margin_ok\": " ++ jsonBool marginOk ++ ",\n" ++
  "    \"check_margin_fail\": " ++ jsonBool marginFail ++ ",\n" ++
  "    \"witness_nonzero_ok\": " ++ jsonBool nonzeroOk ++ ",\n" ++
  "    \"witness_nonzero_fail\": " ++ jsonBool nonzeroFail ++ ",\n" ++
  "    \"check_all_zip_ok\": " ++ jsonBool zipOk ++ ",\n" ++
  "    \"check_all_zip_fail\": " ++ jsonBool zipFail ++ "\n" ++
  "  },\n" ++
  "  \"protocol_cases\": [\n" ++ protoCases ++ "\n  ],\n" ++
  "  \"crypto_cases\": {\n" ++
  "    \"sha256_k_length\": " ++ toString sha256K.length ++ ",\n" ++
  "    \"limb_u32_add\": {\"lo\": " ++ toString limbRes.1 ++ ", \"hi\": " ++ toString limbRes.2 ++
      ", \"val\": " ++ toString (limbVal2 POW32 limbRes.1 limbRes.2) ++ "},\n" ++
  "    \"u64_no_overflow_small\": " ++ jsonBool u64NoOv ++ ",\n" ++
  "    \"u64_no_overflow_wrap\": " ++ jsonBool u64Ov ++ ",\n" ++
  "    \"sha256_vectors\": [\n" ++ shaCases ++ "\n    ]\n" ++
  "  },\n" ++
  "  \"bytesec_cases\": [\n" ++ bytesecCases ++ "\n  ],\n" ++
  "  \"abstract_eqsat_cases\": [\n" ++ eqsatCases ++ "\n  ],\n" ++
  "  \"memlayout_cases\": [\n" ++ memlayoutCases ++ "\n  ],\n" ++
  "  \"consensus_cases\": [\n" ++ consensusCases ++ "\n  ],\n" ++
  "  \"wirejson_cases\": [\n" ++ wirejsonCases ++ "\n  ],\n" ++
  "  \"pairwise_witness_cases\": [\n" ++ pairwiseWitnessCases ++ "\n  ],\n" ++
  "  \"bugcert_cases\": [\n" ++ bugcertCases ++ "\n  ],\n" ++
  "  \"ratinterval_cases\": [\n" ++ ratIntervalCases ++ "\n  ],\n" ++
  "  \"ratq_v18_cases\": [\n" ++ ratV18Cases ++ "\n  ],\n" ++
  "  \"finsum_v19_cases\": [\n" ++ finsumV19Cases ++ "\n  ],\n" ++
  "  \"shifted_v20_cases\": [\n" ++ shiftedV20Cases ++ "\n  ],\n" ++
  "  \"capflow_v21_cases\": [\n" ++ capflowV21Cases ++ "\n  ],\n" ++
  "  \"pinned_registry_v21_cases\": [\n" ++ pinnedV21Cases ++ "\n  ],\n" ++
  "  \"galois_control_v21_cases\": [\n" ++ galoisV21Cases ++ "\n  ],\n" ++
  "  \"bytesec_ascii_v21_cases\": [\n" ++ bytesecAsciiV21Cases ++ "\n  ],\n" ++
  "  \"canon_v22_cases\": [\n" ++ canonV22Cases ++ "\n  ],\n" ++
  "  \"canon_v23_cases\": [\n" ++ canonV23Cases ++ "\n  ],\n" ++
  "  \"canon_v24_cases\": [\n" ++ canonV24Cases ++ "\n  ],\n" ++
  "  \"fenchel_dual_v24_cases\": [\n" ++ fenchelDualV24Cases ++ "\n  ],\n" ++
  "  \"nist448_v24_cases\": [\n" ++ nist448V24Cases ++ "\n  ],\n" ++
  "  \"biome_v25_cases\": [\n" ++ biomeV25Cases ++ "\n  ],\n" ++
  "  \"pedagogy_dsr_v25_cases\": [\n" ++ pedagogyDsrV25Cases ++ "\n  ],\n" ++
  "  \"oskernel_v25_cases\": [\n" ++ oskernelV25Cases ++ "\n  ],\n" ++
  "  \"decentralized_v25_cases\": [\n" ++ decentralizedV25Cases ++ "\n  ],\n" ++
  "  \"pqthreshold_v25_cases\": [\n" ++ pqthresholdV25Cases ++ "\n  ],\n" ++
  "  \"trusted_closure_v26_cases\": [\n" ++ trustedClosureV26Cases ++ "\n  ],\n" ++
  "  \"proofmesh_v27_cases\": [\n" ++ proofMeshV27Cases ++ "\n  ],\n" ++
  "  \"veritap_v28_cases\": [\n" ++ veritapV28Cases ++ "\n  ],\n" ++
  "  \"veristep_v29_cases\": [\n" ++ veristepV29Cases ++ "\n  ],\n" ++
  "  \"proofchain_v210_cases\": [\n" ++ proofchainV210Cases ++ "\n  ]\n" ++
  "}\n"

def main (args : List String) : IO Unit := do
  let hasLakeHere ← System.FilePath.pathExists "lakefile.toml"
  let hasNestedLake ← System.FilePath.pathExists "lean/lakefile.toml"
  if !hasLakeHere || hasNestedLake then
    IO.eprintln "ERROR: EmitGoldenVectors.lean must be run with CWD inside lean/ (containing lakefile.toml)."
    IO.Process.exit 2
  let outPath : System.FilePath :=
    match args with
    | ["--out", p] => System.FilePath.mk p
    | [] => System.FilePath.mk "../artifacts/golden_vectors.json"
    | _ => System.FilePath.mk "../artifacts/golden_vectors.json"
  if let some parentDir := outPath.parent then
    IO.FS.createDirAll parentDir
  let payload := buildPayload
  IO.FS.writeFile outPath payload
  IO.println ("Wrote " ++ outPath.toString ++ " (" ++ toString payload.utf8ByteSize ++ " bytes)")
