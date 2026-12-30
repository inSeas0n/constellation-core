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


private def mkVeriWorldRow (name : String) (b : VeriWorldControl.VeriWorldBundle)
    (inp : TrustedClosure.QedLeafInputs) : String :=
  let osOk := VeriWorldControl.osSafeAdmit b.os b.allowMask b.reqMask
  let crOk := VeriWorldControl.pqPcsTransitionAdmit b.crypto b.msgEpoch
  let crAfter := VeriWorldControl.advanceChunkedKemRatchet b.crypto b.msgEpoch
  let dcOk := VeriWorldControl.pqcTLogAdmit b.decent
  let lnOk := VeriWorldControl.clsRsiDualAdmit b.learning
  let tcOk := VeriWorldControl.worldModelTutorAdmit b.teaching
  let ossOk := VeriWorldControl.ossC3AAdmit b.oss
  let bundleOk := VeriWorldControl.veriWorldControlAdmit b
  let qedOk := TrustedClosure.evalQedLeafGate inp
  let jointOk := VeriWorldControl.veriWorldTrustedClosureAdmit b inp
  "    {" ++
  "\"name\":" ++ jStr name ++ "," ++
  "\"os_ok\":" ++ jBool osOk ++ "," ++
  "\"crypto_ok\":" ++ jBool crOk ++ "," ++
  "\"adv_knows_after\":" ++ jBool crAfter.advKnowsKey ++ "," ++
  "\"decent_ok\":" ++ jBool dcOk ++ "," ++
  "\"learning_ok\":" ++ jBool lnOk ++ "," ++
  "\"teaching_ok\":" ++ jBool tcOk ++ "," ++
  "\"oss_ok\":" ++ jBool ossOk ++ "," ++
  "\"bundle_ok\":" ++ jBool bundleOk ++ "," ++
  "\"qed_leaf_ok\":" ++ jBool qedOk ++ "," ++
  "\"joint_ok\":" ++ jBool jointOk ++
  "}"


private def emitByteProofVmV30 : String :=
  -- Pillar 37: ByteProofVM (v3.0.0: 8 accept/reject cases)
  let bpCfgValid : ByteProofVM.VmConfig := { memBytes := 64, grantedCaps := 7, fuel := 16 }
  let bpProgValid : List ByteProofVM.Instr :=
    [.push 10, .push 32, .add, .store32 0, .load32 0, .capCall 5, .halt]
  let bpFoValid : ByteProofVM.FoAeadWitness :=
    { reencMatch := true, kGood := 9001, kBar := 4004, selectedKey := 9001,
      obsStatusCode := 0, nonceDistinct := true, aadBound := true, poly1305TagOk := true }
  let bpFoImplicit : ByteProofVM.FoAeadWitness :=
    { reencMatch := false, kGood := 9001, kBar := 4004, selectedKey := 4004,
      obsStatusCode := 0, nonceDistinct := true, aadBound := true, poly1305TagOk := true }
  let bpBisValid : ByteProofVM.BisectRound :=
    { loStep := 0, hiStep := 16, midStep := 8, loAgree := true, hiAgree := false,
      midAgree := true, nextLo := 8, nextHi := 16, singleStepOk := false }
  let bpBisLeft : ByteProofVM.BisectRound :=
    { loStep := 0, hiStep := 16, midStep := 8, loAgree := true, hiAgree := false,
      midAgree := false, nextLo := 0, nextHi := 8, singleStepOk := false }
  let bpSysUnsat : List ByteProofVM.LinearIneq :=
    [{ coeffs := [1, 1], rhs := 3 }, { coeffs := [-1, -1], rhs := -4 }]
  let bpSysSat : List ByteProofVM.LinearIneq :=
    [{ coeffs := [1, 1], rhs := 3 }, { coeffs := [-1, -1], rhs := -2 }]
  let bpMasValid : ByteProofVM.MasteryGateState :=
    { farkasCertOk := true, mutantCaught := true, proposedCredit := 15, maxCredit := 20 }
  let bpK6Valid : TrustedClosure.QedLeafInputs :=
    ⟨37, 37, 0, 0, 0, 0, 0, 12, 100, 1, 1⟩
  let bpBase : ByteProofVM.ByteProofBundle :=
    { cfg := bpCfgValid, code := bpProgValid, foAead := bpFoValid, bisect := bpBisValid,
      sys := bpSysUnsat, dualY := [1, 1], nVars := 2, mastery := bpMasValid, kernel6 := bpK6Valid }
  let mkByteProofVmV30Case := fun (name : String) (b : ByteProofVM.ByteProofBundle) =>
    let vmValid := ByteProofVM.validateCode b.cfg b.code
    let stFinal := ByteProofVM.execFuel b.cfg b.code b.cfg.fuel (ByteProofVM.initVmState b.cfg)
    let foOk := ByteProofVM.foAeadAdmit b.foAead
    let bisectOk := ByteProofVM.bisectAdmit b.bisect
    let farkasOk := ByteProofVM.checkFarkasCert b.sys b.dualY b.nVars
    let masteryOk := ByteProofVM.masteryAdmit b.mastery
    let award := ByteProofVM.masteryAward b.mastery
    let bundleOk := ByteProofVM.byteProofBundleAdmit b
    "    {\n" ++
    "      \"name\": \"" ++ name ++ "\",\n" ++
    "      \"vm_valid\": " ++ jsonBool vmValid ++ ",\n" ++
    "      \"vm_halted\": " ++ jsonBool stFinal.halted ++ ",\n" ++
    "      \"vm_trapped\": " ++ jsonBool stFinal.trapped ++ ",\n" ++
    "      \"vm_stack\": " ++ jsonNatList stFinal.stack ++ ",\n" ++
    "      \"vm_cap_log\": " ++ jsonNatList stFinal.capLog ++ ",\n" ++
    "      \"fo_ok\": " ++ jsonBool foOk ++ ",\n" ++
    "      \"bisect_ok\": " ++ jsonBool bisectOk ++ ",\n" ++
    "      \"farkas_ok\": " ++ jsonBool farkasOk ++ ",\n" ++
    "      \"mastery_ok\": " ++ jsonBool masteryOk ++ ",\n" ++
    "      \"mastery_award\": " ++ toString award ++ ",\n" ++
    "      \"bundle_ok\": " ++ jsonBool bundleOk ++ "\n" ++
    "    }"
  let byteproofvmV30Cases := String.intercalate ",\n" [
    mkByteProofVmV30Case "bp_accept_valid_reenc_bundle" bpBase,
    mkByteProofVmV30Case "bp_accept_fo_implicit_reject_bundle"
      { bpBase with foAead := bpFoImplicit, bisect := bpBisLeft },
    mkByteProofVmV30Case "bp_reject_vm_oob_store"
      { bpBase with code := [.push 7, .store32 64, .halt] },
    mkByteProofVmV30Case "bp_reject_vm_cap_escape"
      { bpBase with code := [.capCall 8, .halt] },
    mkByteProofVmV30Case "bp_reject_fo_cca2_status_leak"
      { bpBase with foAead := { bpFoValid with obsStatusCode := 1 } },
    mkByteProofVmV30Case "bp_reject_aead_poly1305_bad_tag"
      { bpBase with foAead := { bpFoValid with poly1305TagOk := false } },
    mkByteProofVmV30Case "bp_reject_farkas_unsound_nonneg_rhs"
      { bpBase with sys := bpSysSat },
    mkByteProofVmV30Case "bp_reject_mastery_illusion"
      { bpBase with mastery := { bpMasValid with farkasCertOk := false, mutantCaught := false } }
  ]
  byteproofvmV30Cases

private def emitCertKernelMpcV320 : String :=
  let cdtTree : List CertKernelMPC.CdtNode := [
    { id := 0, parentId := 0, rights := 15, alive := true },
    { id := 1, parentId := 0, rights := 7, alive := true },
    { id := 2, parentId := 1, rights := 3, alive := true },
    { id := 3, parentId := 0, rights := 1, alive := true }
  ]
  let validOs : CertKernelMPC.OsCaseInput := {
    mfdAllowSealing := true, sealMask := 15, payloadLen := 256, maxLen := 4096,
    parentRights := 15, mintMask := 7, claimedChildRights := 7, revokeTarget := 1,
    cdtNodes := cdtTree,
    parentFrame := { base := 4096, size := 8192 },
    childFrameA := { base := 4096, size := 4096 },
    childFrameB := { base := 8192, size := 4096 }
  }
  let validCrypto : CertKernelMPC.CryptoSpdzInput := {
    a := 11, b := 17, c := (11 * 17) % CertKernelMPC.M61, x := 29, y := 43,
    alpha := 37, openedVal := 100, openedMac := (37 * 100) % CertKernelMPC.M61,
    pqValid := true, classicalValid := true, domainBound := true,
    pqTranscriptHash := 9001, classicalTranscriptHash := 9001
  }
  let validDecent : CertKernelMPC.DecentEconInput := {
    trueVal := 100, altBid := 70, wOtherOut := 60, wOtherIn := 0,
    bond := 500, bribe := 50, pNum := 1, pDen := 4
  }
  let validLearn : CertKernelMPC.LearningInput := {
    goalsBefore := 5, goalsAfter := 3, stepKernelChecked := true,
    goalsFinal := 0, proofKernelVerified := true,
    eNum := 25, eDen := 1, alphaNum := 1, alphaDen := 20
  }
  let validTeach : CertKernelMPC.MasteryClaim := {
    edges := [{ srcRank := 0, dstRank := 1 }, { srcRank := 1, dstRank := 2 }],
    prereqsDone := 3, prereqsTotal := 3, cexMutantCaught := true, proofKernelVerified := true
  }
  let validQed : CertKernelMPC.QedLeafInput := {
    envOk := true, logicalLedgerOk := true, execLedgerOk := true,
    allCheckersAccepted := true, disagreement := false, advisorPassed := false
  }
  let ckBase : CertKernelMPC.SixPillarBundle := {
    os := validOs, crypto := validCrypto, decent := validDecent,
    learning := validLearn, teaching := validTeach, qedLeaf := validQed
  }
  let mkCkCase (name : String) (b : CertKernelMPC.SixPillarBundle) : String :=
    let osOk := CertKernelMPC.osCaseAdmit b.os
    let lucasOk := CertKernelMPC.m61LucasCertOk
    let cryOk := CertKernelMPC.cryptoSpdzAdmit b.crypto
    let decOk := CertKernelMPC.decentEconAdmit b.decent
    let lrnOk := CertKernelMPC.learningAdmit b.learning
    let tchOk := CertKernelMPC.theoremGraphMasteryAdmit b.teaching
    let qedOk := CertKernelMPC.qedLeafDecide b.qedLeaf == CertKernelMPC.GateOutcome.passed
    let advInv := CertKernelMPC.qedLeafDecide { b.qedLeaf with advisorPassed := true } ==
                  CertKernelMPC.qedLeafDecide { b.qedLeaf with advisorPassed := false }
    let bunOk := CertKernelMPC.sixPillarGate b
    "    {\n" ++
    "      \"name\": \"" ++ name ++ "\",\n" ++
    "      \"os_ok\": " ++ jsonBool osOk ++ ",\n" ++
    "      \"m61_lucas_ok\": " ++ jsonBool lucasOk ++ ",\n" ++
    "      \"crypto_ok\": " ++ jsonBool cryOk ++ ",\n" ++
    "      \"decent_ok\": " ++ jsonBool decOk ++ ",\n" ++
    "      \"learning_ok\": " ++ jsonBool lrnOk ++ ",\n" ++
    "      \"teaching_ok\": " ++ jsonBool tchOk ++ ",\n" ++
    "      \"qedleaf_ok\": " ++ jsonBool qedOk ++ ",\n" ++
    "      \"advisor_invariant\": " ++ jsonBool advInv ++ ",\n" ++
    "      \"bundle_ok\": " ++ jsonBool bunOk ++ "\n" ++
    "    }"
  String.intercalate ",\n" [
    mkCkCase "ck_accept_six_pillar_bundle" ckBase,
    mkCkCase "ck_accept_advisor_true_invariant" { ckBase with qedLeaf := { validQed with advisorPassed := true } },
    mkCkCase "ck_reject_m01_unsealed_memfd" { ckBase with os := { validOs with sealMask := 6 } },
    mkCkCase "ck_reject_m03_spdz_mac_forgery" { ckBase with crypto := { validCrypto with openedVal := 101 } },
    mkCkCase "ck_reject_m07_escrow_underfunded" { ckBase with decent := { validDecent with bond := 100 } },
    mkCkCase "ck_reject_m08_worldmodel_skip_kernel" { ckBase with learning := { validLearn with proofKernelVerified := false } },
    mkCkCase "ck_reject_m10_theoremgraph_skip_cex" { ckBase with teaching := { validTeach with cexMutantCaught := false } },
    mkCkCase "ck_reject_qedleaf_exec_violation" { ckBase with qedLeaf := { validQed with execLedgerOk := false, advisorPassed := true } }
  ]

private def emitCoopPoolV400 : String :=
  -- v4.0.0: Pillar 47 CoopPoolReciprocity (8 cases: accept + reject polarity)
  let cpCleanRcpt : CoopPoolReciprocity.ProofReceipt :=
    ⟨0xA1B2, 0xA1B2, true, true, 120, 0, false⟩
  let cpCleanK6 : TrustedClosure.QedLeafInputs :=
    ⟨47, 47, 0, 0, 0, 0, 0, 1, 10, 1, 1⟩
  let cpCleanK7 : CoopPoolReciprocity.Kernel7AuditState :=
    ⟨true, true, 0, 0, 0, false, 0⟩
  let cpBase : CoopPoolReciprocity.V400SuperConvergenceBundle :=
    ⟨256, 512, 0, true, cpCleanRcpt, 4, 100, 20, 1000, 100, [30, 30, 40],
      70, 85, 3, 1, 2, 10, 0, cpCleanK6, cpCleanK7⟩
  let k7OutcomeStr : CoopPoolReciprocity.QedLeafOutcome → String
    | .passed => "passed"
    | .failed => "failed"
    | .inconclusive => "inconclusive"
  let mkCoopPoolV400Case := fun (name : String) (b : CoopPoolReciprocity.V400SuperConvergenceBundle) =>
    let beatsSolo := CoopPoolReciprocity.coopPoolBeatsSolo b.workers b.work b.overhead
    let sybilSum := CoopPoolReciprocity.sumWeights b.sybilWeights
    let sybilCred := CoopPoolReciprocity.sybilSplitCredit b.rewardPool b.poolDenom b.sybilWeights
    let singleCred := (b.rewardPool * sybilSum) / b.poolDenom
    let rcptAdmit := CoopPoolReciprocity.receiptAdmitted b.rcpt
    let rcptCred := CoopPoolReciprocity.receiptCredit b.rcpt
    let k6Ok := TrustedClosure.evalQedLeafGate b.k6Inputs
    let k7Out := CoopPoolReciprocity.decideQedLeafEq1 b.k7State
    let bundleOk := CoopPoolReciprocity.v400SuperConvergenceAdmit b
    "    {\n" ++
    "      \"name\": \"" ++ name ++ "\",\n" ++
    "      \"workers\": " ++ toString b.workers ++ ",\n" ++
    "      \"work\": " ++ toString b.work ++ ",\n" ++
    "      \"overhead\": " ++ toString b.overhead ++ ",\n" ++
    "      \"reward_pool\": " ++ toString b.rewardPool ++ ",\n" ++
    "      \"pool_denom\": " ++ toString b.poolDenom ++ ",\n" ++
    "      \"sybil_weights\": " ++ jsonNatList b.sybilWeights ++ ",\n" ++
    "      \"beats_solo\": " ++ jsonBool beatsSolo ++ ",\n" ++
    "      \"sybil_sum_weights\": " ++ toString sybilSum ++ ",\n" ++
    "      \"sybil_credit\": " ++ toString sybilCred ++ ",\n" ++
    "      \"single_credit\": " ++ toString singleCred ++ ",\n" ++
    "      \"receipt_admitted\": " ++ jsonBool rcptAdmit ++ ",\n" ++
    "      \"receipt_credit\": " ++ toString rcptCred ++ ",\n" ++
    "      \"k6_ok\": " ++ jsonBool k6Ok ++ ",\n" ++
    "      \"k7_outcome\": \"" ++ k7OutcomeStr k7Out ++ "\",\n" ++
    "      \"bundle_ok\": " ++ jsonBool bundleOk ++ "\n" ++
    "    }"
  let cooppoolV400Cases := String.intercalate ",\n" [
    mkCoopPoolV400Case "cp47_accept_clean_v400_bundle" cpBase,
    mkCoopPoolV400Case "cp47_accept_advisor_flip_invariant"
      { cpBase with
        rcpt := { cpCleanRcpt with advisorScore := 999, advisorHint := true },
        k7State := { cpCleanK7 with advisorVerdict := true, advisorConfidence := 100 },
        sybilWeights := [17, 17, 17, 49] },
    mkCoopPoolV400Case "cp47_reject_breakeven_overhead_75"
      { cpBase with overhead := 75 },
    mkCoopPoolV400Case "cp47_reject_single_worker_pool"
      { cpBase with workers := 1, overhead := 0 },
    mkCoopPoolV400Case "cp47_reject_unverified_receipt_advisor_true"
      { cpBase with rcpt := { cpCleanRcpt with kernelVerified := false, advisorHint := true } },
    mkCoopPoolV400Case "cp47_reject_digest_mismatch"
      { cpBase with rcpt := { cpCleanRcpt with verifiedDigest := 0xDEAD } },
    mkCoopPoolV400Case "cp47_reject_k7_preimport_init_breach"
      { cpBase with k7State := { cpCleanK7 with phase1PreImportPassed := false, advisorVerdict := true } },
    mkCoopPoolV400Case "cp47_reject_k7_exec_violation"
      { cpBase with k7State := { cpCleanK7 with trustCriticalViolations := 1, advisorVerdict := true } }
  ]
  cooppoolV400Cases

private def emitUniversalBridgeV40 : String :=
  -- v4.0.0: Pillar 47 UniversalSixPillarBridge (8 cases: 2 accept + 6 targeted pillar rejects)
  let ubBase := UniversalSixPillarBridge.canonicalUniversalBundle
  let mkUniversalBridgeV40Case := fun (name : String) (b : UniversalSixPillarBridge.UniversalSixPillarBundle) =>
    let osOk := UniversalSixPillarBridge.universalOSAdmit b.os
    let crOk := UniversalSixPillarBridge.universalCryptoAdmit b.crypto
    let deOk := UniversalSixPillarBridge.universalDecentralizedAdmit b.decentralized
    let peOk := UniversalSixPillarBridge.universalPedagogyAdmit b.pedagogy
    let osSrcOk := UniversalSixPillarBridge.universalOpenSourceAdmit b.openSource
    let k6Ok := TrustedClosure.evalQedLeafGate b.kernel6
    let bftOk := UniversalSixPillarBridge.bftLightClientAdmit b.decentralized.bft
    let mastery := UniversalSixPillarBridge.pedagogyAwardedMastery b.pedagogy.commitReveal
    let bundleOk := UniversalSixPillarBridge.universalSixPillarAdmit b
    "    {\n" ++
    "      \"name\": \"" ++ name ++ "\",\n" ++
    "      \"os_ok\": " ++ jsonBool osOk ++ ",\n" ++
    "      \"crypto_ok\": " ++ jsonBool crOk ++ ",\n" ++
    "      \"decentralized_ok\": " ++ jsonBool deOk ++ ",\n" ++
    "      \"pedagogy_ok\": " ++ jsonBool peOk ++ ",\n" ++
    "      \"open_source_ok\": " ++ jsonBool osSrcOk ++ ",\n" ++
    "      \"kernel6_ok\": " ++ jsonBool k6Ok ++ ",\n" ++
    "      \"bft_ok\": " ++ jsonBool bftOk ++ ",\n" ++
    "      \"awarded_mastery\": " ++ toString mastery ++ ",\n" ++
    "      \"bundle_ok\": " ++ jsonBool bundleOk ++ "\n" ++
    "    }"
  let universalBridgeV40Cases := String.intercalate ",\n" [
    mkUniversalBridgeV40Case "ub_accept_canonical_six_pillar" ubBase,
    mkUniversalBridgeV40Case "ub_accept_clamped_mastery_cap"
      { ubBase with pedagogy := { ubBase.pedagogy with commitReveal :=
          { ubBase.pedagogy.commitReveal with rawMasteryDelta := 99, maxMasteryDelta := 20 } } },
    mkUniversalBridgeV40Case "ub_reject_os_tnum_overlap"
      { ubBase with os := { ubBase.os with tnum := { val := 3, mask := 2 } } },
    mkUniversalBridgeV40Case "ub_reject_crypto_merkle_tag_swap"
      { ubBase with crypto := { ubBase.crypto with merkleLeafTag := UniversalSixPillarBridge.merkleInnerPrefix } },
    mkUniversalBridgeV40Case "ub_reject_decentralized_bft_expired"
      { ubBase with decentralized := { ubBase.decentralized with bft :=
          { ubBase.decentralized.bft with nowTime := 1600 } } },
    mkUniversalBridgeV40Case "ub_reject_pedagogy_peek_before_commit"
      { ubBase with pedagogy := { ubBase.pedagogy with commitReveal :=
          { ubBase.pedagogy.commitReveal with preCommitHintPeeks := 1 } } },
    mkUniversalBridgeV40Case "ub_reject_oss_abi_oob"
      { ubBase with openSource := { ubBase.openSource with abiFrame :=
          { ubBase.openSource.abiFrame with frameOffset := 224, frameSize := 64 } } },
    mkUniversalBridgeV40Case "ub_reject_kernel6_smuggled_decl"
      { ubBase with kernel6 := { ubBase.kernel6 with smuggledCount := 1 } }
  ]
  universalBridgeV40Cases

private def emitRealCodeCveV40 : String :=
  -- v4.0.0: Pillar 52 RealCodeCvePedagogy (8 cases: 2 accept + 6 targeted pillar/K6 rejects)
  let baseAtt := RealCodeCvePedagogy.canonicalLab10Attempt
  let baseSch := RealCodeCvePedagogy.canonicalLab10Schedule
  let cleanK6 : TrustedClosure.QedLeafInputs := ⟨52, 52, 0, 0, 0, 0, 0, 1, 10, 1, 1⟩
  let mkRealCodeCveCase := fun (name : String)
      (a : RealCodeCvePedagogy.CveDrillAttempt)
      (s : RealCodeCvePedagogy.OuterFringeSchedule)
      (k6 : TrustedClosure.QedLeafInputs) =>
    let antiPeek := RealCodeCvePedagogy.cveAntiPeekOk a
    let mastery := RealCodeCvePedagogy.cveAwardedMastery a
    let confMin := RealCodeCvePedagogy.conformalMinCovered s.calN s.alphaNum s.alphaDen
    let fringeOk := RealCodeCvePedagogy.outerFringeZpdAdmit s
    let sessOk := RealCodeCvePedagogy.realCodeCveSessionAdmit a s
    let k6Ok := TrustedClosure.evalQedLeafGate k6
    let relOk := RealCodeCvePedagogy.realCodeCveTrustedReleaseAdmit a s k6
    "    {\n" ++
    "      \"name\": \"" ++ name ++ "\",\n" ++
    "      \"anti_peek_ok\": " ++ jsonBool antiPeek ++ ",\n" ++
    "      \"awarded_mastery\": " ++ toString mastery ++ ",\n" ++
    "      \"conformal_min_covered\": " ++ toString confMin ++ ",\n" ++
    "      \"outer_fringe_ok\": " ++ jsonBool fringeOk ++ ",\n" ++
    "      \"session_ok\": " ++ jsonBool sessOk ++ ",\n" ++
    "      \"kernel6_ok\": " ++ jsonBool k6Ok ++ ",\n" ++
    "      \"trusted_release_ok\": " ++ jsonBool relOk ++ "\n" ++
    "    }"
  String.intercalate ",\n" [
    mkRealCodeCveCase "rcve_accept_canonical_session" baseAtt baseSch cleanK6,
    mkRealCodeCveCase "rcve_accept_clamped_mastery_cap"
      { baseAtt with commitReveal := { baseAtt.commitReveal with rawMasteryDelta := 99, maxMasteryDelta := 20 } }
      baseSch cleanK6,
    mkRealCodeCveCase "rcve_reject_precommit_peek"
      { baseAtt with commitReveal := { baseAtt.commitReveal with preCommitHintPeeks := 1 } }
      baseSch cleanK6,
    mkRealCodeCveCase "rcve_reject_nonzero_sorry"
      { baseAtt with sorryCount := 1 }
      baseSch cleanK6,
    mkRealCodeCveCase "rcve_reject_unkilled_mutant"
      { baseAtt with commitReveal := { baseAtt.commitReveal with mutantKilled := false } }
      baseSch cleanK6,
    mkRealCodeCveCase "rcve_reject_missing_outer_fringe_prereq"
      baseAtt { baseSch with masteredMask := 3 } cleanK6,
    mkRealCodeCveCase "rcve_reject_already_mastered_target"
      baseAtt { baseSch with masteredMask := 15 } cleanK6,
    mkRealCodeCveCase "rcve_reject_kernel6_smuggle"
      baseAtt baseSch { cleanK6 with smuggledCount := 1 }
  ]

private def emitPcekV41 : String :=
  -- v4.1.0: Pillar 53 ProofCarryingExecKernel (8 cases: 1 accept + 6 single-pillar ablations + 1 K6 smuggle)
  let baseB := ProofCarryingExecKernel.canonicalPcekBundle
  let cleanK6 : TrustedClosure.QedLeafInputs := ⟨53, 53, 0, 0, 0, 0, 0, 1, 10, 1, 1⟩
  let payload : List Nat := [97, 98, 99]
  let domDig := ProofCarryingExecKernel.pcekDomainDigest payload
  let domWords := ProofCarryingExecKernel.pcekDomainHash payload
  let domHex := CryptoPrim.digestToHex domDig
  let mkPcekCase := fun (name : String)
      (b : ProofCarryingExecKernel.PcekBundle)
      (k6 : TrustedClosure.QedLeafInputs) =>
    let osOk := ProofCarryingExecKernel.osSandboxAdmit b.os
    let cryOk := ProofCarryingExecKernel.cryptoReceiptAdmit b.crypto
    let tlogOk := ProofCarryingExecKernel.tlogQuorumAdmit b.tlog
    let lrnOk := ProofCarryingExecKernel.learningMasteryAdmit b.learning
    let tchOk := ProofCarryingExecKernel.teachingGateAdmit b.teaching
    let ossOk := ProofCarryingExecKernel.ossPalomar7Admit b.oss
    let bunOk := ProofCarryingExecKernel.pcekBundleAdmit b
    let k6Ok := TrustedClosure.evalQedLeafGate k6
    let relOk := ProofCarryingExecKernel.pcekTrustedReleaseAdmit b k6
    let cred := ProofCarryingExecKernel.pcekTeachingCredit b.teaching
    let lapse50 := ProofCarryingExecKernel.fsrsLapseStabilityBps b.learning.stabBeforeBps 5000
    let effCap := ProofCarryingExecKernel.effectiveCapMask b.os.parentCapMask b.os.childCapMask
    "    {\n" ++
    "      \"name\": \"" ++ name ++ "\",\n" ++
    "      \"os_seals\": " ++ toString b.os.seals ++ ",\n" ++
    "      \"os_parent_cap\": " ++ toString b.os.parentCapMask ++ ",\n" ++
    "      \"os_child_cap\": " ++ toString b.os.childCapMask ++ ",\n" ++
    "      \"os_req_cap\": " ++ toString b.os.requestedCapMask ++ ",\n" ++
    "      \"os_effective_cap\": " ++ toString effCap ++ ",\n" ++
    "      \"os_ok\": " ++ jsonBool osOk ++ ",\n" ++
    "      \"crypto_sig_len\": " ++ toString b.crypto.sigLen ++ ",\n" ++
    "      \"crypto_s_canonical\": " ++ jsonBool b.crypto.sCanonical ++ ",\n" ++
    "      \"crypto_ok\": " ++ jsonBool cryOk ++ ",\n" ++
    "      \"domain_payload\": " ++ jsonNatList payload ++ ",\n" ++
    "      \"domain_hash_hex\": \"" ++ domHex ++ "\",\n" ++
    "      \"domain_hash_words\": " ++ jsonNatList domWords ++ ",\n" ++
    "      \"tlog_dup_witness\": " ++ toString b.tlog.duplicateWitnessCount ++ ",\n" ++
    "      \"tlog_ok\": " ++ jsonBool tlogOk ++ ",\n" ++
    "      \"learning_prereq_mask\": " ++ toString b.learning.prereqMask ++ ",\n" ++
    "      \"learning_mastered_mask\": " ++ toString b.learning.masteredMask ++ ",\n" ++
    "      \"learning_target_bit\": " ++ toString b.learning.targetBit ++ ",\n" ++
    "      \"learning_stab_before\": " ++ toString b.learning.stabBeforeBps ++ ",\n" ++
    "      \"learning_stab_after\": " ++ toString b.learning.stabAfterBps ++ ",\n" ++
    "      \"learning_ret_bps\": " ++ toString b.learning.retBps ++ ",\n" ++
    "      \"learning_gain_bps\": " ++ toString b.learning.gainBps ++ ",\n" ++
    "      \"learning_lapse_50pct\": " ++ toString lapse50 ++ ",\n" ++
    "      \"learning_ok\": " ++ jsonBool lrnOk ++ ",\n" ++
    "      \"teaching_cex_triggered\": " ++ jsonBool b.teaching.counterexampleTriggered ++ ",\n" ++
    "      \"teaching_credit\": " ++ toString cred ++ ",\n" ++
    "      \"teaching_ok\": " ++ jsonBool tchOk ++ ",\n" ++
    "      \"oss_k6_smuggled\": " ++ toString b.oss.k6SmuggledCount ++ ",\n" ++
    "      \"oss_ok\": " ++ jsonBool ossOk ++ ",\n" ++
    "      \"bundle_ok\": " ++ jsonBool bunOk ++ ",\n" ++
    "      \"qed_leaf_ok\": " ++ jsonBool k6Ok ++ ",\n" ++
    "      \"trusted_release_ok\": " ++ jsonBool relOk ++ "\n" ++
    "    }"
  String.intercalate ",\n" [
    mkPcekCase "pcek_accept_canonical_bundle" baseB cleanK6,
    mkPcekCase "pcek_reject_ablation_1_os_unsealed"
      { baseB with os := { baseB.os with seals := 7 } } cleanK6,
    mkPcekCase "pcek_reject_ablation_2_crypto_malleable"
      { baseB with crypto := { baseB.crypto with sCanonical := false } } cleanK6,
    mkPcekCase "pcek_reject_ablation_3_decent_dup_witness"
      { baseB with tlog := { baseB.tlog with duplicateWitnessCount := 1 } } cleanK6,
    mkPcekCase "pcek_reject_ablation_4_learning_missing_prereq"
      { baseB with learning := { baseB.learning with masteredMask := 3 } } cleanK6,
    mkPcekCase "pcek_reject_ablation_5_teaching_skip_cex"
      { baseB with teaching := { baseB.teaching with counterexampleTriggered := false } } cleanK6,
    mkPcekCase "pcek_reject_ablation_6_oss_k6_smuggle"
      { baseB with oss := { baseB.oss with k6SmuggledCount := 1 } } cleanK6,
    mkPcekCase "pcek_reject_trusted_closure_smuggle"
      baseB { cleanK6 with smuggledCount := 1 }
  ]

private def pcekBytesToHex (bs : List Nat) : String :=
  String.ofList (bs.flatMap fun b => [CryptoPrim.hexNibble (b / 16), CryptoPrim.hexNibble b])

private def pcekVmResToTag (r : ProofCarryingExecKernel.PcekVmResult) : String :=
  match r with
  | .ok _ _ => "ok"
  | .outOfFuel => "outOfFuel"
  | .stackUnderflow => "stackUnderflow"
  | .stackOverflow => "stackOverflow"
  | .invalidPc => "invalidPc"

private def pcekVmResVal (r : ProofCarryingExecKernel.PcekVmResult) : Nat :=
  match r with
  | .ok v _ => v
  | _ => 0

private def pcekVmResSteps (r : ProofCarryingExecKernel.PcekVmResult) : Nat :=
  match r with
  | .ok _ s => s
  | _ => 0

private def emitPcekV41CryptoVm : String :=
  -- Wave 94 Palomar 8/8 Pillar 53 additions (4 deterministic cases: Ed25519 curve, RFC 6962 Merkle, 8-op VM, Triple-Jail + Palomar 8/8)
  let dEqZero := Nat.beq ((121666 * ProofCarryingExecKernel.ED25519_D + 121665) % ProofCarryingExecKernel.P25519) 0
  let baseOnCurve := ProofCarryingExecKernel.onEd25519Curve ProofCarryingExecKernel.ED25519_BX ProofCarryingExecKernel.ED25519_BY
  let idOnCurve := ProofCarryingExecKernel.onEd25519Curve 0 1
  let badOnCurve := ProofCarryingExecKernel.onEd25519Curve ProofCarryingExecKernel.ED25519_BX (ProofCarryingExecKernel.ED25519_BY + 1)
  let strictCanon := ProofCarryingExecKernel.ed25519StrictAdmit ProofCarryingExecKernel.ED25519_BY 42
  let strictMallS := ProofCarryingExecKernel.ed25519StrictAdmit ProofCarryingExecKernel.ED25519_BY ProofCarryingExecKernel.ED25519_L
  let strictNonCanY := ProofCarryingExecKernel.ed25519StrictAdmit ProofCarryingExecKernel.P25519 42
  let tags4 : List Nat := [
    ProofCarryingExecKernel.pcekDomainTagOf ⟨0, by decide⟩,
    ProofCarryingExecKernel.pcekDomainTagOf ⟨1, by decide⟩,
    ProofCarryingExecKernel.pcekDomainTagOf ⟨2, by decide⟩,
    ProofCarryingExecKernel.pcekDomainTagOf ⟨3, by decide⟩
  ]
  let c1 :=
    "    {\n" ++
    "      \"name\": \"pcek_v41_ed25519_basepoint_strict_admit\",\n" ++
    "      \"p25519_str\": \"" ++ toString ProofCarryingExecKernel.P25519 ++ "\",\n" ++
    "      \"ed25519_l_str\": \"" ++ toString ProofCarryingExecKernel.ED25519_L ++ "\",\n" ++
    "      \"ed25519_d_str\": \"" ++ toString ProofCarryingExecKernel.ED25519_D ++ "\",\n" ++
    "      \"ed25519_bx_str\": \"" ++ toString ProofCarryingExecKernel.ED25519_BX ++ "\",\n" ++
    "      \"ed25519_by_str\": \"" ++ toString ProofCarryingExecKernel.ED25519_BY ++ "\",\n" ++
    "      \"d_defining_eq_zero\": " ++ jsonBool dEqZero ++ ",\n" ++
    "      \"basepoint_on_curve\": " ++ jsonBool baseOnCurve ++ ",\n" ++
    "      \"identity_on_curve\": " ++ jsonBool idOnCurve ++ ",\n" ++
    "      \"perturbed_on_curve\": " ++ jsonBool badOnCurve ++ ",\n" ++
    "      \"strict_admit_canonical\": " ++ jsonBool strictCanon ++ ",\n" ++
    "      \"strict_admit_malleable_s\": " ++ jsonBool strictMallS ++ ",\n" ++
    "      \"strict_admit_noncanon_y\": " ++ jsonBool strictNonCanY ++ ",\n" ++
    "      \"domain_tags_4\": " ++ jsonNatList tags4 ++ "\n" ++
    "    }"
  let leaf0 : List Nat := [97, 98, 99]
  let leaf1 : List Nat := [100, 101, 102]
  let leafTamper : List Nat := [97, 98, 100]
  let h0 := ProofCarryingExecKernel.merkleLeafHash leaf0
  let h1 := ProofCarryingExecKernel.merkleLeafHash leaf1
  let root := ProofCarryingExecKernel.merkleNodeHash h0 h1
  let inc0 := ProofCarryingExecKernel.verifyMerkleInclusion leaf0 [(false, h1)] root
  let inc1 := ProofCarryingExecKernel.verifyMerkleInclusion leaf1 [(true, h0)] root
  let incTamper := ProofCarryingExecKernel.verifyMerkleInclusion leafTamper [(false, h1)] root
  let c2 :=
    "    {\n" ++
    "      \"name\": \"pcek_v41_rfc6962_merkle_inclusion_and_tamper\",\n" ++
    "      \"leaf0\": " ++ jsonNatList leaf0 ++ ",\n" ++
    "      \"leaf1\": " ++ jsonNatList leaf1 ++ ",\n" ++
    "      \"leaf_tamper\": " ++ jsonNatList leafTamper ++ ",\n" ++
    "      \"leaf0_hash_len\": " ++ toString h0.length ++ ",\n" ++
    "      \"root_hash_len\": " ++ toString root.length ++ ",\n" ++
    "      \"leaf0_hash_hex\": \"" ++ pcekBytesToHex h0 ++ "\",\n" ++
    "      \"leaf1_hash_hex\": \"" ++ pcekBytesToHex h1 ++ "\",\n" ++
    "      \"root_hash_hex\": \"" ++ pcekBytesToHex root ++ "\",\n" ++
    "      \"verify_leaf0_ok\": " ++ jsonBool inc0 ++ ",\n" ++
    "      \"verify_leaf1_ok\": " ++ jsonBool inc1 ++ ",\n" ++
    "      \"verify_tamper_ok\": " ++ jsonBool incTamper ++ "\n" ++
    "    }"
  let r1 := ProofCarryingExecKernel.pcekVmExec ProofCarryingExecKernel.pcekCanonicalProg1 32
  let r2 := ProofCarryingExecKernel.pcekVmExec ProofCarryingExecKernel.pcekCanonicalProg2 32
  let r0 := ProofCarryingExecKernel.pcekVmExec ProofCarryingExecKernel.pcekCanonicalProg1 0
  let c3 :=
    "    {\n" ++
    "      \"name\": \"pcek_v41_vm_prog1_prog2_and_zero_fuel\",\n" ++
    "      \"prog1_tag\": \"" ++ pcekVmResToTag r1 ++ "\",\n" ++
    "      \"prog1_val\": " ++ toString (pcekVmResVal r1) ++ ",\n" ++
    "      \"prog1_steps\": " ++ toString (pcekVmResSteps r1) ++ ",\n" ++
    "      \"prog2_tag\": \"" ++ pcekVmResToTag r2 ++ "\",\n" ++
    "      \"prog2_val\": " ++ toString (pcekVmResVal r2) ++ ",\n" ++
    "      \"prog2_steps\": " ++ toString (pcekVmResSteps r2) ++ ",\n" ++
    "      \"zero_fuel_tag\": \"" ++ pcekVmResToTag r0 ++ "\"\n" ++
    "    }"
  let mCanon := ProofCarryingExecKernel.canonicalPcekMaster
  let mNoLandlock := { mCanon with os := { mCanon.os with landlockFsRestricted := false } }
  let mK8Vac := { mCanon with oss := { mCanon.oss with k8RefutoVacuityCount := 1 } }
  let c4 :=
    "    {\n" ++
    "      \"name\": \"pcek_v41_triple_jail_and_palomar8_master\",\n" ++
    "      \"triple_jail_canon_ok\": " ++ jsonBool (ProofCarryingExecKernel.osTripleJailAdmit mCanon.os) ++ ",\n" ++
    "      \"triple_jail_no_landlock_ok\": " ++ jsonBool (ProofCarryingExecKernel.osTripleJailAdmit mNoLandlock.os) ++ ",\n" ++
    "      \"palomar8_canon_ok\": " ++ jsonBool (ProofCarryingExecKernel.ossPalomar8Admit mCanon.oss) ++ ",\n" ++
    "      \"palomar8_k8_vacuity_ok\": " ++ jsonBool (ProofCarryingExecKernel.ossPalomar8Admit mK8Vac.oss) ++ ",\n" ++
    "      \"master_canon_ok\": " ++ jsonBool (ProofCarryingExecKernel.pcekMasterAdmit mCanon) ++ ",\n" ++
    "      \"master_no_landlock_ok\": " ++ jsonBool (ProofCarryingExecKernel.pcekMasterAdmit mNoLandlock) ++ ",\n" ++
    "      \"master_k8_vacuity_ok\": " ++ jsonBool (ProofCarryingExecKernel.pcekMasterAdmit mK8Vac) ++ "\n" ++
    "    }"
  String.intercalate ",\n" [c1, c2, c3, c4]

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
  let ktValidOs : KeyTileFabric.OsKeyTileState :=
    { model := .armv8ReleaseAcquire, ctBitWidth := 16, ctSwapBit := true,
      ctInX := 1234, ctInY := 5678, ctOutX := 5678, ctOutY := 1234,
      ctBranchless := true, ctNoSecretMemIndex := true,
      writeDataTs := 10, writeFlagTs := 12, readFlagTs := 12, readDataTs := 15,
      producerPpoBarrier := true, consumerPpoBarrier := true, rfFlagSynchronized := true,
      amoExclusiveLock := true, amoInterveningWrites := 0 }
  let ktOsTsoNoSwap : KeyTileFabric.OsKeyTileState :=
    { ktValidOs with model := .x86TsoFence, ctSwapBit := false, ctOutX := 1234, ctOutY := 5678 }
  let ktOsRiscv : KeyTileFabric.OsKeyTileState :=
    { ktValidOs with model := .riscvPpoAmo }
  let ktValidCrypto : KeyTileFabric.CryptoKeyTileState :=
    { rsN := 15, rsK := 7, rsD := 9, rsRadius := 4, rsObservedErr := 3,
      sdvcTotalAttrs := 6, sdvcDisclosedAttrs := 2, sdvcUndisclosedLeaked := 0,
      sdvcIssuerRoot := 9001, sdvcPresentedRoot := 9001,
      sdvcBoundHolderKey := 4242, sdvcPresentedHolderKey := 4242,
      sdvcValidEpoch := 17, sdvcPresentedEpoch := 17, sdvcExpiryEpoch := 24 }
  let ktValidDecent : KeyTileFabric.KeyhiveCgkaState :=
    { peerId := 3, revokedPeers := [7], delegationEdges := [(1, 2), (2, 3), (7, 8)],
      revClosureFuel := 3, parentCap := .admin, attenuationCap := .edit,
      grantedCap := .edit, requiredCap := .read, prevEpoch := 4, currEpoch := 5,
      revokedMemberRemoved := true, freshEntropyInjected := true,
      oldEpochKeyZeroized := true, retainedOldKeys := 0 }
  let ktValidOss : KeyTileFabric.RekorTileCheckpoint :=
    { leafDomainTag := 0, nodeDomainTag := 1, leafIdx := 515, oldTreeSize := 512,
      treeSize := 768, tileWidth := 256, tileIndex := 2,
      checkpointSizeA := 768, checkpointRootA := 887766,
      checkpointSizeB := 768, checkpointRootB := 887766,
      witnessSigs := 3, witnessQuorum := 2,
      slsaV11HashedRekordValid := true, artifactDigestMatch := true }
  let ktValidLearn : KeyTileFabric.AdaptiveMasterySession :=
    { guessP := 1, guessQ := 4, stakeNum := 1, stakeDen := 2,
      eValueNum := 25, eValueDen := 1, villeInvAlpha := 20,
      masteryNum := 96, masteryDen := 100, thresholdNum := 95, thresholdDen := 100,
      bugInjectionMutantKilled := true, groupAMasteryBps := 9620,
      groupBMasteryBps := 9510, maxEquityGapBps := 200 }
  let ktValidK6 : TrustedClosure.QedLeafInputs :=
    ⟨34, 34, 0, 0, 0, 0, 0, 12, 100, 1, 1⟩
  let ktBase : KeyTileFabric.KeyTileFabricBundle :=
    { os := ktValidOs, crypto := ktValidCrypto, decent := ktValidDecent,
      oss := ktValidOss, learn := ktValidLearn, kernel6 := ktValidK6 }
  let mkKeyTileV29Case := fun (name : String) (b : KeyTileFabric.KeyTileFabricBundle) =>
    let osOk := KeyTileFabric.osKeyTileAdmit b.os
    let cryptoOk := KeyTileFabric.cryptoKeyTileAdmit b.crypto
    let decentOk := KeyTileFabric.keyhiveCgkaAdmit b.decent
    let ossOk := KeyTileFabric.rekorTileAdmit b.oss
    let learnOk := KeyTileFabric.learningKeyTileAdmit b.learn
    let eqGap := KeyTileFabric.natAbsDiff b.learn.groupAMasteryBps b.learn.groupBMasteryBps
    let bundleOk := KeyTileFabric.keyTileFabricAdmit b
    "    {\n" ++
    "      \"name\": \"" ++ name ++ "\",\n" ++
    "      \"os_ok\": " ++ jsonBool osOk ++ ",\n" ++
    "      \"crypto_ok\": " ++ jsonBool cryptoOk ++ ",\n" ++
    "      \"decent_ok\": " ++ jsonBool decentOk ++ ",\n" ++
    "      \"oss_ok\": " ++ jsonBool ossOk ++ ",\n" ++
    "      \"learn_ok\": " ++ jsonBool learnOk ++ ",\n" ++
    "      \"equity_gap_bps\": " ++ toString eqGap ++ ",\n" ++
    "      \"bundle_ok\": " ++ jsonBool bundleOk ++ "\n" ++
    "    }"
  let keytileV29Cases := String.intercalate ",\n" [
    mkKeyTileV29Case "kt_accept_armv8_cswap_true" ktBase,
    mkKeyTileV29Case "kt_accept_tso_cswap_false" { ktBase with os := ktOsTsoNoSwap },
    mkKeyTileV29Case "kt_accept_riscv_amo_exact_bound"
      { ktBase with
        os := ktOsRiscv,
        crypto := { ktValidCrypto with rsObservedErr := 4 },
        learn := { ktValidLearn with groupBMasteryBps := 9420 } },
    mkKeyTileV29Case "kt_reject_os_missing_ppo_barrier"
      { ktBase with os := { ktValidOs with producerPpoBarrier := false } },
    mkKeyTileV29Case "kt_reject_crypto_rs_err_above_radius"
      { ktBase with crypto := { ktValidCrypto with rsObservedErr := 5 } },
    mkKeyTileV29Case "kt_reject_keyhive_transitive_revoked"
      { ktBase with decent := { ktValidDecent with peerId := 8 } },
    mkKeyTileV29Case "kt_reject_rekor_split_view_equivocation"
      { ktBase with oss := { ktValidOss with checkpointRootB := 999999 } },
    mkKeyTileV29Case "kt_reject_learning_equity_breach"
      { ktBase with learn := { ktValidLearn with groupBMasteryBps := 9000 } }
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

  let cpBaseOs : CoopProof.SandboxEnvelope :=
    { memOuterMiB := 4096, memInnerMiB := 2048, cpuOuterSec := 120, cpuInnerSec := 60,
      landlockRo := true, nnpEnabled := true, seccompBlockSocket := true,
      seccompBlockPtraceMount := true, hostWrites := 0 }
  let cpBaseVrf : CoopProof.VrfAuditReceipt :=
    { pNum := 1, pDen := 8, reward := 10, workCost := 6, slashStake := 54,
      domainTag := CoopProof.tagReceipt, commitRound := 2, revealRound := 5, digestBound := true }
  let cpBasePool : CoopProof.PoolSchedule :=
    { nEff := 25, tSerial := 3000, tPar := 600000, tOverhead := 15000,
      work1 := 600, work2 := 400, earned1 := 600, earned2 := 400, stakeFee := 5,
      isoWork := 1000, cacheHits := 250, taintedEntries := 0 }
  let cpBaseLearn : CoopProof.HandoffSocratic :=
    { verifiedBefore := 10, verifiedAfter := 14, capTier1 := 10, capTier2 := 25,
      routedCap := 25, isHardSubgoal := true, deadFailures := 8, recycledCount := 7,
      leachedCount := 1, toxicAdmitted := 0, learnerCommitRound := 1, revealRound := 4,
      mutantCaught := true, rawGain := 6, maxGain := 10 }
  let mkCoopProofV29Case := fun (name : String)
      (s : CoopProof.SandboxEnvelope) (a : CoopProof.VrfAuditReceipt)
      (p : CoopProof.PoolSchedule) (h : CoopProof.HandoffSocratic) =>
    let osOk := CoopProof.sandboxAdmit s
    let vrfOk := CoopProof.vrfAuditAdmit a
    let fasterOk := CoopProof.fasterThanSolo p
    let creditOk := CoopProof.creditConserved p
    let fedOk := CoopProof.fedCacheAdmit p
    let decentOk := CoopProof.decentralizedAdmit p
    let handoffOk := CoopProof.handoffAdmit h
    let socraticOk := CoopProof.socraticAdmit h
    let gain := CoopProof.socraticMasteryGain h
    let sybilSingle := CoopProof.sybilNetSingle p
    let sybilSplit := CoopProof.sybilNetSplit p
    let soloSc := CoopProof.soloScaled p
    let poolSc := CoopProof.poolScaled p
    let bundleOk := CoopProof.coopProofAdmit s a p h
    "    {\n" ++
    "      \"name\": \"" ++ name ++ "\",\n" ++
    "      \"os_ok\": " ++ jsonBool osOk ++ ",\n" ++
    "      \"vrf_ok\": " ++ jsonBool vrfOk ++ ",\n" ++
    "      \"faster_ok\": " ++ jsonBool fasterOk ++ ",\n" ++
    "      \"credit_ok\": " ++ jsonBool creditOk ++ ",\n" ++
    "      \"fed_ok\": " ++ jsonBool fedOk ++ ",\n" ++
    "      \"decent_ok\": " ++ jsonBool decentOk ++ ",\n" ++
    "      \"handoff_ok\": " ++ jsonBool handoffOk ++ ",\n" ++
    "      \"socratic_ok\": " ++ jsonBool socraticOk ++ ",\n" ++
    "      \"mastery_gain\": " ++ toString gain ++ ",\n" ++
    "      \"sybil_single\": " ++ toString sybilSingle ++ ",\n" ++
    "      \"sybil_split\": " ++ toString sybilSplit ++ ",\n" ++
    "      \"solo_scaled\": " ++ toString soloSc ++ ",\n" ++
    "      \"pool_scaled\": " ++ toString poolSc ++ ",\n" ++
    "      \"bundle_ok\": " ++ jsonBool bundleOk ++ "\n" ++
    "    }"
  let coopProofV29Cases := String.intercalate ",\n" [
    mkCoopProofV29Case "cp_accept_six_pillar_base" cpBaseOs cpBaseVrf cpBasePool cpBaseLearn,
    mkCoopProofV29Case "cp_accept_stacked_audit_tag"
      (CoopProof.stackEnvelope cpBaseOs 1024 30)
      { cpBaseVrf with domainTag := CoopProof.tagAudit }
      cpBasePool
      { cpBaseLearn with isHardSubgoal := false, routedCap := 10, rawGain := 25, maxGain := 10 },
    mkCoopProofV29Case "cp_accept_tight_vrf_n2_pool"
      { cpBaseOs with memOuterMiB := 1, memInnerMiB := 1, cpuOuterSec := 1, cpuInnerSec := 1 }
      { cpBaseVrf with pNum := 3, pDen := 32 }
      { cpBasePool with nEff := 2, tSerial := 0, tPar := 100, tOverhead := 49, cacheHits := 0 }
      { cpBaseLearn with deadFailures := 0, recycledCount := 0, leachedCount := 0 },
    mkCoopProofV29Case "cp_accept_large_pool_zero_leach"
      cpBaseOs
      { cpBaseVrf with pNum := 1, pDen := 50, reward := 20, workCost := 10, slashStake := 500 }
      { cpBasePool with nEff := 100, tOverhead := 45000, earned1 := 500, earned2 := 400, cacheHits := 1000 }
      { cpBaseLearn with deadFailures := 8, recycledCount := 8, leachedCount := 0 },
    mkCoopProofV29Case "cp_reject_os_socket_exfil"
      { cpBaseOs with seccompBlockSocket := false } cpBaseVrf cpBasePool cpBaseLearn,
    mkCoopProofV29Case "cp_reject_vrf_under_audit"
      cpBaseOs { cpBaseVrf with pNum := 1, pDen := 20 } cpBasePool cpBaseLearn,
    mkCoopProofV29Case "cp_reject_pool_kill_regime"
      cpBaseOs cpBaseVrf
      { cpBasePool with nEff := 10, tSerial := 200, tPar := 2000, tOverhead := 6500 }
      cpBaseLearn,
    mkCoopProofV29Case "cp_reject_socratic_precommit_peek"
      cpBaseOs cpBaseVrf cpBasePool
      { cpBaseLearn with learnerCommitRound := 4, revealRound := 4 }
  ]

  -- v2.9.0: Pillar 27 CertiTreeOS Six-Pillar Synthesis (12 cases: 6 accept + 6 reject)
  let ctA0 : CertiTreeOS.Tnum := ⟨4, 1⟩
  let ctB0 : CertiTreeOS.Tnum := ⟨2, 0⟩
  let ctRace0 : CertiTreeOS.TensorAccess :=
    { writeEpoch := 1, barrierEpoch := 2, readEpoch := 3,
      sharedTile := true, hasBarrierBetween := true, syncScopeMatches := true }
  let ctKem0 : CertiTreeOS.TreeKemCommit :=
    { nLeaves := 4, treeNodes := 7, epoch := 10, epochNext := 11,
      depth := 2, refreshedNodes := 3, oldSecret := 1001, newSecret := 2002,
      oldKeyErased := true, regrownZombies := 0, msgRejected := true,
      genBefore := 5, genAfter := 5, dhHighBitZero := true, dhNonZero := true }
  let ctBft0 : CertiTreeOS.AccountableBftCheck :=
    { f := 1, n := 4, q1 := 3, q2 := 3, unionSz := 4, interSz := 2 }
  let ctDa0 : CertiTreeOS.DaSamplingCheck :=
    { k := 4, total := 64, withheld := 25 }
  let ctEp0 : CertiTreeOS.EProcessStep :=
    { wealth := RatQ.mkQ 10 1, lam := RatQ.mkQ 1 2, p0 := RatQ.mkQ 1 2,
      passOutcome := true, kernelReceiptOk := true, thresholdInvAlpha := RatQ.mkQ 12 1 }
  let ctFade0 : CertiTreeOS.AdaptiveFadingCheck :=
    { noviceE10 := 0, expertE10 := 10, noviceS10 := 10, expertS10 := 0 }
  let ctTuf0 : CertiTreeOS.TufSlsaGate :=
    { tufSigs := 3, threshold := 2, prevVersion := 280, newVersion := 290,
      nowTs := 1700000000, expiresTs := 1700086400, slsaDigestMatch := true,
      smuggled := 0, forbiddenAxioms := 0, tier1Loc := 10, totalExVendorLoc := 400 }
  let ctK60 : TrustedClosure.QedLeafInputs :=
    ⟨39, 39, 0, 0, 0, 0, 0, 12, 100, 1, 1⟩
  let ctBase : CertiTreeOS.CertiTreeOSBundle :=
    { tnumWidth := 8, tnumA := ctA0, tnumB := ctB0,
      tensorRace := ctRace0, treeKem := ctKem0, bft := ctBft0,
      da := ctDa0, eproc := ctEp0, fading := ctFade0,
      tufSlsa := ctTuf0, kernel6 := ctK60 }
  let mkCertiTreeV29Case := fun (name : String) (b : CertiTreeOS.CertiTreeOSBundle) =>
    let sumT := CertiTreeOS.tnumAdd b.tnumWidth b.tnumA b.tnumB
    let osOk := CertiTreeOS.tnumValid b.tnumWidth b.tnumA &&
      CertiTreeOS.tnumValid b.tnumWidth b.tnumB &&
      CertiTreeOS.tensorRaceAdmit b.tensorRace
    let kemOk := CertiTreeOS.treeKemAdmit b.treeKem
    let bftOk := CertiTreeOS.accountableBftAdmit b.bft
    let daOk := CertiTreeOS.daSamplingAdmit b.da
    let epOk := CertiTreeOS.eProcessAdmit b.eproc
    let credit := CertiTreeOS.eProcessCredit b.eproc
    let fadeOk := CertiTreeOS.adaptiveFadingAdmit b.fading
    let tufOk := CertiTreeOS.tufSlsaAdmit b.tufSlsa
    let bundleOk := CertiTreeOS.certiTreeOSAdmit b
    "    {\n" ++
    "      \"name\": \"" ++ name ++ "\",\n" ++
    "      \"tnum_width\": " ++ toString b.tnumWidth ++ ",\n" ++
    "      \"tnum_a\": [" ++ toString b.tnumA.val ++ ", " ++ toString b.tnumA.mask ++ "],\n" ++
    "      \"tnum_b\": [" ++ toString b.tnumB.val ++ ", " ++ toString b.tnumB.mask ++ "],\n" ++
    "      \"tnum_sum\": [" ++ toString sumT.val ++ ", " ++ toString sumT.mask ++ "],\n" ++
    "      \"os_ok\": " ++ jsonBool osOk ++ ",\n" ++
    "      \"kem_ok\": " ++ jsonBool kemOk ++ ",\n" ++
    "      \"bft_ok\": " ++ jsonBool bftOk ++ ",\n" ++
    "      \"da_ok\": " ++ jsonBool daOk ++ ",\n" ++
    "      \"eproc_ok\": " ++ jsonBool epOk ++ ",\n" ++
    "      \"eproc_credit\": " ++ jsonRat credit ++ ",\n" ++
    "      \"fading_ok\": " ++ jsonBool fadeOk ++ ",\n" ++
    "      \"tuf_ok\": " ++ jsonBool tufOk ++ ",\n" ++
    "      \"bundle_ok\": " ++ jsonBool bundleOk ++ "\n" ++
    "    }"
  let certitreeV29Cases := String.intercalate ",\n" [
    mkCertiTreeV29Case "ct_accept_baseline_8bit" ctBase,
    mkCertiTreeV29Case "ct_accept_tnum_carry_16bit"
      { ctBase with tnumWidth := 16, tnumA := ⟨12, 3⟩, tnumB := ⟨5, 2⟩ },
    mkCertiTreeV29Case "ct_accept_unshared_tensor_tile"
      { ctBase with tensorRace := { ctRace0 with sharedTile := false, hasBarrierBetween := false } },
    mkCertiTreeV29Case "ct_accept_mls_accepted_msg_ratchet"
      { ctBase with treeKem := { ctKem0 with msgRejected := false, genBefore := 5, genAfter := 6 } },
    mkCertiTreeV29Case "ct_accept_bft_f2_da_k8"
      { ctBase with
          bft := { f := 2, n := 7, q1 := 5, q2 := 5, unionSz := 7, interSz := 3 },
          da := { k := 8, total := 256, withheld := 81 } },
    mkCertiTreeV29Case "ct_accept_eproc_fail_survives_ville"
      { ctBase with eproc := { ctEp0 with wealth := RatQ.mkQ 20 1, passOutcome := false } },
    mkCertiTreeV29Case "ct_reject_os_tnum_overlap"
      { ctBase with tnumA := ⟨3, 1⟩ },
    mkCertiTreeV29Case "ct_reject_crypto_zombie_regrowth"
      { ctBase with treeKem := { ctKem0 with regrownZombies := 1 } },
    mkCertiTreeV29Case "ct_reject_decent_bft_underquorum"
      { ctBase with bft := { ctBft0 with q1 := 2 } },
    mkCertiTreeV29Case "ct_reject_learning_unverified_receipt"
      { ctBase with eproc := { ctEp0 with kernelReceiptOk := false } },
    mkCertiTreeV29Case "ct_reject_teaching_static_policy"
      { ctBase with fading := { ctFade0 with expertS10 := 10 } },
    mkCertiTreeV29Case "ct_reject_oss_tuf_rollback"
      { ctBase with tufSlsa := { ctTuf0 with newVersion := 280 } }
  ]

  let plGateStr : ProofLedger.GateOutcome → String
    | .passed => "passed"
    | .failed => "failed"
    | .inconclusive => "inconclusive"
  let plModeStr : ProofLedger.VerifyApiMode → String
    | .classicalOnly => "classicalOnly"
    | .pqcOnly => "pqcOnly"
  let plAlgStr : ProofLedger.SigstoreAlg → String
    | .ecdsaP256 => "ecdsaP256"
    | .mlDsa65 => "mlDsa65"
    | .slhDsaShake128s => "slhDsaShake128s"
    | .hashMlDsaExternalMu => "hashMlDsaExternalMu"
  let plExecClean : ProofLedger.ExecBoundaryLedger :=
    { unpermittedImplementedBy := 0, unpermittedExtern := 0, unpermittedUnsafe := 0,
      unpermittedPartial := 0, unpermittedInitialize := 0 }
  let plRelBase : ProofLedger.QedLeafReleaseCase :=
    { envOk := true, allReqAcc := true, logicalAxiomsOk := true, execLedger := plExecClean,
      attrReject := false, disagree := false, advisorPassed := false }
  let plSigBase : ProofLedger.SigstorePqcLeaf :=
    { apiMode := .pqcOnly, alg := .mlDsa65, hashDigestBytes := 32, rawPiiBytes := 0,
      externalMuUsed := false }
  let plSpqrBase : ProofLedger.SpqrRatchetState :=
    { epoch := 5, chunksRequired := 4, chunksVerified := 4, transcriptBound := true,
      freshKdfMixed := true, classicalDhLeaked := true, stateStolenAtEpoch := 4,
      stolenRootKeyId := 101, activeRootKeyId := 202 }
  let plJoltBase : ProofLedger.JoltAtlasWitness :=
    { tableVal := 47, f1 := 5, g1 := 7, f2 := 3, g2 := 4, chunkK := 16,
      sumcheckG0 := 19, sumcheckG1 := 28, sumcheckClaim := 47,
      writeTs := 3, readTs := 7, noInterveningWrite := true, writtenVal := 47, readVal := 47,
      blindFoldMaskApplied := true, rawWitnessExposedBytes := 0 }
  let plOsBase : ProofLedger.ProtectedSandboxReceipt :=
    { preSpecDigest := 8801, postSpecDigest := 8801, noNewPrivs := true,
      landlockConfined := true, netBlocked := true, envSanitized := true }
  let plMerkBase : ProofLedger.MerkleCheckpointWitness :=
    { prevTreeSize := 64, currTreeSize := 96, witnessTotalN := 5, quorumK := 4,
      byzantineB := 1, sigsViewA := 4, sigsViewB := 4, prefixProofValid := true }
  let plDrillBase : ProofLedger.SpecAuditDrill :=
    { commitRound := 1, revealRound := 2, mutantKilled := true, rawGain := 15, maxGain := 20,
      advisorHintPass := false }
  let plK6Base : TrustedClosure.QedLeafInputs :=
    ⟨38, 38, 0, 0, 0, 0, 0, 12, 100, 1, 1⟩
  let plBase : ProofLedger.ProofLedgerBundle :=
    { release := plRelBase, sigstore := plSigBase, spqr := plSpqrBase, jolt := plJoltBase,
      sandbox := plOsBase, merkle := plMerkBase, drill := plDrillBase, kernel6 := plK6Base }
  let plSpqrStepped := ProofLedger.spqrStepHeal
    { plSpqrBase with epoch := 4, activeRootKeyId := 101 } 303
  let mkProofLedgerV29Case := fun (name : String) (b : ProofLedger.ProofLedgerBundle)
      (targetId axiomOwnerId : Nat) (permittedSuffix : Bool) =>
    let r := ProofLedger.proofLedgerEvalCase b
    let scopedOk := ProofLedger.scopedAxiomPatternMatches targetId axiomOwnerId permittedSuffix
    let el := b.release.execLedger
    "    {\n" ++
    "      \"name\": \"" ++ name ++ "\",\n" ++
    "      \"env_ok\": " ++ jsonBool b.release.envOk ++ ",\n" ++
    "      \"all_req_acc\": " ++ jsonBool b.release.allReqAcc ++ ",\n" ++
    "      \"logical_axioms_ok\": " ++ jsonBool b.release.logicalAxiomsOk ++ ",\n" ++
    "      \"exec_violations\": [" ++ toString el.unpermittedImplementedBy ++ ", " ++
      toString el.unpermittedExtern ++ ", " ++ toString el.unpermittedUnsafe ++ ", " ++
      toString el.unpermittedPartial ++ ", " ++ toString el.unpermittedInitialize ++ "],\n" ++
    "      \"attr_reject\": " ++ jsonBool b.release.attrReject ++ ",\n" ++
    "      \"disagree\": " ++ jsonBool b.release.disagree ++ ",\n" ++
    "      \"advisor_passed\": " ++ jsonBool b.release.advisorPassed ++ ",\n" ++
    "      \"target_id\": " ++ toString targetId ++ ",\n" ++
    "      \"axiom_owner_id\": " ++ toString axiomOwnerId ++ ",\n" ++
    "      \"permitted_suffix\": " ++ jsonBool permittedSuffix ++ ",\n" ++
    "      \"api_mode\": \"" ++ plModeStr b.sigstore.apiMode ++ "\",\n" ++
    "      \"alg\": \"" ++ plAlgStr b.sigstore.alg ++ "\",\n" ++
    "      \"hash_digest_bytes\": " ++ toString b.sigstore.hashDigestBytes ++ ",\n" ++
    "      \"raw_pii_bytes\": " ++ toString b.sigstore.rawPiiBytes ++ ",\n" ++
    "      \"external_mu_used\": " ++ jsonBool b.sigstore.externalMuUsed ++ ",\n" ++
    "      \"spqr_epoch\": " ++ toString b.spqr.epoch ++ ",\n" ++
    "      \"spqr_stolen_epoch\": " ++ toString b.spqr.stateStolenAtEpoch ++ ",\n" ++
    "      \"spqr_chunks_req\": " ++ toString b.spqr.chunksRequired ++ ",\n" ++
    "      \"spqr_chunks_ver\": " ++ toString b.spqr.chunksVerified ++ ",\n" ++
    "      \"spqr_transcript_bound\": " ++ jsonBool b.spqr.transcriptBound ++ ",\n" ++
    "      \"spqr_fresh_kdf\": " ++ jsonBool b.spqr.freshKdfMixed ++ ",\n" ++
    "      \"spqr_dh_leaked\": " ++ jsonBool b.spqr.classicalDhLeaked ++ ",\n" ++
    "      \"spqr_stolen_key\": " ++ toString b.spqr.stolenRootKeyId ++ ",\n" ++
    "      \"spqr_active_key\": " ++ toString b.spqr.activeRootKeyId ++ ",\n" ++
    "      \"jolt_table_val\": " ++ toString b.jolt.tableVal ++ ",\n" ++
    "      \"jolt_factors\": [" ++ toString b.jolt.f1 ++ ", " ++ toString b.jolt.g1 ++ ", " ++
      toString b.jolt.f2 ++ ", " ++ toString b.jolt.g2 ++ "],\n" ++
    "      \"jolt_chunk_k\": " ++ toString b.jolt.chunkK ++ ",\n" ++
    "      \"jolt_sumcheck\": [" ++ toString b.jolt.sumcheckG0 ++ ", " ++
      toString b.jolt.sumcheckG1 ++ ", " ++ toString b.jolt.sumcheckClaim ++ "],\n" ++
    "      \"jolt_ts\": [" ++ toString b.jolt.writeTs ++ ", " ++ toString b.jolt.readTs ++ "],\n" ++
    "      \"jolt_no_intervening\": " ++ jsonBool b.jolt.noInterveningWrite ++ ",\n" ++
    "      \"jolt_vals\": [" ++ toString b.jolt.writtenVal ++ ", " ++ toString b.jolt.readVal ++ "],\n" ++
    "      \"jolt_blindfold_mask\": " ++ jsonBool b.jolt.blindFoldMaskApplied ++ ",\n" ++
    "      \"jolt_exposed_bytes\": " ++ toString b.jolt.rawWitnessExposedBytes ++ ",\n" ++
    "      \"os_pre_digest\": " ++ toString b.sandbox.preSpecDigest ++ ",\n" ++
    "      \"os_post_digest\": " ++ toString b.sandbox.postSpecDigest ++ ",\n" ++
    "      \"os_flags\": [" ++ jsonBool b.sandbox.noNewPrivs ++ ", " ++
      jsonBool b.sandbox.landlockConfined ++ ", " ++ jsonBool b.sandbox.netBlocked ++ ", " ++
      jsonBool b.sandbox.envSanitized ++ "],\n" ++
    "      \"merkle_sizes\": [" ++ toString b.merkle.prevTreeSize ++ ", " ++
      toString b.merkle.currTreeSize ++ "],\n" ++
    "      \"merkle_quorum\": [" ++ toString b.merkle.witnessTotalN ++ ", " ++
      toString b.merkle.quorumK ++ ", " ++ toString b.merkle.byzantineB ++ ", " ++
      toString b.merkle.sigsViewA ++ "],\n" ++
    "      \"merkle_prefix_valid\": " ++ jsonBool b.merkle.prefixProofValid ++ ",\n" ++
    "      \"drill_rounds\": [" ++ toString b.drill.commitRound ++ ", " ++
      toString b.drill.revealRound ++ "],\n" ++
    "      \"drill_mutant_killed\": " ++ jsonBool b.drill.mutantKilled ++ ",\n" ++
    "      \"drill_gains\": [" ++ toString b.drill.rawGain ++ ", " ++
      toString b.drill.maxGain ++ "],\n" ++
    "      \"k6_inputs\": [" ++ toString b.kernel6.targetThms ++ ", " ++
      toString b.kernel6.checkedThms ++ ", " ++ toString b.kernel6.missingThms ++ ", " ++
      toString b.kernel6.axiomStubs ++ ", " ++ toString b.kernel6.incompleteCount ++ ", " ++
      toString b.kernel6.forbiddenAxioms ++ ", " ++ toString b.kernel6.smuggledCount ++ ", " ++
      toString b.kernel6.betaKernelNum ++ ", " ++ toString b.kernel6.betaKernelDen ++ ", " ++
      toString b.kernel6.betaCapNum ++ ", " ++ toString b.kernel6.betaCapDen ++ "],\n" ++
    "      \"gate_outcome\": \"" ++ plGateStr r.gateOutcome ++ "\",\n" ++
    "      \"qedleaf_passed\": " ++ jsonBool r.qedleafPassed ++ ",\n" ++
    "      \"scoped_match\": " ++ jsonBool scopedOk ++ ",\n" ++
    "      \"sigstore_ok\": " ++ jsonBool r.sigstoreOk ++ ",\n" ++
    "      \"spqr_ok\": " ++ jsonBool r.spqrOk ++ ",\n" ++
    "      \"jolt_ok\": " ++ jsonBool r.joltOk ++ ",\n" ++
    "      \"os_ok\": " ++ jsonBool r.osOk ++ ",\n" ++
    "      \"merkle_ok\": " ++ jsonBool r.merkleOk ++ ",\n" ++
    "      \"teaching_ok\": " ++ jsonBool r.teachingOk ++ ",\n" ++
    "      \"kernel6_ok\": " ++ jsonBool r.kernel6Ok ++ ",\n" ++
    "      \"mastery_gain\": " ++ toString r.masteryGain ++ ",\n" ++
    "      \"bundle_ok\": " ++ jsonBool r.bundleOk ++ "\n" ++
    "    }"
  let proofLedgerV29Cases := String.intercalate ",\n" [
    mkProofLedgerV29Case "pl_accept_01_baseline_mldsa65" plBase 7 7 true,
    mkProofLedgerV29Case "pl_accept_02_sigstore_slhdsa"
      ({ plBase with sigstore := { plSigBase with alg := .slhDsaShake128s } }) 7 7 true,
    mkProofLedgerV29Case "pl_accept_03_sigstore_classical_ecdsa"
      ({ plBase with sigstore := { plSigBase with apiMode := .classicalOnly, alg := .ecdsaP256 } }) 9 9 true,
    mkProofLedgerV29Case "pl_accept_04_advisor_true_still_passes"
      ({ plBase with release := { plRelBase with advisorPassed := true }, drill := { plDrillBase with advisorHintPass := true } }) 3 3 true,
    mkProofLedgerV29Case "pl_accept_05_spqr_quantum_dh_leaked"
      ({ plBase with spqr := { plSpqrBase with epoch := 9, stateStolenAtEpoch := 8, chunksRequired := 8, chunksVerified := 8, classicalDhLeaked := true } }) 5 5 true,
    mkProofLedgerV29Case "pl_accept_06_spqr_oververified_chunks"
      ({ plBase with spqr := { plSpqrBase with classicalDhLeaked := false, chunksRequired := 4, chunksVerified := 6 } }) 5 5 true,
    mkProofLedgerV29Case "pl_accept_07_spqr_step_heal_transition"
      ({ plBase with spqr := plSpqrStepped }) 11 11 true,
    mkProofLedgerV29Case "pl_accept_08_jolt_min_chunk_k4"
      ({ plBase with jolt := { plJoltBase with chunkK := 4 } }) 12 12 true,
    mkProofLedgerV29Case "pl_accept_09_jolt_negative_signed_decomp"
      ({ plBase with jolt := { plJoltBase with tableVal := -57, f1 := -7, g1 := 6, f2 := 5, g2 := -3, sumcheckG0 := -80, sumcheckG1 := 23, sumcheckClaim := -57, writtenVal := -57, readVal := -57 } }) 13 13 true,
    mkProofLedgerV29Case "pl_accept_10_jolt_zero_sumcheck"
      ({ plBase with jolt := { plJoltBase with tableVal := 0, f1 := 0, g1 := 11, f2 := 0, g2 := -4, sumcheckG0 := -12, sumcheckG1 := 12, sumcheckClaim := 0, writtenVal := 0, readVal := 0 } }) 14 14 true,
    mkProofLedgerV29Case "pl_accept_11_os_large_spec_digest"
      ({ plBase with sandbox := { plOsBase with preSpecDigest := 999991, postSpecDigest := 999991 } }) 15 15 true,
    mkProofLedgerV29Case "pl_accept_12_merkle_equal_tree_size"
      ({ plBase with merkle := { plMerkBase with prevTreeSize := 64, currTreeSize := 64, witnessTotalN := 3, quorumK := 2, byzantineB := 0, sigsViewA := 2, sigsViewB := 2 } }) 16 16 true,
    mkProofLedgerV29Case "pl_accept_13_merkle_large_quorum_7of10"
      ({ plBase with merkle := { plMerkBase with prevTreeSize := 100, currTreeSize := 250, witnessTotalN := 10, quorumK := 7, byzantineB := 3, sigsViewA := 8, sigsViewB := 7 } }) 17 17 true,
    mkProofLedgerV29Case "pl_accept_14_teaching_gain_clamped_to_max"
      ({ plBase with drill := { plDrillBase with rawGain := 40, maxGain := 20 } }) 18 18 true,
    mkProofLedgerV29Case "pl_accept_15_teaching_gain_boundary_one"
      ({ plBase with drill := { plDrillBase with commitRound := 0, revealRound := 1, rawGain := 1, maxGain := 1 } }) 19 19 true,
    mkProofLedgerV29Case "pl_accept_16_kernel6_tight_beta_cap"
      ({ plBase with kernel6 := ⟨64, 64, 0, 0, 0, 0, 0, 5, 100, 1, 20⟩ }) 20 20 true,
    mkProofLedgerV29Case "pl_reject_01_qedleaf_exec_implemented_by"
      ({ plBase with release := { plRelBase with execLedger := { plExecClean with unpermittedImplementedBy := 1 }, attrReject := true, advisorPassed := true } }) 7 8 true,
    mkProofLedgerV29Case "pl_reject_02_qedleaf_exec_extern_inconclusive"
      ({ plBase with release := { plRelBase with execLedger := { plExecClean with unpermittedExtern := 1 }, attrReject := false } }) 7 7 false,
    mkProofLedgerV29Case "pl_reject_03_qedleaf_exec_initialize"
      ({ plBase with release := { plRelBase with execLedger := { plExecClean with unpermittedInitialize := 1 }, attrReject := true } }) 7 99 true,
    mkProofLedgerV29Case "pl_reject_04_qedleaf_disagreement_blocks"
      ({ plBase with release := { plRelBase with disagree := true, attrReject := false } }) 7 7 true,
    mkProofLedgerV29Case "pl_reject_05_qedleaf_env_fail_inconclusive"
      ({ plBase with release := { plRelBase with envOk := false, attrReject := true } }) 7 7 true,
    mkProofLedgerV29Case "pl_reject_06_sigstore_pqc_classical_downgrade"
      ({ plBase with sigstore := { plSigBase with apiMode := .pqcOnly, alg := .ecdsaP256 } }) 7 7 true,
    mkProofLedgerV29Case "pl_reject_07_sigstore_hash_mldsa_external_mu"
      ({ plBase with sigstore := { plSigBase with apiMode := .pqcOnly, alg := .hashMlDsaExternalMu, externalMuUsed := true } }) 7 7 true,
    mkProofLedgerV29Case "pl_reject_08_sigstore_raw_pii_leak"
      ({ plBase with sigstore := { plSigBase with rawPiiBytes := 12 } }) 7 7 true,
    mkProofLedgerV29Case "pl_reject_09_spqr_partial_chunks"
      ({ plBase with spqr := { plSpqrBase with chunksVerified := 3 } }) 7 7 true,
    mkProofLedgerV29Case "pl_reject_10_spqr_stolen_root_reuse"
      ({ plBase with spqr := { plSpqrBase with activeRootKeyId := 101 } }) 7 7 true,
    mkProofLedgerV29Case "pl_reject_11_jolt_cheated_sumcheck"
      ({ plBase with jolt := { plJoltBase with sumcheckG1 := 29 } }) 7 7 true,
    mkProofLedgerV29Case "pl_reject_12_jolt_stale_tensor_read"
      ({ plBase with jolt := { plJoltBase with writeTs := 7, readTs := 7 } }) 7 7 true,
    mkProofLedgerV29Case "pl_reject_13_jolt_blindfold_witness_leak"
      ({ plBase with jolt := { plJoltBase with rawWitnessExposedBytes := 8 } }) 7 7 true,
    mkProofLedgerV29Case "pl_reject_14_os_spec_tamper"
      ({ plBase with sandbox := { plOsBase with postSpecDigest := 8802 } }) 7 7 true,
    mkProofLedgerV29Case "pl_reject_15_merkle_tree_rollback"
      ({ plBase with merkle := { plMerkBase with currTreeSize := 63 } }) 7 7 true,
    mkProofLedgerV29Case "pl_reject_16_teaching_reveal_before_commit"
      ({ plBase with drill := { plDrillBase with commitRound := 2, revealRound := 2, advisorHintPass := true } }) 7 7 true
  ]

  let vsVfOk : VeriStack.VeriFenceState :=
    { untrustedIdx := 1029, indexMask := 255, arrayBound := 256, maskedIdx := 5,
      phtFenceInserted := true, stlStoreBypassed := true, stlFenceInserted := true,
      secretTaintLeaked := false }
  let vsSh1 : VeriStack.LaTsecShare :=
    { signerId := 1, lhsMod := 37, rhsMod := 20, modulus := 17, zVec := [3, -2, 1], shareL1Bound := 8 }
  let vsSh2 : VeriStack.LaTsecShare :=
    { signerId := 2, lhsMod := 41, rhsMod := 7, modulus := 17, zVec := [-1, 4, -2], shareL1Bound := 8 }
  let vsLaOk : VeriStack.LaTsecSession :=
    { threshold := 2, modulus := 17, shareL1Bound := 8, aggL1Bound := 12, shares := [vsSh1, vsSh2] }
  let vsSpComp : VeriStack.SpqrState :=
    { pqxdhBound := true, epoch := 4, chainKeyId := 10, prevKeyVal := 99,
      compromised := true, lastHealEpoch := 0, pqChunkCount := 2, pqChunkTarget := 4 }
  let vsSpHealed := VeriStack.spqrStep vsSpComp ⟨true, true, true, 11⟩
  let vsJoltOk : VeriStack.JoltAtlasProof :=
    { primeP := 17, claimedSum := 14, c0 := 4, c1 := 3, c2 := 3,
      qMax := 15, qInput := 9, lookupOut := 9,
      tableChunk := 64, numVars := 16, chunks := 4, memBudget := 80 }
  let vsCrdtOk : VeriStack.CertifiedCrdtUpdate :=
    { localState := ⟨5, 3⟩, remoteDelta := ⟨2, 4⟩, mergedState := ⟨7, 12⟩,
      prevEpoch := 3, causalEpoch := 4, latsec := vsLaOk }
  let vsTeachOk : VeriStack.SbdAlfSession :=
    { gammaAlpha := 2, gammaBeta := 5, elapsedDt := 3, lapseWeight := 1,
      commitRound := 1, revealRound := 2, peekCount := 0,
      independentSolve := true, rawGain := 18, maxGain := 25 }
  let vsRelOk : VeriStack.QedLeafRelease :=
    { forbiddenAxioms := 0, smuggledDefs := 0, specDriftCount := 0,
      uncaughtMutants := 0, tcbBps := 420,
      kernel6 := ⟨34, 34, 0, 0, 0, 0, 0, 12, 100, 1, 1⟩ }
  let vsBase : VeriStack.VeriStackBundle :=
    { verifence := vsVfOk, latsec := vsLaOk, spqr := vsSpHealed,
      jolt := vsJoltOk, crdt := vsCrdtOk, teaching := vsTeachOk, release := vsRelOk }
  let mkVeriStackV29Case := fun (name : String) (b : VeriStack.VeriStackBundle) =>
    let vfOk := VeriStack.verifenceAdmit b.verifence
    let laOk := VeriStack.latsecAdmit b.latsec
    let spOk := VeriStack.spqrAdmit b.spqr
    let joOk := VeriStack.joltAtlasAdmit b.jolt
    let crOk := VeriStack.semidirectCrdtAdmit b.crdt
    let teOk := VeriStack.teachingSbdAlfAdmit b.teaching
    let reOk := VeriStack.qedLeafReleaseAdmit b.release
    let credit := VeriStack.alfMasteryCredit b.teaching
    let bundleOk := VeriStack.veristackAdmit b
    "    {\n" ++
    "      \"name\": \"" ++ name ++ "\",\n" ++
    "      \"verifence_ok\": " ++ jsonBool vfOk ++ ",\n" ++
    "      \"latsec_ok\": " ++ jsonBool laOk ++ ",\n" ++
    "      \"spqr_ok\": " ++ jsonBool spOk ++ ",\n" ++
    "      \"jolt_ok\": " ++ jsonBool joOk ++ ",\n" ++
    "      \"crdt_ok\": " ++ jsonBool crOk ++ ",\n" ++
    "      \"teaching_ok\": " ++ jsonBool teOk ++ ",\n" ++
    "      \"release_ok\": " ++ jsonBool reOk ++ ",\n" ++
    "      \"alf_credit\": " ++ toString credit ++ ",\n" ++
    "      \"bundle_ok\": " ++ jsonBool bundleOk ++ "\n" ++
    "    }"
  let veristackV29Cases := String.intercalate ",\n" [
    mkVeriStackV29Case "vs_accept_full_bundle" vsBase,
    mkVeriStackV29Case "vs_accept_stl_clean_relu_neg"
      { vsBase with
        verifence := { vsVfOk with stlStoreBypassed := false, stlFenceInserted := false },
        jolt := { vsJoltOk with qInput := -7, lookupOut := 0 },
        teaching := { vsTeachOk with rawGain := 30, maxGain := 25 },
        release := { vsRelOk with tcbBps := 500 } },
    mkVeriStackV29Case "vs_reject_verifence_skip_stl"
      { vsBase with verifence := { vsVfOk with stlFenceInserted := false } },
    mkVeriStackV29Case "vs_reject_latsec_l1_exceeded"
      { vsBase with latsec := { vsLaOk with shares := [{ vsSh1 with zVec := [10, 0, 0] }, vsSh2] } },
    mkVeriStackV29Case "vs_reject_spqr_unhealed_compromise"
      { vsBase with spqr := vsSpComp },
    mkVeriStackV29Case "vs_reject_jolt_sumcheck_mismatch"
      { vsBase with jolt := { vsJoltOk with claimedSum := 13 } },
    mkVeriStackV29Case "vs_reject_crdt_state_tamper"
      { vsBase with crdt := { vsCrdtOk with mergedState := ⟨8, 12⟩ } },
    mkVeriStackV29Case "vs_reject_teaching_peek_credit_zero"
      { vsBase with teaching := { vsTeachOk with peekCount := 1 } },
    mkVeriStackV29Case "vs_reject_qedleaf_tcb_over_500bps"
      { vsBase with release := { vsRelOk with tcbBps := 501 } }
  ]

  let veValidOs : VeriEpoch.RealmWasiState :=
    { rimMatches := true, remChainValid := true, debugDisabled := true, hostAliasCount := 0,
      wasiParent := 0x00FF, wasiRequested := 0x000F, wasiGranted := 0x000F, ambientFdCount := 0 }
  let veValidCrypto : VeriEpoch.MlsEpochState :=
    { groupLeaves := 8, senderLeaf := 1, prevEpoch := 4, nextEpoch := 5, msgEpoch := 5,
      treeHashBound := true, pqHybridKdf := true, oldKeysZeroized := true,
      compromisedBefore := 0, healedLeaves := 0, compromisedAfter := 0, rootSecretRotated := true }
  let veHealedCrypto : VeriEpoch.MlsEpochState :=
    { veValidCrypto with compromisedBefore := 6, healedLeaves := 6, compromisedAfter := 0, rootSecretRotated := true }
  let veValidDec : VeriEpoch.C2spPeerDasState :=
    { witnessCount := 7, byzantineBound := 2, quorumThreshold := 5, cosigCount := 5,
      leafPrefix := 0, nodePrefix := 1, prevTreeSize := 10, nextTreeSize := 12,
      consistencyValid := true, dasDataCols := 64, dasWithheldCols := 16,
      dasSamples := 16, dasMinSamples := 16 }
  let veValidK6 : TrustedClosure.QedLeafInputs :=
    ⟨52, 52, 0, 0, 0, 0, 0, 120, 4000, 1, 20⟩
  let veValidOss : VeriEpoch.SlsaKernel6State :=
    VeriEpoch.slsaStateOfQedLeaf true true true veValidK6
  let veValidLearn : VeriEpoch.RlvrEProcessState :=
    { verifierBacked := true, mutantKilled := true, kernel6Clean := true,
      scale := 1000000, invAlpha := 20, wealthPrev := 10000000, rawEValue := 5000000 }
  let veValidTeach : VeriEpoch.TeachingZpdState :=
    { dagAcyclic := true, prereqMask := 7, masteredMask := 7,
      learnerTheta := 500, itemDifficulty := 510, zpdHalfWidth := 50,
      mutantRepaired := true, answerNotLeaked := true }
  let veBase : VeriEpoch.VeriEpochBundle :=
    { os := veValidOs, crypto := veValidCrypto, decentralized := veValidDec,
      openSource := veValidOss, learning := veValidLearn, teaching := veValidTeach }
  let mkVeriEpochV29Case := fun (name : String) (b : VeriEpoch.VeriEpochBundle) =>
    let osOk := VeriEpoch.realmWasiAdmit b.os
    let cryOk := VeriEpoch.mlsEpochAdmit b.crypto
    let decOk := VeriEpoch.c2spPeerDasAdmit b.decentralized
    let ossOk := VeriEpoch.slsaKernel6Admit b.openSource
    let learnOk := VeriEpoch.rlvrEProcessAdmit b.learning
    let teachOk := VeriEpoch.teachingZpdAdmit b.teaching
    let wasiAtt := VeriEpoch.wasiCapAttenuate b.os.wasiParent b.os.wasiRequested
    let qOv := VeriEpoch.quorumOverlap b.decentralized.cosigCount b.decentralized.cosigCount b.decentralized.witnessCount
    let effE := VeriEpoch.effectiveEValue b.learning
    let wNext := VeriEpoch.rlvrWealthNext b.learning
    let missP := VeriEpoch.missingPrereqMask b.teaching
    let bundleOk := VeriEpoch.veriEpochAdmit b
    "    {\n" ++
    "      \"name\": \"" ++ name ++ "\",\n" ++
    "      \"os_ok\": " ++ jsonBool osOk ++ ",\n" ++
    "      \"crypto_ok\": " ++ jsonBool cryOk ++ ",\n" ++
    "      \"dec_ok\": " ++ jsonBool decOk ++ ",\n" ++
    "      \"oss_ok\": " ++ jsonBool ossOk ++ ",\n" ++
    "      \"learn_ok\": " ++ jsonBool learnOk ++ ",\n" ++
    "      \"teach_ok\": " ++ jsonBool teachOk ++ ",\n" ++
    "      \"wasi_attenuated\": " ++ toString wasiAtt ++ ",\n" ++
    "      \"quorum_overlap\": " ++ toString qOv ++ ",\n" ++
    "      \"effective_e\": " ++ toString effE ++ ",\n" ++
    "      \"wealth_next\": " ++ toString wNext ++ ",\n" ++
    "      \"missing_prereq\": " ++ toString missP ++ ",\n" ++
    "      \"bundle_ok\": " ++ jsonBool bundleOk ++ "\n" ++
    "    }"
  let veriEpochV29Cases := String.intercalate ",\n" [
    mkVeriEpochV29Case "ve_accept_nominal_six_pillar" veBase,
    mkVeriEpochV29Case "ve_accept_pcs_healed_and_32_das"
      { veBase with crypto := veHealedCrypto, decentralized := { veValidDec with dasSamples := 32 } },
    mkVeriEpochV29Case "ve_reject_m01_realm_debug_enabled"
      { veBase with os := { veValidOs with debugDisabled := false } },
    mkVeriEpochV29Case "ve_reject_m02_wasi_cap_amplify"
      { veBase with os := { veValidOs with wasiParent := 0x000F, wasiRequested := 0x0003, wasiGranted := 0x000F } },
    mkVeriEpochV29Case "ve_reject_m03_rlvr_unkilled_mutant"
      { veBase with learning := { veValidLearn with mutantKilled := false } },
    mkVeriEpochV29Case "ve_reject_m04_mls_stale_epoch"
      { veBase with crypto := { veValidCrypto with msgEpoch := 4 } },
    mkVeriEpochV29Case "ve_reject_m05_mls_unrotated_pcs"
      { veBase with crypto := { veHealedCrypto with rootSecretRotated := false } },
    mkVeriEpochV29Case "ve_reject_m06_rfc6962_prefix_collision"
      { veBase with decentralized := { veValidDec with nodePrefix := 0 } },
    mkVeriEpochV29Case "ve_reject_m07_c2sp_underquorum"
      { veBase with decentralized := { veValidDec with witnessCount := 4, byzantineBound := 1, quorumThreshold := 2, cosigCount := 2 } },
    mkVeriEpochV29Case "ve_reject_m08_peerdas_undersampled"
      { veBase with decentralized := { veValidDec with dasSamples := 8 } },
    mkVeriEpochV29Case "ve_reject_m09_slsa_smuggled_k6"
      { veBase with openSource := { veValidOss with smuggledOutsideTier1 := 1 } },
    mkVeriEpochV29Case "ve_reject_m10_teaching_missing_prereq"
      { veBase with teaching := { veValidTeach with masteredMask := 3 } }
  ]

  -- Pillar 27: Wave87Canon (16 cases: 4 per Wave 87 pillar; 8 accept + 8 reject)
  let w87VfFig2 := Wave87Canon.evalVeriFenceCase Wave87Canon.fig2Prog true
  let w87VfMixed := Wave87Canon.evalVeriFenceCase Wave87Canon.mixedPhtStlProg true
  let w87VfUninit := Wave87Canon.evalVeriFenceCase [.condBranch 1, .uninitRead] true
  let w87VfUnfenced := Wave87Canon.evalVeriFenceCase [.stackStore .scalar .ptr] false
  let w87Lat3 := Wave87Canon.evaluateLatsecSession Wave87Canon.witnessHonestSession
  let w87MatA2 : Wave87Canon.MatZ := [[3, 1], [2, 5]]
  let w87P1 := Wave87Canon.mkHonestPartial 1 1 w87MatA2 2 [1, 2] [3, -1]
  let w87P2 := Wave87Canon.mkHonestPartial 2 (-1) w87MatA2 2 [2, -1] [-1, 2]
  let w87Sess2 : Wave87Canon.LatsecSession :=
    { q := 97, b1 := 20, dim := 2, c := 2, matA := w87MatA2,
      pk := Wave87Canon.witnessPk1, altPk := Wave87Canon.witnessPk2,
      msg := Wave87Canon.witnessMsg, commitList := Wave87Canon.witnessB,
      claimedTranscript := Wave87Canon.frost2BindingTranscript
        Wave87Canon.witnessPk1 Wave87Canon.witnessMsg Wave87Canon.witnessB,
      partials := [w87P1, w87P2] }
  let w87Lat2 := Wave87Canon.evaluateLatsecSession w87Sess2
  let w87LatForged := Wave87Canon.evaluateLatsecSession
    { w87Sess2 with partials := [Wave87Canon.witnessForgedPartial, w87P2] }
  let w87LatOmitPk := Wave87Canon.evaluateLatsecSession
    { Wave87Canon.witnessHonestSession with
      claimedTranscript := Wave87Canon.mutatedOmitPkTranscript
        Wave87Canon.witnessMsg Wave87Canon.witnessB }
  let w87SbdSt : Wave87Canon.SbdState :=
    { s := Wave87Canon.PedQ.ofNat 5, b := Wave87Canon.PedQ.fromFrac 1 4, d := Wave87Canon.PedQ.ofNat 3 }
  let w87Age := Wave87Canon.PedQ.fromFrac 3 2
  let w87Surp := Wave87Canon.PedQ.fromFrac 2 5
  let w87W4 := Wave87Canon.PedQ.fromFrac 9 25
  let w87W5 := Wave87Canon.PedQ.ofNat 4
  let w87SbdPass := Wave87Canon.sbdStep w87SbdSt 3 w87Age w87Surp w87W4 w87W5
  let w87SbdLapse := Wave87Canon.sbdStep w87SbdSt 1 w87Age w87Surp w87W4 w87W5
  let w87LeitnerOk := Wave87Canon.leitnerAdmit (Wave87Canon.PedQ.fromFrac 1 5) (Wave87Canon.PedQ.fromFrac 1 2)
  let w87LeitnerSuper := Wave87Canon.leitnerAdmit (Wave87Canon.PedQ.fromFrac 3 2) Wave87Canon.PedQ.one
  let w87LeitnerSuperUtil := Wave87Canon.leitnerUtil (Wave87Canon.PedQ.fromFrac 3 2) Wave87Canon.PedQ.one
  let w87CrmSamples : List Wave87Canon.CrmSample :=
    [ { piNew := Wave87Canon.PedQ.fromFrac 3 4, piLog := Wave87Canon.PedQ.fromFrac 1 2, reward := Wave87Canon.PedQ.fromFrac 4 5 }
    , { piNew := Wave87Canon.PedQ.fromFrac 9 10, piLog := Wave87Canon.PedQ.fromFrac 1 5, reward := Wave87Canon.PedQ.fromFrac 7 10 } ]
  let w87CrmIps := Wave87Canon.crmIpsMean (Wave87Canon.PedQ.ofNat 2) w87CrmSamples
  let w87CrmOk := Wave87Canon.crmAdmitPolicy w87CrmIps (Wave87Canon.PedQ.fromFrac 1 10) Wave87Canon.PedQ.one
  let w87CrmLowOk := Wave87Canon.crmAdmitPolicy (Wave87Canon.PedQ.fromFrac 4 5) (Wave87Canon.PedQ.fromFrac 1 5) (Wave87Canon.PedQ.fromFrac 7 10)
  let w87CrmLowLcb := Wave87Canon.crmLcb (Wave87Canon.PedQ.fromFrac 4 5) (Wave87Canon.PedQ.fromFrac 1 5)
  let w87LearnPassOk :=
    Wave87Canon.sbdStepValid w87SbdSt 3 w87Age w87Surp w87W4 w87W5 &&
    Wave87Canon.PedQ.ltB w87SbdSt.s w87SbdPass.s && w87LeitnerOk && w87CrmOk
  let w87LearnLapseOk :=
    Wave87Canon.sbdStepValid w87SbdSt 1 w87Age w87Surp w87W4 w87W5 &&
    Wave87Canon.PedQ.ltB w87SbdLapse.s w87SbdSt.s &&
    Wave87Canon.PedQ.ltB w87SbdSt.d w87SbdLapse.d && w87LeitnerOk && w87CrmOk
  let w87Crdt17A := (Wave87Canon.deliverAllOps Wave87Canon.addMultOps Wave87Canon.paperCycleInit
    (Wave87Canon.paperCycleTraceA ++ Wave87Canon.paperCycleTraceB)).state
  let w87Crdt17B := (Wave87Canon.deliverAllOps Wave87Canon.addMultOps Wave87Canon.paperCycleInit
    (Wave87Canon.paperCycleTraceB ++ Wave87Canon.paperCycleTraceA)).state
  let w87Crdt17Ok := Wave87Canon.intEqB w87Crdt17A w87Crdt17B
  let w87SlackA := Wave87Canon.deliverAllOps Wave87Canon.higherOrderMapOps Wave87Canon.slackInitState
    [Wave87Canon.slackOpA, Wave87Canon.slackOpB]
  let w87SlackB := Wave87Canon.deliverAllOps Wave87Canon.higherOrderMapOps Wave87Canon.slackInitState
    [Wave87Canon.slackOpB, Wave87Canon.slackOpA]
  let w87AwA := Wave87Canon.deliverAllOps Wave87Canon.addWinsOps
    (Wave87Canon.initSemidirectState Wave87Canon.addWinsOps Wave87Canon.tokEmpty 2)
    [.op1 (Wave87Canon.mkRemOp 7) [0, 1], .op2 { elem := 7, tag := 1 } [1, 0]]
  let w87AwB := Wave87Canon.deliverAllOps Wave87Canon.addWinsOps
    (Wave87Canon.initSemidirectState Wave87Canon.addWinsOps Wave87Canon.tokEmpty 2)
    [.op2 { elem := 7, tag := 1 } [1, 0], .op1 (Wave87Canon.mkRemOp 7) [0, 1]]
  let w87SlackAwOk :=
    Wave87Canon.homapHasUser Wave87Canon.chMemes Wave87Canon.uDave w87SlackA.state &&
    Wave87Canon.homapHasUser Wave87Canon.chMemes Wave87Canon.uDave w87SlackB.state &&
    Wave87Canon.addWinsContains 7 w87AwA.state &&
    Wave87Canon.addWinsContains 7 w87AwB.state
  let w87RawA := Wave87Canon.addMultOps.eff1 4 (Wave87Canon.addMultOps.eff2 3
    (Wave87Canon.addMultOps.eff1 1 (Wave87Canon.addMultOps.eff2 2 1)))
  let w87RawB := Wave87Canon.addMultOps.eff1 1 (Wave87Canon.addMultOps.eff2 2
    (Wave87Canon.addMultOps.eff1 4 (Wave87Canon.addMultOps.eff2 3 1)))
  let w87RawHomapOk :=
    Wave87Canon.homapHasUser Wave87Canon.chMemes Wave87Canon.uDave
      (Wave87Canon.higherOrderMapOps.eff1 (Wave87Canon.mkMapApplyOp Wave87Canon.chMemes Wave87Canon.uAlice)
        (Wave87Canon.higherOrderMapOps.eff2 Wave87Canon.uDave Wave87Canon.slackInitMap))
  let mkWave87V29Case := fun (name pillar : String) (osOk cryptoOk learnOk crdtOk : Bool) (metric : Int) =>
    let bundleOk := Wave87Canon.wave87BundleAdmit osOk cryptoOk learnOk crdtOk
    "    {\n" ++
    "      \"name\": \"" ++ name ++ "\",\n" ++
    "      \"pillar\": \"" ++ pillar ++ "\",\n" ++
    "      \"os_ok\": " ++ jsonBool osOk ++ ",\n" ++
    "      \"crypto_ok\": " ++ jsonBool cryptoOk ++ ",\n" ++
    "      \"learning_ok\": " ++ jsonBool learnOk ++ ",\n" ++
    "      \"crdt_ok\": " ++ jsonBool crdtOk ++ ",\n" ++
    "      \"metric\": " ++ toString metric ++ ",\n" ++
    "      \"bundle_ok\": " ++ jsonBool bundleOk ++ "\n" ++
    "    }"
  let wave87V29Cases := String.intercalate ",\n" [
    mkWave87V29Case "w87_os_accept_fig2" "os_verifence" w87VfFig2.accept w87Lat3.accept w87LearnPassOk w87Crdt17Ok (Int.ofNat w87VfFig2.verifenceFences),
    mkWave87V29Case "w87_os_accept_mixed_pht_stl" "os_verifence" w87VfMixed.accept w87Lat3.accept w87LearnPassOk w87Crdt17Ok (Int.ofNat w87VfMixed.verifenceFences),
    mkWave87V29Case "w87_os_reject_uninit_read" "os_verifence" w87VfUninit.accept w87Lat3.accept w87LearnPassOk w87Crdt17Ok (Int.ofNat w87VfUninit.verifenceFences),
    mkWave87V29Case "w87_os_reject_unfenced_stl" "os_verifence" w87VfUnfenced.accept w87Lat3.accept w87LearnPassOk w87Crdt17Ok (Int.ofNat w87VfUnfenced.stlBypassCount),
    mkWave87V29Case "w87_crypto_accept_honest_3party" "crypto_latsec_frost2" w87VfFig2.accept w87Lat3.accept w87LearnPassOk w87Crdt17Ok (Int.ofNat w87Lat3.cheaters.length),
    mkWave87V29Case "w87_crypto_accept_two_party_sec" "crypto_latsec_frost2" w87VfFig2.accept w87Lat2.accept w87LearnPassOk w87Crdt17Ok (Int.ofNat w87Lat2.cheaters.length),
    mkWave87V29Case "w87_crypto_reject_niia_forged_residual" "crypto_latsec_frost2" w87VfFig2.accept w87LatForged.accept w87LearnPassOk w87Crdt17Ok (Int.ofNat w87LatForged.cheaters.length),
    mkWave87V29Case "w87_crypto_reject_frost2_omit_pk" "crypto_latsec_frost2" w87VfFig2.accept w87LatOmitPk.accept w87LearnPassOk w87Crdt17Ok (Int.ofNat w87LatOmitPk.cheaters.length),
    mkWave87V29Case "w87_learn_accept_sbd_pass_crm" "learning_sbd_crm" w87VfFig2.accept w87Lat3.accept w87LearnPassOk w87Crdt17Ok w87SbdPass.s.num,
    mkWave87V29Case "w87_learn_accept_sbd_lapse_contract" "learning_sbd_crm" w87VfFig2.accept w87Lat3.accept w87LearnLapseOk w87Crdt17Ok w87SbdLapse.d.num,
    mkWave87V29Case "w87_learn_reject_leitner_supercritical" "learning_sbd_crm" w87VfFig2.accept w87Lat3.accept w87LeitnerSuper w87Crdt17Ok w87LeitnerSuperUtil.num,
    mkWave87V29Case "w87_learn_reject_crm_low_lcb" "learning_sbd_crm" w87VfFig2.accept w87Lat3.accept w87CrmLowOk w87Crdt17Ok w87CrmLowLcb.num,
    mkWave87V29Case "w87_crdt_accept_addmult_17" "decentralized_semidirect" w87VfFig2.accept w87Lat3.accept w87LearnPassOk w87Crdt17Ok w87Crdt17A,
    mkWave87V29Case "w87_crdt_accept_slack_homap_addwins" "decentralized_semidirect" w87VfFig2.accept w87Lat3.accept w87LearnPassOk w87SlackAwOk (if w87SlackAwOk then 1 else 0),
    mkWave87V29Case "w87_crdt_reject_unscaled_addmult" "decentralized_semidirect" w87VfFig2.accept w87Lat3.accept w87LearnPassOk (Wave87Canon.intEqB w87RawA w87RawB) w87RawA,
    mkWave87V29Case "w87_crdt_reject_homap_missing_backfill" "decentralized_semidirect" w87VfFig2.accept w87Lat3.accept w87LearnPassOk w87RawHomapOk (if w87RawHomapOk then 1 else 0)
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

  -- 34. Pillar 36 DecompVault (v3.0.0 Grand Unification Six-Pillar Canon)
  let dvValidAbi : DecompVault.AbiLayoutFrame :=
    { align := 16, frameOffset := 64, frameSize := 128, bufCap := 512,
      spPre := 4096, spPost := 4096, calleeSavedPre := 7711, calleeSavedPost := 7711,
      lifterObsPre := 3301, lifterObsPost := 3301, checkedBoundsPass := true }
  let dvValidOram : DecompVault.PathOramAccess :=
    { treeDepthL := 10, numLeaves := 1024, bucketCapZ := 4, blockId := 19,
      oldLeaf := 317, fetchedLeaf := 317, newLeaf := 842, stashCount := 3,
      stashCap := 32, maxBucketFill := 4, posMapUpdated := true,
      freshRemapEntropy := true, blockPayloadDigest := 55123 }
  let dvValidDispute : DecompVault.BisectionDisputeState :=
    { lo := 1023, hi := 1024, agreeAtLo := true, agreeAtHi := false,
      oneStepExecuted := true, challengerCorrect := true, dishonestBond := 5000,
      slashedAmount := 5000, honestReward := 2500, roundsUsed := 10, maxLogRounds := 12 }
  let dvValidTuf : DecompVault.TufFourRoleBundle :=
    { rootSigs := 3, rootThresh := 2, tsSigs := 2, tsThresh := 2,
      snapSigs := 2, snapThresh := 2, tgtSigs := 2, tgtThresh := 2,
      nowEpoch := 100, tsExpiry := 120, snapExpiry := 150, tgtExpiry := 200,
      prevTsVer := 14, currTsVer := 15, prevSnapVer := 9, currSnapVer := 10,
      prevTgtVer := 4, currTgtVer := 5, tsPinnedSnapHash := 99011,
      actualSnapHash := 99011, snapPinnedTgtHash := 88022, actualTgtHash := 88022,
      tgtPinnedArtifactLen := 65536, downloadedBytes := 65536,
      metadataBytes := 4096, maxMetadataBytes := 65536 }
  let dvValidLearn : DecompVault.KstTeachingStep :=
    { pollack :=
        { parseRoundtripExact := true, kernelTypechecked := true,
          vacuousTrivialityBlocked := true, backTranslationMatch := true,
          sorryCount := 0, smuggledAxiomCount := 0, advisorConfidenceBps := 1000 }
      mastered := [1, 2, 3], targetItem := 4, targetPrereqs := [1, 3] }
  let dvValidK6 : TrustedClosure.QedLeafInputs :=
    ⟨36, 36, 0, 0, 0, 0, 0, 10, 100, 1, 1⟩
  let dvBase : DecompVault.DecompVaultBundle :=
    { abi := dvValidAbi, oram := dvValidOram, dispute := dvValidDispute,
      tuf := dvValidTuf, learning := dvValidLearn, kernel6 := dvValidK6 }
  let dvRows : List (String × DecompVault.DecompVaultBundle) :=
    [ ("dv_accept_full_bundle", dvBase)
    , ("dv_accept_oram_payload_oblivious",
        { dvBase with oram := { dvValidOram with blockPayloadDigest := 999999 } })
    , ("dv_accept_pollack_low_confidence",
        { dvBase with learning := { dvValidLearn with pollack := { dvValidLearn.pollack with advisorConfidenceBps := 0 } } })
    , ("dv_accept_tuf_strict_fresh",
        { dvBase with tuf := { dvValidTuf with currTsVer := 16, currSnapVer := 11, currTgtVer := 6 } })
    , ("dv_reject_abi_oob",
        { dvBase with abi := { dvValidAbi with bufCap := 191 } })
    , ("dv_reject_oram_stale_leaf",
        { dvBase with oram := { dvValidOram with newLeaf := 317 } })
    , ("dv_reject_tuf_mix_and_match",
        { dvBase with tuf := { dvValidTuf with actualSnapHash := 99012 } })
    , ("dv_reject_kst_fringe_skip",
        { dvBase with learning := { dvValidLearn with targetPrereqs := [1, 5] } })
    ]
  let decompVaultV30Cases := String.intercalate ",\n" (dvRows.map fun (nm, b) =>
    "    {\"name\": \"" ++ nm ++ "\"" ++
    ", \"abi_ok\": " ++ jsonBool (DecompVault.abiLayoutAdmit b.abi) ++
    ", \"oram_ok\": " ++ jsonBool (DecompVault.pathOramAdmit b.oram) ++
    ", \"observable_leaf\": " ++ toString (DecompVault.pathOramObservableLeaf b.oram) ++
    ", \"path_capacity\": " ++ toString (DecompVault.pathOramPathCapacity b.oram) ++
    ", \"dispute_ok\": " ++ jsonBool (DecompVault.bisectionTerminalSlashAdmit b.dispute) ++
    ", \"bisect_mid_0_1024\": " ++ toString (DecompVault.bisectMid 0 1024) ++
    ", \"tuf_ok\": " ++ jsonBool (DecompVault.tufFourRoleAdmit b.tuf) ++
    ", \"learning_ok\": " ++ jsonBool (DecompVault.decompLearningAdmit b.learning) ++
    ", \"kernel6_ok\": " ++ jsonBool (TrustedClosure.evalQedLeafGate b.kernel6) ++
    ", \"bundle_ok\": " ++ jsonBool (DecompVault.decompVaultAdmit b) ++ "}")


  -- Pillar 36: PeerLeadFabric (6 cases: 2 accept + 4 reject)
  let plfParent : PeerLeadFabric.PeerCap :=
    { readSpec := true, execVerify := true, proposeClaim := true,
      delegateCap := true, writeHost := true, privEsc := false }
  let plfEff := PeerLeadFabric.attenuateCap plfParent PeerLeadFabric.safePeerPolicy
  let plfBase : PeerLeadFabric.PeerLeadBundle :=
    { parentCap := plfParent, policyCap := PeerLeadFabric.safePeerPolicy, effectiveCap := plfEff,
      c00 := 8, c01 := 2, c10 := 1, c11 := 9,
      nNodes := 7, fByz := 2, q1 := 5, q2 := 5,
      oldSecret := 42, delta0 := 19, qMod := 97 }
  let mkPeerLeadV30Case := fun (name : String) (b : PeerLeadFabric.PeerLeadBundle) =>
    let rawS := PeerLeadFabric.caSurplusRaw b.c00 b.c01 b.c10 b.c11
    let detS := PeerLeadFabric.caSurplusDet b.c00 b.c01 b.c10 b.c11
    let qOv := PeerLeadFabric.honestQuorumOverlap b.q1 b.q2 b.nNodes b.fByz
    let refSec := PeerLeadFabric.refreshSecretMod b.oldSecret b.delta0 b.qMod
    let capSafe := PeerLeadFabric.peerCapSafe b.effectiveCap
    let admitOk := PeerLeadFabric.peerLeadFabricAdmit b
    "    {\n" ++
    "      \"name\": \"" ++ name ++ "\",\n" ++
    "      \"c00\": " ++ toString b.c00 ++ ",\n" ++
    "      \"c01\": " ++ toString b.c01 ++ ",\n" ++
    "      \"c10\": " ++ toString b.c10 ++ ",\n" ++
    "      \"c11\": " ++ toString b.c11 ++ ",\n" ++
    "      \"n_nodes\": " ++ toString b.nNodes ++ ",\n" ++
    "      \"f_byz\": " ++ toString b.fByz ++ ",\n" ++
    "      \"q1\": " ++ toString b.q1 ++ ",\n" ++
    "      \"q2\": " ++ toString b.q2 ++ ",\n" ++
    "      \"old_secret\": " ++ toString b.oldSecret ++ ",\n" ++
    "      \"delta0\": " ++ toString b.delta0 ++ ",\n" ++
    "      \"q_mod\": " ++ toString b.qMod ++ ",\n" ++
    "      \"write_host\": " ++ jsonBool b.effectiveCap.writeHost ++ ",\n" ++
    "      \"priv_esc\": " ++ jsonBool b.effectiveCap.privEsc ++ ",\n" ++
    "      \"cap_safe\": " ++ jsonBool capSafe ++ ",\n" ++
    "      \"surplus_raw\": " ++ toString rawS ++ ",\n" ++
    "      \"surplus_det\": " ++ toString detS ++ ",\n" ++
    "      \"quorum_overlap\": " ++ toString qOv ++ ",\n" ++
    "      \"refreshed_secret\": " ++ toString refSec ++ ",\n" ++
    "      \"admit_ok\": " ++ jsonBool admitOk ++ "\n" ++
    "    }"
  let peerLeadV30Cases := String.intercalate ",\n" [
    mkPeerLeadV30Case "plf_accept_f2_quorum_positive_det" plfBase,
    mkPeerLeadV30Case "plf_accept_f1_quorum_4nodes"
      { plfBase with nNodes := 4, fByz := 1, q1 := 3, q2 := 3, c00 := 5, c01 := 1, c10 := 1, c11 := 4, oldSecret := 80, delta0 := 30, qMod := 97 },
    mkPeerLeadV30Case "plf_reject_host_write_retained"
      { plfBase with policyCap := { PeerLeadFabric.safePeerPolicy with writeHost := true }, effectiveCap := { plfEff with writeHost := true } },
    mkPeerLeadV30Case "plf_reject_const_echo_zero_surplus"
      { plfBase with c00 := 0, c01 := 0, c10 := 12, c11 := 18 },
    mkPeerLeadV30Case "plf_reject_bft_underquorum"
      { plfBase with q1 := 4 },
    mkPeerLeadV30Case "plf_reject_zero_secret_refresh"
      { plfBase with delta0 := 97 }
  ]
  -- Pillar 37: GrandUnification (8 cases: 2 accept + 6 single-pillar breach rejects)
  let guBase := GrandUnification.canonicalGrandBundle
  let mkGrandUnificationV30Case := fun (name : String) (b : GrandUnification.GrandSixPillarBundle) =>
    let osOk := GrandUnification.grandOSAdmit b.os
    let cryptoOk := GrandUnification.grandCryptoAdmit b.crypto
    let decentOk := GrandUnification.grandDecentralizedAdmit b.decentralized
    let learnOk := GrandUnification.grandLearningAdmit b.learning
    let teachOk := GrandUnification.grandTeachingAdmit b.teaching
    let ossOk := GrandUnification.grandOpenSourceAdmit b.openSource
    let grandOk := GrandUnification.grandSixPillarAdmit b
    "    {\n" ++
    "      \"name\": \"" ++ name ++ "\",\n" ++
    "      \"os_ok\": " ++ jsonBool osOk ++ ",\n" ++
    "      \"crypto_ok\": " ++ jsonBool cryptoOk ++ ",\n" ++
    "      \"decentralized_ok\": " ++ jsonBool decentOk ++ ",\n" ++
    "      \"learning_ok\": " ++ jsonBool learnOk ++ ",\n" ++
    "      \"teaching_ok\": " ++ jsonBool teachOk ++ ",\n" ++
    "      \"opensource_ok\": " ++ jsonBool ossOk ++ ",\n" ++
    "      \"grand_ok\": " ++ jsonBool grandOk ++ "\n" ++
    "    }"
  let grandUnificationV30Cases := String.intercalate ",\n" [
    mkGrandUnificationV30Case "gu_accept_canonical_six_pillar" guBase,
    mkGrandUnificationV30Case "gu_accept_higher_bft_and_refresh"
      { guBase with
        crypto := { GrandUnification.canonicalGrandCrypto with oldSecret := 10, refreshDelta := 25, qMod := 97, refreshedSecret := 35 },
        decentralized := { GrandUnification.canonicalGrandDecentralized with nNodes := 10, fByz := 3, q1 := 7, q2 := 7 } },
    mkGrandUnificationV30Case "gu_reject_os_host_write_escape"
      { guBase with os := { GrandUnification.canonicalGrandOS with effectiveCap := { GrandUnification.canonicalGrandOS.effectiveCap with writeHost := true } } },
    mkGrandUnificationV30Case "gu_reject_crypto_zombie_regrowth"
      { guBase with crypto := { GrandUnification.canonicalGrandCrypto with treeKem := { GrandUnification.canonicalGrandCrypto.treeKem with regrownZombies := 1 } } },
    mkGrandUnificationV30Case "gu_reject_decentralized_const_echo"
      { guBase with decentralized := { GrandUnification.canonicalGrandDecentralized with c00 := 0, c01 := 0 } },
    mkGrandUnificationV30Case "gu_reject_learning_rlvr_unkilled_mutant"
      { guBase with learning := { GrandUnification.canonicalGrandLearning with rlvr := { GrandUnification.canonicalGrandLearning.rlvr with mutantKilled := false } } },
    mkGrandUnificationV30Case "gu_reject_teaching_static_policy"
      { guBase with teaching := { GrandUnification.canonicalGrandTeaching with fading := { GrandUnification.canonicalGrandTeaching.fading with expertS10 := 10 } } },
    mkGrandUnificationV30Case "gu_reject_opensource_kernel6_smuggle"
      { guBase with openSource := { GrandUnification.canonicalGrandOpenSource with kernel6 := ⟨300, 300, 0, 0, 0, 0, 1, 12, 100, 1, 1⟩ } }
  ]
  let mkPeerLeadV211Case (name : String) (st : PeerLeadV2.PeerLeadV2State) : String :=
    let ca3Val := PeerLeadV2.ca3Surplus st.learn.c00 st.learn.c01 st.learn.c02
      st.learn.c10 st.learn.c11 st.learn.c12 st.learn.c20 st.learn.c21 st.learn.c22
    "    {\n" ++
    "      \"name\": \"" ++ name ++ "\",\n" ++
    "      \"os_ok\": " ++ jsonBool (PeerLeadV2.peerV2OsAdmit st.osChain) ++ ",\n" ++
    "      \"dpss_ok\": " ++ jsonBool (PeerLeadV2.peerV2DpssAdmit st.dpss) ++ ",\n" ++
    "      \"decen_ok\": " ++ jsonBool (PeerLeadV2.peerV2DecenAdmit st.decen) ++ ",\n" ++
    "      \"learn_ok\": " ++ jsonBool (PeerLeadV2.peerV2LearnAdmit st.learn) ++ ",\n" ++
    "      \"teach_ok\": " ++ jsonBool (PeerLeadV2.peerV2TeachAdmit st.teach) ++ ",\n" ++
    "      \"oss_ok\": " ++ jsonBool (PeerLeadV2.peerV2OssAdmit st.oss) ++ ",\n" ++
    "      \"ca3_surplus\": " ++ toString ca3Val ++ ",\n" ++
    "      \"bundle_ok\": " ++ jsonBool (PeerLeadV2.peerLeadV2Admit st) ++ "\n" ++
    "    }"
  let plBase := PeerLeadV2.canonPeerLeadState
  let peerleadV211Cases := String.intercalate ",\n" [
    mkPeerLeadV211Case "pl_accept_ic_bundle" plBase,
    mkPeerLeadV211Case "pl_accept_nonic_quorum_bundle"
      { plBase with decen := { PeerLeadV2.canonDecen with isIConfluent := false, quorumAcks := 3, directActed := true, proxyWeight := 0 } },
    mkPeerLeadV211Case "pl_reject_os_rank_cycle"
      { plBase with osChain := { PeerLeadV2.canonOsChain with rankC := 12 } },
    mkPeerLeadV211Case "pl_reject_dpss_d0_mismatch"
      { plBase with dpss := { PeerLeadV2.canonDpss with validD0Bindings := 1 } },
    mkPeerLeadV211Case "pl_reject_liquid_superdelegate"
      { plBase with decen := { PeerLeadV2.canonDecen with effectiveWeight := 4 } },
    mkPeerLeadV211Case "pl_reject_ca3_echo_zero"
      { plBase with learn := { PeerLeadV2.canonLearn with c10 := 0, c11 := 0, c12 := 0, c20 := 0, c21 := 0, c22 := 0 } },
    mkPeerLeadV211Case "pl_reject_cclt_expertise_reversal"
      { plBase with teach := { PeerLeadV2.canonTeach with scaffoldLevel := 1 } },
    mkPeerLeadV211Case "pl_reject_oss_shadow_bdfl"
      { plBase with oss := { PeerLeadV2.canonOss with maxEffectiveWeight := 3 } }
  ]
  let wqValidOs : WasmQuorumCert.WasiCapState :=
    { mem := { base := 4096, offset := 128, width := 64, memPages := 2 },
      handleAlive := true, activeBorrows := 0, opDrop := true,
      callSig := 7, expectedSig := 7, fuel := 1000, stepCost := 5 }
  let wqValidSlh : WasmQuorumCert.SlhDsaVerifyState :=
    { w := 16, msgDigits := [3, 12, 7, 14], claimedChecksum := 24,
      adrsType := .wotsHash, expectedAdrsType := .wotsHash,
      forsTrees := 14, forsVerifiedTrees := 14, forsTreeHeight := 6, forsLeafIndex := 41,
      htLayers := 7, htVerifiedLayers := 7, pkRootDigest := 9001, recomputedRootDigest := 9001 }
  let wqValidSync : WasmQuorumCert.SyncCommitteeState :=
    { committeeSize := 512, threshold := 342, byzantineBound := 170,
      signedCount := 380, slotOld := 8192, slotNew := 8224 }
  let wqValidSlash : WasmQuorumCert.SlashingGuardState :=
    { sOld := 10, tOld := 20, rootOld := 111,
      sNew := 20, tNew := 30, rootNew := 222 }
  let wqValidSbom : WasmQuorumCert.SbomBundleState :=
    { depCount := 12, pinnedDeps := 12, unpatchedCves := 0, cycleCount := 0,
      depLicense := .mit, targetLicense := .apache2, topoDepthOk := true }
  let wqValidKst : WasmQuorumCert.KstTransitionState :=
    { itemNotMastered := true, allPrereqsInState := true, stateValid := true,
      commitRound := 1, revealRound := 2, mutantCaught := true, piiLeaked := 0,
      rawCredit := 40, maxCredit := 100 }
  let wqValidK6 : TrustedClosure.QedLeafInputs :=
    ⟨50, 50, 0, 0, 0, 0, 0, 10, 250, 1, 1⟩
  let wqBase : WasmQuorumCert.WasmQuorumCertState :=
    { os := wqValidOs, slh := wqValidSlh, sync := wqValidSync, slash := wqValidSlash,
      sbom := wqValidSbom, kst := wqValidKst, kernel6 := wqValidK6 }
  let mkWasmQuorumV211Case := fun (name : String) (st : WasmQuorumCert.WasmQuorumCertState) =>
    let osOk := WasmQuorumCert.wasmCapStepAdmit st.os
    let slhOk := WasmQuorumCert.slhDsaAdmit st.slh
    let syncOk := WasmQuorumCert.syncCommitteeAdmit st.sync
    let slashOk := WasmQuorumCert.slashingGuardAdmit st.slash
    let sbomOk := WasmQuorumCert.sbomBundleAdmit st.sbom
    let kstOk := WasmQuorumCert.kstAdmit st.kst
    let k6Ok := TrustedClosure.evalQedLeafGate st.kernel6
    let wotsCsum := WasmQuorumCert.wotsChecksum st.slh.w st.slh.msgDigits
    let kstCred := WasmQuorumCert.clampedKstCredit st.kst
    let bundleOk := WasmQuorumCert.wasmQuorumCertAdmit st
    "    {\n" ++
    "      \"name\": \"" ++ name ++ "\",\n" ++
    "      \"os_ok\": " ++ jsonBool osOk ++ ",\n" ++
    "      \"slh_ok\": " ++ jsonBool slhOk ++ ",\n" ++
    "      \"sync_ok\": " ++ jsonBool syncOk ++ ",\n" ++
    "      \"slash_ok\": " ++ jsonBool slashOk ++ ",\n" ++
    "      \"sbom_ok\": " ++ jsonBool sbomOk ++ ",\n" ++
    "      \"kst_ok\": " ++ jsonBool kstOk ++ ",\n" ++
    "      \"kernel6_ok\": " ++ jsonBool k6Ok ++ ",\n" ++
    "      \"wots_checksum\": " ++ toString wotsCsum ++ ",\n" ++
    "      \"kst_credit\": " ++ toString kstCred ++ ",\n" ++
    "      \"bundle_ok\": " ++ jsonBool bundleOk ++ "\n" ++
    "    }"
  let wasmquorumV211Cases := String.intercalate ",\n" [
    mkWasmQuorumV211Case "wq_accept_six_pillar_bundle" wqBase,
    mkWasmQuorumV211Case "wq_accept_clamped_kst_bundle"
      { wqBase with
          sbom := { wqValidSbom with depLicense := .apache2, targetLicense := .gpl3 },
          kst := { wqValidKst with rawCredit := 180, maxCredit := 100 } },
    mkWasmQuorumV211Case "wq_reject_wasm_mem_wrap"
      { wqBase with os := { wqValidOs with mem := { base := 4294967200, offset := 200, width := 4, memPages := 1 } } },
    mkWasmQuorumV211Case "wq_reject_wasi_dangling_borrow"
      { wqBase with os := { wqValidOs with activeBorrows := 1 } },
    mkWasmQuorumV211Case "wq_reject_slhdsa_adrs_confusion"
      { wqBase with slh := { wqValidSlh with adrsType := .forsTree } },
    mkWasmQuorumV211Case "wq_reject_sync_underquorum"
      { wqBase with sync := { wqValidSync with signedCount := 341 } },
    mkWasmQuorumV211Case "wq_reject_eip3076_surround_vote"
      { wqBase with slash := { wqValidSlash with sNew := 9, tNew := 21 } },
    mkWasmQuorumV211Case "wq_reject_spdx_gpl2_apache2"
      { wqBase with sbom := { wqValidSbom with depLicense := .gpl2Only, targetLicense := .apache2 } },
    mkWasmQuorumV211Case "wq_reject_kst_out_of_fringe"
      { wqBase with kst := { wqValidKst with allPrereqsInState := false } },
    mkWasmQuorumV211Case "wq_reject_kst_peek_cheat"
      { wqBase with kst := { wqValidKst with commitRound := 5, revealRound := 5 } }
  ]
  -- v3.1.0: Pillar 33 VeriContinuum Six-Pillar Grand Canon (8 cases)
  let vcBaseOs : VeriContinuum.NapiPollState :=
    { budget := 64, workDone := 10, completeDone := true, schedArmed := false, irqEnabled := true }
  let vcBaseGrs : VeriContinuum.GaloisRsClaim :=
    { elemModP2 := 1, foldParamS := 4, dimK := 8, blockLenN := 32, errorsT := 0 }
  let vcBaseNoise : VeriContinuum.NoiseSessionState :=
    { authLevel := 2, transcriptBound := true, nonce := 1024, rekeyRequired := false }
  let vcBaseR1cs : VeriContinuum.R1csShardState :=
    { unconstrainedWires := 0, cycleCount := 0, canonicalOrderOk := true, constraintsCnt := 64,
      epochPre := 10, epochPost := 11, duplicateNullifiers := 0, foldedProofOk := true }
  let vcBaseLrn : VeriContinuum.ContinualMctsState :=
    { plastBp := 8200, minPlastBp := 7000, interfBp := 120, maxInterfBp := 400,
      forgetBp := 150, maxForgetBp := 300, workflowCollision := false,
      kernelAxiomAuditOk := true, sorryAxCount := 0, pabUsed := 32, pabCap := 128 }
  let vcBaseFade : VeriContinuum.FadingPedagogyState :=
    { scaffoldCur := 3, kernelAuditOk := true, sorryAxCount := 0, forgetBp := 100, maxForgetBp := 300 }
  let vcBaseOss : VeriContinuum.OssChunkGateState :=
    { smuggledCount := 0, forbiddenAxioms := 0, tier1Loc := 10, projLoc := 400, maxChunkBytes := 16384 }
  let vcBase : VeriContinuum.VeriContinuumState :=
    { os := vcBaseOs, grs := vcBaseGrs, noise := vcBaseNoise, r1csShard := vcBaseR1cs,
      learning := vcBaseLrn, fading := vcBaseFade, oss := vcBaseOss }
  let mkVeriContinuumV31Case := fun (name : String) (st : VeriContinuum.VeriContinuumState) =>
    let napiOk := VeriContinuum.napiPollAdmit st.os
    let grsOk := VeriContinuum.galoisFoldedRsAdmit st.grs
    let noiseOk := VeriContinuum.noiseSessionAdmit st.noise
    let r1csOk := VeriContinuum.r1csShardAdmit st.r1csShard
    let mctsOk := VeriContinuum.continualMctsAdmit st.learning
    let fadingOk := VeriContinuum.fadingStepAdmit st.fading
    let fadingNext := VeriContinuum.fadingNextScaffold st.fading
    let ossOk := VeriContinuum.ossChunkGateAdmit st.oss
    let bundleOk := VeriContinuum.vericontinuumAdmit st
    "    {\n" ++
    "      \"name\": \"" ++ name ++ "\",\n" ++
    "      \"napi_ok\": " ++ jsonBool napiOk ++ ",\n" ++
    "      \"grs_ok\": " ++ jsonBool grsOk ++ ",\n" ++
    "      \"noise_ok\": " ++ jsonBool noiseOk ++ ",\n" ++
    "      \"r1cs_shard_ok\": " ++ jsonBool r1csOk ++ ",\n" ++
    "      \"mcts_ok\": " ++ jsonBool mctsOk ++ ",\n" ++
    "      \"fading_ok\": " ++ jsonBool fadingOk ++ ",\n" ++
    "      \"fading_next\": " ++ toString fadingNext ++ ",\n" ++
    "      \"oss_ok\": " ++ jsonBool ossOk ++ ",\n" ++
    "      \"bundle_ok\": " ++ jsonBool bundleOk ++ "\n" ++
    "    }"
  let vericontinuumV31Cases := String.intercalate ",\n" [
    mkVeriContinuumV31Case "vc_accept_six_pillar_base" vcBase,
    mkVeriContinuumV31Case "vc_accept_u64_sub1_step1_cap22k"
      { vcBase with
        os := { budget := 32, workDone := 32, completeDone := false, schedArmed := true, irqEnabled := false }
        grs := { elemModP2 := 4295098368, foldParamS := 8, dimK := 16, blockLenN := 128, errorsT := 0 }
        noise := { authLevel := 2, transcriptBound := true, nonce := 18446744073709551614, rekeyRequired := false }
        fading := { scaffoldCur := 1, kernelAuditOk := true, sorryAxCount := 0, forgetBp := 0, maxForgetBp := 200 }
        oss := { smuggledCount := 0, forbiddenAxioms := 0, tier1Loc := 20, projLoc := 400, maxChunkBytes := 22000 } },
    mkVeriContinuumV31Case "vc_reject_napi_exceed_budget"
      { vcBase with os := { budget := 16, workDone := 17, completeDone := false, schedArmed := true, irqEnabled := false } },
    mkVeriContinuumV31Case "vc_reject_grs_zero_divisor"
      { vcBase with grs := { vcBaseGrs with elemModP2 := 65537 } },
    mkVeriContinuumV31Case "vc_reject_noise_max_nonce"
      { vcBase with noise := { vcBaseNoise with nonce := VeriContinuum.noiseU64Max } },
    mkVeriContinuumV31Case "vc_reject_r1cs_unconstrained"
      { vcBase with r1csShard := { vcBaseR1cs with unconstrainedWires := 1 } },
    mkVeriContinuumV31Case "vc_reject_mcts_sorryax_exploit"
      { vcBase with learning := { vcBaseLrn with sorryAxCount := 1 } },
    mkVeriContinuumV31Case "vc_reject_fading_forget_and_oss_chunk"
      { vcBase with
        fading := { vcBaseFade with forgetBp := 800, maxForgetBp := 300 }
        oss := { vcBaseOss with maxChunkBytes := 22001 } }
  ]
  let vrValidAlive2 : VeriRefine.Alive2NswState :=
    { x := 42, sumVal := 43, tgtNonPoison := true, tgtVal := true }
  let vrParentCap : VeriRefine.CheriCap :=
    { tag := true, base := 1024, top := 4096, perms := 15, permWidth := 8 }
  let vrChildCap : VeriRefine.CheriCap := VeriRefine.deriveCap vrParentCap 1536 3072 5
  let vrValidCheri : VeriRefine.CheriStepState :=
    { parent := vrParentCap, child := vrChildCap, addr := 2048 }
  let vrValidMldsa : VeriRefine.MlDsaRejectState :=
    { y := 1000, cs1 := 50, z := 1050, gamma1 := 131072, beta := 78,
      r0 := 1200, gamma2 := 95232, ct0 := 4000, hintWt := 12, omega := 80 }
  let vrValidSlh : VeriRefine.SlhAdrsPair :=
    { layer1 := 2, type1 := VeriRefine.adrsWotsHash, kp1 := 7,
      layer2 := 2, type2 := VeriRefine.adrsForsTree, kp2 := 7 }
  let vrValidHotstuff : VeriRefine.HotStuffPdrState :=
    { f := 1, n := 4, byz := 1, q1 := 3, q2 := 3, overlap := 2,
      qcHighView := 9, lockView := 7, f0 := 1, f1 := 3, f2 := 5, safeProp := 10 }
  let vrValidOs : VeriRefine.OpenSourceManifestState :=
    { forbidUnsafe := true, unsafeBlocks := 0, extCrates := 0,
      crBytes := 0, manifestVerified := true }
  let vrValidLearn : VeriRefine.LearningOracleState :=
    { ctxBefore := 4096, ctxAfter := 4096, attempts := 12, pabCap := 64,
      kernelRc := 0, holeCount := 0, forbiddenAx := 0,
      localPrem := 8, globalPrem := 16, premBudget := 32 }
  let vrValidTeach : VeriRefine.TeachingRepairState :=
    { commitRound := 1, revealRound := 2, mutantKilled := true,
      rawGain := 18, maxGain := 25 }
  let vrValidK6 : TrustedClosure.QedLeafInputs :=
    ⟨40, 40, 0, 0, 0, 0, 0, 12, 100, 1, 1⟩
  let vrBase : VeriRefine.VeriRefineBundle :=
    { alive2 := vrValidAlive2, cheri := vrValidCheri, mldsa := vrValidMldsa,
      slh := vrValidSlh, hotstuff := vrValidHotstuff, opensource := vrValidOs,
      learning := vrValidLearn, teaching := vrValidTeach, kernel6 := vrValidK6 }
  let mkVeriRefineV30Case := fun (name : String) (b : VeriRefine.VeriRefineBundle) =>
    let alive2Ok := VeriRefine.alive2NswAdmit b.alive2
    let cheriOk := VeriRefine.cheriStepAdmit b.cheri
    let mldsaOk := VeriRefine.mldsaRejectAdmit b.mldsa
    let slhOk := VeriRefine.slhAdrsAdmit b.slh
    let hotstuffOk := VeriRefine.hotstuffPdrAdmit b.hotstuff
    let osOk := VeriRefine.openSourceAdmit b.opensource
    let learnOk := VeriRefine.learningOracleAdmit b.learning
    let teachOk := VeriRefine.teachingRepairAdmit b.teaching
    let gain := VeriRefine.teachingMasteryGain b.teaching
    let adrs1 := VeriRefine.packAdrs b.slh.layer1 b.slh.type1 b.slh.kp1
    let adrs2 := VeriRefine.packAdrs b.slh.layer2 b.slh.type2 b.slh.kp2
    let bundleOk := VeriRefine.verirefineAdmit b
    "    {\n" ++
    "      \"name\": \"" ++ name ++ "\",\n" ++
    "      \"alive2_ok\": " ++ jsonBool alive2Ok ++ ",\n" ++
    "      \"cheri_ok\": " ++ jsonBool cheriOk ++ ",\n" ++
    "      \"mldsa_ok\": " ++ jsonBool mldsaOk ++ ",\n" ++
    "      \"slh_ok\": " ++ jsonBool slhOk ++ ",\n" ++
    "      \"hotstuff_ok\": " ++ jsonBool hotstuffOk ++ ",\n" ++
    "      \"opensource_ok\": " ++ jsonBool osOk ++ ",\n" ++
    "      \"learning_ok\": " ++ jsonBool learnOk ++ ",\n" ++
    "      \"teaching_ok\": " ++ jsonBool teachOk ++ ",\n" ++
    "      \"mastery_gain\": " ++ toString gain ++ ",\n" ++
    "      \"adrs_pack1\": " ++ toString adrs1 ++ ",\n" ++
    "      \"adrs_pack2\": " ++ toString adrs2 ++ ",\n" ++
    "      \"bundle_ok\": " ++ jsonBool bundleOk ++ "\n" ++
    "    }"
  let verirefineV30Cases := String.intercalate ",\n" [
    mkVeriRefineV30Case "vr_accept_six_pillar_bundle" vrBase,
    mkVeriRefineV30Case "vr_accept_clamped_mastery_and_neg_x"
      { vrBase with
        alive2 := { vrValidAlive2 with x := -128, sumVal := -127 },
        teaching := { vrValidTeach with rawGain := 40, maxGain := 25 } },
    mkVeriRefineV30Case "vr_reject_alive2_int_max_wrap"
      { vrBase with alive2 := { vrValidAlive2 with x := 127, sumVal := -128 } },
    mkVeriRefineV30Case "vr_reject_cheri_perm_amplify"
      { vrBase with cheri := { vrValidCheri with child := { vrChildCap with perms := 31 } } },
    mkVeriRefineV30Case "vr_reject_mldsa_z_exceeds_bound"
      { vrBase with mldsa := { vrValidMldsa with z := 130994 } },
    mkVeriRefineV30Case "vr_reject_hotstuff_lock_regression"
      { vrBase with hotstuff := { vrValidHotstuff with qcHighView := 6 } },
    mkVeriRefineV30Case "vr_reject_learning_hole_ax"
      { vrBase with learning := { vrValidLearn with holeCount := 1 } },
    mkVeriRefineV30Case "vr_reject_teaching_peek_attempt"
      { vrBase with teaching := { vrValidTeach with revealRound := 1 } }
  ]
  -- Pillar 36: FoldWasmProof (v3.0.0 Grand Canon 5-Domain + Kernel #6 Synthesis, 16 cases)
  let fwWasmOk : FoldWasmProof.WasmSandboxState :=
    { base := 4096, off := 1024, width := 256, pages := 2, guardBytes := 65536,
      path := [.normal 1, .dot, .normal 2], preopenRootValid := true,
      fuel := 1000, cost := 25 }
  let fwNovaNonzero : FoldWasmProof.NovaFoldReceipt :=
    { a1 := 3, b1 := 5, c1 := 7, u1 := 2, e1 := 1,
      a2 := 2, b2 := 9, c2 := 4, u2 := 4, e2 := 2,
      crossTerm := 1, r := 5, modulus := 97,
      transcriptDigest := 5151, expectedTranscriptDigest := 5151,
      fsDerivedChallenge := 5, domainTag := FoldWasmProof.novaDomainTag }
  let fwNovaZeroT : FoldWasmProof.NovaFoldReceipt :=
    { a1 := 3, b1 := 5, c1 := 7, u1 := 2, e1 := 1,
      a2 := 4, b2 := 6, c2 := 5, u2 := 4, e2 := 4,
      crossTerm := 0, r := 7, modulus := 97,
      transcriptDigest := 4242, expectedTranscriptDigest := 4242,
      fsDerivedChallenge := 7, domainTag := FoldWasmProof.novaDomainTag }
  let fwSimplexFin : FoldWasmProof.SimplexView :=
    { f := 1, n := 4, byz := 1, notarizeVotes := 3, finalizeVotes := 3, nullifyVotes := 1,
      view := 10, nextView := 11, proposalMatchesHash := true }
  let fwSimplexNul : FoldWasmProof.SimplexView :=
    { f := 1, n := 4, byz := 1, notarizeVotes := 3, finalizeVotes := 1, nullifyVotes := 3,
      view := 10, nextView := 11, proposalMatchesHash := true }
  let fwZpdOk : FoldWasmProof.ConformalZpdSession :=
    { nCal := 19, alphaNum := 1, alphaDen := 10, chosenRank := 18,
      errCount := 16, trials := 100, loNum := 10, loDen := 100, hiNum := 22, hiDen := 100,
      commitRound := 1, revealRound := 2, preCommitPeek := 0,
      mutantCaught := true, rawGain := 14, maxGain := 20 }
  let fwSlsaOk : FoldWasmProof.SlsaL3Provenance :=
    { builderId := 3001, pinnedBuilderId := 3001, internalParamsIsolated := true,
      unverifiedDeps := 0, subjectDigest := 998877, expectedSubjectDigest := 998877,
      provenanceSigned := true, hermeticNetworkOff := true }
  let fwK6Ok : TrustedClosure.QedLeafInputs :=
    ⟨40, 40, 0, 0, 0, 0, 0, 0, 100, 1, 1⟩
  let fwBase : FoldWasmProof.FoldWasmBundle :=
    { wasm := fwWasmOk, nova := fwNovaNonzero, simplex := fwSimplexFin,
      zpd := fwZpdOk, slsa := fwSlsaOk, kernel6 := fwK6Ok }
  let mkFoldWasmV300Case := fun (name : String) (b : FoldWasmProof.FoldWasmBundle) =>
    let wasmOk := FoldWasmProof.wasmSandboxAdmit b.wasm
    let guardTrap := FoldWasmProof.wasmGuardTrap b.wasm.base b.wasm.off b.wasm.width b.wasm.pages b.wasm.guardBytes
    let novaOk := FoldWasmProof.novaVerifyFold b.nova
    let crossT := FoldWasmProof.novaCrossTerm b.nova.a1 b.nova.b1 b.nova.c1 b.nova.u1
      b.nova.a2 b.nova.b2 b.nova.c2 b.nova.u2
    let simpOk := FoldWasmProof.simplexAdmit b.simplex
    let zpdOk := FoldWasmProof.conformalZpdAdmit b.zpd
    let confRank := FoldWasmProof.splitConformalRank b.zpd.nCal b.zpd.alphaNum b.zpd.alphaDen
    let gain := FoldWasmProof.zpdMasteryGain b.zpd
    let slsaOk := FoldWasmProof.slsaL3Admit b.slsa
    let bundleOk := FoldWasmProof.foldWasmBundleAdmit b
    "    {\n" ++
    "      \"name\": \"" ++ name ++ "\",\n" ++
    "      \"wasm_ok\": " ++ jsonBool wasmOk ++ ",\n" ++
    "      \"wasm_guard_trap\": " ++ jsonBool guardTrap ++ ",\n" ++
    "      \"nova_ok\": " ++ jsonBool novaOk ++ ",\n" ++
    "      \"nova_crossterm\": " ++ toString crossT ++ ",\n" ++
    "      \"simplex_ok\": " ++ jsonBool simpOk ++ ",\n" ++
    "      \"zpd_ok\": " ++ jsonBool zpdOk ++ ",\n" ++
    "      \"conformal_rank\": " ++ toString confRank ++ ",\n" ++
    "      \"mastery_gain\": " ++ toString gain ++ ",\n" ++
    "      \"slsa_ok\": " ++ jsonBool slsaOk ++ ",\n" ++
    "      \"bundle_ok\": " ++ jsonBool bundleOk ++ "\n" ++
    "    }"
  let foldwasmV300Cases := String.intercalate ",\n" [
    mkFoldWasmV300Case "fw_accept_baseline_nonzero_t" fwBase,
    mkFoldWasmV300Case "fw_accept_zero_crossterm_and_nullify"
      { fwBase with nova := fwNovaZeroT, simplex := fwSimplexNul },
    mkFoldWasmV300Case "fw_accept_max_boundary_wasm_mem"
      { fwBase with wasm := { fwWasmOk with base := 130816, off := 0, width := 256 } },
    mkFoldWasmV300Case "fw_accept_tight_conformal_rank"
      { fwBase with zpd := { fwZpdOk with nCal := 99, alphaNum := 5, alphaDen := 100, chosenRank := 95, errCount := 15 } },
    mkFoldWasmV300Case "fw_accept_negative_challenge_nova"
      { fwBase with nova := { fwNovaNonzero with r := (-3), fsDerivedChallenge := (-3) } },
    mkFoldWasmV300Case "fw_accept_exact_fuel_exhaust"
      { fwBase with wasm := { fwWasmOk with fuel := 25, cost := 25 } },
    mkFoldWasmV300Case "fw_accept_wasi_dot_only_path"
      { fwBase with wasm := { fwWasmOk with path := [.dot, .normal 7] } },
    mkFoldWasmV300Case "fw_accept_simplex_f2_quorum5"
      { fwBase with simplex := { f := 2, n := 7, byz := 2, notarizeVotes := 5, finalizeVotes := 5, nullifyVotes := 2, view := 20, nextView := 21, proposalMatchesHash := true } },
    mkFoldWasmV300Case "fw_reject_wasm_oob_guard_trap"
      { fwBase with wasm := { fwWasmOk with base := 131072, off := 0, width := 16 } },
    mkFoldWasmV300Case "fw_reject_wasi_dotdot_escape"
      { fwBase with wasm := { fwWasmOk with path := [.normal 1, .dotDot] } },
    mkFoldWasmV300Case "fw_reject_wasi_symlink_escape"
      { fwBase with wasm := { fwWasmOk with path := [.normal 1, .symlink] } },
    mkFoldWasmV300Case "fw_reject_nova_dropped_crossterm"
      { fwBase with nova := { fwNovaNonzero with crossTerm := 0 } },
    mkFoldWasmV300Case "fw_reject_nova_transcript_tamper"
      { fwBase with nova := { fwNovaNonzero with transcriptDigest := 9999 } },
    mkFoldWasmV300Case "fw_reject_simplex_underquorum"
      { fwBase with simplex := { fwSimplexFin with finalizeVotes := 2, nullifyVotes := 1 } },
    mkFoldWasmV300Case "fw_reject_zpd_precommit_peek"
      { fwBase with zpd := { fwZpdOk with preCommitPeek := 1 } },
    mkFoldWasmV300Case "fw_reject_slsa_unverified_dep"
      { fwBase with slsa := { fwSlsaOk with unverifiedDeps := 1 } }
  ]
  -- v3.0.0: Pillar 36 ResiliCompress (32 accept/reject golden vectors across 7 domains + unified bundle)
  let mkRcNttCase (name : String) (c : ResiliCompress.NttAbftCase) : String :=
    "    {\n" ++
    "      \"name\": \"" ++ name ++ "\",\n" ++
    "      \"domain\": \"ntt\",\n" ++
    "      \"expected\": " ++ jsonBool (ResiliCompress.evalGoldenVector (.ntt c)) ++ ",\n" ++
    "      \"q_mod\": " ++ toString c.qMod ++ ",\n" ++
    "      \"c_in\": " ++ toString c.cIn ++ ",\n" ++
    "      \"c_out\": " ++ toString c.cOut ++ ",\n" ++
    "      \"j_idx\": " ++ toString c.jIdx ++ ",\n" ++
    "      \"j_shadow\": " ++ toString c.jShadow ++ ",\n" ++
    "      \"i_idx\": " ++ toString c.iIdx ++ ",\n" ++
    "      \"i_shadow\": " ++ toString c.iShadow ++ ",\n" ++
    "      \"fault_delta\": " ++ toString c.faultDelta ++ "\n" ++
    "    }"
  let mkRcVcmmCase (name : String) (c : ResiliCompress.VcmmFreeXorCase) : String :=
    "    {\n" ++
    "      \"name\": \"" ++ name ++ "\",\n" ++
    "      \"domain\": \"vcmm\",\n" ++
    "      \"expected\": " ++ jsonBool (ResiliCompress.evalGoldenVector (.vcmm c)) ++ ",\n" ++
    "      \"q_mod\": " ++ toString c.qMod ++ ",\n" ++
    "      \"c0\": " ++ toString c.c0 ++ ",\n" ++
    "      \"c1\": " ++ toString c.c1 ++ ",\n" ++
    "      \"mu_plus\": " ++ toString c.muPlus ++ ",\n" ++
    "      \"mu_minus\": " ++ toString c.muMinus ++ ",\n" ++
    "      \"y0\": " ++ toString c.y0 ++ ",\n" ++
    "      \"y1\": " ++ toString c.y1 ++ ",\n" ++
    "      \"y2\": " ++ toString c.y2 ++ ",\n" ++
    "      \"y3\": " ++ toString c.y3 ++ ",\n" ++
    "      \"i_idx\": " ++ toString c.iIdx ++ ",\n" ++
    "      \"i_shadow\": " ++ toString c.iShadow ++ ",\n" ++
    "      \"sigma_a\": " ++ toString c.sigmaA ++ ",\n" ++
    "      \"sigma_b\": " ++ toString c.sigmaB ++ ",\n" ++
    "      \"sigma_max\": " ++ toString c.sigmaMax ++ "\n" ++
    "    }"
  let mkRcDebtCase (name : String) (c : ResiliCompress.CompressionDebtCase) : String :=
    "    {\n" ++
    "      \"name\": \"" ++ name ++ "\",\n" ++
    "      \"domain\": \"debt\",\n" ++
    "      \"expected\": " ++ jsonBool (ResiliCompress.evalGoldenVector (.debt c)) ++ ",\n" ++
    "      \"sw\": " ++ toString c.sw ++ ",\n" ++
    "      \"pu\": " ++ toString c.pu ++ ",\n" ++
    "      \"pw_new\": " ++ toString c.pwNew ++ ",\n" ++
    "      \"sw_ref\": " ++ toString c.swRef ++ ",\n" ++
    "      \"pu_ref\": " ++ toString c.puRef ++ ",\n" ++
    "      \"pw_ref\": " ++ toString c.pwRef ++ "\n" ++
    "    }"
  let mkRcScodeCase (name : String) (c : ResiliCompress.SCodeSkillCase) : String :=
    "    {\n" ++
    "      \"name\": \"" ++ name ++ "\",\n" ++
    "      \"domain\": \"scode\",\n" ++
    "      \"expected\": " ++ jsonBool (ResiliCompress.evalGoldenVector (.scode c)) ++ ",\n" ++
    "      \"check_before_fail\": " ++ jsonBool c.checkBeforeFail ++ ",\n" ++
    "      \"edit_applied\": " ++ jsonBool c.editApplied ++ ",\n" ++
    "      \"check_after_pass\": " ++ jsonBool c.checkAfterPass ++ ",\n" ++
    "      \"acq_ts\": " ++ toString c.acqTs ++ ",\n" ++
    "      \"privacy_reset_rho\": " ++ toString c.privacyResetRho ++ ",\n" ++
    "      \"age_days\": " ++ toString c.ageDays ++ ",\n" ++
    "      \"perm_delta\": " ++ toString c.permDelta ++ ",\n" ++
    "      \"secrets_found\": " ++ toString c.secretsFound ++ ",\n" ++
    "      \"pub_id\": " ++ toString c.pubId ++ ",\n" ++
    "      \"eval1_id\": " ++ toString c.eval1Id ++ ",\n" ++
    "      \"eval2_id\": " ++ toString c.eval2Id ++ ",\n" ++
    "      \"eval1_pass\": " ++ jsonBool c.eval1Pass ++ ",\n" ++
    "      \"eval2_pass\": " ++ jsonBool c.eval2Pass ++ "\n" ++
    "    }"
  let mkRcOsCase (name : String) (c : ResiliCompress.OsMprotectCase) : String :=
    "    {\n" ++
    "      \"name\": \"" ++ name ++ "\",\n" ++
    "      \"domain\": \"os\",\n" ++
    "      \"expected\": " ++ jsonBool (ResiliCompress.evalGoldenVector (.os c)) ++ ",\n" ++
    "      \"prot_read\": " ++ jsonBool c.protRead ++ ",\n" ++
    "      \"prot_write\": " ++ jsonBool c.protWrite ++ ",\n" ++
    "      \"nnp_enabled\": " ++ jsonBool c.nnpEnabled ++ ",\n" ++
    "      \"seccomp_arch_ok\": " ++ jsonBool c.seccompArchOk ++ ",\n" ++
    "      \"rlimit_ok\": " ++ jsonBool c.rlimitOk ++ ",\n" ++
    "      \"env_sanitized\": " ++ jsonBool c.envSanitized ++ ",\n" ++
    "      \"sigsegv_caught\": " ++ jsonBool c.sigsegvCaught ++ ",\n" ++
    "      \"abft_clean\": " ++ jsonBool c.abftClean ++ "\n" ++
    "    }"
  let mkRcQuorumCase (name : String) (c : ResiliCompress.TfheQuorumCase) : String :=
    "    {\n" ++
    "      \"name\": \"" ++ name ++ "\",\n" ++
    "      \"domain\": \"quorum\",\n" ++
    "      \"expected\": " ++ jsonBool (ResiliCompress.evalGoldenVector (.quorum c)) ++ ",\n" ++
    "      \"n_workers\": " ++ toString c.nWorkers ++ ",\n" ++
    "      \"f_byz\": " ++ toString c.fByz ++ ",\n" ++
    "      \"t_agree\": " ++ toString c.tAgree ++ ",\n" ++
    "      \"abft_fail_count\": " ++ toString c.abftFailCount ++ ",\n" ++
    "      \"unhashed_deps\": " ++ toString c.unhashedDeps ++ ",\n" ++
    "      \"attestation_sig_ok\": " ++ jsonBool c.attestationSigOk ++ "\n" ++
    "    }"
  let mkRcPedCase (name : String) (c : ResiliCompress.PedagogyDrillCase) : String :=
    "    {\n" ++
    "      \"name\": \"" ++ name ++ "\",\n" ++
    "      \"domain\": \"pedagogy\",\n" ++
    "      \"expected\": " ++ jsonBool (ResiliCompress.evalGoldenVector (.pedagogy c)) ++ ",\n" ++
    "      \"gate_passed\": " ++ jsonBool c.gatePassed ++ ",\n" ++
    "      \"commit_round\": " ++ toString c.commitRound ++ ",\n" ++
    "      \"reveal_round\": " ++ toString c.revealRound ++ ",\n" ++
    "      \"mutant_caught\": " ++ jsonBool c.mutantCaught ++ ",\n" ++
    "      \"claimed_gain\": " ++ toString c.claimedGain ++ ",\n" ++
    "      \"max_gain\": " ++ toString c.maxGain ++ "\n" ++
    "    }"
  let mkRcBundleCase (name : String) (b : ResiliCompress.ResiliCompressBundle) : String :=
    "    {\n" ++
    "      \"name\": \"" ++ name ++ "\",\n" ++
    "      \"domain\": \"bundle\",\n" ++
    "      \"expected\": " ++ jsonBool (ResiliCompress.evalGoldenVector (.bundle b)) ++ ",\n" ++
    "      \"ntt_ok\": " ++ jsonBool (ResiliCompress.nttAbftAdmit b.ntt) ++ ",\n" ++
    "      \"vcmm_ok\": " ++ jsonBool (ResiliCompress.vcmmFreeXorAdmit b.vcmm) ++ ",\n" ++
    "      \"debt_ok\": " ++ jsonBool (ResiliCompress.compressionDebtAdmit b.debt) ++ ",\n" ++
    "      \"scode_ok\": " ++ jsonBool (ResiliCompress.scodeSkillAdmit b.scode) ++ ",\n" ++
    "      \"os_ok\": " ++ jsonBool (ResiliCompress.osMprotectAdmit b.os) ++ ",\n" ++
    "      \"quorum_ok\": " ++ jsonBool (ResiliCompress.tfheQuorumAdmit b.quorum) ++ ",\n" ++
    "      \"pedagogy_ok\": " ++ jsonBool (ResiliCompress.pedagogyDrillAdmit b.pedagogy) ++ "\n" ++
    "    }"
  let resiliCompressV30Cases := String.intercalate ",\n" [
    mkRcNttCase "rc_ntt_accept_q12289"
      { qMod := 12289, cIn := 4120, cOut := 4120, jIdx := 8, jShadow := 8, iIdx := 4, iShadow := 4, faultDelta := 0 },
    mkRcNttCase "rc_ntt_accept_wrap_mod"
      { qMod := 12289, cIn := 16409, cOut := 4120, jIdx := 16, jShadow := 16, iIdx := 3, iShadow := 3, faultDelta := 0 },
    mkRcNttCase "rc_ntt_reject_wm01_checksum" ResiliCompress.wM01,
    mkRcNttCase "rc_ntt_reject_dmr_glitch"
      { qMod := 12289, cIn := 4120, cOut := 4120, jIdx := 8, jShadow := 7, iIdx := 4, iShadow := 4, faultDelta := 0 },
    mkRcVcmmCase "rc_vcmm_accept_exact"
      { qMod := 12289, c0 := 5, c1 := 7, muPlus := 10, muMinus := 20, y0 := 40, y1 := 50, y2 := 50, y3 := 50,
        iIdx := 3, iShadow := 3, sigmaA := 12, sigmaB := 15, sigmaMax := 40 },
    mkRcVcmmCase "rc_vcmm_accept_tight_noise"
      { qMod := 12289, c0 := 100, c1 := 200, muPlus := 30, muMinus := 50, y0 := 1000, y1 := 2000, y2 := 5000, y3 := 5000,
        iIdx := 0, iShadow := 0, sigmaA := 20, sigmaB := 20, sigmaMax := 40 },
    mkRcVcmmCase "rc_vcmm_reject_wm02_dmr" ResiliCompress.wM02,
    mkRcVcmmCase "rc_vcmm_reject_noise_overflow"
      { qMod := 12289, c0 := 5, c1 := 7, muPlus := 10, muMinus := 20, y0 := 40, y1 := 50, y2 := 50, y3 := 50,
        iIdx := 3, iShadow := 3, sigmaA := 25, sigmaB := 20, sigmaMax := 40 },
    mkRcDebtCase "rc_debt_accept_mvt_table1" ResiliCompress.wMvtTable1Refactor,
    mkRcDebtCase "rc_debt_accept_matched_cut"
      { sw := 24, pu := 249127, pwNew := 200, swRef := 24, puRef := 249127, pwRef := 265 },
    mkRcDebtCase "rc_debt_reject_wm03_monolith" ResiliCompress.wM03,
    mkRcDebtCase "rc_debt_reject_wm04_regression" ResiliCompress.wM04,
    mkRcScodeCase "rc_scode_accept_two_evals"
      { checkBeforeFail := true, editApplied := true, checkAfterPass := true, acqTs := 200, privacyResetRho := 100,
        ageDays := 15, permDelta := 0, secretsFound := 0, pubId := 10, eval1Id := 11, eval2Id := 12, eval1Pass := true, eval2Pass := true },
    mkRcScodeCase "rc_scode_accept_day90_boundary"
      { checkBeforeFail := true, editApplied := true, checkAfterPass := true, acqTs := 101, privacyResetRho := 100,
        ageDays := 90, permDelta := 0, secretsFound := 0, pubId := 1, eval1Id := 2, eval2Id := 3, eval1Pass := true, eval2Pass := true },
    mkRcScodeCase "rc_scode_reject_wm05_self_eval" ResiliCompress.wM05,
    mkRcScodeCase "rc_scode_reject_expired_day91"
      { checkBeforeFail := true, editApplied := true, checkAfterPass := true, acqTs := 200, privacyResetRho := 100,
        ageDays := 91, permDelta := 0, secretsFound := 0, pubId := 10, eval1Id := 11, eval2Id := 12, eval1Pass := true, eval2Pass := true },
    mkRcOsCase "rc_os_accept_mprotect_ro_1"
      { protRead := true, protWrite := false, nnpEnabled := true, seccompArchOk := true,
        rlimitOk := true, envSanitized := true, sigsegvCaught := true, abftClean := true },
    mkRcOsCase "rc_os_accept_mprotect_ro_2"
      { protRead := true, protWrite := false, nnpEnabled := true, seccompArchOk := true,
        rlimitOk := true, envSanitized := true, sigsegvCaught := true, abftClean := true },
    mkRcOsCase "rc_os_accept_mprotect_ro_3"
      { protRead := true, protWrite := false, nnpEnabled := true, seccompArchOk := true,
        rlimitOk := true, envSanitized := true, sigsegvCaught := true, abftClean := true },
    mkRcOsCase "rc_os_reject_wm06_writable" ResiliCompress.wM06,
    mkRcOsCase "rc_os_reject_sigsegv_uncaught"
      { protRead := true, protWrite := false, nnpEnabled := true, seccompArchOk := true,
        rlimitOk := true, envSanitized := true, sigsegvCaught := false, abftClean := true },
    mkRcOsCase "rc_os_reject_abft_dirty"
      { protRead := true, protWrite := false, nnpEnabled := true, seccompArchOk := true,
        rlimitOk := true, envSanitized := true, sigsegvCaught := true, abftClean := false },
    mkRcQuorumCase "rc_quorum_accept_7w_2f_3t"
      { nWorkers := 7, fByz := 2, tAgree := 3, abftFailCount := 0, unhashedDeps := 0, attestationSigOk := true },
    mkRcQuorumCase "rc_quorum_accept_4w_1f_2t"
      { nWorkers := 4, fByz := 1, tAgree := 2, abftFailCount := 0, unhashedDeps := 0, attestationSigOk := true },
    mkRcQuorumCase "rc_quorum_reject_wm07_byz" ResiliCompress.wM07,
    mkRcQuorumCase "rc_quorum_reject_unhashed_slsa"
      { nWorkers := 7, fByz := 2, tAgree := 3, abftFailCount := 0, unhashedDeps := 2, attestationSigOk := true },
    mkRcPedCase "rc_ped_accept_commit_lt_reveal"
      { gatePassed := true, commitRound := 1, revealRound := 2, mutantCaught := true, claimedGain := 10, maxGain := 10 },
    mkRcPedCase "rc_ped_accept_mid_gain"
      { gatePassed := true, commitRound := 2, revealRound := 5, mutantCaught := true, claimedGain := 5, maxGain := 10 },
    mkRcPedCase "rc_ped_reject_wm08_precommit" ResiliCompress.wM08,
    mkRcPedCase "rc_ped_reject_gain_exceeds_max"
      { gatePassed := true, commitRound := 1, revealRound := 2, mutantCaught := true, claimedGain := 15, maxGain := 10 },
    mkRcBundleCase "rc_bundle_accept_clean" ResiliCompress.wCleanBundle,
    mkRcBundleCase "rc_bundle_reject_wm01_ntt" { ResiliCompress.wCleanBundle with ntt := ResiliCompress.wM01 }
  ]
  let cp36Sb1 : CoopProof.SandboxEnvelope :=
    { memOuterMiB := 4096, memInnerMiB := 2048, cpuOuterSec := 120, cpuInnerSec := 60,
      landlockRo := true, nnpEnabled := true, seccompBlockSocket := true,
      seccompBlockPtraceMount := true, hostWrites := 0 }
  let cp36Sb2 : CoopProof.SandboxEnvelope :=
    { memOuterMiB := 2048, memInnerMiB := 1024, cpuOuterSec := 90, cpuInnerSec := 45,
      landlockRo := true, nnpEnabled := true, seccompBlockSocket := true,
      seccompBlockPtraceMount := true, hostWrites := 0 }
  let cp36S4a : VeriTapFabric.SeL4CapState :=
    { capParent := 15, capMask := 7, capChild := 7, cnodeUserMapped := false,
      ipcGrant := false, badge := 11, expectedBadge := 11, cspaceRootValid := true }
  let cp36S4b : VeriTapFabric.SeL4CapState :=
    { capParent := 13, capMask := 5, capChild := 5, cnodeUserMapped := false,
      ipcGrant := false, badge := 29, expectedBadge := 29, cspaceRootValid := true }
  let cp36KemA : VeriTapFabric.HybridKemTranscript :=
    { suite := .x25519MLKEM768, concatOrder := .pqFirst, pqShareBytes := 32,
      clShareBytes := 32, outputBytes := 64, clAllZero := false,
      transcriptBoundHkdf := true, pqUnbroken := true, clUnbroken := true }
  let cp36PoolA : CoopProof.PoolSchedule :=
    { nEff := 8, tSerial := 100, tPar := 10000, tOverhead := 500,
      work1 := 300, work2 := 200, earned1 := 300, earned2 := 200, stakeFee := 5,
      isoWork := 400, cacheHits := 120, taintedEntries := 0 }
  let cp36PoolB : CoopProof.PoolSchedule :=
    { nEff := 16, tSerial := 200, tPar := 20000, tOverhead := 800,
      work1 := 500, work2 := 400, earned1 := 450, earned2 := 400, stakeFee := 5,
      isoWork := 600, cacheHits := 180, taintedEntries := 0 }
  let cp36DetA : BiomeCalculus.DetritusRecord := ⟨100, 30, 70, true, false⟩
  let cp36DetB : BiomeCalculus.DetritusRecord := ⟨80, 25, 55, true, false⟩
  let cp36SocA : VeriTapFabric.SocraticRepairSession :=
    { commitRound := 1, revealRound := 2, preCommitPeek := 0, mutantCaught := true,
      rawGain := 12, maxGain := 20, failedAttempts := 3, recycledNegControls := 3 }
  let cp36SocB : VeriTapFabric.SocraticRepairSession :=
    { commitRound := 2, revealRound := 4, preCommitPeek := 0, mutantCaught := true,
      rawGain := 15, maxGain := 25, failedAttempts := 4, recycledNegControls := 4 }
  let cp36K6A : TrustedClosure.QedLeafInputs := ⟨120, 120, 0, 0, 0, 0, 0, 18, 100, 1, 2⟩
  let cp36K6B : TrustedClosure.QedLeafInputs := ⟨180, 180, 0, 0, 0, 0, 0, 22, 100, 1, 2⟩
  let cp36TcbA : BugCert.AntiGoodhartDualTcbSpec := ⟨true, true, false, true, true⟩
  let cp36F1 : CrossPillarFibration.SixPillarFiber :=
    { osSandbox := cp36Sb1, landlockBase := [true, true, false],
      landlockLayers := [[true, false, true]], landlockReq := [true, false, false],
      landlockRoot := [47, 97], landlockPath := [47, 97, 47, 98],
      sel4 := cp36S4a,
      pqShares := [⟨1, [3, -2], CryptoPrim.sha256IV⟩],
      pqCommits := [CryptoPrim.sha256IV], pqThreshold := 1, pqShareBound := 5, pqAggBound := 5,
      kem := cp36KemA, crdtCounter := [2, 5, 1], pool := cp36PoolA, detritus := cp36DetA,
      cltIntrinsic := RatQ.ofInt 3, cltExtraneous := RatQ.ofInt 1,
      cltGermane := RatQ.ofInt 2, cltCap := RatQ.ofInt 7,
      socratic := cp36SocA, kernel6 := cp36K6A, dualTcb := cp36TcbA }
  let cp36F2 : CrossPillarFibration.SixPillarFiber :=
    { osSandbox := cp36Sb2, landlockBase := [true, true, true],
      landlockLayers := [[true, true, false]], landlockReq := [true, false, false],
      landlockRoot := [47, 97], landlockPath := [47, 97, 47, 98],
      sel4 := cp36S4b,
      pqShares := [⟨2, [-1, 4], CryptoPrim.sha256IV⟩],
      pqCommits := [CryptoPrim.sha256IV], pqThreshold := 1, pqShareBound := 5, pqAggBound := 5,
      kem := cp36KemA, crdtCounter := [3, 4, 2], pool := cp36PoolB, detritus := cp36DetB,
      cltIntrinsic := RatQ.ofInt 2, cltExtraneous := RatQ.ofInt 1,
      cltGermane := RatQ.ofInt 3, cltCap := RatQ.ofInt 8,
      socratic := cp36SocB, kernel6 := cp36K6B, dualTcb := cp36TcbA }
  let cp36CdGood : CrossPillarFibration.CounterexampleDetritus :=
    { clause := .fail 404, detritus := cp36DetA, commitRound := 1, revealRound := 3,
      preCommitPeek := 0, rawGain := 14, maxGain := 20 }
  let cp36Muts : List Nat := [1, 2, 3, 4]
  let cp36K1 : Nat → Bool := fun m => Nat.beq m 1 || Nat.beq m 2
  let cp36K2 : Nat → Bool := fun m => Nat.beq m 2 || Nat.beq m 3
  let cp36KillUnion := CrossPillarFibration.killCount cp36Muts (CrossPillarFibration.killedUnion cp36K1 cp36K2)
  let mkCrossPillarV30Case := fun (name : String)
      (fa fb : CrossPillarFibration.SixPillarFiber)
      (cd : CrossPillarFibration.CounterexampleDetritus) =>
    let comp := CrossPillarFibration.composeFiber fa fb
    let fiberOk := CrossPillarFibration.fiberAdmit comp
    let hostZero := Nat.beq comp.osSandbox.hostWrites 0
    let k6Ok := TrustedClosure.evalQedLeafGate comp.kernel6
    let drill := CrossPillarFibration.liftCounterexampleToDrill cd
    let drillOk := VeriTapFabric.socraticRepairAdmit drill
    let drillGain := VeriTapFabric.socraticMasteryGain drill
    let bundleOk := fiberOk && drillOk
    "    {\n" ++
    "      \"name\": \"" ++ name ++ "\",\n" ++
    "      \"fiber_ok\": " ++ jsonBool fiberOk ++ ",\n" ++
    "      \"host_zero\": " ++ jsonBool hostZero ++ ",\n" ++
    "      \"kernel6_ok\": " ++ jsonBool k6Ok ++ ",\n" ++
    "      \"crdt_counter\": " ++ jsonNatList comp.crdtCounter ++ ",\n" ++
    "      \"kill_union\": " ++ toString cp36KillUnion ++ ",\n" ++
    "      \"drill_ok\": " ++ jsonBool drillOk ++ ",\n" ++
    "      \"drill_gain\": " ++ toString drillGain ++ ",\n" ++
    "      \"bundle_ok\": " ++ jsonBool bundleOk ++ "\n" ++
    "    }"
  let crossPillarV30Cases := String.intercalate ",\n" [
    mkCrossPillarV30Case "cp36_accept_composed_fiber" cp36F1 cp36F2 cp36CdGood,
    mkCrossPillarV30Case "cp36_accept_clamped_drill_gain" cp36F1 cp36F2
      { cp36CdGood with rawGain := 30, maxGain := 20 },
    mkCrossPillarV30Case "cp36_reject_host_write_compose" cp36F1
      { cp36F2 with osSandbox := { cp36Sb2 with hostWrites := 1 } } cp36CdGood,
    mkCrossPillarV30Case "cp36_reject_sel4_cap_breach" cp36F1
      { cp36F2 with sel4 := { cp36S4b with ipcGrant := true } } cp36CdGood,
    mkCrossPillarV30Case "cp36_reject_kernel6_smuggle_compose" cp36F1
      { cp36F2 with kernel6 := { cp36K6B with smuggledCount := 1 } } cp36CdGood,
    mkCrossPillarV30Case "cp36_reject_pool_taint_compose" cp36F1
      { cp36F2 with pool := { cp36PoolB with taintedEntries := 1 } } cp36CdGood,
    mkCrossPillarV30Case "cp36_reject_transport_toxic_detritus" cp36F1 cp36F2
      { cp36CdGood with detritus := { cp36DetA with toxicFlag := true } },
    mkCrossPillarV30Case "cp36_reject_transport_precommit_peek" cp36F1 cp36F2
      { cp36CdGood with revealRound := 1 }
  ]
  let gsBase := GrandSynthesis.canonicalGrandBundle
  let mkGrandSynthesisV300Case := fun (name : String) (b : GrandSynthesis.GrandSynthesisBundle) =>
    let v := GrandSynthesis.evalMissionVerdict b
    let cnt := GrandSynthesis.admittedCount v
    let adm := GrandSynthesis.grandSynthesisAdmit b
    "    {\n" ++
    "      \"name\": \"" ++ name ++ "\",\n" ++
    "      \"os_ok\": " ++ jsonBool v.os ++ ",\n" ++
    "      \"learning_ok\": " ++ jsonBool v.learning ++ ",\n" ++
    "      \"teaching_ok\": " ++ jsonBool v.teaching ++ ",\n" ++
    "      \"crypto_ok\": " ++ jsonBool v.crypto ++ ",\n" ++
    "      \"decentralized_ok\": " ++ jsonBool v.decentralized ++ ",\n" ++
    "      \"open_source_ok\": " ++ jsonBool v.openSource ++ ",\n" ++
    "      \"admitted_count\": " ++ toString cnt ++ ",\n" ++
    "      \"bundle_ok\": " ++ jsonBool adm ++ "\n" ++
    "    }"
  let grandSynthesisV300Cases := String.intercalate ",\n" [
    mkGrandSynthesisV300Case "gs_accept_six_mission_bundle" gsBase,
    mkGrandSynthesisV300Case "gs_reject_os_verifence_stl"
      { gsBase with osFence := { gsBase.osFence with stlFenceInserted := false } },
    mkGrandSynthesisV300Case "gs_reject_learning_pesco_ring0"
      { gsBase with learnPesco := { gsBase.learnPesco with ring0DigestPost := 1234 } },
    mkGrandSynthesisV300Case "gs_reject_teaching_audit_reveal"
      { gsBase with teachAudit := { gsBase.teachAudit with revealRound := 1 } },
    mkGrandSynthesisV300Case "gs_reject_crypto_spqr_partial"
      { gsBase with cryptoSpqr := { gsBase.cryptoSpqr with chunksVerified := 3 } },
    mkGrandSynthesisV300Case "gs_reject_decentralized_rekor_split"
      { gsBase with decentRekor := { gsBase.decentRekor with checkpointRootB := 888 } },
    mkGrandSynthesisV300Case "gs_reject_oss_kernel6_smuggle"
      { gsBase with ossKernel6 := { gsBase.ossKernel6 with smuggledCount := 1 } }
  ]

  -- Pillar 47 (v4.0.0): VeriWorldControl Six-Pillar + Kernel #6 Cross-Canon
  let vwCb := VeriWorldControl.canonicalBundle
  let vwCleanInp : TrustedClosure.QedLeafInputs := ⟨49, 49, 0, 0, 0, 0, 0, 12, 100, 1, 1⟩
  let vwSmugInp : TrustedClosure.QedLeafInputs := ⟨49, 49, 0, 0, 0, 0, 1, 12, 100, 1, 1⟩
  let vwAltBundle : VeriWorldControl.VeriWorldBundle :=
    { vwCb with
      os := { vwCb.os with capMask := 255, maxRetries := 5, denials := 0 },
      allowMask := 63,
      reqMask := 42,
      decent := { vwCb.decent with pqcSigBytes := 4627, validatorCount := 10, maxByzantine := 3, witnessCount := 7 },
      oss := { vwCb.oss with buildHashA := 4000047, buildHashB := 4000047 } }
  let veriWorldV40Cases := String.intercalate ",\n" [
    mkVeriWorldRow "vw_accept_canonical_bundle" vwCb vwCleanInp,
    mkVeriWorldRow "vw_accept_alt_high_quorum" vwAltBundle vwCleanInp,
    mkVeriWorldRow "vw_reject_os_dirty_caps" { vwCb with os := { vwCb.os with dirtyCaps := 1 } } vwCleanInp,
    mkVeriWorldRow "vw_reject_os_cap_escalation" { vwCb with os := { vwCb.os with capMask := 5 }, allowMask := 2, reqMask := 7 } vwCleanInp,
    mkVeriWorldRow "vw_reject_crypto_incomplete_chunks" { vwCb with crypto := { vwCb.crypto with chunksReceived := 2 } } vwCleanInp,
    mkVeriWorldRow "vw_reject_decent_dup_witness" { vwCb with decent := { vwCb.decent with duplicateWitnesses := 2 } } vwCleanInp,
    mkVeriWorldRow "vw_reject_learning_anchor_reg" { vwCb with learning := { vwCb.learning with anchorAfter := 42 } } vwCleanInp,
    mkVeriWorldRow "vw_reject_teaching_proof_leak" { vwCb with teaching := { vwCb.teaching with answerLeaked := true } } vwCleanInp,
    mkVeriWorldRow "vw_reject_oss_sorry_nonzero" { vwCb with oss := { vwCb.oss with sorryCount := 1 } } vwCleanInp,
    mkVeriWorldRow "vw_reject_trusted_closure_smuggle" vwCb vwSmugInp
  ]

  -- Pillar 54 (v4.2.0): ProofCarryingPqcAttest (6 vectors: Barrett, Noise, EK/FO, Attest, Socratic, Master)
  let pqcBase := ProofCarryingPqcAttest.canonicalPqcMasterBundle
  let pqcAtt := ProofCarryingPqcAttest.canonicalPqcAttestState
  let emitPqcAttestV42 := String.intercalate ",\n" [
    "    {\n" ++
    "      \"name\": \"pqc_v42_barrett_exact_and_m4_cliff\",\n" ++
    "      \"d10_x2079_exact\": " ++ toString (ProofCarryingPqcAttest.pqcCompressExact .d10 2079) ++ ",\n" ++
    "      \"d10_x2079_ct\": " ++ toString (ProofCarryingPqcAttest.pqcCompressBarrettCT .d10 2079) ++ ",\n" ++
    "      \"d11_x3328_ct\": " ++ toString (ProofCarryingPqcAttest.pqcCompressBarrettCT .d11 3328) ++ ",\n" ++
    "      \"d10_dist_2079\": " ++ toString (ProofCarryingPqcAttest.pqcCircDistModQ 2079 (ProofCarryingPqcAttest.pqcDecompress .d10 640)) ++ "\n" ++
    "    }",
    "    {\n" ++
    "      \"name\": \"pqc_v42_noise_margin_and_sharp_flip\",\n" ++
    "      \"bit0_e831\": " ++ toString (ProofCarryingPqcAttest.pqcCompressExact .d1 ((ProofCarryingPqcAttest.PQC_MLKEM_Q + 1663 - 832) % ProofCarryingPqcAttest.PQC_MLKEM_Q)) ++ ",\n" ++
    "      \"bit1_e831\": " ++ toString (ProofCarryingPqcAttest.pqcCompressExact .d1 ((1665 + ProofCarryingPqcAttest.PQC_MLKEM_Q + 1663 - 832) % ProofCarryingPqcAttest.PQC_MLKEM_Q)) ++ ",\n" ++
    "      \"bit1_e832_flip\": " ++ toString (ProofCarryingPqcAttest.pqcCompressExact .d1 ((1665 + 832) % ProofCarryingPqcAttest.PQC_MLKEM_Q)) ++ "\n" ++
    "    }",
    "    {\n" ++
    "      \"name\": \"pqc_v42_ek_canonical_and_fo_select\",\n" ++
    "      \"ek_canon_ok\": " ++ jsonBool (ProofCarryingPqcAttest.pqcEkAllCanonicalB [0, 17, 1664, 3328]) ++ ",\n" ++
    "      \"ek_3329_reject\": " ++ jsonBool (ProofCarryingPqcAttest.pqcEkAllCanonicalB [3329, 0]) ++ ",\n" ++
    "      \"fo_valid_out\": " ++ jsonNatList (ProofCarryingPqcAttest.pqcFoSelect [1, 2] [1, 2] [9, 9] [7, 7]) ++ ",\n" ++
    "      \"fo_tamper_out\": " ++ jsonNatList (ProofCarryingPqcAttest.pqcFoSelect [1, 2] [1, 3] [9, 9] [7, 7]) ++ "\n" ++
    "    }",
    "    {\n" ++
    "      \"name\": \"pqc_v42_attest_bft_quorum_and_ablations\",\n" ++
    "      \"canon_ok\": " ++ jsonBool (ProofCarryingPqcAttest.pqcAttestAdmit pqcAtt) ++ ",\n" ++
    "      \"div_leak_reject\": " ++ jsonBool (ProofCarryingPqcAttest.pqcAttestAdmit { pqcAtt with elfDivInstructions := 1 }) ++ ",\n" ++
    "      \"underquorum_reject\": " ++ jsonBool (ProofCarryingPqcAttest.pqcAttestAdmit { pqcAtt with validDistinctSigners := 2 }) ++ ",\n" ++
    "      \"k8_vacuity_reject\": " ++ jsonBool (ProofCarryingPqcAttest.pqcAttestAdmit { pqcAtt with k8RefutoVacuous := 1 }) ++ "\n" ++
    "    }",
    "    {\n" ++
    "      \"name\": \"pqc_v42_socratic_antipeek_monotone\",\n" ++
    "      \"valid_credit\": " ++ jsonBool (ProofCarryingPqcAttest.pqcSocraticCredit pqcBase.socratic) ++ ",\n" ++
    "      \"valid_step\": " ++ toString (ProofCarryingPqcAttest.pqcSocraticMasteryStep 3 pqcBase.socratic) ++ ",\n" ++
    "      \"peek_credit\": " ++ jsonBool (ProofCarryingPqcAttest.pqcSocraticCredit { pqcBase.socratic with peekedBeforeCommit := true }) ++ ",\n" ++
    "      \"peek_step\": " ++ toString (ProofCarryingPqcAttest.pqcSocraticMasteryStep 3 { pqcBase.socratic with peekedBeforeCommit := true }) ++ "\n" ++
    "    }",
    "    {\n" ++
    "      \"name\": \"pqc_v42_master_bundle_and_4_ablations\",\n" ++
    "      \"master_ok\": " ++ jsonBool (ProofCarryingPqcAttest.pqcMasterBundleAdmit pqcBase) ++ ",\n" ++
    "      \"ab1_div\": " ++ jsonBool (ProofCarryingPqcAttest.pqcMasterBundleAdmit { pqcBase with attest := { pqcAtt with elfDivInstructions := 1 } }) ++ ",\n" ++
    "      \"ab2_ek\": " ++ jsonBool (ProofCarryingPqcAttest.pqcMasterBundleAdmit { pqcBase with ekCoeffs := [0, 3329] }) ++ ",\n" ++
    "      \"ab3_bft\": " ++ jsonBool (ProofCarryingPqcAttest.pqcMasterBundleAdmit { pqcBase with attest := { pqcAtt with validDistinctSigners := 2 } }) ++ ",\n" ++
    "      \"ab4_peek\": " ++ jsonBool (ProofCarryingPqcAttest.pqcMasterBundleAdmit { pqcBase with socratic := { pqcBase.socratic with peekedBeforeCommit := true } }) ++ "\n" ++
    "    }"
  ]

  let skBase := CertifiedSparseKvSkip.canonicalSparseKvSkipState
  let skDense := CertifiedSparseKvSkip.canonicalSparseKvDenseState
  let skPart := CertifiedSparseKvSkip.canonicalSparseKvPartialState
  let skKept : List (Int × Int) := [(1000, 5), (500, -3)]
  let skOmit : List (Int × Int) := [(1, 8), (1, -6)]
  let skNKeep := CertifiedSparseKvSkip.skWeightedSum skKept
  let skNSkip := CertifiedSparseKvSkip.skWeightedSum skOmit
  let skZKeep := CertifiedSparseKvSkip.skWeightTotal skKept
  let skWSkip := CertifiedSparseKvSkip.skWeightTotal skOmit
  let skDiffAbs := CertifiedSparseKvSkip.skAbsInt (skNKeep * (skZKeep + skWSkip) - (skNKeep + skNSkip) * skZKeep)
  let skBound := 2 * ((skOmit.length : Int) * 1) * skZKeep * 10
  let skSub := CertifiedSparseKvSkip.skVecSubList [7, -2, 5] [4, 2, 1]
  let skQ : List Int := [3, -1, 2]
  let skDot := LinAlg.dotIntList skQ skSub
  let skQNorm := LinAlg.normSqIntList skQ
  let skSubNorm := LinAlg.normSqIntList skSub
  let emitSparseKvV43 := String.intercalate ",\n" [
    "    {\n" ++
    "      \"name\": \"sk_v43_seed_and_omitted_mass\",\n" ++
    "      \"seed_max\": " ++ toString (CertifiedSparseKvSkip.skListMax (-100) [20, 18]) ++ ",\n" ++
    "      \"global_max\": " ++ toString (CertifiedSparseKvSkip.skListMax (-100) [20, 18, 4, 2, 19]) ++ ",\n" ++
    "      \"diff_abs\": " ++ toString skDiffAbs ++ ",\n" ++
    "      \"bound\": " ++ toString skBound ++ ",\n" ++
    "      \"bound_holds\": " ++ jsonBool (decide (skDiffAbs ≤ skBound)) ++ "\n" ++
    "    }",
    "    {\n" ++
    "      \"name\": \"sk_v43_ballot_masks_and_warp_modes\",\n" ++
    "      \"mask_zero\": " ++ toString (CertifiedSparseKvSkip.skBallotMask (List.replicate 32 false)) ++ ",\n" ++
    "      \"mask_partial_4\": " ++ toString (CertifiedSparseKvSkip.skBallotMask [true, true, true, true, false]) ++ ",\n" ++
    "      \"mask_dense_32\": " ++ toString (CertifiedSparseKvSkip.skBallotMask (List.replicate 32 true)) ++ ",\n" ++
    "      \"mode_skip\": " ++ toString (CertifiedSparseKvSkip.skWarpExecMode 0) ++ ",\n" ++
    "      \"mode_dense\": " ++ toString (CertifiedSparseKvSkip.skWarpExecMode CertifiedSparseKvSkip.SK_DENSE_WARP_MASK) ++ ",\n" ++
    "      \"mode_sparse\": " ++ toString (CertifiedSparseKvSkip.skWarpExecMode 15) ++ "\n" ++
    "    }",
    "    {\n" ++
    "      \"name\": \"sk_v43_cauchy_schwarz_page_envelope\",\n" ++
    "      \"dot_val\": " ++ toString skDot ++ ",\n" ++
    "      \"dot_sq\": " ++ toString (skDot * skDot) ++ ",\n" ++
    "      \"q_norm_sq\": " ++ toString skQNorm ++ ",\n" ++
    "      \"diff_norm_sq\": " ++ toString skSubNorm ++ ",\n" ++
    "      \"cs_holds\": " ++ jsonBool (decide (skDot * skDot ≤ skQNorm * skSubNorm)) ++ "\n" ++
    "    }",
    "    {\n" ++
    "      \"name\": \"sk_v43_gate_canonical_modes\",\n" ++
    "      \"skip_admit\": " ++ jsonBool (CertifiedSparseKvSkip.sparseKvSkipAdmit skBase) ++ ",\n" ++
    "      \"dense_skip_admit\": " ++ jsonBool (CertifiedSparseKvSkip.sparseKvSkipAdmit skDense) ++ ",\n" ++
    "      \"dense_exec_admit\": " ++ jsonBool (CertifiedSparseKvSkip.sparseKvExecModeAdmit skDense) ++ ",\n" ++
    "      \"partial_skip_admit\": " ++ jsonBool (CertifiedSparseKvSkip.sparseKvSkipAdmit skPart) ++ ",\n" ++
    "      \"partial_exec_admit\": " ++ jsonBool (CertifiedSparseKvSkip.sparseKvExecModeAdmit skPart) ++ "\n" ++
    "    }",
    "    {\n" ++
    "      \"name\": \"sk_v43_gate_ablations_unseeded_gqa_card\",\n" ++
    "      \"ab1_unseeded\": " ++ jsonBool (CertifiedSparseKvSkip.sparseKvSkipAdmit { skBase with seedIsSubset := false }) ++ ",\n" ++
    "      \"ab2_existential_gqa\": " ++ jsonBool (CertifiedSparseKvSkip.sparseKvSkipAdmit { skBase with gqaAllHeadsDominated := false }) ++ ",\n" ++
    "      \"ab3_dropped_card\": " ++ jsonBool (CertifiedSparseKvSkip.sparseKvSkipAdmit { skBase with cardinalityCounted := false }) ++ "\n" ++
    "    }",
    "    {\n" ++
    "      \"name\": \"sk_v43_gate_ablations_ballot_lanes_k8\",\n" ++
    "      \"ab4_nonzero_ballot\": " ++ jsonBool (CertifiedSparseKvSkip.sparseKvSkipAdmit { skBase with warpMask := 1 }) ++ ",\n" ++
    "      \"ab5_bad_lanes\": " ++ jsonBool (CertifiedSparseKvSkip.sparseKvSkipAdmit { skBase with warpLaneCount := 16 }) ++ ",\n" ++
    "      \"ab6_k8_vacuity\": " ++ jsonBool (CertifiedSparseKvSkip.sparseKvSkipAdmit { skBase with k8RefutoVacuous := 1 }) ++ "\n" ++
    "    }"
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
  "  \"keytile_v29_cases\": [\n" ++ keytileV29Cases ++ "\n  ],\n" ++
  "  \"veristep_v29_cases\": [\n" ++ veristepV29Cases ++ "\n  ],\n" ++
  "  \"coopproof_v29_cases\": [\n" ++ coopProofV29Cases ++ "\n  ],\n" ++
  "  \"certitree_v29_cases\": [\n" ++ certitreeV29Cases ++ "\n  ],\n" ++
  "  \"proofledger_v29_cases\": [\n" ++ proofLedgerV29Cases ++ "\n  ],\n" ++
  "  \"veristack_v29_cases\": [\n" ++ veristackV29Cases ++ "\n  ],\n" ++
  "  \"veriepoch_v29_cases\": [\n" ++ veriEpochV29Cases ++ "\n  ],\n" ++
  "  \"wave87_v29_cases\": [\n" ++ wave87V29Cases ++ "\n  ],\n" ++
  "  \"proofchain_v210_cases\": [\n" ++ proofchainV210Cases ++ "\n  ],\n" ++
  "  \"decompvault_v30_cases\": [\n" ++ decompVaultV30Cases ++ "\n  ],\n" ++
  "  \"peerlead_v30_cases\": [\n" ++ peerLeadV30Cases ++ "\n  ],\n" ++
  "  \"grand_unification_v30_cases\": [\n" ++ grandUnificationV30Cases ++ "\n  ],\n" ++
  "  \"peerlead_v211_cases\": [\n" ++ peerleadV211Cases ++ "\n  ],\n" ++
  "  \"wasmquorum_v211_cases\": [\n" ++ wasmquorumV211Cases ++ "\n  ],\n" ++
  "  \"vericontinuum_cases\": [\n" ++ vericontinuumV31Cases ++ "\n  ],\n" ++
  "  \"verirefine_v30_cases\": [\n" ++ verirefineV30Cases ++ "\n  ],\n" ++
  "  \"foldwasm_v300_cases\": [\n" ++ foldwasmV300Cases ++ "\n  ],\n" ++
  "  \"resilicompress_v30_cases\": [\n" ++ resiliCompressV30Cases ++ "\n  ],\n" ++
  "  \"cross_pillar_v30_cases\": [\n" ++ crossPillarV30Cases ++ "\n  ],\n" ++
  "  \"grand_synthesis_v300_cases\": [\n" ++ grandSynthesisV300Cases ++ "\n  ],\n" ++
  "  \"veriworld_v40_cases\": [\n" ++ veriWorldV40Cases ++ "\n  ],\n" ++
  "  \"byteproofvm_v30_cases\": [\n" ++ emitByteProofVmV30 ++ "\n  ],\n" ++
  "  \"certkernel_mpc_v320_cases\": [\n" ++ emitCertKernelMpcV320 ++ "\n  ],\n" ++
  "  \"cooppool_v400_cases\": [\n" ++ emitCoopPoolV400 ++ "\n  ],\n" ++
  "  \"universal_bridge_v40_cases\": [\n" ++ emitUniversalBridgeV40 ++ "\n  ],\n" ++
  "  \"realcode_cve_v40_cases\": [\n" ++ emitRealCodeCveV40 ++ "\n  ],\n" ++
  "  \"pcek_v41_cases\": [\n" ++ emitPcekV41 ++ "\n  ],\n" ++
  "  \"pcek_v41_crypto_vm_cases\": [\n" ++ emitPcekV41CryptoVm ++ "\n  ],\n" ++
  "  \"pqc_attest_v42_cases\": [\n" ++ emitPqcAttestV42 ++ "\n  ],\n" ++
  "  \"sparse_kv_v43_cases\": [\n" ++ emitSparseKvV43 ++ "\n  ]\n" ++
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
