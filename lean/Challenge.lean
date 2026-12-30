import ConstellationCore

/-!
# The Theorems of ConstellationCore, Restated, and Their Axioms (`Challenge.lean`)

`lake build` builds this file. Structured after the Palomar minimal-import `Challenge.lean`
convention (Pure `Init`-only Lean 4.37.0, `0` Mathlib, `0` external libraries):
- Definitional `example`s verify by `rfl` how every core structure and operator unfolds into
  primitive Lean `Init` types (`Nat`, `Int`, `Bool`, `Fin`, `List`, `UInt32`, `UInt64`).
- 197 curated flagship theorems (spanning all 18 pillars: `RatQ`, `LinAlg`, `FinSum`,
  `CertComb`, `Protocol`, `CryptoPrim`, `ByteSec`, `AbstractEqSat`, `MemLayout`, `Consensus`,
  `WireJson`, `PairwiseWitness`, `BugCert`, `RatInterval`, `CapFlow`, `PinnedRegistry`,
  `GaloisControl`, `FenchelDual`, including `v1.8.0` constructive `isqrtNat`, `reduce`, `clip`,
  sublinear envelopes, `E8` motif bridges, `v1.9.0` `RatQ` ring-hom/e-value/CBF, Pillar 14
  `FinSum`, scoped `WireJson.Golden`, `CryptoPrim.padSha256`, `v2.0.0`
  `PairwiseWitness.ShiftedProj`/`mkVec`, `RatQ` `mul_eqv_mul`/`le_of_eqv_left`/`mul_pos`,
  `WireJson.Golden.buildGoldenRowsChars_noRawCrLf`, `v2.1.0` `ByteSec.asciiLowerByte`,
  `CapFlow`, `PinnedRegistry`, `GaloisControl`, `v2.2.0` `RatQ`
  `mul_zero_eqv`/`zero_mul_eqv`/`mul_lt_mul_of_pos_{right,left}` + monotonicity/cancellation
  companions, `PairwiseWitness.normSq`, `WireJson.Golden.jRat`, `v2.3.0` Evergreen E8 canon,
  and `v2.4.0` Pillar 18 `FenchelDual` + `CryptoPrim` NIST-448 58-repo state/compression motifs)
  are restated as anonymous `example`s with full un-abbreviated types.
- Every `#guard_msgs` block pins the exact live axiom footprint strictly within
  `{propext}` (subset of `{propext, Quot.sound}`; ZERO `Classical.choice`, ZERO `sorryAx`,
  ZERO `Lean.ofReduceBool`, ZERO `Lean.trustCompiler`, ZERO custom axioms).
-/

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

namespace ConstellationCore.Challenge

/-! ## Definitions (Definitional Unfolding Checks) -/

example (n : Int) : RatQ.ofInt n = ⟨n, 1, Nat.zero_lt_one⟩ := rfl
example (a b : RatQ) :
    RatQ.add a b =
      ⟨a.num * (b.den : Int) + b.num * (a.den : Int), a.den * b.den,
        Nat.mul_pos a.den_pos b.den_pos⟩ := rfl
example (a b : RatQ) : RatQ.le a b = (a.num * (b.den : Int) ≤ b.num * (a.den : Int)) := rfl
example (a b : RatQ) : RatQ.lt a b = (a.num * (b.den : Int) < b.num * (a.den : Int)) := rfl
example {n : Nat} (u v : Fin n → Int) : dotInt u v = sumFin (fun i => u i * v i) := rfl
example {n : Nat} (u : Fin n → Int) : normSqInt u = dotInt u u := rfl
example {α : Type u} (p : α → Bool) (x : α) (xs : List α) :
    checkAll p (x :: xs) = (p x && checkAll p xs) := rfl
example (lo hi gap : RatQ) : checkMargin lo hi gap = decide (RatQ.le (RatQ.add lo gap) hi) := rfl
example {S : Type u} (sys : TransSys S) (epoch : S → Nat) :
    EpochMono sys epoch = (∀ s s', sys.step s s' → epoch s ≤ epoch s') := rfl
example (a b : UInt64) : addNoOverflowU64 a b = decide (a.toNat + b.toNat < POW64) := rfl
example (radix lo hi : Nat) : limbVal2 radix lo hi = lo + hi * radix := rfl
example (off len cap : Nat) : sliceInBounds off len cap = decide (off + len ≤ cap) := rfl
example (b : Nat) : isCrLf b = decide (b = 13 ∨ b = 10) := rfl
example (b : Nat) : isPathSep b = decide (b = 47 ∨ b = 92) := rfl
example (hasCL hasTE : Bool) : clTeExclusive hasCL hasTE = !(hasCL && hasTE) := rfl
example (declared payload maxFrame : Nat) :
    frameBoundOk declared payload maxFrame = decide (declared ≤ maxFrame ∧ payload ≤ declared) := rfl
example : Sign.join .pos .unknown = .unknown := rfl
example : Sign.join .pos .nonNeg = .nonNeg := rfl
example (ctx : Nat → Sign) (t : ATerm) : evalSign ctx (.sq t) = Sign.sq (evalSign ctx t) := rfl
example (ctx : Nat → Sign) (start : ATerm) : checkLeChain ctx start [] = true := rfl
example {α : Type u} {β : Type v} (p : α → β → Bool) (x : α) (xs : List α) (y : β) (ys : List β) :
    checkAllZip p (x :: xs) (y :: ys) = (p x y && checkAllZip p xs ys) := rfl
example (nbytes align : Nat) :
    alignPad nbytes align = (if align = 0 then nbytes else ((nbytes + align - 1) / align) * align) := rfl
example (cur factor cap : Nat) :
    mulFitsBound cur factor cap = (if 1 < factor then decide (cur ≤ cap / factor) else decide (cur ≤ cap)) := rfl
example (elems blck : Nat) :
    blockDivisible elems blck = decide (0 < blck ∧ elems % blck = 0) := rfl
example {n : Nat} (vr : VoteRecord n) (cand : Nat) :
    quorumVotes vr cand = Protocol.countFin (votesFor vr cand) := rfl
example (voter cand : LogPos) :
    logUpToDate voter cand =
      (decide (voter.lastTerm < cand.lastTerm) ||
        (decide (voter.lastTerm = cand.lastTerm) && decide (voter.lastIndex ≤ cand.lastIndex))) := rfl
example (a b : RevPair) :
    revLe a b = (a.main < b.main ∨ (a.main = b.main ∧ a.sub ≤ b.sub)) := rfl
example (compacted rev : RevPair) :
    compactionAdmit compacted rev = revLeBool compacted rev := rfl
example (ls : LeaseState) (nowTick : Nat) :
    leaseActive ls nowTick = ((!ls.revoked) && decide (nowTick < ls.grantTick + ls.ttl)) := rfl
example (outer inner : KeyRange) :
    rangeSubsumes outer inner = (decide (outer.lo ≤ inner.lo) && decide (inner.hi ≤ outer.hi)) := rfl
example {α : Type u} (p : α → α → Bool) (x : α) (y : α) (ys : List α) :
    checkNatPairRow p x (y :: ys) = (p x y && checkNatPairRow p x ys) := rfl
example {α : Type u} (p : α → α → Bool) (x : α) (xs : List α) :
    checkAllNatPairs p (x :: xs) = (checkNatPairRow p x xs && checkAllNatPairs p xs) := rfl
example {α : Type u} {β : Type v} (valid : α → β → Bool) (xs : List α) (ys : List β) :
    checkAllValid valid xs ys = checkAllZip valid xs ys := rfl
example {α : Type u} {β : Type v} (valid : α → β → Bool) (pairOk : β → β → Bool)
    (frames : List α) (shifted : List β) :
    checkWitnessCert valid pairOk frames shifted =
      (checkAllValid valid frames shifted && checkAllNatPairs pairOk shifted) := rfl
example (qScale pBound rawNat shiftNat : Nat) :
    checkShiftedLinearLt qScale pBound rawNat shiftNat =
      Nat.blt (qScale * rawNat) (pBound + qScale * shiftNat) := rfl
example (bs : List Nat) : sha256Hex bs = digest256ToHex (sha256Bytes bs) := rfl
example (cs : List ClauseResult) :
    allClausesPass (ClauseResult.pass :: cs) = allClausesPass cs := rfl
example (s : SlotSummary) : slotSummaryOk s = allClausesPass s.clauses := rfl
example {S : Type u} (initCore : S → Prop) (viol : S → Bool) (st : ObsState S) :
    obsInit initCore viol st = (initCore st.core ∧ st.violated = viol st.core) := rfl
example {S : Type u} (rawStep : S → S → Prop) (viol : S → Bool) (st st' : ObsState S) :
    obsStep rawStep viol st st' = (rawStep st.core st'.core ∧ st'.violated = (st.violated || viol st'.core)) := rfl
example {S : Type u} (initCore : S → Prop) (rawStep : S → S → Prop) (viol : S → Bool) :
    obsSys initCore rawStep viol = ⟨obsInit initCore viol, obsStep rawStep viol⟩ := rfl
example {S : Type u} (st : ObsState S) : noViolation st = (st.violated = false) := rfl
example (r : ParityRow) : parityRowOk r = (r.leanAccept == r.implAccept) := rfl
example (iv : QInterval) (x : RatQ) :
    contains iv x = (RatQ.le iv.lo x ∧ RatQ.le x iv.hi) := rfl
example (iv1 iv2 : QInterval) :
    subset iv1 iv2 = (RatQ.le iv2.lo iv1.lo ∧ RatQ.le iv1.hi iv2.hi) := rfl
example (iv : QInterval) (x : RatQ) :
    checkContains iv x = (RatQ.bleRat iv.lo x && RatQ.bleRat x iv.hi) := rfl
example (iv1 iv2 : QInterval) :
    checkSubset iv1 iv2 = (RatQ.bleRat iv2.lo iv1.lo && RatQ.bleRat iv1.hi iv2.hi) := rfl
example (iv : QInterval) : RatInterval.width iv = RatQ.sub iv.hi iv.lo := rfl
example (iv1 iv2 : QInterval) :
    RatInterval.add iv1 iv2 =
      ⟨RatQ.add iv1.lo iv2.lo, RatQ.add iv1.hi iv2.hi, RatQ.add_le_add iv1.valid iv2.valid⟩ := rfl
example (iv1 iv2 : QInterval) :
    RatInterval.sub iv1 iv2 = RatInterval.add iv1 (RatInterval.neg iv2) := rfl
example (a : RatQ) : RatQ.reduce a = RatQ.mkNorm a.num a.den := rfl
example (x lo hi : RatQ) : RatQ.clip x lo hi = RatQ.minQ hi (RatQ.maxQ lo x) := rfl
example (n : Nat) : RatQ.isqrtNat n = RatQ.isqrtAux n n := rfl
example (a b : RatQ) : RatQ.equiv a b = RatQ.eqv a b := rfl
example (n : Nat) (f : Fin n → Int) : FinSum.finSum n f = LinAlg.sumFin f := rfl
example (xs : List Int) : FinSum.listSum xs = LinAlg.sumInt xs := rfl
example (s : Nat) (cs : List Nat) : PairwiseWitness.mkVec s cs = ⟨s, cs⟩ := rfl
example (p q : PairwiseWitness.ShiftedProj) :
    PairwiseWitness.shiftedProjDot p q =
      PairwiseWitness.dotShiftedInt (p.shift : Int) (q.shift : Int) p.coords q.coords := rfl
example (bound : Int) (p q : PairwiseWitness.ShiftedProj) :
    PairwiseWitness.checkShiftedProjBound bound p q =
      (decide (p.shift = q.shift) &&
        decide (p.coords.length = q.coords.length) &&
        decide (PairwiseWitness.shiftedProjDot p q ≤ bound)) := rfl
example (bound : Int) (ps : List PairwiseWitness.ShiftedProj) :
    PairwiseWitness.checkAllShiftedProjPairs bound ps =
      PairwiseWitness.checkAllNatPairs (PairwiseWitness.checkShiftedProjBound bound) ps := rfl
example (cs : List Char) : WireJson.Golden.jsonEscapeChars cs = WireJson.escapeJsonChars cs := rfl
example : WireJson.Golden.buildGoldenRowsChars [] = ['[', ']'] := rfl
example (i l p : List Char) (e : Bool) :
    WireJson.Golden.buildGoldenRowsChars [(i, l, e, p)] =
      ['['] ++ WireJson.Golden.renderRowChars i l e p ++ [']'] := rfl
example (id label payload : String) (expected : Bool) :
    WireJson.Golden.mkRow id label expected payload = ⟨id, label, expected, payload⟩ := rfl
example (msg : List Nat) : CryptoPrim.padSha256 msg = CryptoPrim.sha256Pad msg := rfl
example (a : Int) (as : List Int) :
    PairwiseWitness.normSq (a :: as) = a * a + PairwiseWitness.normSq as := rfl
example (p : PairwiseWitness.ShiftedProj) :
    PairwiseWitness.shiftedProjNormSq p = PairwiseWitness.shiftedProjDot p p := rfl
example (r : RatQ) :
    WireJson.Golden.jRat r = String.ofList (WireJson.Golden.jRatChars r) := rfl
example (r : RatQ) :
    WireJson.Golden.jRatPair r = String.ofList (WireJson.Golden.jRatPairChars r) := rfl
example (bs : List Nat) : ByteSec.asciiLowerBytes bs = bs.map ByteSec.asciiLowerByte := rfl
example (a b : Nat) :
    ByteSec.asciiByteEqIgnoreCase a b = Nat.beq (ByteSec.asciiLowerByte a) (ByteSec.asciiLowerByte b) := rfl
example (a : Bool) (as : CapFlow.ReaderMask) : CapFlow.maskGet (a :: as) 0 = a := rfl
example (sub sup : CapFlow.ReaderMask) :
    CapFlow.readerSubset sub sup = (∀ i : Nat, CapFlow.maskGet sub i = true → CapFlow.maskGet sup i = true) := rfl
example (c1 c2 : CapFlow.Cap) :
    CapFlow.capJoin c1 c2 = ⟨CapFlow.taintJoin c1.taint c2.taint, CapFlow.readerInter c1.readers c2.readers⟩ := rfl
example (pc v : CapFlow.Cap) : CapFlow.modeCap .strictPc pc v = CapFlow.capJoin pc v := rfl
example (pc condCap : CapFlow.Cap) :
    CapFlow.branchPc .strictPc pc condCap = CapFlow.capJoin pc condCap := rfl
example (prePc raisedPc : CapFlow.Cap) :
    CapFlow.catchPc .strictPc prePc raisedPc = CapFlow.capJoin prePc raisedPc := rfl
example (c : CapFlow.Cap) (req : CapFlow.ReaderMask) :
    CapFlow.policyAllows c req =
      (match c.taint with | .trusted => CapFlow.readerSubsetB req c.readers | .untrusted => false) := rfl
example (payload : List Nat) :
    PinnedRegistry.entryHygieneOk payload =
      (ByteSec.allBytes payload && ByteSec.noNullBytes payload && ByteSec.noCtlHeader payload) := rfl
example (e : PinnedRegistry.PinnedEntry) :
    PinnedRegistry.checkEntryPin e =
      (PinnedRegistry.entryHygieneOk e.payload &&
        CryptoPrim.digestEq (CryptoPrim.sha256Bytes e.payload) e.pinnedDigest) := rfl
example (reg : List PinnedRegistry.PinnedEntry) (sid eid : Nat) :
    PinnedRegistry.dispatchPinned reg sid eid =
      (match PinnedRegistry.lookupScoped reg sid eid with
        | none => none
        | some e => match PinnedRegistry.checkEntryPin e with | true => some e | false => none) := rfl
example {m n : Nat} (rel : Fin m → Fin n → Bool) (C : GaloisControl.Mask m) :
    GaloisControl.galoisAlpha rel C = (fun t => GaloisControl.anyFin m (fun c => C c && rel c t)) := rfl
example {m n : Nat} (rel : Fin m → Fin n → Bool) (T : GaloisControl.Mask n) :
    GaloisControl.galoisGamma rel T = (fun c => GaloisControl.allFin n (fun t => !rel c t || T t)) := rfl
example (n : Nat) (weights : Fin n → Int) (cov : GaloisControl.Mask n) :
    GaloisControl.coveredSurface n weights cov = FinSum.finSum n (fun t => if cov t then weights t else 0) := rfl
example (n : Nat) (weights : Fin n → Int) (cov : GaloisControl.Mask n) :
    GaloisControl.residualSurface n weights cov = FinSum.finSum n (fun t => if cov t then 0 else weights t) := rfl
example (init : RatQ) (factors : List RatQ) :
    GaloisControl.eProcessValue init factors = RatQ.mul init (GaloisControl.ratListProd factors) := rfl
example (init alpha : RatQ) (factors : List RatQ) :
    GaloisControl.checkVilleThreshold init alpha factors =
      (RatQ.bltRat RatQ.zero init &&
        CertComb.checkAll (fun f => RatQ.bltRat RatQ.zero f) factors &&
        RatQ.bleRat RatQ.one (RatQ.mul (GaloisControl.eProcessValue init factors) alpha)) := rfl
example (pi tpr tnr : RatQ) :
    GaloisControl.ppvDen pi tpr tnr =
      RatQ.add (RatQ.mul pi tpr) (RatQ.mul (RatQ.sub RatQ.one pi) (RatQ.sub RatQ.one tnr)) := rfl
example (e : FenchelDual.FenchelLagEntry) :
    e.c = e.K + e.lin + e.quad := rfl
example (M : Int) (e : FenchelDual.FenchelLagEntry) :
    e.dualLowerBound M =
      2 * M * (e.w * e.K) - e.w * e.w -
        2 * M * (AbstractEqSat.intAbs e.w * e.L) -
        2 * M * (AbstractEqSat.intAbs e.w * e.q) := rfl
example (k k_hat : UInt16) :
    FenchelDual.xorU16 k k_hat = UInt16.ofNat (FenchelDual.xorBits 16 k.toNat k_hat.toNat) := rfl
example (x : UInt16) :
    FenchelDual.splitU16 x = (FenchelDual.splitHiU16 x, FenchelDual.splitLoU16 x) := rfl
example (hi lo : UInt8) :
    FenchelDual.joinU16 hi lo = UInt16.ofNat (hi.toNat * 256 + lo.toNat) := rfl
example : CryptoPrim.nist448Msg = CryptoPrim.nist448BitBytes := rfl

/-! ## Pillar 1: `ConstellationCore.RatQ` (6 Flagship Theorems) -/

example (x : Int) : (0 : Int) ≤ x * x :=
  RatQ.int_sq_nonneg x

example (a b : Int) : 2 * a * b ≤ a * a + b * b :=
  RatQ.int_am_gm a b

example {a b c : RatQ} (hab : RatQ.le a b) (hbc : RatQ.le b c) : RatQ.le a c :=
  RatQ.le_trans hab hbc

example {a b c d : RatQ} (hab : RatQ.le a b) (hcd : RatQ.le c d) :
    RatQ.le (RatQ.add a c) (RatQ.add b d) :=
  RatQ.add_le_add hab hcd

example {a b c : RatQ} (h : RatQ.le a b) (hc : RatQ.le RatQ.zero c) :
    RatQ.le (RatQ.mul c a) (RatQ.mul c b) :=
  RatQ.mul_le_mul_of_nonneg_left h hc

example (a b : RatQ) :
    RatQ.le (RatQ.mul (RatQ.ofInt 2) (RatQ.mul a b)) (RatQ.add (RatQ.sq a) (RatQ.sq b)) :=
  RatQ.ratq_am_gm a b

/-! ## Pillar 2: `ConstellationCore.LinAlg` (6 Flagship Theorems) -/

example {n : Nat} (f g : Fin n → Int) :
    sumFin (fun i => f i + g i) = sumFin f + sumFin g :=
  LinAlg.sumFin_add f g

example {m n : Nat} (f : Fin m → Fin n → Int) :
    sumFin (fun i => sumFin (fun j => f i j)) =
    sumFin (fun j => sumFin (fun i => f i j)) :=
  LinAlg.sumFin_swap f

example {n : Nat} (u v : Fin n → Int) : dotInt u v = dotInt v u :=
  LinAlg.dotInt_comm u v

example {n : Nat} (u : Fin n → Int) : (0 : Int) ≤ normSqInt u :=
  LinAlg.normSqInt_nonneg u

example {n : Nat} (u v : Fin n → Int) :
    sumFin (fun i => sumFin (fun j =>
      (u i * v j - u j * v i) * (u i * v j - u j * v i))) =
    2 * (normSqInt u * normSqInt v - dotInt u v * dotInt u v) :=
  LinAlg.lagrange_identity u v

example {n : Nat} (u v : Fin n → Int) :
    dotInt u v * dotInt u v ≤ normSqInt u * normSqInt v :=
  LinAlg.cauchy_schwarz_int u v

/-! ## Pillar 3: `ConstellationCore.CertComb` (6 Flagship Theorems) -/

example {α : Type u} (p : α → Bool) (xs : List α) (h : checkAll p xs = true) :
    ∀ x, x ∈ xs → p x = true :=
  CertComb.checkAll_sound p xs h

example {α : Type u} (p : α → Bool) (xs : List α) :
    checkAll p xs = true ↔ ∀ x, x ∈ xs → p x = true :=
  CertComb.checkAll_iff p xs

example {α : Type u} (p : α → α → Bool) (xs : List α) (h : checkAllPairs p xs = true) :
    ∀ x, x ∈ xs → ∀ y, y ∈ xs → p x y = true :=
  CertComb.checkAllPairs_sound p xs h

example (xs : List Int) (h : witnessAllNonzero xs = true) :
    ∀ x, x ∈ xs → x ≠ 0 :=
  CertComb.witnessAllNonzero_sound xs h

example (lo hi gap : RatQ) (h : checkMargin lo hi gap = true) :
    RatQ.le (RatQ.add lo gap) hi :=
  CertComb.checkMargin_sound lo hi gap h

example {lo hi gap : RatQ} (h : checkMargin lo hi gap = true)
    (hpos : RatQ.lt RatQ.zero gap) : RatQ.lt lo hi :=
  CertComb.checkMargin_strict h hpos

/-! ## Pillar 4: `ConstellationCore.Protocol` (6 Flagship Theorems) -/

example {S : Type u} (sys : TransSys S) (Inv : S → Prop) (h : InvPreserved sys Inv) :
    ∀ s, Reachable sys s → Inv s :=
  Protocol.inv_holds_all_reachable sys Inv h

example {S : Type u} (sys : TransSys S) (epoch : S → Nat)
    (hmono : EpochMono sys epoch) {s0 s : S} (hr : ReachableFrom sys s0 s) :
    epoch s0 ≤ epoch s :=
  Protocol.epoch_mono_reachable sys epoch hmono hr

example {S : Type u} (sys : TransSys S) (epoch : S → Nat)
    (hmono : EpochMono sys epoch) {s0 s : S} (hr : ReachableFrom sys s0 s)
    (hlt : epoch s < epoch s0) : False :=
  Protocol.epoch_no_rollback sys epoch hmono hr hlt

example {n q : Nat} (Q1 Q2 : Fin n → Bool)
    (h1 : q ≤ countFin Q1) (h2 : q ≤ countFin Q2) (hmaj : n < 2 * q) :
    ∃ v : Fin n, Q1 v = true ∧ Q2 v = true :=
  Protocol.quorum_intersection Q1 Q2 h1 h2 hmaj

example (x : RatQ) (hx : RatQ.le RatQ.zero x) :
    RatQ.le (logLowerNonneg x) (padeLogNonneg x) ∧ RatQ.le (padeLogNonneg x) x :=
  Protocol.log_tangent_sandwich x hx

example {n : Nat} (p q : Fin n → RatQ) (hq : ∀ i, RatQ.lt RatQ.zero (q i)) :
    RatQ.le RatQ.zero (chiSqFin p q hq) :=
  Protocol.chiSqFin_nonneg p q hq

/-! ## Pillar 5: `ConstellationCore.CryptoPrim` (6 Flagship Theorems) -/

example (a b : UInt64) (h : addNoOverflowU64 a b = true) :
    (a + b).toNat = a.toNat + b.toNat :=
  CryptoPrim.addNoOverflowU64_sound a b h

example (radix lo1 hi1 lo2 hi2 : Nat) :
    limbVal2 radix (limbAdd2 radix lo1 hi1 lo2 hi2).1 (limbAdd2 radix lo1 hi1 lo2 hi2).2 =
    limbVal2 radix lo1 hi1 + limbVal2 radix lo2 hi2 :=
  CryptoPrim.limbVal2_add radix lo1 hi1 lo2 hi2

example : sha256K.length = 64 :=
  CryptoPrim.sha256K_length

example : sha256Bytes [] = nistEmptyDigest :=
  CryptoPrim.sha256_empty_nist

example : sha256Bytes nistAbcBytes = nistAbcDigest :=
  CryptoPrim.sha256_abc_nist

example : sha256Bytes nist448BitBytes = nist448BitDigest :=
  CryptoPrim.sha256_448bit_nist

/-! ## Pillar 6: `ConstellationCore.ByteSec` (6 Flagship Theorems) -/

example (off len cap subOff subLen : Nat)
    (hwin : sliceInBounds off len cap = true)
    (hsub : sliceInBounds subOff subLen len = true) :
    sliceInBounds (off + subOff) subLen cap = true :=
  ByteSec.subwindow_safe off len cap subOff subLen hwin hsub

example (off len cap split : Nat)
    (hwin : sliceInBounds off len cap = true) (hsp : split ≤ len) :
    sliceInBounds off split cap = true ∧
    sliceInBounds (off + split) (len - split) cap = true :=
  ByteSec.prefix_suffix_partition_safe off len cap split hwin hsp

example (bs : List Nat) (h : noCtlHeader bs = true) :
    noCrLfInject bs = true :=
  ByteSec.noCtlHeader_implies_noCrLf bs h

example (pfx sfx : List Nat) :
    headerSanitized (pfx ++ (13 :: 10 :: sfx)) = false :=
  ByteSec.headerSanitized_rejects_smuggling pfx sfx

example (root rel : List Nat) (h : confinedUnderRoot root rel = true) :
    pathNormalizedSafe (joinPath root rel) = true ∧
    isPrefixOf root (joinPath root rel) = true ∧
    (∀ b, b ∈ joinPath root rel → b ≠ 0 ∧ b ≠ 92) ∧
    hasDotDotSeg (joinPath root rel) = false :=
  ByteSec.confinedUnderRoot_sound root rel h

example (hasCL hasTE : Bool) (h : clTeExclusive hasCL hasTE = true) :
    ¬(hasCL = true ∧ hasTE = true) :=
  ByteSec.clTeExclusive_rejects_dual_framing hasCL hasTE h

/-! ## Strict Exact Axiom Pinning (<= `{propext}`, ZERO `Classical.choice`, ZERO `sorryAx`) -/

/-- info: 'ConstellationCore.RatQ.int_sq_nonneg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.RatQ.int_sq_nonneg

/-- info: 'ConstellationCore.RatQ.int_am_gm' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.RatQ.int_am_gm

/-- info: 'ConstellationCore.RatQ.le_trans' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.RatQ.le_trans

/-- info: 'ConstellationCore.RatQ.add_le_add' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.RatQ.add_le_add

/-- info: 'ConstellationCore.RatQ.mul_le_mul_of_nonneg_left' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.RatQ.mul_le_mul_of_nonneg_left

/-- info: 'ConstellationCore.RatQ.ratq_am_gm' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.RatQ.ratq_am_gm

/-- info: 'ConstellationCore.LinAlg.sumFin_add' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.LinAlg.sumFin_add

/-- info: 'ConstellationCore.LinAlg.sumFin_swap' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.LinAlg.sumFin_swap

/-- info: 'ConstellationCore.LinAlg.dotInt_comm' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.LinAlg.dotInt_comm

/-- info: 'ConstellationCore.LinAlg.normSqInt_nonneg' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.LinAlg.normSqInt_nonneg

/-- info: 'ConstellationCore.LinAlg.lagrange_identity' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.LinAlg.lagrange_identity

/-- info: 'ConstellationCore.LinAlg.cauchy_schwarz_int' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.LinAlg.cauchy_schwarz_int

/-- info: 'ConstellationCore.CertComb.checkAll_sound' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.CertComb.checkAll_sound

/-- info: 'ConstellationCore.CertComb.checkAll_iff' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.CertComb.checkAll_iff

/-- info: 'ConstellationCore.CertComb.checkAllPairs_sound' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.CertComb.checkAllPairs_sound

/-- info: 'ConstellationCore.CertComb.witnessAllNonzero_sound' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.CertComb.witnessAllNonzero_sound

/-- info: 'ConstellationCore.CertComb.checkMargin_sound' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.CertComb.checkMargin_sound

/-- info: 'ConstellationCore.CertComb.checkMargin_strict' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.CertComb.checkMargin_strict

/-- info: 'ConstellationCore.Protocol.inv_holds_all_reachable' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.Protocol.inv_holds_all_reachable

/-- info: 'ConstellationCore.Protocol.epoch_mono_reachable' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.Protocol.epoch_mono_reachable

/-- info: 'ConstellationCore.Protocol.epoch_no_rollback' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.Protocol.epoch_no_rollback

/-- info: 'ConstellationCore.Protocol.quorum_intersection' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.Protocol.quorum_intersection

/-- info: 'ConstellationCore.Protocol.log_tangent_sandwich' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.Protocol.log_tangent_sandwich

/-- info: 'ConstellationCore.Protocol.chiSqFin_nonneg' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.Protocol.chiSqFin_nonneg

/-- info: 'ConstellationCore.CryptoPrim.addNoOverflowU64_sound' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.CryptoPrim.addNoOverflowU64_sound

/-- info: 'ConstellationCore.CryptoPrim.limbVal2_add' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.CryptoPrim.limbVal2_add

/-- info: 'ConstellationCore.CryptoPrim.sha256K_length' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.CryptoPrim.sha256K_length

/-- info: 'ConstellationCore.CryptoPrim.sha256_empty_nist' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.CryptoPrim.sha256_empty_nist

/-- info: 'ConstellationCore.CryptoPrim.sha256_abc_nist' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.CryptoPrim.sha256_abc_nist

/-- info: 'ConstellationCore.CryptoPrim.sha256_448bit_nist' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.CryptoPrim.sha256_448bit_nist

/-- info: 'ConstellationCore.ByteSec.subwindow_safe' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.ByteSec.subwindow_safe

/-- info: 'ConstellationCore.ByteSec.prefix_suffix_partition_safe' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.ByteSec.prefix_suffix_partition_safe

/-- info: 'ConstellationCore.ByteSec.noCtlHeader_implies_noCrLf' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.ByteSec.noCtlHeader_implies_noCrLf

/-- info: 'ConstellationCore.ByteSec.headerSanitized_rejects_smuggling' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.ByteSec.headerSanitized_rejects_smuggling

/-- info: 'ConstellationCore.ByteSec.confinedUnderRoot_sound' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.ByteSec.confinedUnderRoot_sound

/-- info: 'ConstellationCore.ByteSec.clTeExclusive_rejects_dual_framing' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.ByteSec.clTeExclusive_rejects_dual_framing

/-! ## Pillar 7: `ConstellationCore.AbstractEqSat` (6 Flagship Theorems) -/

example (a b : Sign) : Sign.join a b = Sign.join b a :=
  AbstractEqSat.sign_join_comm a b

example (ctx : Nat → Sign) (env : Nat → Int) (hctx : CtxSound ctx env) (t : ATerm) :
    (evalSign ctx t).holds (evalTerm env t) :=
  AbstractEqSat.evalSign_sound ctx env hctx t

example (eps a b : Int) : 2 * eps * a * b ≤ eps * eps * (a * a) + b * b :=
  AbstractEqSat.weighted_young_cleared eps a b

example {a b c : Int} (ha : (0 : Int) < a) (hdet : (0 : Int) ≤ a * c - b * b) (x y : Int) :
    (0 : Int) ≤ a * (x * x) + 2 * b * x * y + c * (y * y) :=
  AbstractEqSat.schur_2x2_psd_cleared ha hdet x y

example (x y : Int) : intAbs (x + y) ≤ intAbs x + intAbs y :=
  AbstractEqSat.intAbs_triangle x y

example (ctx : Nat → Sign) (env : Nat → Int) (hctx : CtxSound ctx env)
    (steps : List ATerm) (start : ATerm) (h : checkLeChain ctx start steps = true) :
    evalTerm env start ≤ evalTerm env (lastTerm start steps) :=
  AbstractEqSat.checkLeChain_sound ctx env hctx steps start h

/-- info: 'ConstellationCore.AbstractEqSat.sign_join_comm' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.AbstractEqSat.sign_join_comm

/-- info: 'ConstellationCore.AbstractEqSat.evalSign_sound' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.AbstractEqSat.evalSign_sound

/-- info: 'ConstellationCore.AbstractEqSat.weighted_young_cleared' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.AbstractEqSat.weighted_young_cleared

/-- info: 'ConstellationCore.AbstractEqSat.schur_2x2_psd_cleared' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.AbstractEqSat.schur_2x2_psd_cleared

/-- info: 'ConstellationCore.AbstractEqSat.intAbs_triangle' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.AbstractEqSat.intAbs_triangle

/-- info: 'ConstellationCore.AbstractEqSat.checkLeChain_sound' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.AbstractEqSat.checkLeChain_sound

/-! ## Pillar 8: `ConstellationCore.MemLayout` (6 Flagship Theorems) -/

example (a : Nat) (h : isPow2Nat a = true) : 0 < a ∧ ∃ k, a = 2 ^ k :=
  MemLayout.isPow2Nat_sound a h

example (nbytes align : Nat) (hpos : 0 < align) :
    nbytes ≤ alignPad nbytes align ∧ alignPad nbytes align % align = 0 :=
  MemLayout.alignPad_ge_and_aligned nbytes align hpos

example (nbytes align : Nat) (hpos : 0 < align) :
    alignPad (alignPad nbytes align) align = alignPad nbytes align :=
  MemLayout.alignPad_idempotent nbytes align hpos

example (d0 d1 d2 d3 cap : Nat) (h : shape4dFitsBound d0 d1 d2 d3 cap = true) :
    d0 * d1 * d2 * d3 ≤ cap :=
  MemLayout.shape4dFitsBound_sound d0 d1 d2 d3 cap h

example (elems blck : Nat) (h : blockDivisible elems blck = true) :
    (elems / blck) * blck = elems :=
  MemLayout.blockDivisible_reconstruct elems blck h

example (baseOff subOff subLen totalCap align : Nat)
    (h : mmapSubrangeSafe baseOff subOff subLen totalCap align = true) :
    (0 < align ∧ ∃ k, align = 2 ^ k) ∧
    baseOff % align = 0 ∧
    subOff % align = 0 ∧
    noOverflowWindow (baseOff + subOff) subLen totalCap :=
  MemLayout.mmapSubrangeSafe_sound baseOff subOff subLen totalCap align h

/-- info: 'ConstellationCore.MemLayout.isPow2Nat_sound' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.MemLayout.isPow2Nat_sound

/-- info: 'ConstellationCore.MemLayout.alignPad_ge_and_aligned' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.MemLayout.alignPad_ge_and_aligned

/-- info: 'ConstellationCore.MemLayout.alignPad_idempotent' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.MemLayout.alignPad_idempotent

/-- info: 'ConstellationCore.MemLayout.shape4dFitsBound_sound' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.MemLayout.shape4dFitsBound_sound

/-- info: 'ConstellationCore.MemLayout.blockDivisible_reconstruct' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.MemLayout.blockDivisible_reconstruct

/-- info: 'ConstellationCore.MemLayout.mmapSubrangeSafe_sound' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.MemLayout.mmapSubrangeSafe_sound

/-! ## Pillar 9: `ConstellationCore.Consensus` (6 Flagship Theorems) -/

example {n q : Nat} (vr : VoteRecord n) (c1 c2 : Nat)
    (h1 : q ≤ quorumVotes vr c1) (h2 : q ≤ quorumVotes vr c2) (hmaj : n < 2 * q) :
    c1 = c2 :=
  Consensus.election_safety vr c1 c2 h1 h2 hmaj

example (hist : LogHistory) (log1 log2 : List LogEntry)
    (hv1 : LogValid hist log1) (hv2 : LogValid hist log2)
    {idx : Nat} (h1 : idx < log1.length) (h2 : idx < log2.length)
    (hterm : log1[idx].term = log2[idx].term)
    (j : Nat) (hj : j ≤ idx) :
    log1[j]'(Nat.lt_of_le_of_lt hj h1) = log2[j]'(Nat.lt_of_le_of_lt hj h2) :=
  Consensus.log_matching_prefix hist log1 log2 hv1 hv2 h1 h2 hterm j hj

example {a b c : LogPos} (hab : logUpToDate a b = true) (hbc : logUpToDate b c = true) :
    logUpToDate a c = true :=
  Consensus.logUpToDate_trans hab hbc

example {S : Type u} (sys : TransSys S) (commitIndex : S → Nat)
    (hmono : EpochMono sys commitIndex) {s0 s : S} (hr : ReachableFrom sys s0 s) :
    commitIndex s0 ≤ commitIndex s ∧ ¬ (commitIndex s < commitIndex s0) :=
  Consensus.commit_mono_no_rollback sys commitIndex hmono hr

example (compacted rev : RevPair) (hstale : revLt rev compacted) :
    compactionAdmit compacted rev = false :=
  Consensus.compaction_rejects_stale compacted rev hstale

example (outer inner : KeyRange) (h : rangeSubsumes outer inner = true) :
    ∀ k, keyInRange inner k → keyInRange outer k :=
  Consensus.rangeSubsumes_sound outer inner h

/-- info: 'ConstellationCore.Consensus.election_safety' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.Consensus.election_safety

/-- info: 'ConstellationCore.Consensus.log_matching_prefix' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.Consensus.log_matching_prefix

/-- info: 'ConstellationCore.Consensus.logUpToDate_trans' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.Consensus.logUpToDate_trans

/-- info: 'ConstellationCore.Consensus.commit_mono_no_rollback' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.Consensus.commit_mono_no_rollback

/-- info: 'ConstellationCore.Consensus.compaction_rejects_stale' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.Consensus.compaction_rejects_stale

/-- info: 'ConstellationCore.Consensus.rangeSubsumes_sound' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.Consensus.rangeSubsumes_sound

/-! ## Pillar 10: `ConstellationCore.WireJson` (6 Flagship Theorems) -/

example (v : Nat) (hv : v < CryptoPrim.POW32) :
    readBE32 (writeBE32 v) = some v :=
  WireJson.readBE32_writeBE32_roundtrip v hv

example (v : Nat) (hv : v < CryptoPrim.POW64) :
    readBE64 (writeBE64 v) = some v :=
  WireJson.readBE64_writeBE64_roundtrip v hv

example (bs : List Nat) (h : bs.length < 4) :
    readBE32 bs = none :=
  WireJson.readBE32_short_none bs h

example {a b : Nat} (ha : a < 16) (hb : b < 16) (h : hexDigit a = hexDigit b) :
    a = b :=
  WireJson.hexDigit_injective ha hb h

example (bs : List Nat) :
    (bytesToHexChars bs).length = 2 * bs.length :=
  WireJson.bytesToHexChars_length bs

example (cs : List Char) :
    noRawCrLfChars (escapeJsonChars cs) = true :=
  WireJson.escapeJsonChars_noRawCrLf cs

/-- info: 'ConstellationCore.WireJson.readBE32_writeBE32_roundtrip' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.WireJson.readBE32_writeBE32_roundtrip

/-- info: 'ConstellationCore.WireJson.readBE64_writeBE64_roundtrip' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.WireJson.readBE64_writeBE64_roundtrip

/-- info: 'ConstellationCore.WireJson.readBE32_short_none' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.WireJson.readBE32_short_none

/-- info: 'ConstellationCore.WireJson.hexDigit_injective' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.WireJson.hexDigit_injective

/-- info: 'ConstellationCore.WireJson.bytesToHexChars_length' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.WireJson.bytesToHexChars_length

/-- info: 'ConstellationCore.WireJson.escapeJsonChars_noRawCrLf' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.WireJson.escapeJsonChars_noRawCrLf

/-! ## Pillar 11: `ConstellationCore.PairwiseWitness` (6 Flagship Theorems) -/

example {α : Type u} (p : α → α → Bool) (xs : List α)
    (h : checkAllNatPairs p xs = true) :
    ∀ (i j : Nat) (hi : i < xs.length) (hj : j < xs.length), i < j → p xs[i] xs[j] = true :=
  PairwiseWitness.checkAllNatPairs_sound p xs h

example {α : Type u} (p : α → α → Bool) (xs : List α) :
    checkAllNatPairs p xs = true ↔
    ∀ (i j : Nat) (hi : i < xs.length) (hj : j < xs.length), i < j → p xs[i] xs[j] = true :=
  PairwiseWitness.checkAllNatPairs_iff p xs

example {α : Type u} (p : α → α → Bool) {xs ys : List α}
    (hsub : List.Sublist xs ys) (hy : checkAllNatPairs p ys = true) :
    checkAllNatPairs p xs = true :=
  PairwiseWitness.checkAllNatPairs_sublist p hsub hy

example {α : Type u} {β : Type v}
    (valid : α → β → Bool) (pairOk : β → β → Bool) (Rel : α → α → Prop)
    (frames : List α) (shifted : List β)
    (hCert : checkWitnessCert valid pairOk frames shifted = true)
    (hBridge : ∀ (f1 f2 : α) (s1 s2 : β),
      valid f1 s1 = true → valid f2 s2 = true → pairOk s1 s2 = true → Rel f1 f2) :
    ∀ (i j : Nat) (hi : i < frames.length) (hj : j < frames.length),
      i < j → Rel frames[i] frames[j] :=
  PairwiseWitness.witness_pairwise_lift valid pairOk Rel frames shifted hCert hBridge

example (s qSq rhsBound : Nat) (xs ys : List Nat) (hlen : xs.length = ys.length)
    (hchk : checkShiftedSqLt qSq rhsBound
      (dotListNat xs ys + xs.length * (s * s))
      (s * (sumListNat xs + sumListNat ys)) = true) :
    dotShiftedInt (s : Int) (s : Int) xs ys ≤ 0 ∨
      (qSq : Int) * (dotShiftedInt (s : Int) (s : Int) xs ys *
        dotShiftedInt (s : Int) (s : Int) xs ys) < (rhsBound : Int) :=
  PairwiseWitness.shiftedDot_bound_sound s qSq rhsBound xs ys hlen hchk

example (si sj qScale pBound : Nat) (xs ys : List Nat) (hlen : xs.length = ys.length)
    (hchk : checkShiftedLinearLt qScale pBound
      (dotListNat xs ys + xs.length * (si * sj))
      (sj * sumListNat xs + si * sumListNat ys) = true) :
    (qScale : Int) * dotShiftedInt (si : Int) (sj : Int) xs ys < (pBound : Int) :=
  PairwiseWitness.shiftedDot_linear_lt_sound si sj qScale pBound xs ys hlen hchk

/-- info: 'ConstellationCore.PairwiseWitness.checkAllNatPairs_sound' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.PairwiseWitness.checkAllNatPairs_sound

/-- info: 'ConstellationCore.PairwiseWitness.checkAllNatPairs_iff' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.PairwiseWitness.checkAllNatPairs_iff

/-- info: 'ConstellationCore.PairwiseWitness.checkAllNatPairs_sublist' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.PairwiseWitness.checkAllNatPairs_sublist

/-- info: 'ConstellationCore.PairwiseWitness.witness_pairwise_lift' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.PairwiseWitness.witness_pairwise_lift

/-- info: 'ConstellationCore.PairwiseWitness.shiftedDot_bound_sound' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.PairwiseWitness.shiftedDot_bound_sound

/-- info: 'ConstellationCore.PairwiseWitness.shiftedDot_linear_lt_sound' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.PairwiseWitness.shiftedDot_linear_lt_sound

/-! ## Pillar 12: `ConstellationCore.BugCert` (6 Flagship Theorems) -/

example {α : Type u} (safe : α → Bool) (w : α) (h : safe w = false) :
    ¬ (∀ x, safe x = true) :=
  BugCert.disproof_forall_bool safe w h

example {α : Type u} {β : Type v} {P : β → Prop} {clean buggy : α → β} (w : α)
    (hc : P (clean w)) (hb : ¬ P (buggy w)) :
    P (clean w) ∧ ¬ P (buggy w) ∧ clean ≠ buggy :=
  BugCert.nonvacuous_of_witness_pair w hc hb

example (cs : List ClauseResult) :
    allClausesPass cs = true ↔ ∀ c, c ∈ cs → c = ClauseResult.pass :=
  BugCert.allClausesPass_iff cs

example (slots : List SlotSummary) (s : SlotSummary) (hs : s ∈ slots)
    (code : Nat) (hc : ClauseResult.fail code ∈ s.clauses) :
    allSlotsPass slots = false :=
  BugCert.allSlotsPass_false_of_slot_fail slots s hs code hc

example {S : Type u} {initCore : S → Prop} {cleanStep buggyStep : S → S → Prop} {viol : S → Bool}
    {s0 s1 : S}
    (hinit : ∀ s, initCore s → viol s = false)
    (hclean : ∀ s s', cleanStep s s' → viol s' = false)
    (hi : initCore s0) (hbug : buggyStep s0 s1) (hviol : viol s1 = true) :
    (∀ st, Reachable (obsSys initCore cleanStep viol) st → noViolation st) ∧
    ¬ (∀ st, Reachable (obsSys initCore buggyStep viol) st → noViolation st) :=
  BugCert.obsSys_clean_and_buggy_separate hinit hclean hi hbug hviol

example (rows : List ParityRow) :
    allParityMatch rows = true ↔ ∀ r, r ∈ rows → r.leanAccept = r.implAccept :=
  BugCert.allParityMatch_iff rows

/-- info: 'ConstellationCore.BugCert.disproof_forall_bool' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.BugCert.disproof_forall_bool

/-- info: 'ConstellationCore.BugCert.nonvacuous_of_witness_pair' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.BugCert.nonvacuous_of_witness_pair

/-- info: 'ConstellationCore.BugCert.allClausesPass_iff' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.BugCert.allClausesPass_iff

/-- info: 'ConstellationCore.BugCert.allSlotsPass_false_of_slot_fail' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.BugCert.allSlotsPass_false_of_slot_fail

/-- info: 'ConstellationCore.BugCert.obsSys_clean_and_buggy_separate' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.BugCert.obsSys_clean_and_buggy_separate

/-- info: 'ConstellationCore.BugCert.allParityMatch_iff' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.BugCert.allParityMatch_iff

/-! ## Pillar 13: `ConstellationCore.RatInterval` (6 Flagship Theorems) -/

example (iv : QInterval) (x : RatQ) :
    checkContains iv x = true ↔ contains iv x :=
  RatInterval.checkContains_iff iv x

example (iv : QInterval) (pad : RatQ) (hpad : RatQ.le RatQ.zero pad)
    {x : RatQ} (hx : contains iv x) :
    contains (widenPad iv pad hpad) x :=
  RatInterval.widenPad_contains iv pad hpad hx

example {iv1 iv2 : QInterval} {x y : RatQ}
    (hx : contains iv1 x) (hy : contains iv2 y) :
    contains (RatInterval.add iv1 iv2) (RatQ.add x y) :=
  RatInterval.add_contains hx hy

example {iv1 iv2 : QInterval} {x y : RatQ}
    (hx : contains iv1 x) (hy : contains iv2 y) :
    contains (RatInterval.sub iv1 iv2) (RatQ.sub x y) :=
  RatInterval.sub_contains hx hy

example {iv1 iv2 : QInterval} {x : RatQ} (hx : contains iv1 x) :
    contains (RatInterval.hull iv1 iv2) x :=
  RatInterval.hull_contains_left hx

example (iv : QInterval) : RatQ.le RatQ.zero (RatInterval.width iv) :=
  RatInterval.width_nonneg iv

/-- info: 'ConstellationCore.RatInterval.checkContains_iff' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.RatInterval.checkContains_iff

/-- info: 'ConstellationCore.RatInterval.widenPad_contains' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.RatInterval.widenPad_contains

/-- info: 'ConstellationCore.RatInterval.add_contains' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.RatInterval.add_contains

/-- info: 'ConstellationCore.RatInterval.sub_contains' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.RatInterval.sub_contains

/-- info: 'ConstellationCore.RatInterval.hull_contains_left' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.RatInterval.hull_contains_left

/-- info: 'ConstellationCore.RatInterval.width_nonneg' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.RatInterval.width_nonneg

/-! ## `v1.8.0` Canon Extensions: Constructive `RatQ` Reduction/Clipping/`isqrtNat`/Sublinearity & `E8` Motif Bridges (11 Flagship Theorems) -/

example (a : RatQ) : RatQ.eqv (RatQ.reduce a) a :=
  RatQ.reduce_eqv a

example {x lo hi : RatQ} (hlo : RatQ.le lo x) (hhi : RatQ.le x hi) :
    RatQ.eqv (RatQ.clip x lo hi) x :=
  RatQ.clip_eqv_self hlo hhi

example (a b c : RatQ) (hb : RatQ.lt RatQ.zero b) :
    RatQ.le (RatQ.divPos a b hb) c ↔ RatQ.le a (RatQ.mul c b) :=
  RatQ.divPos_le_iff a b c hb

example (t : Nat) : RatQ.isqrtNat t ≤ RatQ.isqrtNat (t + 1) :=
  RatQ.isqrtNat_mono t

example (n : Nat) : RatQ.isqrtNat n * RatQ.isqrtNat n ≤ n :=
  RatQ.isqrtNat_sq_le n

example (n : Nat) : n < (RatQ.isqrtNat n + 1) * (RatQ.isqrtNat n + 1) :=
  RatQ.isqrtNat_lt_succ_sq n

example : RatQ.SublinearGrowth RatQ.hSqrtInt :=
  RatQ.hSqrtInt_sublinear

example : RatQ.SublinearGrowth RatQ.hLog2Int :=
  RatQ.hLog2Int_sublinear

example {α : Type u} {β : Type v}
    (valid : α → β → Bool) (P : α → β → Prop)
    (frames : List α) (shifted : List β)
    (hchk : checkAllValid valid frames shifted = true)
    (hlift : ∀ f s, valid f s = true → P f s) :
    frames.length = shifted.length ∧
    ∀ (i : Nat) (hf : i < frames.length) (hs : i < shifted.length),
      P frames[i] shifted[i] :=
  PairwiseWitness.witness_valid_all valid P frames shifted hchk hlift

example {β : Type v}
    (pairOk : β → β → Bool) (R : β → β → Prop)
    (shifted : List β)
    (hchk : checkAllNatPairs pairOk shifted = true)
    (hlift : ∀ s1 s2, pairOk s1 s2 = true → R s1 s2) :
    ∀ (i j : Nat) (hi : i < shifted.length) (hj : j < shifted.length),
      i < j → R shifted[i] shifted[j] :=
  PairwiseWitness.witness_pairs_nat_ok pairOk R shifted hchk hlift

example {α : Type u} {β : Type v}
    (valid : α → β → Bool) (pairOk : β → β → Bool)
    (P : α → β → Prop) (R : β → β → Prop)
    (frames : List α) (shifted : List β)
    (hchk : checkWitnessCert valid pairOk frames shifted = true)
    (hP : ∀ f s, valid f s = true → P f s)
    (hR : ∀ s1 s2, pairOk s1 s2 = true → R s1 s2) :
    frames.length = shifted.length ∧
    (∀ (i : Nat) (hf : i < frames.length) (hs : i < shifted.length), P frames[i] shifted[i]) ∧
    (∀ (i j : Nat) (hi : i < shifted.length) (hj : j < shifted.length),
      i < j → R shifted[i] shifted[j]) :=
  PairwiseWitness.witness_cert_valid_and_pairs_lift valid pairOk P R frames shifted hchk hP hR

/-- info: 'ConstellationCore.RatQ.reduce_eqv' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.RatQ.reduce_eqv

/-- info: 'ConstellationCore.RatQ.clip_eqv_self' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.RatQ.clip_eqv_self

/-- info: 'ConstellationCore.RatQ.divPos_le_iff' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.RatQ.divPos_le_iff

/-- info: 'ConstellationCore.RatQ.isqrtNat_mono' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.RatQ.isqrtNat_mono

/-- info: 'ConstellationCore.RatQ.isqrtNat_sq_le' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.RatQ.isqrtNat_sq_le

/-- info: 'ConstellationCore.RatQ.isqrtNat_lt_succ_sq' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.RatQ.isqrtNat_lt_succ_sq

/-- info: 'ConstellationCore.RatQ.hSqrtInt_sublinear' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.RatQ.hSqrtInt_sublinear

/-- info: 'ConstellationCore.RatQ.hLog2Int_sublinear' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.RatQ.hLog2Int_sublinear

/-- info: 'ConstellationCore.PairwiseWitness.witness_valid_all' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.PairwiseWitness.witness_valid_all

/-- info: 'ConstellationCore.PairwiseWitness.witness_pairs_nat_ok' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.PairwiseWitness.witness_pairs_nat_ok

/-- info: 'ConstellationCore.PairwiseWitness.witness_cert_valid_and_pairs_lift' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.PairwiseWitness.witness_cert_valid_and_pairs_lift

/-! ## `v1.9.0` Canon Extensions: `RatQ` Ring-Hom/Equiv, Pillar 14 `FinSum`, `GoldenVector`/`renderJson` & `padSha256` -/

example (a b c : RatQ) :
    RatQ.equiv (RatQ.add (RatQ.add a b) c) (RatQ.add a (RatQ.add b c)) :=
  RatQ.add_assoc_eqv a b c

example (a b c : RatQ) :
    RatQ.equiv (RatQ.mul a (RatQ.add b c)) (RatQ.add (RatQ.mul a b) (RatQ.mul a c)) :=
  RatQ.mul_add_eqv a b c

example (a b c : RatQ) :
    RatQ.equiv (RatQ.mul (RatQ.mul a b) c) (RatQ.mul a (RatQ.mul b c)) :=
  RatQ.mul_assoc_eqv a b c

example {a b c d : RatQ} (hab : RatQ.eqv a b) (hcd : RatQ.eqv c d) (hac : RatQ.le a c) :
    RatQ.le b d :=
  RatQ.le_congr hab hcd hac

example {e1 e2 b : RatQ} (h1 : RatQ.le e1 b) (h2 : RatQ.le e2 b) :
    RatQ.le (RatQ.half (RatQ.add e1 e2)) b :=
  RatQ.eValue_convex_avg_le h1 h2

example {hNext hCurr gamma : RatQ}
    (hgamma : RatQ.le RatQ.zero gamma) (hCurrNn : RatQ.le RatQ.zero hCurr)
    (hstep : RatQ.le (RatQ.mul gamma hCurr) hNext) : RatQ.le RatQ.zero hNext :=
  RatQ.cbf_discrete_margin_preserve hgamma hCurrNn hstep

example {n : Nat} {f : Fin n → Int} {bound : Int} (h : ∀ i, f i ≤ bound) :
    FinSum.finSum n f ≤ bound * (n : Int) :=
  FinSum.finSum_le_mul_card h

example {n : Nat} {f g : Nat → Int} (h : ∀ i, i < n → f i ≤ g i) :
    FinSum.sumRange n f ≤ FinSum.sumRange n g :=
  FinSum.sumRange_le_of_pointwise h

example {xs ys : List Int} (h : FinSum.listLe xs ys) :
    FinSum.listSum xs ≤ FinSum.listSum ys :=
  FinSum.listSum_le_of_listLe h

example {xs : List Int} {bound : Int} (h : ∀ x, x ∈ xs → x ≤ bound) :
    FinSum.listSum xs ≤ bound * (xs.length : Int) :=
  FinSum.listSum_le_mul_len h

example {bs : List Nat} (h : WireJson.Golden.checkJsonSafeBytes bs = true) :
    ∀ b, b ∈ bs → 32 ≤ b ∧ b ≤ 126 ∧ b ≠ 34 ∧ b ≠ 92 :=
  WireJson.Golden.checkJsonSafeBytes_sound h

example (idChars labelChars : List Char) (expected : Bool)
    (payloadChars : List Char) (hp : WireJson.noRawCrLfChars payloadChars = true) :
    WireJson.noRawCrLfChars
      (WireJson.Golden.renderRowChars idChars labelChars expected payloadChars) = true :=
  WireJson.Golden.renderRowChars_noRawCrLf idChars labelChars expected payloadChars hp

example (msg : List Nat) : (CryptoPrim.padSha256 msg).length % 64 = 0 :=
  CryptoPrim.padSha256_len_mod_64 msg

/-- info: 'ConstellationCore.RatQ.add_assoc_eqv' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.RatQ.add_assoc_eqv

/-- info: 'ConstellationCore.RatQ.mul_add_eqv' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.RatQ.mul_add_eqv

/-- info: 'ConstellationCore.RatQ.mul_assoc_eqv' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.RatQ.mul_assoc_eqv

/-- info: 'ConstellationCore.RatQ.le_congr' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.RatQ.le_congr

/-- info: 'ConstellationCore.RatQ.eValue_convex_avg_le' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.RatQ.eValue_convex_avg_le

/-- info: 'ConstellationCore.RatQ.cbf_discrete_margin_preserve' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.RatQ.cbf_discrete_margin_preserve

/-- info: 'ConstellationCore.FinSum.finSum_le_mul_card' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.FinSum.finSum_le_mul_card

/-- info: 'ConstellationCore.FinSum.sumRange_le_of_pointwise' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.FinSum.sumRange_le_of_pointwise

/-- info: 'ConstellationCore.FinSum.listSum_le_of_listLe' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.FinSum.listSum_le_of_listLe

/-- info: 'ConstellationCore.FinSum.listSum_le_mul_len' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.FinSum.listSum_le_mul_len

/-- info: 'ConstellationCore.WireJson.Golden.checkJsonSafeBytes_sound' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.WireJson.Golden.checkJsonSafeBytes_sound

/-- info: 'ConstellationCore.WireJson.Golden.renderRowChars_noRawCrLf' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.WireJson.Golden.renderRowChars_noRawCrLf

/-- info: 'ConstellationCore.CryptoPrim.padSha256_len_mod_64' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.CryptoPrim.padSha256_len_mod_64

/-! ## `v2.0.0` Cross-Repo `ShiftedProj`, `RatQ` Congruence/Positivity & `WireJson.Golden` Flagship Bridges (6 Flagship Theorems) -/

example {a b c d : RatQ} (hab : RatQ.eqv a b) (hcd : RatQ.eqv c d) :
    RatQ.eqv (RatQ.mul a c) (RatQ.mul b d) :=
  RatQ.mul_eqv_mul hab hcd

example {a b c : RatQ} (hab : RatQ.eqv a b) (hac : RatQ.le a c) :
    RatQ.le b c :=
  RatQ.le_of_eqv_left hab hac

example {a b : RatQ} (ha : RatQ.lt RatQ.zero a) (hb : RatQ.lt RatQ.zero b) :
    RatQ.lt RatQ.zero (RatQ.mul a b) :=
  RatQ.mul_pos ha hb

example (p : PairwiseWitness.ShiftedProj) :
    (0 : Int) ≤ PairwiseWitness.shiftedProjDot p p :=
  PairwiseWitness.shiftedProjDot_self_nonneg p

example (bound : Int) (ps : List PairwiseWitness.ShiftedProj)
    (h : PairwiseWitness.checkAllShiftedProjPairs bound ps = true) :
    ∀ (i j : Nat) (hi : i < ps.length) (hj : j < ps.length),
      i < j → ps[i].shift = ps[j].shift ∧
        ps[i].coords.length = ps[j].coords.length ∧
        PairwiseWitness.shiftedProjDot ps[i] ps[j] ≤ bound :=
  PairwiseWitness.checkAllShiftedProjPairs_sound bound ps h

example (rows : List (List Char × List Char × Bool × List Char))
    (h : ∀ r, r ∈ rows → WireJson.noRawCrLfChars r.2.2.2 = true) :
    WireJson.noRawCrLfChars (WireJson.Golden.buildGoldenRowsChars rows) = true :=
  WireJson.Golden.buildGoldenRowsChars_noRawCrLf rows h

/-- info: 'ConstellationCore.RatQ.mul_eqv_mul' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.RatQ.mul_eqv_mul

/-- info: 'ConstellationCore.RatQ.le_of_eqv_left' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.RatQ.le_of_eqv_left

/-- info: 'ConstellationCore.RatQ.mul_pos' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.RatQ.mul_pos

/-- info: 'ConstellationCore.PairwiseWitness.shiftedProjDot_self_nonneg' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.PairwiseWitness.shiftedProjDot_self_nonneg

/-- info: 'ConstellationCore.PairwiseWitness.checkAllShiftedProjPairs_sound' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.PairwiseWitness.checkAllShiftedProjPairs_sound

/-- info: 'ConstellationCore.WireJson.Golden.buildGoldenRowsChars_noRawCrLf' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.WireJson.Golden.buildGoldenRowsChars_noRawCrLf

/-! ## Pillar 15: `ConstellationCore.CapFlow` & `ByteSec.asciiLowerByte` (8 Flagship Theorems) -/

example (b : Nat) :
    ByteSec.asciiLowerByte (ByteSec.asciiLowerByte b) = ByteSec.asciiLowerByte b :=
  ByteSec.asciiLowerByte_idempotent b

example (xs ys : List Nat) :
    ByteSec.asciiBytesEqIgnoreCase xs ys = true ↔
      ByteSec.asciiLowerBytes xs = ByteSec.asciiLowerBytes ys :=
  ByteSec.asciiBytesEqIgnoreCase_iff xs ys

example (c1 c2 : CapFlow.Cap) :
    CapFlow.capJoin c1 c2 = CapFlow.capJoin c2 c1 :=
  CapFlow.capJoin_comm c1 c2

example (c1 c2 c3 : CapFlow.Cap) :
    CapFlow.capJoin (CapFlow.capJoin c1 c2) c3 = CapFlow.capJoin c1 (CapFlow.capJoin c2 c3) :=
  CapFlow.capJoin_assoc c1 c2 c3

example (c1 c2 : CapFlow.Cap) (req : CapFlow.ReaderMask)
    (h : CapFlow.policyAllows (CapFlow.capJoin c1 c2) req = true) :
    CapFlow.policyAllows c1 req = true ∧ CapFlow.policyAllows c2 req = true :=
  CapFlow.policyAllows_monotone_join c1 c2 req h

example (pc condCap : CapFlow.Cap) (hcond : condCap.taint = .untrusted) :
    (CapFlow.branchPc .strictPc pc condCap).taint = .untrusted :=
  CapFlow.branchPc_strictPc_absorbs_untrusted pc condCap hcond

example {α : Type u} (pc1 pc2 v : CapFlow.Cap) (p : α)
    (tr1 tr2 : List (CapFlow.TaggedEvent α))
    (hinv : CapFlow.StrictPcTraceInv pc1 pc2 tr1 tr2) (hpc1 : pc1.taint = .untrusted) :
    CapFlow.StrictPcTraceInv pc1 pc2 (tr1 ++ [⟨CapFlow.modeCap .strictPc pc1 v, p⟩]) tr2 :=
  CapFlow.strictPcTraceInv_emit_untrusted_left pc1 pc2 v p tr1 tr2 hinv hpc1

example {α : Type u} {pc1 pc2 : CapFlow.Cap} {tr1 tr2 : List (CapFlow.TaggedEvent α)}
    (hinv : CapFlow.StrictPcTraceInv pc1 pc2 tr1 tr2) :
    CapFlow.filterTrustedEvents tr1 = CapFlow.filterTrustedEvents tr2 :=
  CapFlow.strictPcTraceInv_implies_trusted_trace_eq hinv

/-- info: 'ConstellationCore.ByteSec.asciiLowerByte_idempotent' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.ByteSec.asciiLowerByte_idempotent

/-- info: 'ConstellationCore.ByteSec.asciiBytesEqIgnoreCase_iff' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.ByteSec.asciiBytesEqIgnoreCase_iff

/-- info: 'ConstellationCore.CapFlow.capJoin_comm' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.CapFlow.capJoin_comm

/-- info: 'ConstellationCore.CapFlow.capJoin_assoc' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.CapFlow.capJoin_assoc

/-- info: 'ConstellationCore.CapFlow.policyAllows_monotone_join' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.CapFlow.policyAllows_monotone_join

/-- info: 'ConstellationCore.CapFlow.branchPc_strictPc_absorbs_untrusted' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.CapFlow.branchPc_strictPc_absorbs_untrusted

/-- info: 'ConstellationCore.CapFlow.strictPcTraceInv_emit_untrusted_left' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.CapFlow.strictPcTraceInv_emit_untrusted_left

/-- info: 'ConstellationCore.CapFlow.strictPcTraceInv_implies_trusted_trace_eq' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.CapFlow.strictPcTraceInv_implies_trusted_trace_eq

/-! ## Pillar 16: `ConstellationCore.PinnedRegistry` (6 Flagship Theorems) -/

example (payload : List Nat) (h : PinnedRegistry.entryHygieneOk payload = true) :
    ByteSec.allBytes payload = true ∧
      ByteSec.noNullBytes payload = true ∧
      ByteSec.noCtlHeader payload = true ∧
      ByteSec.noCrLfInject payload = true :=
  PinnedRegistry.entryHygieneOk_sound payload h

example (e : PinnedRegistry.PinnedEntry) (h : PinnedRegistry.checkEntryPin e = true) :
    WireJson.sha256HexChars e.payload = WireJson.digest256ToHexChars e.pinnedDigest ∧
      (WireJson.sha256HexChars e.payload).length = 64 ∧
      WireJson.allLowerHex (WireJson.sha256HexChars e.payload) = true :=
  PinnedRegistry.checkEntryPin_certifies_hex e h

example (reg : List PinnedRegistry.PinnedEntry)
    (hns : PinnedRegistry.registryNoShadowing reg = true)
    (e : PinnedRegistry.PinnedEntry) (hmem : e ∈ reg) :
    PinnedRegistry.lookupScoped reg e.scopeId e.entryId = some e :=
  PinnedRegistry.lookupScoped_unique_of_noShadowing reg hns e hmem

example {reg : List PinnedRegistry.PinnedEntry} {sid eid : Nat} {e : PinnedRegistry.PinnedEntry}
    (h : PinnedRegistry.dispatchPinned reg sid eid = some e) :
    e ∈ reg ∧ e.scopeId = sid ∧ e.entryId = eid ∧
      PinnedRegistry.entryHygieneOk e.payload = true ∧
      CryptoPrim.sha256Bytes e.payload = e.pinnedDigest :=
  PinnedRegistry.dispatchPinned_sound h

example (attacker : PinnedRegistry.PinnedEntry) (reg : List PinnedRegistry.PinnedEntry)
    (sid eid : Nat) (hne : attacker.scopeId ≠ sid) :
    PinnedRegistry.dispatchPinned (attacker :: reg) sid eid =
      PinnedRegistry.dispatchPinned reg sid eid :=
  PinnedRegistry.dispatchPinned_immune_to_other_scope_shadowing attacker reg sid eid hne

example (reg : List PinnedRegistry.PinnedEntry)
    (hvalid : PinnedRegistry.registryValid reg = true)
    (e : PinnedRegistry.PinnedEntry) (hmem : e ∈ reg) :
    PinnedRegistry.dispatchPinned reg e.scopeId e.entryId = some e :=
  PinnedRegistry.dispatchPinned_complete_of_valid reg hvalid e hmem

/-- info: 'ConstellationCore.PinnedRegistry.entryHygieneOk_sound' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.PinnedRegistry.entryHygieneOk_sound

/-- info: 'ConstellationCore.PinnedRegistry.checkEntryPin_certifies_hex' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.PinnedRegistry.checkEntryPin_certifies_hex

/-- info: 'ConstellationCore.PinnedRegistry.lookupScoped_unique_of_noShadowing' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.PinnedRegistry.lookupScoped_unique_of_noShadowing

/-- info: 'ConstellationCore.PinnedRegistry.dispatchPinned_sound' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.PinnedRegistry.dispatchPinned_sound

/-- info: 'ConstellationCore.PinnedRegistry.dispatchPinned_immune_to_other_scope_shadowing' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.PinnedRegistry.dispatchPinned_immune_to_other_scope_shadowing

/-- info: 'ConstellationCore.PinnedRegistry.dispatchPinned_complete_of_valid' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.PinnedRegistry.dispatchPinned_complete_of_valid

/-! ## Pillar 17: `ConstellationCore.GaloisControl` (6 Flagship Theorems) -/

example {m n : Nat} (rel : Fin m → Fin n → Bool)
    (C : GaloisControl.Mask m) (T : GaloisControl.Mask n) :
    GaloisControl.maskLe (GaloisControl.galoisAlpha rel C) T ↔
      GaloisControl.maskLe C (GaloisControl.galoisGamma rel T) :=
  GaloisControl.galois_adjunction rel C T

example (n : Nat) (weights : Fin n → Int) (cov : GaloisControl.Mask n) :
    GaloisControl.coveredSurface n weights cov + GaloisControl.residualSurface n weights cov =
      FinSum.finSum n weights :=
  GaloisControl.surface_partition_eq n weights cov

example (n : Nat) (weights : Fin n → Int) (cov : GaloisControl.Mask n)
    (hfull : ∀ i : Fin n, cov i = true) :
    GaloisControl.residualSurface n weights cov = 0 :=
  GaloisControl.residualSurface_zero_of_full_cover n weights cov hfull

example (init : RatQ) (factors : List RatQ) (hinit : RatQ.le RatQ.zero init)
    (hf : ∀ f, f ∈ factors → RatQ.le RatQ.zero f ∧ RatQ.le f RatQ.one) :
    RatQ.le (GaloisControl.eProcessValue init factors) init :=
  GaloisControl.eProcess_supermartingale_le_init init factors hinit hf

example (init alpha : RatQ) (factors : List RatQ)
    (h : GaloisControl.checkVilleThreshold init alpha factors = true) :
    RatQ.lt RatQ.zero (GaloisControl.eProcessValue init factors) ∧
      RatQ.le RatQ.one (RatQ.mul (GaloisControl.eProcessValue init factors) alpha) :=
  GaloisControl.ville_threshold_sound init alpha factors h

example (pi tpr tnrBad tnrGood : RatQ)
    (hpi : RatQ.lt pi RatQ.one) (htnr : RatQ.lt tnrBad tnrGood) :
    RatQ.lt (GaloisControl.ppvDen pi tpr tnrGood) (GaloisControl.ppvDen pi tpr tnrBad) :=
  GaloisControl.ppvDen_strict_decrease_of_tnr_lift pi tpr tnrBad tnrGood hpi htnr

/-- info: 'ConstellationCore.GaloisControl.galois_adjunction' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.GaloisControl.galois_adjunction

/-- info: 'ConstellationCore.GaloisControl.surface_partition_eq' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.GaloisControl.surface_partition_eq

/-- info: 'ConstellationCore.GaloisControl.residualSurface_zero_of_full_cover' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.GaloisControl.residualSurface_zero_of_full_cover

/-- info: 'ConstellationCore.GaloisControl.eProcess_supermartingale_le_init' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.GaloisControl.eProcess_supermartingale_le_init

/-- info: 'ConstellationCore.GaloisControl.ville_threshold_sound' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.GaloisControl.ville_threshold_sound

/-- info: 'ConstellationCore.GaloisControl.ppvDen_strict_decrease_of_tnr_lift' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.GaloisControl.ppvDen_strict_decrease_of_tnr_lift

/-! ## `v2.2.0` Canon Extensions: `RatQ` Absorbing-Zero & Strict/Non-Strict Monotonicity, `PairwiseWitness.normSq` & `WireJson.Golden.jRat` (35 Flagship Theorems) -/

example (a : RatQ) : RatQ.eqv (RatQ.mul a RatQ.zero) RatQ.zero :=
  RatQ.mul_zero_eqv a

example (a : RatQ) : RatQ.eqv (RatQ.mul RatQ.zero a) RatQ.zero :=
  RatQ.zero_mul_eqv a

example {a b c d : RatQ} (hab : RatQ.eqv a b) (hcd : RatQ.eqv c d) (hac : RatQ.lt a c) :
    RatQ.lt b d :=
  RatQ.lt_congr hab hcd hac

example {a b c : RatQ} (h : RatQ.lt a b) (hc : RatQ.lt RatQ.zero c) :
    RatQ.lt (RatQ.mul a c) (RatQ.mul b c) :=
  RatQ.mul_lt_mul_of_pos_right h hc

example {a b c : RatQ} (h : RatQ.lt a b) (hc : RatQ.lt RatQ.zero c) :
    RatQ.lt (RatQ.mul c a) (RatQ.mul c b) :=
  RatQ.mul_lt_mul_of_pos_left h hc

example {a b c : RatQ} (h : RatQ.le a b) (hc : RatQ.lt RatQ.zero c) :
    RatQ.le (RatQ.mul a c) (RatQ.mul b c) :=
  RatQ.mul_le_mul_of_pos_right h hc

example {a b c : RatQ} (h : RatQ.le a b) (hc : RatQ.lt RatQ.zero c) :
    RatQ.le (RatQ.mul c a) (RatQ.mul c b) :=
  RatQ.mul_le_mul_of_pos_left h hc

example {a b c d : RatQ} (hab : RatQ.le a b) (hcd : RatQ.le c d)
    (hc : RatQ.le RatQ.zero c) (hb : RatQ.le RatQ.zero b) :
    RatQ.le (RatQ.mul a c) (RatQ.mul b d) :=
  RatQ.mul_le_mul hab hcd hc hb

example {a b c d : RatQ} (hab : RatQ.lt a b) (hcd : RatQ.lt c d)
    (hc : RatQ.lt RatQ.zero c) (hb : RatQ.lt RatQ.zero b) :
    RatQ.lt (RatQ.mul a c) (RatQ.mul b d) :=
  RatQ.mul_lt_mul_of_pos hab hcd hc hb

example {a b c : RatQ} (h : RatQ.le (RatQ.mul a c) (RatQ.mul b c))
    (hc : RatQ.lt RatQ.zero c) : RatQ.le a b :=
  RatQ.le_of_mul_le_mul_of_pos_right h hc

example {a b c : RatQ} (h : RatQ.le (RatQ.mul c a) (RatQ.mul c b))
    (hc : RatQ.lt RatQ.zero c) : RatQ.le a b :=
  RatQ.le_of_mul_le_mul_of_pos_left h hc

example {a b c : RatQ} (h : RatQ.lt (RatQ.mul a c) (RatQ.mul b c))
    (hc : RatQ.lt RatQ.zero c) : RatQ.lt a b :=
  RatQ.lt_of_mul_lt_mul_of_pos_right h hc

example {a b c : RatQ} (h : RatQ.lt (RatQ.mul c a) (RatQ.mul c b))
    (hc : RatQ.lt RatQ.zero c) : RatQ.lt a b :=
  RatQ.lt_of_mul_lt_mul_of_pos_left h hc

example : PairwiseWitness.normSq [] = 0 :=
  PairwiseWitness.normSq_nil

example (a : Int) (as : List Int) :
    PairwiseWitness.normSq (a :: as) = a * a + PairwiseWitness.normSq as :=
  PairwiseWitness.normSq_cons a as

example (xs ys : List Int) :
    PairwiseWitness.normSq (xs ++ ys) = PairwiseWitness.normSq xs + PairwiseWitness.normSq ys :=
  PairwiseWitness.normSq_append xs ys

example (xs : List Int) : (0 : Int) ≤ PairwiseWitness.normSq xs :=
  PairwiseWitness.normSq_nonneg xs

example (xs : List Int) : PairwiseWitness.normSq xs = 0 ↔ ∀ x, x ∈ xs → x = 0 :=
  PairwiseWitness.normSq_eq_zero_iff xs

example {xs : List Int} {x : Int} (hmem : x ∈ xs) (hne : x ≠ 0) :
    (0 : Int) < PairwiseWitness.normSq xs :=
  PairwiseWitness.normSq_pos_of_nonzero_mem hmem hne

example (p : PairwiseWitness.ShiftedProj) :
    PairwiseWitness.shiftedProjNormSq p =
      PairwiseWitness.normSq (p.coords.map (fun (a : Nat) => (a : Int) - (p.shift : Int))) :=
  PairwiseWitness.shiftedProjNormSq_eq_normSq p

example (p : PairwiseWitness.ShiftedProj) : (0 : Int) ≤ PairwiseWitness.shiftedProjNormSq p :=
  PairwiseWitness.shiftedProjNormSq_nonneg p

example (n : Nat) : WireJson.Golden.isDecDigitChar (WireJson.Golden.decDigit n) = true :=
  WireJson.Golden.isDecDigitChar_decDigit n

example (n : Nat) : WireJson.Golden.allDecDigits (WireJson.Golden.natToDecChars n) = true :=
  WireJson.Golden.natToDecChars_allDecDigits n

example (n : Nat) : WireJson.noRawCrLfChars (WireJson.Golden.natToDecChars n) = true :=
  WireJson.Golden.natToDecChars_noRawCrLf n

example (z : Int) : WireJson.noRawCrLfChars (WireJson.Golden.intToDecChars z) = true :=
  WireJson.Golden.intToDecChars_noRawCrLf z

example (n : Nat) : WireJson.Golden.evalDecChars (WireJson.Golden.natToDecChars n) = n :=
  WireJson.Golden.evalDecChars_natToDecChars n

example (z : Int) : WireJson.Golden.evalIntChars (WireJson.Golden.intToDecChars z) = z :=
  WireJson.Golden.evalIntChars_intToDecChars z

example (r : RatQ) : WireJson.noRawCrLfChars (WireJson.Golden.jRatChars r) = true :=
  WireJson.Golden.jRatChars_noRawCrLf r

example (r : RatQ) : WireJson.noRawCrLfChars (WireJson.Golden.jRatPairChars r) = true :=
  WireJson.Golden.jRatPairChars_noRawCrLf r

example (r : RatQ) :
    WireJson.Golden.jRatChars r =
      ['{', '"', 'n', 'u', 'm', '"', ':', ' '] ++ WireJson.Golden.intToDecChars r.num ++
      [',', ' ', '"', 'd', 'e', 'n', '"', ':', ' '] ++ WireJson.Golden.natToDecChars r.den ++ ['}'] :=
  WireJson.Golden.jRatChars_exact_format r

example (r : RatQ) :
    WireJson.Golden.evalIntChars (WireJson.Golden.intToDecChars r.num) = r.num ∧
    WireJson.Golden.evalDecChars (WireJson.Golden.natToDecChars r.den) = r.den ∧
    0 < WireJson.Golden.evalDecChars (WireJson.Golden.natToDecChars r.den) ∧
    WireJson.Golden.allDecDigits (WireJson.Golden.natToDecChars r.den) = true ∧
    (r.num < 0 → WireJson.Golden.intToDecChars r.num = '-' :: WireJson.Golden.natToDecChars r.num.natAbs) ∧
    ((0 : Int) ≤ r.num → WireJson.Golden.allDecDigits (WireJson.Golden.intToDecChars r.num) = true) ∧
    WireJson.noRawCrLfChars (WireJson.Golden.jRatChars r) = true :=
  WireJson.Golden.jRatChars_sign_den_sound r

example {r1 r2 : RatQ} (h : WireJson.Golden.jRatChars r1 = WireJson.Golden.jRatChars r2) :
    r1.num = r2.num ∧ r1.den = r2.den :=
  WireJson.Golden.jRatChars_injective h

example : WireJson.Golden.jRat RatQ.zero = "{\"num\": 0, \"den\": 1}" :=
  WireJson.Golden.jRat_zero

example : WireJson.Golden.jRat (RatQ.mkQ (-1) 2) = "{\"num\": -1, \"den\": 2}" :=
  WireJson.Golden.jRat_neg_half

example : WireJson.Golden.jRatPair (RatQ.mkQ (-1) 2) = "[-1, 2]" :=
  WireJson.Golden.jRatPair_neg_half

/-- info: 'ConstellationCore.RatQ.mul_zero_eqv' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.RatQ.mul_zero_eqv

/-- info: 'ConstellationCore.RatQ.zero_mul_eqv' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.RatQ.zero_mul_eqv

/-- info: 'ConstellationCore.RatQ.lt_congr' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.RatQ.lt_congr

/-- info: 'ConstellationCore.RatQ.mul_lt_mul_of_pos_right' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.RatQ.mul_lt_mul_of_pos_right

/-- info: 'ConstellationCore.RatQ.mul_lt_mul_of_pos_left' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.RatQ.mul_lt_mul_of_pos_left

/-- info: 'ConstellationCore.RatQ.mul_le_mul_of_pos_right' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.RatQ.mul_le_mul_of_pos_right

/-- info: 'ConstellationCore.RatQ.mul_le_mul_of_pos_left' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.RatQ.mul_le_mul_of_pos_left

/-- info: 'ConstellationCore.RatQ.mul_le_mul' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.RatQ.mul_le_mul

/-- info: 'ConstellationCore.RatQ.mul_lt_mul_of_pos' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.RatQ.mul_lt_mul_of_pos

/-- info: 'ConstellationCore.RatQ.le_of_mul_le_mul_of_pos_right' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.RatQ.le_of_mul_le_mul_of_pos_right

/-- info: 'ConstellationCore.RatQ.le_of_mul_le_mul_of_pos_left' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.RatQ.le_of_mul_le_mul_of_pos_left

/-- info: 'ConstellationCore.RatQ.lt_of_mul_lt_mul_of_pos_right' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.RatQ.lt_of_mul_lt_mul_of_pos_right

/-- info: 'ConstellationCore.RatQ.lt_of_mul_lt_mul_of_pos_left' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.RatQ.lt_of_mul_lt_mul_of_pos_left

/-- info: 'ConstellationCore.PairwiseWitness.normSq_nil' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.PairwiseWitness.normSq_nil

/-- info: 'ConstellationCore.PairwiseWitness.normSq_cons' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.PairwiseWitness.normSq_cons

/-- info: 'ConstellationCore.PairwiseWitness.normSq_append' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.PairwiseWitness.normSq_append

/-- info: 'ConstellationCore.PairwiseWitness.normSq_nonneg' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.PairwiseWitness.normSq_nonneg

/-- info: 'ConstellationCore.PairwiseWitness.normSq_eq_zero_iff' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.PairwiseWitness.normSq_eq_zero_iff

/-- info: 'ConstellationCore.PairwiseWitness.normSq_pos_of_nonzero_mem' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.PairwiseWitness.normSq_pos_of_nonzero_mem

/-- info: 'ConstellationCore.PairwiseWitness.shiftedProjNormSq_eq_normSq' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.PairwiseWitness.shiftedProjNormSq_eq_normSq

/-- info: 'ConstellationCore.PairwiseWitness.shiftedProjNormSq_nonneg' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.PairwiseWitness.shiftedProjNormSq_nonneg

/-- info: 'ConstellationCore.WireJson.Golden.isDecDigitChar_decDigit' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.WireJson.Golden.isDecDigitChar_decDigit

/-- info: 'ConstellationCore.WireJson.Golden.natToDecChars_allDecDigits' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.WireJson.Golden.natToDecChars_allDecDigits

/-- info: 'ConstellationCore.WireJson.Golden.natToDecChars_noRawCrLf' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.WireJson.Golden.natToDecChars_noRawCrLf

/-- info: 'ConstellationCore.WireJson.Golden.intToDecChars_noRawCrLf' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.WireJson.Golden.intToDecChars_noRawCrLf

/-- info: 'ConstellationCore.WireJson.Golden.evalDecChars_natToDecChars' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.WireJson.Golden.evalDecChars_natToDecChars

/-- info: 'ConstellationCore.WireJson.Golden.evalIntChars_intToDecChars' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.WireJson.Golden.evalIntChars_intToDecChars

/-- info: 'ConstellationCore.WireJson.Golden.jRatChars_noRawCrLf' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.WireJson.Golden.jRatChars_noRawCrLf

/-- info: 'ConstellationCore.WireJson.Golden.jRatPairChars_noRawCrLf' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.WireJson.Golden.jRatPairChars_noRawCrLf

/-- info: 'ConstellationCore.WireJson.Golden.jRatChars_exact_format' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.WireJson.Golden.jRatChars_exact_format

/-- info: 'ConstellationCore.WireJson.Golden.jRatChars_sign_den_sound' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.WireJson.Golden.jRatChars_sign_den_sound

/-- info: 'ConstellationCore.WireJson.Golden.jRatChars_injective' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.WireJson.Golden.jRatChars_injective

/-- info: 'ConstellationCore.WireJson.Golden.jRat_zero' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.WireJson.Golden.jRat_zero

/-- info: 'ConstellationCore.WireJson.Golden.jRat_neg_half' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.WireJson.Golden.jRat_neg_half

/-- info: 'ConstellationCore.WireJson.Golden.jRatPair_neg_half' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.WireJson.Golden.jRatPair_neg_half

/-! ## `v2.3.0` Evergreen E8 Canon: `reduceRatQ`, `equiv_trans`, `ratq_le_of_eqv_right`, `not_le_of_lt`, `sumFinRatQ_le_sum`, `containsNat` & `AntiGoodhartDualTcbSpec` (12 Flagship Theorems) -/

example (a : RatQ) : RatQ.eqv (RatQ.reduceRatQ a) a :=
  RatQ.reduceRatQ_eqv a

example {a b c : RatQ} (hab : RatQ.equiv a b) (hbc : RatQ.equiv b c) : RatQ.equiv a c :=
  RatQ.equiv_trans hab hbc

example {a b c : RatQ} (hab : RatQ.le a b) (hbc : RatQ.eqv b c) : RatQ.le a c :=
  RatQ.ratq_le_of_eqv_right hab hbc

example {a b : RatQ} (h : RatQ.lt a b) : ¬ RatQ.le b a :=
  RatQ.not_le_of_lt h

example {n : Nat} {f g : Fin n → RatQ} (h : ∀ i, RatQ.le (f i) (g i)) :
    RatQ.le (LinAlg.sumFinRatQ f) (LinAlg.sumFinRatQ g) :=
  LinAlg.sumFinRatQ_le_sum h

example {n : Nat} (f g : Fin n → RatQ) :
    RatQ.eqv (LinAlg.sumFinRatQ (fun i => RatQ.add (f i) (g i)))
             (RatQ.add (LinAlg.sumFinRatQ f) (LinAlg.sumFinRatQ g)) :=
  LinAlg.sumFinRatQ_add_eqv f g

example (x : Nat) (xs : List Nat) (h : CertComb.containsNat x xs = true) : x ∈ xs :=
  CertComb.containsNat_sound x xs h

example (x : Nat) (xs : List Nat) : CertComb.containsNat x xs = true ↔ x ∈ xs :=
  CertComb.containsNat_iff x xs

example (x : Nat) (xs ys : List Nat) :
    CertComb.containsNat x (xs ++ ys) = (CertComb.containsNat x xs || CertComb.containsNat x ys) :=
  CertComb.containsNat_append x xs ys

example (s : BugCert.AntiGoodhartDualTcbSpec) (h : BugCert.antiGoodhartDualTcbOk s = true) :
    s.leanSafe = true ∧ s.implSafe = true ∧ s.buggySafe = false ∧
    s.hasMutantWitness = true ∧ s.tcbParityOk = true :=
  BugCert.antiGoodhartDualTcbOk_sound s h

example (s : BugCert.AntiGoodhartDualTcbSpec) :
    BugCert.antiGoodhartDualTcbOk s = true ↔
      (s.leanSafe = true ∧ s.implSafe = true ∧ s.buggySafe = false ∧
       s.hasMutantWitness = true ∧ s.tcbParityOk = true) :=
  BugCert.antiGoodhartDualTcbOk_iff s

example (s : BugCert.AntiGoodhartDualTcbSpec) (hb : s.buggySafe = true) :
    BugCert.antiGoodhartDualTcbOk s = false :=
  BugCert.antiGoodhartDualTcb_rejects_buggy_safe s hb

/-- info: 'ConstellationCore.RatQ.reduceRatQ_eqv' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.RatQ.reduceRatQ_eqv

/-- info: 'ConstellationCore.RatQ.equiv_trans' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.RatQ.equiv_trans

/-- info: 'ConstellationCore.RatQ.ratq_le_of_eqv_right' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.RatQ.ratq_le_of_eqv_right

/-- info: 'ConstellationCore.RatQ.not_le_of_lt' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.RatQ.not_le_of_lt

/-- info: 'ConstellationCore.LinAlg.sumFinRatQ_le_sum' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.LinAlg.sumFinRatQ_le_sum

/-- info: 'ConstellationCore.LinAlg.sumFinRatQ_add_eqv' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.LinAlg.sumFinRatQ_add_eqv

/-- info: 'ConstellationCore.CertComb.containsNat_sound' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.CertComb.containsNat_sound

/-- info: 'ConstellationCore.CertComb.containsNat_iff' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.CertComb.containsNat_iff

/-- info: 'ConstellationCore.CertComb.containsNat_append' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.CertComb.containsNat_append

/-- info: 'ConstellationCore.BugCert.antiGoodhartDualTcbOk_sound' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.BugCert.antiGoodhartDualTcbOk_sound

/-- info: 'ConstellationCore.BugCert.antiGoodhartDualTcbOk_iff' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.BugCert.antiGoodhartDualTcbOk_iff

/-- info: 'ConstellationCore.BugCert.antiGoodhartDualTcb_rejects_buggy_safe' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.BugCert.antiGoodhartDualTcb_rejects_buggy_safe

/-! ## Pillar 18: `ConstellationCore.FenchelDual` (`v2.4.0`, 15 Flagship Theorems) -/

example (M w c : Int) :
    M * M * (c * c) ≥ 2 * M * (w * c) - w * w :=
  FenchelDual.fenchel_sq_ineq M w c

example (M w K lin quad L q : Int)
    (hM : (0 : Int) ≤ M)
    (hlin : AbstractEqSat.intAbs lin ≤ L)
    (hquad : AbstractEqSat.intAbs quad ≤ q) :
    M * M * ((K + lin + quad) * (K + lin + quad)) ≥
      2 * M * (w * K) - w * w -
        2 * M * (AbstractEqSat.intAbs w * L) -
        2 * M * (AbstractEqSat.intAbs w * q) :=
  FenchelDual.fenchel_dual_single_lag_lb M w K lin quad L q hM hlin hquad

example (M : Int) (hM : (0 : Int) ≤ M) (xs : List FenchelDual.FenchelLagEntry)
    (hB : ∀ e, e ∈ xs → e.boundsOk) :
    FenchelDual.fenchelPrimalEnergy M xs ≥ FenchelDual.fenchelDualSum M xs :=
  FenchelDual.fenchel_dual_list_sum_lb M hM xs hB

example (M target : Int) (xs : List FenchelDual.FenchelLagEntry)
    (h : FenchelDual.fenchelCheckListCert M target xs = true) :
    FenchelDual.fenchelPrimalEnergy M xs ≥ target :=
  FenchelDual.fenchel_dual_list_cert_sound M target xs h

example (xs ys : List Int) (hlen : xs.length = ys.length) :
    FenchelDual.lagrangePairsSum xs ys =
      LinAlg.normSqIntList xs * LinAlg.normSqIntList ys -
        LinAlg.dotIntList xs ys * LinAlg.dotIntList xs ys :=
  FenchelDual.lagrange_identity_list xs ys hlen

example (xs ys : List Int) :
    LinAlg.dotIntList xs ys * LinAlg.dotIntList xs ys ≤
      LinAlg.normSqIntList xs * LinAlg.normSqIntList ys :=
  FenchelDual.cauchy_schwarz_sq_list xs ys

example (xs ys : List Nat) :
    FenchelDual.dotNatList xs ys * FenchelDual.dotNatList xs ys ≤
      FenchelDual.normSqNatList xs * FenchelDual.normSqNatList ys :=
  FenchelDual.cauchy_schwarz_sq_nat xs ys

example (k k_hat : UInt16) :
    FenchelDual.xorU16 (FenchelDual.xorU16 k k_hat) k_hat = k :=
  FenchelDual.xor_residual_u16_roundtrip k k_hat

example (x : UInt16) :
    FenchelDual.joinU16 (FenchelDual.splitHiU16 x) (FenchelDual.splitLoU16 x) = x :=
  FenchelDual.bitplane_u16_split_join_exact x

example {e U m : Nat} (hlt : e < U) (hmod : e % m = U % m) (hm : 0 < m) :
    e ≤ U - m :=
  FenchelDual.step_improvement_of_mod_eq hlt hmod hm

example {e U : Nat} (hlt : e < U) (hmod : e % 8 = U % 8) :
    e ≤ U - 8 :=
  FenchelDual.step8_improvement_of_mod8_eq hlt hmod

example :
    FenchelDual.fenchelCheckListCert 2 50
      [⟨3, 5, -1, -1, 1, 1⟩, ⟨-2, -7, 1, 0, 1, 1⟩] = true :=
  FenchelDual.fenchel_dual_concrete_witness

example :
    decide (LinAlg.dotIntList [3, -4, 5] [2, 1, -2] * LinAlg.dotIntList [3, -4, 5] [2, 1, -2] ≤
      LinAlg.normSqIntList [3, -4, 5] * LinAlg.normSqIntList [2, 1, -2]) = true ∧
    decide (FenchelDual.dotNatList [3, 4, 5] [2, 1, 6] * FenchelDual.dotNatList [3, 4, 5] [2, 1, 6] ≤
      FenchelDual.normSqNatList [3, 4, 5] * FenchelDual.normSqNatList [2, 1, 6]) = true :=
  FenchelDual.cauchy_schwarz_concrete_witness

example :
    FenchelDual.xorU16 (FenchelDual.xorU16 0xCAFE 0xBEEF) 0xBEEF = 0xCAFE ∧
    FenchelDual.joinU16 (FenchelDual.splitHiU16 0xCAFE) (FenchelDual.splitLoU16 0xCAFE) = 0xCAFE ∧
    FenchelDual.splitU16 (FenchelDual.joinU16 0xCA 0xFE) = (0xCA, 0xFE) :=
  FenchelDual.xor_residual_concrete_witness

example :
    decide (19 < 35 ∧ 19 % 8 = 35 % 8 ∧ 19 ≤ 35 - 8) = true :=
  FenchelDual.step8_mod8_concrete_witness

/-- info: 'ConstellationCore.FenchelDual.fenchel_sq_ineq' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.FenchelDual.fenchel_sq_ineq

/-- info: 'ConstellationCore.FenchelDual.fenchel_dual_single_lag_lb' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.FenchelDual.fenchel_dual_single_lag_lb

/-- info: 'ConstellationCore.FenchelDual.fenchel_dual_list_sum_lb' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.FenchelDual.fenchel_dual_list_sum_lb

/-- info: 'ConstellationCore.FenchelDual.fenchel_dual_list_cert_sound' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.FenchelDual.fenchel_dual_list_cert_sound

/-- info: 'ConstellationCore.FenchelDual.lagrange_identity_list' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.FenchelDual.lagrange_identity_list

/-- info: 'ConstellationCore.FenchelDual.cauchy_schwarz_sq_list' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.FenchelDual.cauchy_schwarz_sq_list

/-- info: 'ConstellationCore.FenchelDual.cauchy_schwarz_sq_nat' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.FenchelDual.cauchy_schwarz_sq_nat

/-- info: 'ConstellationCore.FenchelDual.xor_residual_u16_roundtrip' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.FenchelDual.xor_residual_u16_roundtrip

/-- info: 'ConstellationCore.FenchelDual.bitplane_u16_split_join_exact' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.FenchelDual.bitplane_u16_split_join_exact

/-- info: 'ConstellationCore.FenchelDual.step_improvement_of_mod_eq' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.FenchelDual.step_improvement_of_mod_eq

/-- info: 'ConstellationCore.FenchelDual.step8_improvement_of_mod8_eq' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.FenchelDual.step8_improvement_of_mod8_eq

/-- info: 'ConstellationCore.FenchelDual.fenchel_dual_concrete_witness' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.FenchelDual.fenchel_dual_concrete_witness

/-- info: 'ConstellationCore.FenchelDual.cauchy_schwarz_concrete_witness' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.FenchelDual.cauchy_schwarz_concrete_witness

/-- info: 'ConstellationCore.FenchelDual.xor_residual_concrete_witness' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.FenchelDual.xor_residual_concrete_witness

/-- info: 'ConstellationCore.FenchelDual.step8_mod8_concrete_witness' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.FenchelDual.step8_mod8_concrete_witness

/-! ## `v2.4.0` `ConstellationCore.CryptoPrim` NIST-448 58-Repo Compression-Debt Cure (7 Flagship Theorems) -/

example : CryptoPrim.compressBlock CryptoPrim.sha256IV CryptoPrim.nist448Block0 = CryptoPrim.nist448Mid0 :=
  CryptoPrim.nist448_block0_compress_exact

example :
    CryptoPrim.compressBlock
      (CryptoPrim.compressBlock CryptoPrim.sha256IV CryptoPrim.nist448Block0)
      CryptoPrim.nist448Block1 = CryptoPrim.nist448BitDigest :=
  CryptoPrim.nist448_two_block_chain_exact

example :
    CryptoPrim.nist448States0.head? =
      some (CryptoPrim.compressRound
        (CryptoPrim.listGet0 CryptoPrim.sha256K 0)
        (CryptoPrim.listGet0 CryptoPrim.nist448Block0 0)
        CryptoPrim.sha256IV) ∧
    (match CryptoPrim.nist448States0 with
     | s :: _ =>
         s.h1 = CryptoPrim.sha256IV.h0 ∧ s.h2 = CryptoPrim.sha256IV.h1 ∧ s.h3 = CryptoPrim.sha256IV.h2 ∧
         s.h5 = CryptoPrim.sha256IV.h4 ∧ s.h6 = CryptoPrim.sha256IV.h5 ∧ s.h7 = CryptoPrim.sha256IV.h6
     | [] => False) :=
  CryptoPrim.nist448States0_head_eq_init

example :
    CryptoPrim.nist448States0.length = 64 ∧ CryptoPrim.nist448States1.length = 64 :=
  CryptoPrim.nist448States0_len_exact

example : CryptoPrim.compressBlock CryptoPrim.sha256IV CryptoPrim.nistEmptyBlock0 = CryptoPrim.nistEmptyDigest :=
  CryptoPrim.nist256_empty_block_compress_exact

example : CryptoPrim.compressBlock CryptoPrim.sha256IV CryptoPrim.nistAbcBlock0 = CryptoPrim.nistAbcDigest :=
  CryptoPrim.nist256_abc_block_compress_exact

example :
    CryptoPrim.nist448Msg.length = 56 ∧
    CryptoPrim.nist448Block0.length = 16 ∧
    CryptoPrim.nist448Block1.length = 16 ∧
    CryptoPrim.nist448States0.length = 64 ∧
    CryptoPrim.nist448States1.length = 64 ∧
    CryptoPrim.checkScheduleTrace 48 CryptoPrim.nist448Block0.reverse CryptoPrim.nist448WExt0 = true ∧
    CryptoPrim.checkRoundTrace CryptoPrim.sha256K
      (CryptoPrim.appendRev CryptoPrim.nist448WExt0 CryptoPrim.nist448Block0.reverse)
      CryptoPrim.sha256IV CryptoPrim.nist448States0 = true ∧
    CryptoPrim.checkScheduleTrace 48 CryptoPrim.nist448Block1.reverse CryptoPrim.nist448WExt1 = true ∧
    CryptoPrim.checkRoundTrace CryptoPrim.sha256K
      (CryptoPrim.appendRev CryptoPrim.nist448WExt1 CryptoPrim.nist448Block1.reverse)
      CryptoPrim.nist448Mid0 CryptoPrim.nist448States1 = true ∧
    CryptoPrim.digestEq (CryptoPrim.compressBlock CryptoPrim.sha256IV CryptoPrim.nist448Block0)
      CryptoPrim.nist448Mid0 = true ∧
    CryptoPrim.digestEq
      (CryptoPrim.compressBlock
        (CryptoPrim.compressBlock CryptoPrim.sha256IV CryptoPrim.nist448Block0)
        CryptoPrim.nist448Block1)
      CryptoPrim.nist448BitDigest = true ∧
    CryptoPrim.digestEq CryptoPrim.nist448Mid0 CryptoPrim.sha256IV = false ∧
    CryptoPrim.digestEq CryptoPrim.nist448BitDigest CryptoPrim.nist448Mid0 = false :=
  CryptoPrim.nist448_golden_state_witness

/-- info: 'ConstellationCore.CryptoPrim.nist448_block0_compress_exact' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.CryptoPrim.nist448_block0_compress_exact

/-- info: 'ConstellationCore.CryptoPrim.nist448_two_block_chain_exact' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.CryptoPrim.nist448_two_block_chain_exact

/-- info: 'ConstellationCore.CryptoPrim.nist448States0_head_eq_init' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.CryptoPrim.nist448States0_head_eq_init

/-- info: 'ConstellationCore.CryptoPrim.nist448States0_len_exact' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.CryptoPrim.nist448States0_len_exact

/-- info: 'ConstellationCore.CryptoPrim.nist256_empty_block_compress_exact' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.CryptoPrim.nist256_empty_block_compress_exact

/-- info: 'ConstellationCore.CryptoPrim.nist256_abc_block_compress_exact' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.CryptoPrim.nist256_abc_block_compress_exact

/-- info: 'ConstellationCore.CryptoPrim.nist448_golden_state_witness' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.CryptoPrim.nist448_golden_state_witness

/-! ## Pillar 19: `ConstellationCore.BiomeCalculus` (5 Flagship Theorems) -/

example {p1 p2 s1 s2 : RatQ}
    (hp1 : RatQ.lt RatQ.zero p1) (hp2 : RatQ.lt RatQ.zero p2)
    (hsum : RatQ.eqv (RatQ.add p1 p2) RatQ.one)
    (hs : RatQ.lt s1 s2) :
    RatQ.lt (BiomeCalculus.jcRenormNum p1 s1)
      (RatQ.mul p1 (BiomeCalculus.jcRenormDen p1 p2 s1 s2)) :=
  BiomeCalculus.bm1_jc_dominant_share_contracts hp1 hp2 hsum hs

example {sFloor : RatQ} (s : RatQ) (hFloor : RatQ.le sFloor RatQ.one) :
    RatQ.le sFloor (BiomeCalculus.clampSurvivalFloor sFloor s) :=
  BiomeCalculus.bm2_clamp_ge_floor s hFloor

example (d : BiomeCalculus.DetritusRecord) (h : BiomeCalculus.admitNutrient d = true) :
    d.recycled ≤ d.deadBiomass :=
  BiomeCalculus.bm3_admit_implies_recycled_le_dead d h

example (e : RatQ) : RatQ.le (BiomeCalculus.egComplexity e) RatQ.one :=
  BiomeCalculus.bm8_complexity_le_one e

example :
    let d : BiomeCalculus.DetritusRecord := ⟨310, 34, 276, true, false⟩
    BiomeCalculus.admitNutrient d = true ∧
      BiomeCalculus.panarchyBurnAllowed true false = false ∧
      RatQ.beqRat (BiomeCalculus.egComplexity (RatQ.mkQ 1 2)) RatQ.one = true ∧
      RatQ.bleRat (BiomeCalculus.egComplexity (RatQ.mkQ 6193 10000)) RatQ.one = true :=
  BiomeCalculus.biome_concrete_witness

/-- info: 'ConstellationCore.BiomeCalculus.bm1_jc_dominant_share_contracts' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.BiomeCalculus.bm1_jc_dominant_share_contracts

/-- info: 'ConstellationCore.BiomeCalculus.bm2_clamp_ge_floor' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.BiomeCalculus.bm2_clamp_ge_floor

/-- info: 'ConstellationCore.BiomeCalculus.bm3_admit_implies_recycled_le_dead' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.BiomeCalculus.bm3_admit_implies_recycled_le_dead

/-- info: 'ConstellationCore.BiomeCalculus.bm8_complexity_le_one' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.BiomeCalculus.bm8_complexity_le_one

/-- info: 'ConstellationCore.BiomeCalculus.biome_concrete_witness' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.BiomeCalculus.biome_concrete_witness

/-! ## Pillar 20: `ConstellationCore.PedagogyDSR` (5 Flagship Theorems) -/

example {t1 t2 stability factor : RatQ} (k : Nat)
    (ht1 : RatQ.le RatQ.zero t1) (ht12 : RatQ.lt t1 t2)
    (hs : RatQ.lt RatQ.zero stability) (hf : RatQ.lt RatQ.zero factor) :
    RatQ.lt
      (PedagogyDSR.fsrsRetrievability t2 stability factor (k + 1) (RatQ.le_trans ht1 (RatQ.le_of_lt ht12)) hs hf)
      (PedagogyDSR.fsrsRetrievability t1 stability factor (k + 1) ht1 hs hf) :=
  PedagogyDSR.fsrs_retrievability_strict_decay k ht1 ht12 hs hf

example {s gainCoeff r1 r2 : RatQ}
    (hs : RatQ.lt RatQ.zero s) (hg : RatQ.lt RatQ.zero gainCoeff) (hr : RatQ.lt r1 r2) :
    RatQ.lt (PedagogyDSR.fsrsRecallStability s gainCoeff r2)
      (PedagogyDSR.fsrsRecallStability s gainCoeff r1) :=
  PedagogyDSR.fsrs_recall_desirable_difficulty hs hg hr

example (s sRaw : RatQ) : RatQ.le (PedagogyDSR.fsrsPostLapseStability s sRaw) s :=
  PedagogyDSR.fsrs_post_lapse_le_prior s sRaw

example {pL pSlip pGuess : RatQ}
    (hpL0 : RatQ.lt RatQ.zero pL) (hpL1 : RatQ.lt pL RatQ.one)
    (hnondeg : RatQ.lt (RatQ.add pGuess pSlip) RatQ.one) :
    RatQ.lt (RatQ.mul pL (PedagogyDSR.bktCorrectDen pL pSlip pGuess))
      (PedagogyDSR.bktCorrectNum pL pSlip) :=
  PedagogyDSR.bkt_correct_strictly_increases_mastery hpL0 hpL1 hnondeg

example :
    let r1 := PedagogyDSR.fsrsRetrievabilityExec (RatQ.ofInt 5) (RatQ.ofInt 20) (RatQ.mkQ 19 81) 1
    let r2 := PedagogyDSR.fsrsRetrievabilityExec (RatQ.ofInt 15) (RatQ.ofInt 20) (RatQ.mkQ 19 81) 1
    RatQ.bltRat r2 r1 = true ∧
      RatQ.bleRat r1 RatQ.one = true ∧
      PedagogyDSR.cltBudgetOk (RatQ.ofInt 4) (RatQ.ofInt 2) (RatQ.ofInt 3) (RatQ.ofInt 9) = true :=
  PedagogyDSR.pedagogy_concrete_witness

/-- info: 'ConstellationCore.PedagogyDSR.fsrs_retrievability_strict_decay' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.PedagogyDSR.fsrs_retrievability_strict_decay

/-- info: 'ConstellationCore.PedagogyDSR.fsrs_recall_desirable_difficulty' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.PedagogyDSR.fsrs_recall_desirable_difficulty

/-- info: 'ConstellationCore.PedagogyDSR.fsrs_post_lapse_le_prior' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.PedagogyDSR.fsrs_post_lapse_le_prior

/-- info: 'ConstellationCore.PedagogyDSR.bkt_correct_strictly_increases_mastery' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.PedagogyDSR.bkt_correct_strictly_increases_mastery

/-- info: 'ConstellationCore.PedagogyDSR.pedagogy_concrete_witness' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.PedagogyDSR.pedagogy_concrete_witness

/-! ## Pillar 21: `ConstellationCore.OSKernel` (5 Flagship Theorems) -/

example (ts : List OSKernel.EevdfTask) :
    OSKernel.sumWeightedLag (OSKernel.totalWeight ts) (OSKernel.weightedVruntime ts) ts = 0 :=
  OSKernel.eevdf_weighted_lag_conservation ts

example (ts : List OSKernel.EevdfTask) (hne : ts ≠ []) (hw : ∀ t, t ∈ ts → 0 < t.weight) :
    OSKernel.findFirstEligible (OSKernel.totalWeight ts) (OSKernel.weightedVruntime ts) ts ≠ none :=
  OSKernel.eevdf_exists_eligible_of_nonempty ts hne hw

example (ts : List OSKernel.EevdfTask) (w : OSKernel.EevdfTask)
    (hw : ∀ t, t ∈ ts → 0 < t.weight) (hpick : OSKernel.pickEevdf ts = some w) :
    w ∈ ts ∧
      0 ≤ OSKernel.scaledLag (OSKernel.totalWeight ts) (OSKernel.weightedVruntime ts) w ∧
      (∀ u, u ∈ ts →
        0 ≤ OSKernel.scaledLag (OSKernel.totalWeight ts) (OSKernel.weightedVruntime ts) u →
        OSKernel.deadlineLe w u = true) :=
  OSKernel.pickEevdf_sound_and_optimal ts w hw hpick

example (base : OSKernel.RightsMask) (layers : List OSKernel.RightsMask) (r : OSKernel.RightsMask) :
    OSKernel.rightsSubset (OSKernel.effectiveRights base (layers ++ [r]))
      (OSKernel.effectiveRights base layers) :=
  OSKernel.landlock_restrict_monotone base layers r

example :
    let tBatch : OSKernel.EevdfTask := ⟨1, 1024, 9, 12⟩
    let tInter : OSKernel.EevdfTask := ⟨2, 1024, 10, 2⟩
    let tAhead : OSKernel.EevdfTask := ⟨3, 1024, 11, 1⟩
    let q := [tBatch, tInter, tAhead]
    OSKernel.sumWeightedLag (OSKernel.totalWeight q) (OSKernel.weightedVruntime q) q = 0 ∧
      OSKernel.isEligible (OSKernel.totalWeight q) (OSKernel.weightedVruntime q) tAhead = false ∧
      OSKernel.pickEevdf q = some tBatch ∧
      OSKernel.landlockAllowAccess [true, true, false] [[true, false, true]] [true, false, false]
        [47, 97] [47, 97, 47, 98] = true ∧
      OSKernel.landlockAllowAccess [true, true, false] [[true, false, true]] [true, true, false]
        [47, 97] [47, 97, 47, 98] = false :=
  OSKernel.oskernel_concrete_witness

/-- info: 'ConstellationCore.OSKernel.eevdf_weighted_lag_conservation' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.OSKernel.eevdf_weighted_lag_conservation

/-- info: 'ConstellationCore.OSKernel.eevdf_exists_eligible_of_nonempty' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.OSKernel.eevdf_exists_eligible_of_nonempty

/-- info: 'ConstellationCore.OSKernel.pickEevdf_sound_and_optimal' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.OSKernel.pickEevdf_sound_and_optimal

/-- info: 'ConstellationCore.OSKernel.landlock_restrict_monotone' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.OSKernel.landlock_restrict_monotone

/-- info: 'ConstellationCore.OSKernel.oskernel_concrete_witness' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.OSKernel.oskernel_concrete_witness

/-! ## Pillar 22: `ConstellationCore.DecentralizedCRDT` (5 Flagship Theorems) -/

example (base a b : DecentralizedCRDT.GCounter) :
    DecentralizedCRDT.gcJoin
        (DecentralizedCRDT.gcJoin (DecentralizedCRDT.gcJoin base a) b) a =
      DecentralizedCRDT.gcJoin (DecentralizedCRDT.gcJoin base b) a :=
  DecentralizedCRDT.gcJoin_sec_converges_reorder_dup base a b

example (a b : DecentralizedCRDT.LWWReg) :
    DecentralizedCRDT.lwwJoin a b = DecentralizedCRDT.lwwJoin b a :=
  DecentralizedCRDT.lwwJoin_comm a b

example (rA rB : Nat) (hne : rA ≠ rB)
    (xsA xsB : List DecentralizedCRDT.BlockItem)
    (hA : ∀ x, x ∈ xsA → x.replica = rA)
    (hB : ∀ y, y ∈ xsB → y.replica = rB) :
    (if decide (rA < rB) then
      DecentralizedCRDT.noInterleave rA rB false
        (DecentralizedCRDT.linearizeConcurrentBlocks rA rB xsA xsB) = true
     else
      DecentralizedCRDT.noInterleave rB rA false
        (DecentralizedCRDT.linearizeConcurrentBlocks rA rB xsA xsB) = true) :=
  DecentralizedCRDT.fugue_concurrent_blocks_non_interleaving rA rB hne xsA xsB hA hB

example {n f : Nat} (q1 q2 honest : Fin n → Bool)
    (hn : n = 3 * f + 1)
    (hbyz : DecentralizedCRDT.countFin (fun i => !honest i) ≤ f)
    (hq1 : 2 * f + 1 ≤ DecentralizedCRDT.countFin q1)
    (hq2 : 2 * f + 1 ≤ DecentralizedCRDT.countFin q2) :
    ∃ i : Fin n, q1 i = true ∧ q2 i = true ∧ honest i = true :=
  DecentralizedCRDT.bullshark_quorum_honest_intersection q1 q2 honest hn hbyz hq1 hq2

example :
    DecentralizedCRDT.gcJoin [2, 5, 1] [3, 4, 1] = [3, 5, 1] ∧
      DecentralizedCRDT.lwwJoin ⟨⟨4, 1⟩, 10⟩ ⟨⟨4, 2⟩, 20⟩ = ⟨⟨4, 2⟩, 20⟩ ∧
      DecentralizedCRDT.noInterleave 1 2 false
        (DecentralizedCRDT.linearizeConcurrentBlocks 1 2 [⟨1, 0⟩, ⟨1, 1⟩] [⟨2, 0⟩, ⟨2, 1⟩]) = true :=
  DecentralizedCRDT.decentralized_concrete_witness

/-- info: 'ConstellationCore.DecentralizedCRDT.gcJoin_sec_converges_reorder_dup' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.DecentralizedCRDT.gcJoin_sec_converges_reorder_dup

/-- info: 'ConstellationCore.DecentralizedCRDT.lwwJoin_comm' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.DecentralizedCRDT.lwwJoin_comm

/-- info: 'ConstellationCore.DecentralizedCRDT.fugue_concurrent_blocks_non_interleaving' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.DecentralizedCRDT.fugue_concurrent_blocks_non_interleaving

/-- info: 'ConstellationCore.DecentralizedCRDT.bullshark_quorum_honest_intersection' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.DecentralizedCRDT.bullshark_quorum_honest_intersection

/-- info: 'ConstellationCore.DecentralizedCRDT.decentralized_concrete_witness' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.DecentralizedCRDT.decentralized_concrete_witness

/-! ## Pillar 23: `ConstellationCore.PQThreshold` (5 Flagship Theorems) -/

example (c : Int) (r1 r2 s1 s2 : List Int)
    (h1 : r1.length = s1.length) (h2 : r2.length = s2.length) :
    LinAlg.vecAddList (LinAlg.vecAddList r1 (PQThreshold.vecScaleList c s1))
        (LinAlg.vecAddList r2 (PQThreshold.vecScaleList c s2)) =
      LinAlg.vecAddList (LinAlg.vecAddList r1 r2)
        (PQThreshold.vecScaleList c (LinAlg.vecAddList s1 s2)) :=
  PQThreshold.threshold_response_linearity c r1 r2 s1 s2 h1 h2

example (B : Nat) (vs : List (List Int)) (hall : ∀ v, v ∈ vs → PQThreshold.vecInfNorm v ≤ B) :
    PQThreshold.vecInfNorm (PQThreshold.aggVecList vs) ≤ vs.length * B :=
  PQThreshold.agg_inf_norm_le_mul_bound B vs hall

example (shares : List PQThreshold.PartialSig) (expectedCommits : List CryptoPrim.Digest256)
    (threshold shareBound aggBound : Nat)
    (h : PQThreshold.verifyThresholdAgg shares expectedCommits threshold shareBound aggBound = true) :
    threshold ≤ shares.length ∧
      shares.length = expectedCommits.length ∧
      PQThreshold.vecInfNorm (PQThreshold.aggVecList (shares.map (·.z))) ≤ aggBound :=
  PQThreshold.verifyThresholdAgg_sound shares expectedCommits threshold shareBound aggBound h

example (c1 c2 : Int) (r s : List Int) (h : r.length = s.length) :
    PQThreshold.vecSubList (LinAlg.vecAddList r (PQThreshold.vecScaleList c1 s))
        (LinAlg.vecAddList r (PQThreshold.vecScaleList c2 s)) =
      PQThreshold.vecScaleList (c1 - c2) s :=
  PQThreshold.fswa_rewind_extract_linear c1 c2 r s h

example :
    let z1 := LinAlg.vecAddList [10, -4, 7] (PQThreshold.vecScaleList 3 [2, -1, 5])
    let z2 := LinAlg.vecAddList [10, -4, 7] (PQThreshold.vecScaleList (-1) [2, -1, 5])
    PQThreshold.vecSubList z1 z2 = PQThreshold.vecScaleList (3 - (-1)) [2, -1, 5] ∧
      PQThreshold.vecInfNorm z1 = 22 ∧
      PQThreshold.vecInfNorm z2 = 8 ∧
      PQThreshold.vecInfNorm (PQThreshold.vecSubList z1 z2) ≤ 2 * 22 ∧
      PQThreshold.verifyThresholdAgg
        [⟨1, [3, -2, 4], CryptoPrim.sha256IV⟩, ⟨2, [-1, 5, -2], CryptoPrim.sha256IV⟩]
        [CryptoPrim.sha256IV, CryptoPrim.sha256IV] 2 6 8 = true :=
  PQThreshold.pqthreshold_concrete_witness

/-- info: 'ConstellationCore.PQThreshold.threshold_response_linearity' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.PQThreshold.threshold_response_linearity

/-- info: 'ConstellationCore.PQThreshold.agg_inf_norm_le_mul_bound' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.PQThreshold.agg_inf_norm_le_mul_bound

/-- info: 'ConstellationCore.PQThreshold.verifyThresholdAgg_sound' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.PQThreshold.verifyThresholdAgg_sound

/-- info: 'ConstellationCore.PQThreshold.fswa_rewind_extract_linear' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.PQThreshold.fswa_rewind_extract_linear

/-- info: 'ConstellationCore.PQThreshold.pqthreshold_concrete_witness' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.PQThreshold.pqthreshold_concrete_witness

/-! ## Pillar 24: `ConstellationCore.TrustedClosure` (6 Flagship Theorems) -/

example (f : Nat → List Nat) (env : List TrustedClosure.DeclNode)
    (roots : List Nat) (fuel : Nat) :
    TrustedClosure.stmtClosure (TrustedClosure.replaceProofDeps f env) roots fuel =
      TrustedClosure.stmtClosure env roots fuel :=
  TrustedClosure.stmtClosure_ignores_proof_body f env roots fuel

example (env : List TrustedClosure.DeclNode) (inBugInj : Bool) (xs : List Nat) :
    TrustedClosure.countSmuggled env inBugInj xs = 0 ↔
      ∀ id, TrustedClosure.memNat id xs = true →
        TrustedClosure.isTrustedStratum inBugInj (TrustedClosure.lookupStratum env id) = true :=
  TrustedClosure.countSmuggled_zero_iff_all_trusted env inBugInj xs

example (target : Nat) (env : List TrustedClosure.DeclNode) (inBugInj : Bool) (xs : List Nat) :
    TrustedClosure.countSmuggled (TrustedClosure.hoistDeclToTier1 target env) inBugInj xs ≤
      TrustedClosure.countSmuggled env inBugInj xs :=
  TrustedClosure.hoistDeclToTier1_le_countSmuggled target env inBugInj xs

example (ownClos ownEnv venClos : Nat) (h : ownClos ≤ ownEnv) :
    ownClos * (ownEnv + venClos) ≤ (ownClos + venClos) * ownEnv :=
  TrustedClosure.betaKernel_ex_le_inclusive ownClos ownEnv venClos h

example (inp : TrustedClosure.QedLeafInputs) (h : TrustedClosure.evalQedLeafGate inp = true) :
    1 ≤ inp.targetThms ∧
    inp.checkedThms = inp.targetThms ∧
    inp.missingThms = 0 ∧
    inp.axiomStubs = 0 ∧
    inp.incompleteCount = 0 ∧
    inp.forbiddenAxioms = 0 ∧
    inp.smuggledCount = 0 ∧
    1 ≤ inp.betaKernelDen ∧
    1 ≤ inp.betaCapDen ∧
    inp.betaKernelNum * inp.betaCapDen ≤ inp.betaCapNum * inp.betaKernelDen :=
  TrustedClosure.evalQedLeafGate_sound inp h

example :
    let envBefore : List TrustedClosure.DeclNode :=
      [ { id := 1, stratum := .tier1Spec, typeDeps := [2], proofDeps := [99] }
      , { id := 2, stratum := .smuggled,  typeDeps := [3], proofDeps := [88] }
      , { id := 3, stratum := .initKernel, typeDeps := [], proofDeps := [] } ]
    let envAfter := TrustedClosure.hoistDeclToTier1 2 envBefore
    let closBefore := TrustedClosure.stmtClosure envBefore [1] 3
    let closAfter := TrustedClosure.stmtClosure envAfter [1] 3
    closBefore = closAfter ∧
    TrustedClosure.countSmuggled envBefore false closBefore = 1 ∧
    TrustedClosure.countSmuggled envAfter false closAfter = 0 ∧
    TrustedClosure.evalQedLeafGate ⟨74, 74, 0, 0, 0, 0, 1, 172, 519, 1, 1⟩ = false ∧
    TrustedClosure.evalQedLeafGate ⟨74, 74, 0, 0, 0, 0, 0, 172, 519, 1, 1⟩ = true :=
  TrustedClosure.trustedClosure_concrete_witness

/-- info: 'ConstellationCore.TrustedClosure.stmtClosure_ignores_proof_body' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.TrustedClosure.stmtClosure_ignores_proof_body

/-- info: 'ConstellationCore.TrustedClosure.countSmuggled_zero_iff_all_trusted' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.TrustedClosure.countSmuggled_zero_iff_all_trusted

/-- info: 'ConstellationCore.TrustedClosure.hoistDeclToTier1_le_countSmuggled' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.TrustedClosure.hoistDeclToTier1_le_countSmuggled

/-- info: 'ConstellationCore.TrustedClosure.betaKernel_ex_le_inclusive' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.TrustedClosure.betaKernel_ex_le_inclusive

/-- info: 'ConstellationCore.TrustedClosure.evalQedLeafGate_sound' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.TrustedClosure.evalQedLeafGate_sound

/-- info: 'ConstellationCore.TrustedClosure.trustedClosure_concrete_witness' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.TrustedClosure.trustedClosure_concrete_witness

/-! ## Pillar 25: `ConstellationCore.ProofMesh` (6 Flagship Theorems) -/

example (s : ProofMesh.SandboxReceipt) (h : ProofMesh.sandboxAdmit s = true) :
    s.nnpEnabled = true ∧
    s.seccompArchOk = true ∧
    s.hostWrites = 0 ∧
    s.effectiveRights = ProofMesh.attenuateRights s.parentRights s.policyRights ∧
    ProofMesh.rightsSubset s.effectiveRights s.parentRights = true ∧
    s.effectiveRights.writeHost = false ∧
    s.effectiveRights.netAccess = false ∧
    s.effectiveRights.privEsc = false :=
  ProofMesh.sandboxAdmit_sound s h

example (c : ProofMesh.PqCredential) (h : ProofMesh.verifyPqCredential c = true) :
    c.commitTag = .commitTag ∧
    c.revealTag = .receiptTag ∧
    c.commitRound < c.revealRound ∧
    c.preCommitLeak = 0 ∧
    c.commitDigest = c.expectedCommitDigest ∧
    0 < c.wotsChainLen ∧
    c.wotsStepsVerified = c.wotsChainLen ∧
    c.merkleRoot = c.expectedMerkleRoot :=
  ProofMesh.verifyPqCredential_sound c h

example (y : Nat) (a b : List Nat) :
    ProofMesh.memId y (ProofMesh.mergeIds a b) = ProofMesh.memId y (ProofMesh.mergeIds b a) :=
  ProofMesh.mergeIds_comm_mem y a b

example (log : List Nat) (blk : ProofMesh.CrdtBlock)
    (h : ProofMesh.admitCrdtBlock log blk = true) :
    blk.blockTag = .crdtNodeTag ∧
    blk.contentHash = blk.expectedHash ∧
    (blk.isGenesis = true ∨ ProofMesh.memId blk.parentId log = true) :=
  ProofMesh.admitCrdtBlock_sound log blk h

example (b : ProofMesh.ProofMeshBundle) (h : ProofMesh.verifyProofMeshBundle b = true) :
    b.sandbox.nnpEnabled = true ∧
    b.sandbox.seccompArchOk = true ∧
    b.sandbox.hostWrites = 0 ∧
    b.sandbox.effectiveRights.writeHost = false ∧
    b.sandbox.effectiveRights.privEsc = false ∧
    b.pq.commitRound < b.pq.revealRound ∧
    b.pq.preCommitLeak = 0 ∧
    b.pq.merkleRoot = b.pq.expectedMerkleRoot ∧
    b.crdtBlock.contentHash = b.crdtBlock.expectedHash ∧
    (b.crdtBlock.isGenesis = true ∨ ProofMesh.memId b.crdtBlock.parentId b.crdtLog = true) ∧
    0 < ProofMesh.boundedMasteryGain b.mutantCaught b.rawMasteryGain b.maxMasteryCap ∧
    ProofMesh.boundedMasteryGain b.mutantCaught b.rawMasteryGain b.maxMasteryCap ≤ b.maxMasteryCap ∧
    b.detritivore.recycledNegControls = b.detritivore.failedAttempts ∧
    b.detritivore.toxicAdmitted = 0 ∧
    b.kernel6.smuggledCount = 0 ∧
    b.kernel6.forbiddenAxioms = 0 ∧
    b.kernel6.axiomStubs = 0 :=
  ProofMesh.proofMesh_end_to_end_verified_learning_sound b h

example :
    let validSb : ProofMesh.SandboxReceipt :=
      { parentRights := { readSpec := true, execMutant := true, emitReceipt := true,
                          writeHost := true, netAccess := true, privEsc := false }
        policyRights := ProofMesh.hermeticPolicy
        effectiveRights := ProofMesh.hermeticPolicy
        nnpEnabled := true
        seccompArchOk := true
        hostWrites := 0 }
    let validPq : ProofMesh.PqCredential :=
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
    let validBlk : ProofMesh.CrdtBlock :=
      { nodeId := 102
        parentId := 101
        isGenesis := false
        blockTag := .crdtNodeTag
        contentHash := 7711
        expectedHash := 7711 }
    let validDet : ProofMesh.DetritivoreRecord :=
      { failedAttempts := 5, recycledNegControls := 5, leachedFailures := 0, toxicAdmitted := 0 }
    let validK6 : TrustedClosure.QedLeafInputs :=
      ⟨28, 28, 0, 0, 0, 0, 0, 12, 100, 1, 1⟩
    let bundle : ProofMesh.ProofMeshBundle :=
      { sandbox := validSb
        pq := validPq
        crdtLog := [100, 101]
        crdtBlock := validBlk
        mutantCaught := true
        rawMasteryGain := 15
        maxMasteryCap := 20
        detritivore := validDet
        kernel6 := validK6 }
    ProofMesh.verifyProofMeshBundle bundle = true ∧
    ProofMesh.verifyProofMeshBundle { bundle with sandbox := { validSb with hostWrites := 1 } } = false ∧
    ProofMesh.verifyProofMeshBundle { bundle with pq := { validPq with preCommitLeak := 1 } } = false ∧
    ProofMesh.verifyProofMeshBundle { bundle with crdtBlock := { validBlk with parentId := 999 } } = false ∧
    ProofMesh.verifyProofMeshBundle { bundle with mutantCaught := false } = false ∧
    ProofMesh.boundedMasteryGain false 15 20 = 0 ∧
    ProofMesh.memId 102 (ProofMesh.mergeIds [100, 101] [101, 102]) = true :=
  ProofMesh.proofMesh_concrete_witness

/-- info: 'ConstellationCore.ProofMesh.sandboxAdmit_sound' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.ProofMesh.sandboxAdmit_sound

/-- info: 'ConstellationCore.ProofMesh.verifyPqCredential_sound' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.ProofMesh.verifyPqCredential_sound

/-- info: 'ConstellationCore.ProofMesh.mergeIds_comm_mem' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.ProofMesh.mergeIds_comm_mem

/-- info: 'ConstellationCore.ProofMesh.admitCrdtBlock_sound' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.ProofMesh.admitCrdtBlock_sound

/-- info: 'ConstellationCore.ProofMesh.proofMesh_end_to_end_verified_learning_sound' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.ProofMesh.proofMesh_end_to_end_verified_learning_sound

/-- info: 'ConstellationCore.ProofMesh.proofMesh_concrete_witness' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.ProofMesh.proofMesh_concrete_witness

/-! ## Pillar 26: `ConstellationCore.VeriTapFabric` (6 Flagship Theorems) -/

example (s : VeriTapFabric.SeL4CapState) (h : VeriTapFabric.seL4Admit s = true) :
    s.cspaceRootValid = true ∧
    s.cnodeUserMapped = false ∧
    s.ipcGrant = false ∧
    s.capChild = VeriTapFabric.capAttenuate s.capParent s.capMask ∧
    VeriTapFabric.capSubset s.capChild s.capParent = true ∧
    s.badge = s.expectedBadge :=
  VeriTapFabric.seL4Admit_sound s h

example (t : VeriTapFabric.TapToolCall) (h : VeriTapFabric.tapAdmit t = true) :
    t.sopCompliant = true ∧
    t.callerContextId = t.ownerContextId ∧
    t.taskCancelled = false ∧
    t.guardVerified = true :=
  VeriTapFabric.tapAdmit_sound t h

example (k : VeriTapFabric.HybridKemTranscript) (h : VeriTapFabric.verifyHybridKem k = true) :
    k.concatOrder = VeriTapFabric.expectedConcatOrder k.suite ∧
    k.pqShareBytes = VeriTapFabric.expectedPqBytes k.suite ∧
    k.clShareBytes = VeriTapFabric.expectedClBytes k.suite ∧
    k.outputBytes = VeriTapFabric.expectedOutputBytes k.suite ∧
    k.clAllZero = false ∧
    k.transcriptBoundHkdf = true ∧
    (k.pqUnbroken = true ∨ k.clUnbroken = true) :=
  VeriTapFabric.verifyHybridKem_sound k h

example (f n byz qCommit qSkip : Nat)
    (hn : n = 3 * f + 1) (hbyz : byz ≤ f)
    (hc : 2 * f + 1 ≤ qCommit) (hs : 2 * f + 1 ≤ qSkip) :
    f + 1 ≤ qCommit + qSkip - n ∧
    byz < qCommit + qSkip - n ∧
    1 ≤ (qCommit + qSkip - n) - byz :=
  VeriTapFabric.mysticeti_quorum_intersection f n byz qCommit qSkip hn hbyz hc hs

example (b : VeriTapFabric.VeriTapFabricBundle) (h : VeriTapFabric.veritapFabricAdmit b = true) :
    b.sel4.cnodeUserMapped = false ∧
    b.sel4.ipcGrant = false ∧
    b.sel4.capChild = VeriTapFabric.capAttenuate b.sel4.capParent b.sel4.capMask ∧
    b.tap.sopCompliant = true ∧
    b.tap.callerContextId = b.tap.ownerContextId ∧
    b.tap.taskCancelled = false ∧
    b.tap.guardVerified = true ∧
    b.kem.concatOrder = VeriTapFabric.expectedConcatOrder b.kem.suite ∧
    b.kem.clAllZero = false ∧
    (b.kem.pqUnbroken = true ∨ b.kem.clUnbroken = true) ∧
    b.dag.n = 3 * b.dag.f + 1 ∧
    b.dag.byz ≤ b.dag.f ∧
    (2 * b.dag.f + 1 ≤ b.dag.certBlocks ∨
      (b.dag.indirectAnchorCommitted = true ∧ b.dag.certifiedLinkFromAnchor = true)) ∧
    b.repro.undeclaredHostInputs = 0 ∧
    b.repro.rebuildDigestA = b.repro.rebuildDigestB ∧
    b.socratic.commitRound < b.socratic.revealRound ∧
    0 < VeriTapFabric.socraticMasteryGain b.socratic ∧
    VeriTapFabric.socraticMasteryGain b.socratic ≤ b.socratic.maxGain ∧
    b.kernel6.smuggledCount = 0 ∧
    b.kernel6.forbiddenAxioms = 0 ∧
    b.kernel6.axiomStubs = 0 :=
  VeriTapFabric.veritapFabricAdmit_sound b h

example :
    let validSeL4 : VeriTapFabric.SeL4CapState :=
      { capParent := 15
        capMask := 5
        capChild := 5
        cnodeUserMapped := false
        ipcGrant := false
        badge := 77
        expectedBadge := 77
        cspaceRootValid := true }
    let validTap : VeriTapFabric.TapToolCall :=
      { sopCompliant := true
        callerContextId := 42
        ownerContextId := 42
        taskCancelled := false
        guardVerified := true
        promptInjected := true }
    let validKemX25519 : VeriTapFabric.HybridKemTranscript :=
      { suite := .x25519MLKEM768
        concatOrder := .pqFirst
        pqShareBytes := 32
        clShareBytes := 32
        outputBytes := 64
        clAllZero := false
        transcriptBoundHkdf := true
        pqUnbroken := true
        clUnbroken := false }
    let validKemP256 : VeriTapFabric.HybridKemTranscript :=
      { suite := .secP256r1MLKEM768
        concatOrder := .classicalFirst
        pqShareBytes := 32
        clShareBytes := 32
        outputBytes := 64
        clAllZero := false
        transcriptBoundHkdf := true
        pqUnbroken := false
        clUnbroken := true }
    let validKemP384 : VeriTapFabric.HybridKemTranscript :=
      { suite := .secP384r1MLKEM1024
        concatOrder := .classicalFirst
        pqShareBytes := 32
        clShareBytes := 48
        outputBytes := 80
        clAllZero := false
        transcriptBoundHkdf := true
        pqUnbroken := true
        clUnbroken := true }
    let validKemSsh : VeriTapFabric.HybridKemTranscript :=
      { suite := .sshMlkem768X25519Sha256
        concatOrder := .pqFirst
        pqShareBytes := 32
        clShareBytes := 32
        outputBytes := 32
        clAllZero := false
        transcriptBoundHkdf := true
        pqUnbroken := true
        clUnbroken := true }
    let validDag : VeriTapFabric.MysticetiRound :=
      { f := 1, n := 4, byz := 1, certBlocks := 3, skipPatterns := 1,
        indirectAnchorCommitted := false, certifiedLinkFromAnchor := false }
    let validRepro : VeriTapFabric.ReproBuildReceipt :=
      { undeclaredHostInputs := 0
        toolchainDigest := 4370
        pinnedToolchainDigest := 4370
        sourceDigest := 8601
        pinnedSourceDigest := 8601
        rebuildDigestA := 9942
        rebuildDigestB := 9942 }
    let validSoc : VeriTapFabric.SocraticRepairSession :=
      { commitRound := 1
        revealRound := 2
        preCommitPeek := 0
        mutantCaught := true
        rawGain := 18
        maxGain := 25
        failedAttempts := 4
        recycledNegControls := 4 }
    let validK6 : TrustedClosure.QedLeafInputs :=
      ⟨32, 32, 0, 0, 0, 0, 0, 12, 100, 1, 1⟩
    let bundle : VeriTapFabric.VeriTapFabricBundle :=
      { sel4 := validSeL4
        tap := validTap
        kem := validKemX25519
        dag := validDag
        repro := validRepro
        socratic := validSoc
        kernel6 := validK6 }
    VeriTapFabric.veritapFabricAdmit bundle = true ∧
    VeriTapFabric.verifyHybridKem validKemP256 = true ∧
    VeriTapFabric.verifyHybridKem validKemP384 = true ∧
    VeriTapFabric.verifyHybridKem validKemSsh = true ∧
    VeriTapFabric.veritapFabricAdmit { bundle with sel4 := { validSeL4 with capChild := 15 } } = false ∧
    VeriTapFabric.veritapFabricAdmit { bundle with tap := { validTap with taskCancelled := true } } = false ∧
    VeriTapFabric.veritapFabricAdmit { bundle with kem := { validKemX25519 with concatOrder := .classicalFirst } } = false ∧
    VeriTapFabric.veritapFabricAdmit { bundle with kem := { validKemX25519 with clAllZero := true } } = false ∧
    VeriTapFabric.veritapFabricAdmit { bundle with dag := { validDag with certBlocks := 2 } } = false ∧
    VeriTapFabric.veritapFabricAdmit { bundle with repro := { validRepro with undeclaredHostInputs := 1 } } = false ∧
    VeriTapFabric.veritapFabricAdmit { bundle with socratic := { validSoc with revealRound := 1 } } = false :=
  VeriTapFabric.veritapFabric_concrete_witness

/-- info: 'ConstellationCore.VeriTapFabric.seL4Admit_sound' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.VeriTapFabric.seL4Admit_sound

/-- info: 'ConstellationCore.VeriTapFabric.tapAdmit_sound' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.VeriTapFabric.tapAdmit_sound

/-- info: 'ConstellationCore.VeriTapFabric.verifyHybridKem_sound' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.VeriTapFabric.verifyHybridKem_sound

/-- info: 'ConstellationCore.VeriTapFabric.mysticeti_quorum_intersection' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.VeriTapFabric.mysticeti_quorum_intersection

/-- info: 'ConstellationCore.VeriTapFabric.veritapFabricAdmit_sound' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.VeriTapFabric.veritapFabricAdmit_sound

/-- info: 'ConstellationCore.VeriTapFabric.veritapFabric_concrete_witness' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.VeriTapFabric.veritapFabric_concrete_witness

/-! ## Pillar 27: `ConstellationCore.VeriStepFabric` (`v2.9.0`, 6 Flagship Theorems) -/

example
    (mem : Nat → Prop) (step : Nat → Option Nat)
    (hStepSome : ∀ z s, step z = some s → mem s ∧ z < s ∧ ∀ y, mem y → z < y → s ≤ y)
    (hStepNone : ∀ z, step z = none → ∀ y, mem y → y ≤ z)
    (lo hi : Nat) (hle : lo ≤ hi) :
    (∃ x, lo ≤ x ∧ x ≤ hi ∧ mem x) ↔
      (mem lo ∨ ∃ s, step lo = some s ∧ s ≤ hi) :=
  VeriStepFabric.abstract_step_interval_iff mem step hStepSome hStepNone lo hi hle

example {α : Type}
    (pre post cond : α → Prop)
    (hSound : ∀ x, pre x → cond x → post x)
    (hEmpty : ∀ x, ¬ post x) :
    ∀ x, pre x → ¬ cond x :=
  VeriStepFabric.dead_branch_principle pre post cond hSound hEmpty

example (s : VeriStepFabric.LaTsecState) (h : VeriStepFabric.latsecAdmit s = true) :
    s.aMat * (s.lam1 * s.z1 + s.lam2 * s.z2) - s.chal * (s.aMat * (s.lam1 * s.s1 + s.lam2 * s.s2)) =
      s.lam1 * (s.aMat * s.r1) + s.lam2 * (s.aMat * s.r2) ∧
    (s.lam1 * s.z1 + s.lam2 * s.z2).natAbs ≤ s.lamL1 * s.b1 ∧
    s.tCorrupt < s.actSize :=
  VeriStepFabric.latsecAdmit_sound s h

example
    (d1 d2 e1 e2 alpha beta rho1 rho2 rhoStar : Int)
    (hAlpha : 0 < alpha) (hBeta : 0 < beta)
    (hE1 : 0 < e1) (hE2 : 0 < e2)
    (hR1 : rho1 < rhoStar) (hR2 : rho2 < rhoStar) :
    alpha * (d1 + rho1 * e1) + beta * (d2 + rho2 * e2) ≠
      (alpha * d1 + beta * d2) + rhoStar * (alpha * e1 + beta * e2) :=
  VeriStepFabric.frost_binding_anti_ros_nonlinear d1 d2 e1 e2 alpha beta rho1 rho2 rhoStar
    hAlpha hBeta hE1 hE2 hR1 hR2

example (b : VeriStepFabric.VeriStepBundle) (h : VeriStepFabric.veristepAdmit b = true) :
    VeriStepFabric.andBits b.ebpf.width b.ebpf.tnumV b.ebpf.tnumM = 0 ∧
    VeriStepFabric.fiveDomainBoxCount b.ebpf.i64Cnt b.ebpf.subPerI64 b.ebpf.i32Cnt ≤ 12 ∧
    (b.latsec.lam1 * b.latsec.z1 + b.latsec.lam2 * b.latsec.z2).natAbs ≤
      b.latsec.lamL1 * b.latsec.b1 ∧
    b.latsec.tCorrupt < b.latsec.actSize ∧
    b.frost.alpha * (b.frost.d1 + b.frost.rho1 * b.frost.e1) +
      b.frost.beta * (b.frost.d2 + b.frost.rho2 * b.frost.e2) ≠
      (b.frost.alpha * b.frost.d1 + b.frost.beta * b.frost.d2) +
        b.frost.rhoStar * (b.frost.alpha * b.frost.e1 + b.frost.beta * b.frost.e2) ∧
    b.frost.nonceReused = false ∧
    VeriStepFabric.treeKemEpochKey b.treekem.leafNew b.treekem.epochNext ≠
      VeriStepFabric.treeKemEpochKey b.treekem.leafOld b.treekem.epochNext ∧
    b.treekem.oldZeroized = true ∧
    b.merkle.leafPrefix ≠ b.merkle.nodePrefix ∧
    b.merkle.leafIdx < b.merkle.newSize ∧
    b.merkle.unsafeBlocks = 0 ∧
    b.merkle.extCrates = 0 ∧
    b.merlean.tokensSpent ≤ b.merlean.budgetCap ∧
    b.merlean.sorryCount = 0 ∧
    b.merlean.verifiedBefore ≤ b.merlean.verifiedAfter ∧
    b.socratic.commitRound < b.socratic.revealRound ∧
    0 < VeriStepFabric.socraticStepGain b.socratic ∧
    VeriStepFabric.socraticStepGain b.socratic ≤ b.socratic.maxGain ∧
    b.kernel6.smuggledCount = 0 ∧
    b.kernel6.forbiddenAxioms = 0 :=
  VeriStepFabric.veristep_end_to_end_sound b h

example :
    let validEbpf : VeriStepFabric.EbpfRegCheck :=
      { width := 8, tnumV := 9, tnumM := 130, lo := 130, hi := 138,
        i64Cnt := 2, subPerI64 := 3, i32Cnt := 2 }
    let validLatsec : VeriStepFabric.LaTsecState :=
      { aMat := 7, chal := 3, s1 := 2, s2 := -1, r1 := 5, r2 := 4,
        lam1 := 2, lam2 := -1, z1 := 11, z2 := 1, b1 := 12, lamL1 := 3,
        tCorrupt := 1, tUf := 2, tSig := 3, actSize := 4 }
    let validFrost : VeriStepFabric.FrostState :=
      { d1 := 5, d2 := 9, e1 := 3, e2 := 4, alpha := 2, beta := 1,
        rho1 := 7, rho2 := 11, rhoStar := 13, nonceReused := false }
    let validTreeKem : VeriStepFabric.TreeKemEpoch :=
      { epochPrev := 4, epochNext := 5, leafOld := 101, leafNew := 209,
        copathEnc := 3, treeDepth := 3, oldZeroized := true }
    let validMerkle : VeriStepFabric.MerkleLogState :=
      { leafPrefix := 0, nodePrefix := 1, leafIdx := 3, oldSize := 8, newSize := 12,
        sthVerified := true, unsafeBlocks := 0, extCrates := 0 }
    let validMerLean : VeriStepFabric.MerLeanRepairState :=
      { tokensSpent := 4200, budgetCap := 8000, kernelRc := 0, sorryCount := 0,
        forbiddenAxioms := 0, smuggledDecls := 0, verifiedBefore := 30, verifiedAfter := 36 }
    let validSocratic : VeriStepFabric.SocraticStepState :=
      { commitRound := 1, revealRound := 2, preCommitPeek := 0,
        mutantKilled := true, rawGain := 20, maxGain := 25 }
    let validK6 : TrustedClosure.QedLeafInputs :=
      ⟨36, 36, 0, 0, 0, 0, 0, 12, 100, 1, 1⟩
    let bundle : VeriStepFabric.VeriStepBundle :=
      { ebpf := validEbpf, latsec := validLatsec, frost := validFrost,
        treekem := validTreeKem, merkle := validMerkle, merlean := validMerLean,
        socratic := validSocratic, kernel6 := validK6 }
    VeriStepFabric.veristepAdmit bundle = true ∧
    VeriStepFabric.tnumStep 8 9 130 130 = 137 ∧
    VeriStepFabric.tnumStep 8 16 202 158 = 208 ∧
    VeriStepFabric.veristepAdmit { bundle with ebpf := { validEbpf with lo := 140, hi := 200 } } = false ∧
    VeriStepFabric.veristepAdmit { bundle with latsec := { validLatsec with b1 := 10 } } = false ∧
    VeriStepFabric.veristepAdmit { bundle with frost := { validFrost with nonceReused := true } } = false ∧
    VeriStepFabric.veristepAdmit { bundle with treekem := { validTreeKem with oldZeroized := false } } = false ∧
    VeriStepFabric.veristepAdmit { bundle with merkle := { validMerkle with nodePrefix := 0 } } = false ∧
    VeriStepFabric.veristepAdmit { bundle with merlean := { validMerLean with sorryCount := 1 } } = false ∧
    VeriStepFabric.veristepAdmit { bundle with socratic := { validSocratic with revealRound := 1 } } = false :=
  VeriStepFabric.veristep_concrete_witness

/-- info: 'ConstellationCore.VeriStepFabric.abstract_step_interval_iff' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.VeriStepFabric.abstract_step_interval_iff

/-- info: 'ConstellationCore.VeriStepFabric.dead_branch_principle' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.VeriStepFabric.dead_branch_principle

/-- info: 'ConstellationCore.VeriStepFabric.latsecAdmit_sound' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.VeriStepFabric.latsecAdmit_sound

/-- info: 'ConstellationCore.VeriStepFabric.frost_binding_anti_ros_nonlinear' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.VeriStepFabric.frost_binding_anti_ros_nonlinear

/-- info: 'ConstellationCore.VeriStepFabric.veristep_end_to_end_sound' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.VeriStepFabric.veristep_end_to_end_sound

/-- info: 'ConstellationCore.VeriStepFabric.veristep_concrete_witness' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.VeriStepFabric.veristep_concrete_witness

/-! ## Pillar 28: `ConstellationCore.ProofChainRSI` (`v2.10.0`, 6 Flagship Theorems) -/

example (s : ProofChainRSI.TideSandState) (h : ProofChainRSI.tidesandAdmit s = true) :
    1 ≤ s.reqLoad ∧ s.activeLoad + s.reqLoad ≤ s.hostCap ∧
    s.allocLoad = s.reqLoad ∧ s.restoredDigest = s.offloadedDigest :=
  ProofChainRSI.tidesand_admit_within_capacity s h

example (c : ProofChainRSI.GkrSmtClaim) (h : ProofChainRSI.gkrSmtAdmit c = true) :
    c.chainCheck = true ∧ c.poseidonSubcircuitOk = true ∧ 1 ≤ c.securityFactor ∧
    (c.sOut + c.layerWireBudget) * c.securityFactor < ProofChainRSI.koalaBearExt4 :=
  ProofChainRSI.gkr_soundness_admit_sound c h

example (r : ProofChainRSI.RekorTransition) (h : ProofChainRSI.rekorTransitionAdmit r = true) :
    r.sizeOld ≤ r.sizeNew ∧ r.prefixVerified = true ∧
    1 ≤ r.quorum ∧ r.quorum ≤ r.distinctWitnesses ∧ r.operatorInWitnesses = false :=
  ProofChainRSI.rekor_transition_admit_sound r h

example (p : ProofChainRSI.PescoGateState) (h : ProofChainRSI.pescoAdmit p = true) :
    ProofChainRSI.saffronNextWealth p + p.alphaSpend = p.wealthCur + p.rejectGain :=
  ProofChainRSI.pesco_saffron_wealth_conservation p h

example (a : ProofChainRSI.SpecAuditState) :
    ProofChainRSI.specAuditMasteryGain a ≤ a.maxGain :=
  ProofChainRSI.spec_audit_mastery_clamped a

example (st : ProofChainRSI.ProofChainState) (h : ProofChainRSI.proofChainAdmit st = true) :
    (st.os.activeLoad + st.os.reqLoad ≤ st.os.hostCap ∧ st.os.restoredDigest = st.os.offloadedDigest) ∧
    (st.gkr.chainCheck = true ∧ (st.gkr.sOut + st.gkr.layerWireBudget) * st.gkr.securityFactor < ProofChainRSI.koalaBearExt4) ∧
    (st.sig.exitCode = 0 ∧ st.sig.epochPre < st.sig.epochPost ∧ st.sig.nonceReused = false ∧ st.sig.freshPqDh = true) ∧
    (st.rekor.sizeOld ≤ st.rekor.sizeNew ∧ st.rekor.prefixVerified = true ∧ st.rekor.quorum ≤ st.rekor.distinctWitnesses ∧ st.rekor.operatorInWitnesses = false) ∧
    (st.pesco.ring0DigestPost = st.pesco.ring0DigestPre ∧ st.pesco.exposuresPre = 0 ∧ st.pesco.baseCompAccBp ≤ st.pesco.compAccBp ∧ st.pesco.truncBp ≤ st.pesco.maxTruncBp) ∧
    (st.audit.nonVacuityWitness = true ∧ st.audit.commitRound < st.audit.revealRound ∧ st.audit.mutantCaught = true ∧ st.audit.smuggledCount = 0) ∧
    (st.slsa.slsaPinned = true ∧ st.slsa.smuggledCount = 0 ∧ st.slsa.forbiddenAxioms = 0 ∧ st.slsa.tier1Loc * 20 ≤ st.slsa.projLoc) :=
  ProofChainRSI.proofchain_rsi_six_pillar_soundness st h

/-- info: 'ConstellationCore.ProofChainRSI.tidesand_admit_within_capacity' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.ProofChainRSI.tidesand_admit_within_capacity

/-- info: 'ConstellationCore.ProofChainRSI.gkr_soundness_admit_sound' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.ProofChainRSI.gkr_soundness_admit_sound

/-- info: 'ConstellationCore.ProofChainRSI.rekor_transition_admit_sound' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.ProofChainRSI.rekor_transition_admit_sound

/-- info: 'ConstellationCore.ProofChainRSI.pesco_saffron_wealth_conservation' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.ProofChainRSI.pesco_saffron_wealth_conservation

/-- info: 'ConstellationCore.ProofChainRSI.spec_audit_mastery_clamped' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.ProofChainRSI.spec_audit_mastery_clamped

/-- info: 'ConstellationCore.ProofChainRSI.proofchain_rsi_six_pillar_soundness' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.ProofChainRSI.proofchain_rsi_six_pillar_soundness

/-! ## Pillar 34: `ConstellationCore.Wave87Canon` (8 Flagship Theorems) -/

example (prog : Wave87Canon.BpfProg) (hsafe : Wave87Canon.archSafe prog = true) :
    Wave87Canon.verifenceAccepts prog = true :=
  Wave87Canon.archSafe_implies_verifenceAccepts prog hsafe

example (prog : Wave87Canon.BpfProg) :
    Wave87Canon.countVeriFence prog ≤ Wave87Canon.countNaiveFence prog :=
  Wave87Canon.verifence_dominates_naive prog

example (pid : Nat) (lam : Int) (A : Wave87Canon.MatZ) (c : Int) (q b1 : Nat)
    (s r : Wave87Canon.VecZ) (hlen : s.length = r.length)
    (hShort : Wave87Canon.vecL1Norm (Wave87Canon.vecAdd (Wave87Canon.vecScale c s) r) ≤ b1)
    (hWeight : Wave87Canon.weightInvertibleModQ lam q = true) :
    Wave87Canon.blameParty A c q b1 (Wave87Canon.mkHonestPartial pid lam A c s r) = false :=
  Wave87Canon.niia_zero_false_blame pid lam A c q b1 s r hlen hShort hWeight

example (pk1 pk2 msg1 msg2 b1 b2 : Wave87Canon.ByteSeq)
    (hpk1 : pk1.length < Wave87Canon.u32Limit) (hpk2 : pk2.length < Wave87Canon.u32Limit)
    (hm1 : msg1.length < Wave87Canon.u32Limit) (hm2 : msg2.length < Wave87Canon.u32Limit)
    (hb1 : b1.length < Wave87Canon.u32Limit) (hb2 : b2.length < Wave87Canon.u32Limit)
    (heq : Wave87Canon.frost2BindingTranscript pk1 msg1 b1 =
           Wave87Canon.frost2BindingTranscript pk2 msg2 b2) :
    pk1 = pk2 ∧ msg1 = msg2 ∧ b1 = b2 :=
  Wave87Canon.frost2_transcript_injective pk1 pk2 msg1 msg2 b1 b2 hpk1 hpk2 hm1 hm2 hb1 hb2 heq

example (st : Wave87Canon.SbdState) (rating : Nat) (age surprise w4 w5 : Wave87Canon.PedQ)
    (hvalid : Wave87Canon.sbdStepValid st rating age surprise w4 w5 = true) :
    (rating = 1 →
      Wave87Canon.PedQ.lt Wave87Canon.PedQ.zero (Wave87Canon.sbdStep st rating age surprise w4 w5).s ∧
      Wave87Canon.PedQ.lt (Wave87Canon.sbdStep st rating age surprise w4 w5).s st.s ∧
      Wave87Canon.PedQ.lt st.d (Wave87Canon.sbdStep st rating age surprise w4 w5).d) ∧
    (rating ≥ 2 →
      Wave87Canon.PedQ.lt st.s (Wave87Canon.sbdStep st rating age surprise w4 w5).s ∧
      Wave87Canon.PedQ.le st.d (Wave87Canon.sbdStep st rating age surprise w4 w5).d) :=
  Wave87Canon.sbd_step_soundness st rating age surprise w4 w5 hvalid

example (ipsMean rad incumbent : Wave87Canon.PedQ)
    (hadmit : Wave87Canon.crmAdmitPolicy ipsMean rad incumbent = true) :
    Wave87Canon.PedQ.le Wave87Canon.PedQ.zero rad ∧
    Wave87Canon.PedQ.lt incumbent (Wave87Canon.crmLcb ipsMean rad) ∧
    Wave87Canon.PedQ.le (Wave87Canon.crmLcb ipsMean rad) ipsMean ∧
    Wave87Canon.PedQ.lt incumbent ipsMean :=
  Wave87Canon.crm_admit_certifies_margin ipsMean rad incumbent hadmit

example (sys : Wave87Canon.SemidirectSystem)
    (st : Wave87Canon.SemidirectState sys.toSemidirectOps)
    (traceA traceB : List (Wave87Canon.TaggedOp sys.Op1 sys.Op2))
    (hConc : Wave87Canon.AllPairwiseConcurrent traceA traceB) :
    Wave87Canon.SemidirectEquiv sys.toSemidirectOps
      (Wave87Canon.deliverAll sys st (traceA ++ traceB))
      (Wave87Canon.deliverAll sys st (traceB ++ traceA)) :=
  Wave87Canon.semidirect_two_replica_sec sys st traceA traceB hConc

example :
    let vfFig2 := Wave87Canon.evalVeriFenceCase Wave87Canon.fig2Prog true
    let vfMixed := Wave87Canon.evalVeriFenceCase Wave87Canon.mixedPhtStlProg true
    let vfUnfenced := Wave87Canon.evalVeriFenceCase [.stackStore .scalar .ptr] false
    let latOk := Wave87Canon.evaluateLatsecSession Wave87Canon.witnessHonestSession
    let sbdSt : Wave87Canon.SbdState :=
      { s := Wave87Canon.PedQ.ofNat 5, b := Wave87Canon.PedQ.fromFrac 1 4, d := Wave87Canon.PedQ.ofNat 3 }
    let crmSamples : List Wave87Canon.CrmSample :=
      [ { piNew := Wave87Canon.PedQ.fromFrac 3 4, piLog := Wave87Canon.PedQ.fromFrac 1 2, reward := Wave87Canon.PedQ.fromFrac 4 5 }
      , { piNew := Wave87Canon.PedQ.fromFrac 9 10, piLog := Wave87Canon.PedQ.fromFrac 1 5, reward := Wave87Canon.PedQ.fromFrac 7 10 } ]
    let crmIps := Wave87Canon.crmIpsMean (Wave87Canon.PedQ.ofNat 2) crmSamples
    let crdt17A := (Wave87Canon.deliverAllOps Wave87Canon.addMultOps Wave87Canon.paperCycleInit
      (Wave87Canon.paperCycleTraceA ++ Wave87Canon.paperCycleTraceB)).state
    let crdt17B := (Wave87Canon.deliverAllOps Wave87Canon.addMultOps Wave87Canon.paperCycleInit
      (Wave87Canon.paperCycleTraceB ++ Wave87Canon.paperCycleTraceA)).state
    let slackA := Wave87Canon.deliverAllOps Wave87Canon.higherOrderMapOps Wave87Canon.slackInitState
      [Wave87Canon.slackOpA, Wave87Canon.slackOpB]
    let slackB := Wave87Canon.deliverAllOps Wave87Canon.higherOrderMapOps Wave87Canon.slackInitState
      [Wave87Canon.slackOpB, Wave87Canon.slackOpA]
    let awA := Wave87Canon.deliverAllOps Wave87Canon.addWinsOps
      (Wave87Canon.initSemidirectState Wave87Canon.addWinsOps Wave87Canon.tokEmpty 2)
      [.op1 (Wave87Canon.mkRemOp 7) [0, 1], .op2 { elem := 7, tag := 1 } [1, 0]]
    let awB := Wave87Canon.deliverAllOps Wave87Canon.addWinsOps
      (Wave87Canon.initSemidirectState Wave87Canon.addWinsOps Wave87Canon.tokEmpty 2)
      [.op2 { elem := 7, tag := 1 } [1, 0], .op1 (Wave87Canon.mkRemOp 7) [0, 1]]
    vfFig2.accept = true ∧
    Wave87Canon.upstreamAccepts Wave87Canon.fig2Prog = false ∧
    vfMixed.accept = true ∧
    vfUnfenced.accept = false ∧
    latOk.accept = true ∧
    latOk.cheaters = [] ∧
    Wave87Canon.blameParty [[3, 1], [2, 5]] 2 97 20 Wave87Canon.witnessForgedPartial = true ∧
    Wave87Canon.frost2PkBoundOk Wave87Canon.witnessPk1 Wave87Canon.witnessMsg Wave87Canon.witnessB
      (Wave87Canon.mutatedOmitPkTranscript Wave87Canon.witnessMsg Wave87Canon.witnessB) = false ∧
    Wave87Canon.sbdStepValid sbdSt 3 (Wave87Canon.PedQ.fromFrac 3 2) (Wave87Canon.PedQ.fromFrac 2 5)
      (Wave87Canon.PedQ.fromFrac 9 25) (Wave87Canon.PedQ.ofNat 4) = true ∧
    Wave87Canon.leitnerAdmit (Wave87Canon.PedQ.fromFrac 1 5) (Wave87Canon.PedQ.fromFrac 1 2) = true ∧
    Wave87Canon.leitnerAdmit (Wave87Canon.PedQ.fromFrac 3 2) Wave87Canon.PedQ.one = false ∧
    Wave87Canon.crmAdmitPolicy crmIps (Wave87Canon.PedQ.fromFrac 1 10) Wave87Canon.PedQ.one = true ∧
    Wave87Canon.crmAdmitPolicy (Wave87Canon.PedQ.fromFrac 4 5) (Wave87Canon.PedQ.fromFrac 1 5)
      (Wave87Canon.PedQ.fromFrac 7 10) = false ∧
    crdt17A = 17 ∧
    crdt17B = 17 ∧
    Wave87Canon.homapHasUser Wave87Canon.chMemes Wave87Canon.uDave slackA.state = true ∧
    Wave87Canon.homapHasUser Wave87Canon.chMemes Wave87Canon.uDave slackB.state = true ∧
    Wave87Canon.addWinsContains 7 awA.state = true ∧
    Wave87Canon.addWinsContains 7 awB.state = true ∧
    Wave87Canon.wave87BundleAdmit vfFig2.accept latOk.accept
      (Wave87Canon.crmAdmitPolicy crmIps (Wave87Canon.PedQ.fromFrac 1 10) Wave87Canon.PedQ.one)
      (Wave87Canon.intEqB crdt17A crdt17B) = true :=
  Wave87Canon.wave87_concrete_witness

/-- info: 'ConstellationCore.Wave87Canon.archSafe_implies_verifenceAccepts' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.Wave87Canon.archSafe_implies_verifenceAccepts

/-- info: 'ConstellationCore.Wave87Canon.verifence_dominates_naive' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.Wave87Canon.verifence_dominates_naive

/-- info: 'ConstellationCore.Wave87Canon.niia_zero_false_blame' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.Wave87Canon.niia_zero_false_blame

/-- info: 'ConstellationCore.Wave87Canon.frost2_transcript_injective' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.Wave87Canon.frost2_transcript_injective

/-- info: 'ConstellationCore.Wave87Canon.sbd_step_soundness' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.Wave87Canon.sbd_step_soundness

/-- info: 'ConstellationCore.Wave87Canon.crm_admit_certifies_margin' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.Wave87Canon.crm_admit_certifies_margin

/-- info: 'ConstellationCore.Wave87Canon.semidirect_two_replica_sec' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.Wave87Canon.semidirect_two_replica_sec

/-- info: 'ConstellationCore.Wave87Canon.wave87_concrete_witness' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.Wave87Canon.wave87_concrete_witness

/-! ## Pillar 32: `ConstellationCore.VeriStack` (8 Flagship Theorems) -/

example (s : VeriStack.VeriFenceState) (h : VeriStack.verifenceAdmit s = true) :
    s.indexMask < s.arrayBound ∧
    s.maskedIdx = VeriStack.maskIndex s.untrustedIdx s.indexMask ∧
    s.maskedIdx < s.arrayBound ∧
    s.phtFenceInserted = true ∧
    (s.stlStoreBypassed = false ∨ s.stlFenceInserted = true) ∧
    s.secretTaintLeaked = false :=
  VeriStack.verifenceAdmit_sound s h

example (s : VeriStack.LaTsecShare)
    (hq : 0 < s.modulus)
    (hmod : s.lhsMod % s.modulus = s.rhsMod % s.modulus)
    (hnorm : VeriStack.vecL1Norm s.zVec ≤ s.shareL1Bound) :
    VeriStack.latsecBlame s = false :=
  VeriStack.latsec_zero_false_blame s hq hmod hnorm

example (s : VeriStack.SpqrState) (f : VeriStack.SpqrFrame)
    (hbad : f.frameMacValid = false ∨ f.frameSeqValid = false) :
    VeriStack.spqrStep s f = s :=
  VeriStack.spqrStep_malformed_frame_invariant s f hbad

example (j : VeriStack.JoltAtlasProof) (h : VeriStack.joltAtlasAdmit j = true) :
    1 < j.primeP ∧
    (2 * j.c0 + j.c1 + j.c2) % j.primeP = j.claimedSum % j.primeP ∧
    j.lookupOut = VeriStack.qRelu j.qMax j.qInput ∧
    j.lookupOut ≤ j.qMax ∧
    VeriStack.streamingSpace j.tableChunk j.numVars ≤ j.memBudget ∧
    VeriStack.streamingSpace j.tableChunk j.numVars ≤ j.chunks * j.tableChunk :=
  VeriStack.joltAtlasAdmit_sound j h

example (u : VeriStack.CertifiedCrdtUpdate) (h : VeriStack.semidirectCrdtAdmit u = true) :
    u.prevEpoch < u.causalEpoch ∧
    u.mergedState = VeriStack.mergeAddMultReg u.localState u.remoteDelta ∧
    u.latsec.threshold ≤ u.latsec.shares.length ∧
    (∀ s, s ∈ u.latsec.shares → VeriStack.latsecBlame s = false) ∧
    VeriStack.vecL1Norm (VeriStack.aggVecInt (u.latsec.shares.map (·.zVec))) ≤ u.latsec.aggL1Bound :=
  VeriStack.semidirectCrdtAdmit_sound u h

example (s : VeriStack.SbdAlfSession) (h : VeriStack.teachingSbdAlfAdmit s = true) :
    s.gammaAlpha * s.gammaBeta < s.gammaAlpha * VeriStack.sbdPassBeta s.gammaBeta s.elapsedDt ∧
    s.gammaAlpha * s.gammaBeta < VeriStack.sbdLapseAlpha s.gammaAlpha s.lapseWeight * s.gammaBeta ∧
    s.commitRound < s.revealRound ∧
    s.peekCount = 0 ∧
    s.independentSolve = true ∧
    0 < VeriStack.alfMasteryCredit s ∧
    VeriStack.alfMasteryCredit s ≤ s.maxGain :=
  VeriStack.teachingSbdAlfAdmit_sound s h

example (b : VeriStack.VeriStackBundle) (h : VeriStack.veristackAdmit b = true) :
    b.verifence.maskedIdx < b.verifence.arrayBound ∧
    b.verifence.phtFenceInserted = true ∧
    (b.verifence.stlStoreBypassed = false ∨ b.verifence.stlFenceInserted = true) ∧
    b.latsec.threshold ≤ b.latsec.shares.length ∧
    (∀ s, s ∈ b.latsec.shares → VeriStack.latsecBlame s = false) ∧
    VeriStack.vecL1Norm (VeriStack.aggVecInt (b.latsec.shares.map (·.zVec))) ≤ b.latsec.aggL1Bound ∧
    b.spqr.prevKeyVal = 0 ∧
    b.spqr.compromised = false ∧
    (2 * b.jolt.c0 + b.jolt.c1 + b.jolt.c2) % b.jolt.primeP = b.jolt.claimedSum % b.jolt.primeP ∧
    b.jolt.lookupOut = VeriStack.qRelu b.jolt.qMax b.jolt.qInput ∧
    VeriStack.streamingSpace b.jolt.tableChunk b.jolt.numVars ≤ b.jolt.memBudget ∧
    b.crdt.mergedState = VeriStack.mergeAddMultReg b.crdt.localState b.crdt.remoteDelta ∧
    b.teaching.gammaAlpha * b.teaching.gammaBeta <
      b.teaching.gammaAlpha * VeriStack.sbdPassBeta b.teaching.gammaBeta b.teaching.elapsedDt ∧
    0 < VeriStack.alfMasteryCredit b.teaching ∧
    VeriStack.alfMasteryCredit b.teaching ≤ b.teaching.maxGain ∧
    b.release.forbiddenAxioms = 0 ∧
    b.release.smuggledDefs = 0 ∧
    b.release.specDriftCount = 0 ∧
    b.release.uncaughtMutants = 0 ∧
    b.release.tcbBps ≤ 500 ∧
    b.release.kernel6.smuggledCount = 0 :=
  VeriStack.veristackAdmit_sound b h

example :
    let vfOk : VeriStack.VeriFenceState :=
      { untrustedIdx := 1029
        indexMask := 255
        arrayBound := 256
        maskedIdx := 5
        phtFenceInserted := true
        stlStoreBypassed := true
        stlFenceInserted := true
        secretTaintLeaked := false }
    let sh1 : VeriStack.LaTsecShare :=
      { signerId := 1, lhsMod := 37, rhsMod := 20, modulus := 17, zVec := [3, -2, 1], shareL1Bound := 8 }
    let sh2 : VeriStack.LaTsecShare :=
      { signerId := 2, lhsMod := 41, rhsMod := 7, modulus := 17, zVec := [-1, 4, -2], shareL1Bound := 8 }
    let laOk : VeriStack.LaTsecSession :=
      { threshold := 2, modulus := 17, shareL1Bound := 8, aggL1Bound := 12, shares := [sh1, sh2] }
    let spComp : VeriStack.SpqrState :=
      { pqxdhBound := true, epoch := 4, chainKeyId := 10, prevKeyVal := 99,
        compromised := true, lastHealEpoch := 0, pqChunkCount := 2, pqChunkTarget := 4 }
    let spHealed := VeriStack.spqrStep spComp ⟨true, true, true, 11⟩
    let joltOk : VeriStack.JoltAtlasProof :=
      { primeP := 17, claimedSum := 14, c0 := 4, c1 := 3, c2 := 3,
        qMax := 15, qInput := 9, lookupOut := 9,
        tableChunk := 64, numVars := 16, chunks := 4, memBudget := 80 }
    let regA : VeriStack.AddMultReg := ⟨5, 3⟩
    let regB : VeriStack.AddMultReg := ⟨2, 4⟩
    let crdtOk : VeriStack.CertifiedCrdtUpdate :=
      { localState := regA, remoteDelta := regB, mergedState := ⟨7, 12⟩,
        prevEpoch := 3, causalEpoch := 4, latsec := laOk }
    let teachOk : VeriStack.SbdAlfSession :=
      { gammaAlpha := 2, gammaBeta := 5, elapsedDt := 3, lapseWeight := 1,
        commitRound := 1, revealRound := 2, peekCount := 0,
        independentSolve := true, rawGain := 18, maxGain := 25 }
    let relOk : VeriStack.QedLeafRelease :=
      { forbiddenAxioms := 0, smuggledDefs := 0, specDriftCount := 0,
        uncaughtMutants := 0, tcbBps := 420,
        kernel6 := ⟨34, 34, 0, 0, 0, 0, 0, 12, 100, 1, 1⟩ }
    let bundle : VeriStack.VeriStackBundle :=
      { verifence := vfOk, latsec := laOk, spqr := spHealed,
        jolt := joltOk, crdt := crdtOk, teaching := teachOk, release := relOk }
    VeriStack.veristackAdmit bundle = true ∧
    VeriStack.latsecBlame sh1 = false ∧
    VeriStack.spqrStep spHealed ⟨false, true, false, 999⟩ = spHealed ∧
    VeriStack.addMultRegEq (VeriStack.mergeAddMultReg regA regB) (VeriStack.mergeAddMultReg regB regA) = true ∧
    VeriStack.qRelu 15 (-7) = 0 ∧
    VeriStack.veristackAdmit { bundle with verifence := { vfOk with stlFenceInserted := false } } = false ∧
    VeriStack.veristackAdmit { bundle with latsec := { laOk with shares := [{ sh1 with zVec := [10, 0, 0] }, sh2] } } = false ∧
    VeriStack.veristackAdmit { bundle with spqr := spComp } = false ∧
    VeriStack.veristackAdmit { bundle with jolt := { joltOk with claimedSum := 13 } } = false ∧
    VeriStack.veristackAdmit { bundle with crdt := { crdtOk with mergedState := ⟨8, 12⟩ } } = false ∧
    VeriStack.veristackAdmit { bundle with teaching := { teachOk with peekCount := 1 } } = false ∧
    VeriStack.veristackAdmit { bundle with release := { relOk with tcbBps := 501 } } = false :=
  VeriStack.veristack_concrete_witness

/-- info: 'ConstellationCore.VeriStack.verifenceAdmit_sound' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.VeriStack.verifenceAdmit_sound

/-- info: 'ConstellationCore.VeriStack.latsec_zero_false_blame' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.VeriStack.latsec_zero_false_blame

/-- info: 'ConstellationCore.VeriStack.spqrStep_malformed_frame_invariant' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.VeriStack.spqrStep_malformed_frame_invariant

/-- info: 'ConstellationCore.VeriStack.joltAtlasAdmit_sound' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.VeriStack.joltAtlasAdmit_sound

/-- info: 'ConstellationCore.VeriStack.semidirectCrdtAdmit_sound' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.VeriStack.semidirectCrdtAdmit_sound

/-- info: 'ConstellationCore.VeriStack.teachingSbdAlfAdmit_sound' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.VeriStack.teachingSbdAlfAdmit_sound

/-- info: 'ConstellationCore.VeriStack.veristackAdmit_sound' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.VeriStack.veristackAdmit_sound

/-- info: 'ConstellationCore.VeriStack.veristack_concrete_witness' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.VeriStack.veristack_concrete_witness

/-! ## Pillar 33: `ConstellationCore.VeriEpoch` (6 Flagship Theorems) -/

example (r : VeriEpoch.RealmWasiState) (h : VeriEpoch.realmWasiAdmit r = true) :
    r.rimMatches = true ∧
    r.remChainValid = true ∧
    r.debugDisabled = true ∧
    r.hostAliasCount = 0 ∧
    r.wasiGranted = VeriEpoch.wasiCapAttenuate r.wasiParent r.wasiRequested ∧
    r.ambientFdCount = 0 :=
  VeriEpoch.realmWasi_admit_implies_isolation r h

example (m : VeriEpoch.MlsEpochState) (h : VeriEpoch.mlsEpochAdmit m = true)
    (hComp : 0 < m.compromisedBefore) :
    m.rootSecretRotated = true ∧ m.compromisedAfter = 0 :=
  VeriEpoch.mls_admit_pcs_clears_compromise m h hComp

example (n f t w1 w2 u : Nat)
    (hQuorum : n + f < 2 * t) (hw1 : t ≤ w1) (hw2 : t ≤ w2) (hu : u ≤ n) :
    f < VeriEpoch.quorumOverlap w1 w2 u :=
  VeriEpoch.c2sp_quorum_intersection_honest_witness n f t w1 w2 u hQuorum hw1 hw2 hu

example (l : VeriEpoch.RlvrEProcessState)
    (hW : l.wealthPrev ≤ l.scale) (hE : l.rawEValue ≤ l.scale) :
    VeriEpoch.rlvrEProcessAdmit l = false :=
  VeriEpoch.rlvr_null_supermartingale_never_promotes l hW hE

example (b : VeriEpoch.VeriEpochBundle) (h : VeriEpoch.veriEpochAdmit b = true) :
    (b.os.debugDisabled = true ∧ b.os.hostAliasCount = 0 ∧
     b.os.wasiGranted = VeriEpoch.wasiCapAttenuate b.os.wasiParent b.os.wasiRequested) ∧
    (b.crypto.prevEpoch < b.crypto.msgEpoch ∧ b.crypto.oldKeysZeroized = true) ∧
    (b.decentralized.witnessCount + b.decentralized.byzantineBound < 2 * b.decentralized.quorumThreshold ∧
     b.decentralized.leafPrefix = 0 ∧ b.decentralized.nodePrefix = 1 ∧ 16 ≤ b.decentralized.dasSamples) ∧
    (b.openSource.tlogIncluded = true ∧ b.openSource.smuggledOutsideTier1 = 0 ∧
     b.openSource.tier1Loc * 20 ≤ b.openSource.projectTotalLoc) ∧
    (b.learning.mutantKilled = true ∧ b.learning.scale * b.learning.invAlpha ≤ VeriEpoch.rlvrWealthNext b.learning) ∧
    (VeriEpoch.missingPrereqMask b.teaching = 0 ∧ b.teaching.mutantRepaired = true ∧ b.teaching.answerNotLeaked = true) :=
  VeriEpoch.veriEpoch_six_pillar_master_soundness b h

example :
    let validOs : VeriEpoch.RealmWasiState :=
      { rimMatches := true
        remChainValid := true
        debugDisabled := true
        hostAliasCount := 0
        wasiParent := 0x00FF
        wasiRequested := 0x000F
        wasiGranted := 0x000F
        ambientFdCount := 0 }
    let validCrypto : VeriEpoch.MlsEpochState :=
      { groupLeaves := 8
        senderLeaf := 1
        prevEpoch := 4
        nextEpoch := 5
        msgEpoch := 5
        treeHashBound := true
        pqHybridKdf := true
        oldKeysZeroized := true
        compromisedBefore := 0
        healedLeaves := 0
        compromisedAfter := 0
        rootSecretRotated := true }
    let healedCrypto : VeriEpoch.MlsEpochState :=
      { validCrypto with
        compromisedBefore := 6
        healedLeaves := 6
        compromisedAfter := 0
        rootSecretRotated := true }
    let validDec : VeriEpoch.C2spPeerDasState :=
      { witnessCount := 7
        byzantineBound := 2
        quorumThreshold := 5
        cosigCount := 5
        leafPrefix := 0
        nodePrefix := 1
        prevTreeSize := 10
        nextTreeSize := 12
        consistencyValid := true
        dasDataCols := 64
        dasWithheldCols := 16
        dasSamples := 16
        dasMinSamples := 16 }
    let validK6 : TrustedClosure.QedLeafInputs :=
      ⟨52, 52, 0, 0, 0, 0, 0, 120, 4000, 1, 20⟩
    let validOss : VeriEpoch.SlsaKernel6State :=
      VeriEpoch.slsaStateOfQedLeaf true true true validK6
    let validLearn : VeriEpoch.RlvrEProcessState :=
      { verifierBacked := true
        mutantKilled := true
        kernel6Clean := true
        scale := 1000000
        invAlpha := 20
        wealthPrev := 10000000
        rawEValue := 5000000 }
    let validTeach : VeriEpoch.TeachingZpdState :=
      { dagAcyclic := true
        prereqMask := 7
        masteredMask := 7
        learnerTheta := 500
        itemDifficulty := 510
        zpdHalfWidth := 50
        mutantRepaired := true
        answerNotLeaked := true }
    let bundle : VeriEpoch.VeriEpochBundle :=
      { os := validOs
        crypto := validCrypto
        decentralized := validDec
        openSource := validOss
        learning := validLearn
        teaching := validTeach }
    VeriEpoch.veriEpochAdmit bundle = true ∧
    VeriEpoch.veriEpochAdmit { bundle with crypto := healedCrypto, decentralized := { validDec with dasSamples := 32 } } = true ∧
    TrustedClosure.evalQedLeafGate validK6 = true ∧
    VeriEpoch.peerDasEscapeBounded 1 65536 16 = true ∧
    VeriEpoch.veriEpochAdmit { bundle with os := { validOs with debugDisabled := false } } = false ∧
    VeriEpoch.veriEpochAdmit { bundle with os := { validOs with wasiGranted := 0x00FF } } = false ∧
    VeriEpoch.veriEpochAdmit { bundle with crypto := { validCrypto with msgEpoch := 4 } } = false ∧
    VeriEpoch.veriEpochAdmit { bundle with crypto := { healedCrypto with rootSecretRotated := false } } = false ∧
    VeriEpoch.veriEpochAdmit { bundle with decentralized := { validDec with nodePrefix := 0 } } = false ∧
    VeriEpoch.veriEpochAdmit { bundle with decentralized := { validDec with witnessCount := 4, byzantineBound := 1, quorumThreshold := 2, cosigCount := 2 } } = false ∧
    VeriEpoch.veriEpochAdmit { bundle with openSource := { validOss with smuggledOutsideTier1 := 1 } } = false ∧
    VeriEpoch.veriEpochAdmit { bundle with learning := { validLearn with mutantKilled := false } } = false ∧
    VeriEpoch.veriEpochAdmit { bundle with learning := { validLearn with wealthPrev := 1000000, rawEValue := 1000000 } } = false ∧
    VeriEpoch.veriEpochAdmit { bundle with teaching := { validTeach with masteredMask := 3 } } = false :=
  VeriEpoch.veriEpoch_concrete_witness

/-- info: 'ConstellationCore.VeriEpoch.realmWasi_admit_implies_isolation' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.VeriEpoch.realmWasi_admit_implies_isolation

/-- info: 'ConstellationCore.VeriEpoch.mls_admit_pcs_clears_compromise' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.VeriEpoch.mls_admit_pcs_clears_compromise

/-- info: 'ConstellationCore.VeriEpoch.c2sp_quorum_intersection_honest_witness' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.VeriEpoch.c2sp_quorum_intersection_honest_witness

/-- info: 'ConstellationCore.VeriEpoch.rlvr_null_supermartingale_never_promotes' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.VeriEpoch.rlvr_null_supermartingale_never_promotes

/-- info: 'ConstellationCore.VeriEpoch.veriEpoch_six_pillar_master_soundness' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.VeriEpoch.veriEpoch_six_pillar_master_soundness

/-- info: 'ConstellationCore.VeriEpoch.veriEpoch_concrete_witness' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.VeriEpoch.veriEpoch_concrete_witness

/-! ## Pillar 31: `ConstellationCore.ProofLedger` (6 Flagship Theorems) -/

example (c : ProofLedger.QedLeafReleaseCase)
    (h : 0 < c.execLedger.unpermittedImplementedBy ∨
         0 < c.execLedger.unpermittedExtern ∨
         0 < c.execLedger.unpermittedUnsafe ∨
         0 < c.execLedger.unpermittedPartial ∨
         0 < c.execLedger.unpermittedInitialize) :
    ProofLedger.evalReleaseGate c ≠ .passed :=
  ProofLedger.decideGate_exec_boundary_blocks_passed c h

example (s : ProofLedger.SpqrRatchetState)
    (hreq : 1 ≤ s.chunksRequired)
    (hver : s.chunksRequired ≤ s.chunksVerified)
    (htr : s.transcriptBound = true)
    (hkdf : s.freshKdfMixed = true)
    (hepoch : s.stateStolenAtEpoch ≤ s.epoch)
    (nextKey : Nat)
    (hkey : nextKey ≠ s.stolenRootKeyId)
    (dhLeak : Bool) :
    ProofLedger.spqrPqPcsAdmit
      (ProofLedger.spqrStepHeal { s with classicalDhLeaked := dhLeak } nextKey) = true :=
  ProofLedger.spqr_complete_unintercepted_kem_heals_under_quantum_dh_leak
    s hreq hver htr hkdf hepoch nextKey hkey dhLeak

example (w : ProofLedger.JoltAtlasWitness) (h : ProofLedger.joltAtlasAdmit w = true) :
    w.tableVal = w.f1 * w.g1 + w.f2 * w.g2 ∧
    2 * w.chunkK < w.chunkK * w.chunkK ∧
    w.sumcheckG0 + w.sumcheckG1 = w.sumcheckClaim ∧
    w.writeTs < w.readTs ∧
    w.noInterveningWrite = true ∧
    w.readVal = w.writtenVal ∧
    w.blindFoldMaskApplied = true ∧
    w.rawWitnessExposedBytes = 0 :=
  ProofLedger.joltAtlasAdmit_sound w h

example (r : ProofLedger.ProtectedSandboxReceipt) (h : ProofLedger.osSandboxAdmit r = true) :
    0 < r.preSpecDigest ∧
    r.preSpecDigest = r.postSpecDigest ∧
    r.noNewPrivs = true ∧
    r.landlockConfined = true ∧
    r.netBlocked = true ∧
    r.envSanitized = true :=
  ProofLedger.os_gate_requires_nnp_landlock_and_net_block r h

example (n k b qA qB : Nat)
    (hb : b + 1 + n ≤ 2 * k) (hA : k ≤ qA) (hB : k ≤ qB) :
    b < qA + qB - n ∧
    1 ≤ (qA + qB - n) - b :=
  ProofLedger.witness_quorum_overlap_blocks_split_view n k b qA qB hb hA hB

example (b : ProofLedger.ProofLedgerBundle) (h : ProofLedger.proofLedgerAdmit b = true) :
    ProofLedger.evalReleaseGate b.release = .passed ∧
    b.release.execLedger.unpermittedImplementedBy = 0 ∧
    b.release.execLedger.unpermittedExtern = 0 ∧
    b.release.execLedger.unpermittedUnsafe = 0 ∧
    b.release.execLedger.unpermittedPartial = 0 ∧
    b.release.execLedger.unpermittedInitialize = 0 ∧
    b.sigstore.rawPiiBytes = 0 ∧
    b.sigstore.externalMuUsed = false ∧
    b.spqr.stateStolenAtEpoch < b.spqr.epoch ∧
    b.spqr.activeRootKeyId ≠ b.spqr.stolenRootKeyId ∧
    b.jolt.tableVal = b.jolt.f1 * b.jolt.g1 + b.jolt.f2 * b.jolt.g2 ∧
    2 * b.jolt.chunkK < b.jolt.chunkK * b.jolt.chunkK ∧
    b.jolt.sumcheckG0 + b.jolt.sumcheckG1 = b.jolt.sumcheckClaim ∧
    b.jolt.rawWitnessExposedBytes = 0 ∧
    b.sandbox.preSpecDigest = b.sandbox.postSpecDigest ∧
    b.sandbox.noNewPrivs = true ∧
    b.sandbox.landlockConfined = true ∧
    b.sandbox.netBlocked = true ∧
    b.merkle.prevTreeSize ≤ b.merkle.currTreeSize ∧
    b.merkle.witnessTotalN < 2 * b.merkle.quorumK ∧
    b.drill.commitRound < b.drill.revealRound ∧
    0 < ProofLedger.specAuditMasteryGain b.drill ∧
    ProofLedger.specAuditMasteryGain b.drill ≤ b.drill.maxGain ∧
    b.kernel6.smuggledCount = 0 ∧
    b.kernel6.forbiddenAxioms = 0 ∧
    b.kernel6.axiomStubs = 0 :=
  ProofLedger.proofLedgerAdmit_sound b h

/-- info: 'ConstellationCore.ProofLedger.decideGate_exec_boundary_blocks_passed' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.ProofLedger.decideGate_exec_boundary_blocks_passed

/-- info: 'ConstellationCore.ProofLedger.spqr_complete_unintercepted_kem_heals_under_quantum_dh_leak' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.ProofLedger.spqr_complete_unintercepted_kem_heals_under_quantum_dh_leak

/-- info: 'ConstellationCore.ProofLedger.joltAtlasAdmit_sound' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.ProofLedger.joltAtlasAdmit_sound

/-- info: 'ConstellationCore.ProofLedger.os_gate_requires_nnp_landlock_and_net_block' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.ProofLedger.os_gate_requires_nnp_landlock_and_net_block

/-- info: 'ConstellationCore.ProofLedger.witness_quorum_overlap_blocks_split_view' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.ProofLedger.witness_quorum_overlap_blocks_split_view

/-- info: 'ConstellationCore.ProofLedger.proofLedgerAdmit_sound' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.ProofLedger.proofLedgerAdmit_sound

/-! ## Pillar 30: `ConstellationCore.CertiTreeOS` (8 Flagship Theorems) -/

example (d x y : Nat) (a b : CertiTreeOS.Tnum)
    (hva : CertiTreeOS.tnumValid d a = true) (hvb : CertiTreeOS.tnumValid d b = true)
    (hx : CertiTreeOS.tnumIn d x a = true) (hy : CertiTreeOS.tnumIn d y b = true) :
    CertiTreeOS.tnumIn d (x + y) (CertiTreeOS.tnumAdd d a b) = true :=
  CertiTreeOS.tnum_add_sound d x y a b hva hvb hx hy

example (c : CertiTreeOS.TreeKemCommit) (h : CertiTreeOS.treeKemAdmit c = true) :
    2 ≤ c.nLeaves ∧
    c.treeNodes = 2 * c.nLeaves - 1 ∧
    c.epochNext = c.epoch + 1 ∧
    1 ≤ c.depth ∧
    c.refreshedNodes = c.depth + 1 ∧
    c.newSecret ≠ c.oldSecret ∧
    c.oldKeyErased = true ∧
    c.regrownZombies = 0 ∧
    (c.msgRejected = true → c.genAfter = c.genBefore) ∧
    c.dhHighBitZero = true ∧
    c.dhNonZero = true :=
  CertiTreeOS.treeKemAdmit_sound c h

example (b : CertiTreeOS.AccountableBftCheck) (h : CertiTreeOS.accountableBftAdmit b = true) :
    b.n = 3 * b.f + 1 ∧
    2 * b.f + 1 ≤ b.q1 ∧
    2 * b.f + 1 ≤ b.q2 ∧
    b.unionSz ≤ b.n ∧
    b.interSz + b.unionSz = b.q1 + b.q2 ∧
    b.f + 1 ≤ b.interSz :=
  CertiTreeOS.accountableBftAdmit_pigeonhole_slashing b h

example (W lam p0 mu : RatQ)
    (hW : RatQ.le RatQ.zero W) (hlam : RatQ.le RatQ.zero lam) (hmu : RatQ.le mu p0) :
    RatQ.le (CertiTreeOS.eBetExpected W lam p0 mu) W :=
  CertiTreeOS.eBetExpected_supermartingale W lam p0 mu hW hlam hmu

example :
    CertiTreeOS.cltTransfer100 0 0 < CertiTreeOS.cltTransfer100 0 10 ∧
    CertiTreeOS.cltTransfer100 10 10 < CertiTreeOS.cltTransfer100 10 0 :=
  CertiTreeOS.clt_expertise_reversal_canonical

example (g : CertiTreeOS.TufSlsaGate) (h : CertiTreeOS.tufSlsaAdmit g = true) :
    2 ≤ g.threshold ∧
    g.threshold ≤ g.tufSigs ∧
    2 ≤ g.tufSigs ∧
    g.prevVersion < g.newVersion ∧
    g.nowTs < g.expiresTs ∧
    g.slsaDigestMatch = true ∧
    g.smuggled = 0 ∧
    g.forbiddenAxioms = 0 ∧
    0 < g.tier1Loc ∧
    g.tier1Loc * 20 ≤ g.totalExVendorLoc :=
  CertiTreeOS.tufSlsaAdmit_sound g h

example (b : CertiTreeOS.CertiTreeOSBundle) (h : CertiTreeOS.certiTreeOSAdmit b = true) :
    CertiTreeOS.tnumValid b.tnumWidth (CertiTreeOS.tnumAdd b.tnumWidth b.tnumA b.tnumB) = true ∧
    (∀ x y, CertiTreeOS.tnumIn b.tnumWidth x b.tnumA = true →
      CertiTreeOS.tnumIn b.tnumWidth y b.tnumB = true →
      CertiTreeOS.tnumIn b.tnumWidth (x + y) (CertiTreeOS.tnumAdd b.tnumWidth b.tnumA b.tnumB) = true) ∧
    (b.tensorRace.sharedTile = true → b.tensorRace.writeEpoch < b.tensorRace.readEpoch) ∧
    b.treeKem.epochNext = b.treeKem.epoch + 1 ∧
    b.treeKem.newSecret ≠ b.treeKem.oldSecret ∧
    b.treeKem.regrownZombies = 0 ∧
    (b.treeKem.msgRejected = true → b.treeKem.genAfter = b.treeKem.genBefore) ∧
    b.treeKem.dhHighBitZero = true ∧
    b.treeKem.dhNonZero = true ∧
    b.bft.f + 1 ≤ b.bft.interSz ∧
    b.da.total < 4 * b.da.withheld ∧
    b.eproc.kernelReceiptOk = true ∧
    RatQ.lt RatQ.zero (CertiTreeOS.eBetStep b.eproc.wealth b.eproc.lam b.eproc.p0 RatQ.zero) ∧
    RatQ.le b.eproc.thresholdInvAlpha (CertiTreeOS.eProcessCredit b.eproc) ∧
    b.fading.expertS10 < b.fading.noviceS10 ∧
    CertiTreeOS.cltTransfer1000 b.fading.noviceE10 0 <
      CertiTreeOS.cltTransfer1000 b.fading.noviceE10 b.fading.noviceS10 ∧
    CertiTreeOS.cltTransfer1000 b.fading.expertE10 10 <
      CertiTreeOS.cltTransfer1000 b.fading.expertE10 b.fading.expertS10 ∧
    b.tufSlsa.prevVersion < b.tufSlsa.newVersion ∧
    b.tufSlsa.nowTs < b.tufSlsa.expiresTs ∧
    b.tufSlsa.tier1Loc * 20 ≤ b.tufSlsa.totalExVendorLoc ∧
    b.kernel6.smuggledCount = 0 ∧
    b.kernel6.forbiddenAxioms = 0 ∧
    b.kernel6.axiomStubs = 0 :=
  CertiTreeOS.certiTreeOS_end_to_end_verified_sound b h

example :
    let validA : CertiTreeOS.Tnum := ⟨4, 1⟩
    let validB : CertiTreeOS.Tnum := ⟨2, 0⟩
    let validRace : CertiTreeOS.TensorAccess :=
      { writeEpoch := 1, barrierEpoch := 2, readEpoch := 3,
        sharedTile := true, hasBarrierBetween := true, syncScopeMatches := true }
    let validKem : CertiTreeOS.TreeKemCommit :=
      { nLeaves := 4, treeNodes := 7, epoch := 10, epochNext := 11,
        depth := 2, refreshedNodes := 3, oldSecret := 1001, newSecret := 2002,
        oldKeyErased := true, regrownZombies := 0, msgRejected := true,
        genBefore := 5, genAfter := 5, dhHighBitZero := true, dhNonZero := true }
    let validBft : CertiTreeOS.AccountableBftCheck :=
      { f := 1, n := 4, q1 := 3, q2 := 3, unionSz := 4, interSz := 2 }
    let validDa : CertiTreeOS.DaSamplingCheck :=
      { k := 4, total := 64, withheld := 25 }
    let validEp : CertiTreeOS.EProcessStep :=
      { wealth := RatQ.mkQ 10 1, lam := RatQ.mkQ 1 2, p0 := RatQ.mkQ 1 2,
        passOutcome := true, kernelReceiptOk := true, thresholdInvAlpha := RatQ.mkQ 12 1 }
    let validFade : CertiTreeOS.AdaptiveFadingCheck :=
      { noviceE10 := 0, expertE10 := 10, noviceS10 := 10, expertS10 := 0 }
    let validTuf : CertiTreeOS.TufSlsaGate :=
      { tufSigs := 3, threshold := 2, prevVersion := 280, newVersion := 290,
        nowTs := 1700000000, expiresTs := 1700086400, slsaDigestMatch := true,
        smuggled := 0, forbiddenAxioms := 0, tier1Loc := 10, totalExVendorLoc := 400 }
    let validK6 : TrustedClosure.QedLeafInputs :=
      ⟨39, 39, 0, 0, 0, 0, 0, 12, 100, 1, 1⟩
    let bundle : CertiTreeOS.CertiTreeOSBundle :=
      { tnumWidth := 8, tnumA := validA, tnumB := validB,
        tensorRace := validRace, treeKem := validKem, bft := validBft,
        da := validDa, eproc := validEp, fading := validFade,
        tufSlsa := validTuf, kernel6 := validK6 }
    CertiTreeOS.certiTreeOSAdmit bundle = true ∧
    CertiTreeOS.tnumAdd 8 validA validB = ⟨6, 1⟩ ∧
    CertiTreeOS.tnumIn 8 7 (CertiTreeOS.tnumAdd 8 validA validB) = true ∧
    CertiTreeOS.certiTreeOSAdmit { bundle with tnumA := ⟨3, 1⟩ } = false ∧
    CertiTreeOS.certiTreeOSAdmit { bundle with tensorRace := { validRace with hasBarrierBetween := false } } = false ∧
    CertiTreeOS.certiTreeOSAdmit { bundle with treeKem := { validKem with regrownZombies := 1 } } = false ∧
    CertiTreeOS.certiTreeOSAdmit { bundle with treeKem := { validKem with genAfter := 6 } } = false ∧
    CertiTreeOS.certiTreeOSAdmit { bundle with treeKem := { validKem with dhHighBitZero := false } } = false ∧
    CertiTreeOS.certiTreeOSAdmit { bundle with bft := { validBft with q1 := 2 } } = false ∧
    CertiTreeOS.certiTreeOSAdmit { bundle with da := { validDa with withheld := 24 } } = false ∧
    CertiTreeOS.certiTreeOSAdmit { bundle with eproc := { validEp with kernelReceiptOk := false } } = false ∧
    CertiTreeOS.certiTreeOSAdmit { bundle with fading := { validFade with expertS10 := 10 } } = false ∧
    CertiTreeOS.certiTreeOSAdmit { bundle with tufSlsa := { validTuf with newVersion := 280 } } = false ∧
    CertiTreeOS.certiTreeOSAdmit { bundle with tufSlsa := { validTuf with totalExVendorLoc := 199 } } = false :=
  CertiTreeOS.certiTreeOS_concrete_witness

/-- info: 'ConstellationCore.CertiTreeOS.tnum_add_sound' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.CertiTreeOS.tnum_add_sound

/-- info: 'ConstellationCore.CertiTreeOS.treeKemAdmit_sound' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.CertiTreeOS.treeKemAdmit_sound

/-- info: 'ConstellationCore.CertiTreeOS.accountableBftAdmit_pigeonhole_slashing' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.CertiTreeOS.accountableBftAdmit_pigeonhole_slashing

/-- info: 'ConstellationCore.CertiTreeOS.eBetExpected_supermartingale' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.CertiTreeOS.eBetExpected_supermartingale

/-- info: 'ConstellationCore.CertiTreeOS.clt_expertise_reversal_canonical' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.CertiTreeOS.clt_expertise_reversal_canonical

/-- info: 'ConstellationCore.CertiTreeOS.tufSlsaAdmit_sound' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.CertiTreeOS.tufSlsaAdmit_sound

/-- info: 'ConstellationCore.CertiTreeOS.certiTreeOS_end_to_end_verified_sound' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.CertiTreeOS.certiTreeOS_end_to_end_verified_sound

/-- info: 'ConstellationCore.CertiTreeOS.certiTreeOS_concrete_witness' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.CertiTreeOS.certiTreeOS_concrete_witness

/-! ## Pillar 29: `ConstellationCore.CoopProof` (7 Flagship Theorems) -/

example (outer : CoopProof.SandboxEnvelope) (reqMem reqCpu : Nat)
    (hOuter : CoopProof.sandboxAdmit outer = true) (hMem : 0 < reqMem) (hCpu : 0 < reqCpu) :
    CoopProof.sandboxAdmit (CoopProof.stackEnvelope outer reqMem reqCpu) = true :=
  CoopProof.stackEnvelope_preserves_admit outer reqMem reqCpu hOuter hMem hCpu

example (a : CoopProof.VrfAuditReceipt) (h : CoopProof.vrfAuditAdmit a = true) :
    CoopProof.cheaterScaledPayoff a ≤ CoopProof.honestScaledPayoff a ∧
    0 ≤ CoopProof.honestScaledPayoff a ∧
    a.commitRound < a.revealRound ∧
    a.digestBound = true :=
  CoopProof.vrfAuditAdmit_sound a h

example (p : CoopProof.PoolSchedule) (hN : 2 ≤ p.nEff) :
    CoopProof.fasterThanSolo p = true ↔ CoopProof.poolScaled p < CoopProof.soloScaled p :=
  CoopProof.fasterThanSolo_iff_strict_speedup p hN

example (p : CoopProof.PoolSchedule)
    (hN : 2 ≤ p.nEff) (hKill : (p.nEff - 1) * p.tPar ≤ p.nEff * p.tOverhead) :
    CoopProof.soloScaled p ≤ CoopProof.poolScaled p ∧ CoopProof.fasterThanSolo p = false :=
  CoopProof.kill_regime_forces_solo_dominance p hN hKill

example (p : CoopProof.PoolSchedule) :
    CoopProof.sybilNetSplit p ≤ CoopProof.sybilNetSingle p :=
  CoopProof.sybil_split_non_amplifying p

example (s : CoopProof.SandboxEnvelope) (a : CoopProof.VrfAuditReceipt)
    (p : CoopProof.PoolSchedule) (h : CoopProof.HandoffSocratic)
    (hAll : CoopProof.coopProofAdmit s a p h = true) :
    s.hostWrites = 0 ∧
    CoopProof.cheaterScaledPayoff a ≤ CoopProof.honestScaledPayoff a ∧
    CoopProof.poolScaled p < CoopProof.soloScaled p ∧
    p.earned1 + p.earned2 ≤ p.work1 + p.work2 ∧
    h.verifiedBefore ≤ h.verifiedAfter ∧
    CoopProof.socraticMasteryGain h ≤ h.maxGain :=
  CoopProof.coopProofAdmit_sound s a p h hAll

example :
    let baseOs : CoopProof.SandboxEnvelope :=
      { memOuterMiB := 4096, memInnerMiB := 2048, cpuOuterSec := 120, cpuInnerSec := 60,
        landlockRo := true, nnpEnabled := true, seccompBlockSocket := true,
        seccompBlockPtraceMount := true, hostWrites := 0 }
    let baseVrf : CoopProof.VrfAuditReceipt :=
      { pNum := 1, pDen := 8, reward := 10, workCost := 6, slashStake := 54,
        domainTag := CoopProof.tagReceipt, commitRound := 2, revealRound := 5, digestBound := true }
    let basePool : CoopProof.PoolSchedule :=
      { nEff := 25, tSerial := 3000, tPar := 600000, tOverhead := 15000,
        work1 := 600, work2 := 400, earned1 := 600, earned2 := 400, stakeFee := 5,
        isoWork := 1000, cacheHits := 250, taintedEntries := 0 }
    let baseLearn : CoopProof.HandoffSocratic :=
      { verifiedBefore := 10, verifiedAfter := 14, capTier1 := 10, capTier2 := 25,
        routedCap := 25, isHardSubgoal := true, deadFailures := 8, recycledCount := 7,
        leachedCount := 1, toxicAdmitted := 0, learnerCommitRound := 1, revealRound := 4,
        mutantCaught := true, rawGain := 6, maxGain := 10 }
    CoopProof.coopProofAdmit baseOs baseVrf basePool baseLearn = true ∧
    CoopProof.coopProofAdmit (CoopProof.stackEnvelope baseOs 1024 30) { baseVrf with domainTag := CoopProof.tagAudit } basePool baseLearn = true ∧
    CoopProof.coopProofAdmit { baseOs with cpuInnerSec := 0 } baseVrf basePool baseLearn = false ∧
    CoopProof.coopProofAdmit { baseOs with seccompBlockSocket := false } baseVrf basePool baseLearn = false ∧
    CoopProof.coopProofAdmit baseOs { baseVrf with pNum := 1, pDen := 20 } basePool baseLearn = false ∧
    CoopProof.coopProofAdmit baseOs { baseVrf with commitRound := 5, revealRound := 5 } basePool baseLearn = false ∧
    CoopProof.coopProofAdmit baseOs baseVrf { basePool with earned1 := 601 } baseLearn = false ∧
    CoopProof.coopProofAdmit baseOs baseVrf { basePool with nEff := 10, tSerial := 200, tPar := 2000, tOverhead := 6500 } baseLearn = false ∧
    CoopProof.coopProofAdmit baseOs baseVrf basePool { baseLearn with verifiedAfter := 9 } = false ∧
    CoopProof.coopProofAdmit baseOs baseVrf basePool { baseLearn with learnerCommitRound := 4, revealRound := 4 } = false :=
  CoopProof.coopProof_concrete_witness

/-- info: 'ConstellationCore.CoopProof.stackEnvelope_preserves_admit' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.CoopProof.stackEnvelope_preserves_admit

/-- info: 'ConstellationCore.CoopProof.vrfAuditAdmit_sound' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.CoopProof.vrfAuditAdmit_sound

/-- info: 'ConstellationCore.CoopProof.fasterThanSolo_iff_strict_speedup' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.CoopProof.fasterThanSolo_iff_strict_speedup

/-- info: 'ConstellationCore.CoopProof.kill_regime_forces_solo_dominance' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.CoopProof.kill_regime_forces_solo_dominance

/-- info: 'ConstellationCore.CoopProof.sybil_split_non_amplifying' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.CoopProof.sybil_split_non_amplifying

/-- info: 'ConstellationCore.CoopProof.coopProofAdmit_sound' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.CoopProof.coopProofAdmit_sound

/-- info: 'ConstellationCore.CoopProof.coopProof_concrete_witness' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.CoopProof.coopProof_concrete_witness

/-! ## Pillar 27: `ConstellationCore.KeyTileFabric` (6 Flagship Theorems) -/

example (s : KeyTileFabric.OsKeyTileState) (h : KeyTileFabric.osKeyTileAdmit s = true) :
    0 < s.ctBitWidth ∧
    s.ctBranchless = true ∧
    s.ctNoSecretMemIndex = true ∧
    s.ctOutX = (KeyTileFabric.ctCswap s.ctBitWidth s.ctSwapBit s.ctInX s.ctInY).1 ∧
    s.ctOutY = (KeyTileFabric.ctCswap s.ctBitWidth s.ctSwapBit s.ctInX s.ctInY).2 ∧
    s.writeDataTs < s.readDataTs ∧
    ¬ (s.readDataTs ≤ s.writeDataTs) ∧
    s.amoExclusiveLock = true ∧
    s.amoInterveningWrites = 0 :=
  KeyTileFabric.osKeyTileAdmit_sound s h

example (n k t : Nat) (c1 c2 w : List Nat)
    (hkn : k ≤ n)
    (hl1 : c1.length = w.length) (hl2 : w.length = c2.length)
    (ht : 2 * t < n - k + 1) :
    k + (n - k + 1) = n + 1 ∧
    ¬ (KeyTileFabric.hammingDist c1 w ≤ t ∧
      KeyTileFabric.hammingDist w c2 ≤ t ∧
      n - k + 1 ≤ KeyTileFabric.hammingDist c1 c2) :=
  KeyTileFabric.rs_mds_unique_decoding_contradiction n k t c1 c2 w hkn hl1 hl2 ht

example (r1 r2 : List Nat) (edges : List (Nat × Nat)) (fuel p : Nat) :
    KeyTileFabric.isRevokedTrans (r1 ++ r2) edges fuel p =
    KeyTileFabric.isRevokedTrans (r2 ++ r1) edges fuel p :=
  KeyTileFabric.isRevokedTrans_merge_comm r1 r2 edges fuel p

example (r : KeyTileFabric.RekorTileCheckpoint) (h : KeyTileFabric.rekorTileAdmit r = true) :
    r.leafDomainTag = 0 ∧
    r.nodeDomainTag = 1 ∧
    r.leafIdx < r.treeSize ∧
    r.oldTreeSize ≤ r.treeSize ∧
    0 < r.tileWidth ∧
    r.tileIndex = r.leafIdx / r.tileWidth ∧
    (r.checkpointSizeA = r.checkpointSizeB → r.checkpointRootA = r.checkpointRootB) ∧
    0 < r.witnessQuorum ∧
    r.witnessQuorum ≤ r.witnessSigs ∧
    r.slsaV11HashedRekordValid = true ∧
    r.artifactDigestMatch = true :=
  KeyTileFabric.rekorTileAdmit_sound r h

example (p q l d : Nat) (hp : p ≤ q) (hl : l ≤ d) :
    p * (q * d + l * (q - p)) + (q - p) * (q * d - l * p) = q * (q * d) :=
  KeyTileFabric.eprocess_null_guessing_exact_conservation p q l d hp hl

example (b : KeyTileFabric.KeyTileFabricBundle) (h : KeyTileFabric.keyTileFabricAdmit b = true) :
    b.os.ctBranchless = true ∧
    b.os.writeDataTs < b.os.readDataTs ∧
    b.os.amoInterveningWrites = 0 ∧
    b.crypto.rsK + b.crypto.rsD = b.crypto.rsN + 1 ∧
    2 * b.crypto.rsRadius < b.crypto.rsD ∧
    b.crypto.sdvcUndisclosedLeaked = 0 ∧
    b.crypto.sdvcPresentedHolderKey = b.crypto.sdvcBoundHolderKey ∧
    KeyTileFabric.isRevokedTrans b.decent.revokedPeers b.decent.delegationEdges
      b.decent.revClosureFuel b.decent.peerId = false ∧
    b.decent.grantedCap = KeyTileFabric.capMeet b.decent.parentCap b.decent.attenuationCap ∧
    b.decent.prevEpoch < b.decent.currEpoch ∧
    b.decent.oldEpochKeyZeroized = true ∧
    b.decent.retainedOldKeys = 0 ∧
    b.oss.leafDomainTag = 0 ∧
    b.oss.nodeDomainTag = 1 ∧
    b.oss.leafIdx < b.oss.treeSize ∧
    b.oss.oldTreeSize ≤ b.oss.treeSize ∧
    (b.oss.checkpointSizeA = b.oss.checkpointSizeB →
      b.oss.checkpointRootA = b.oss.checkpointRootB) ∧
    b.oss.slsaV11HashedRekordValid = true ∧
    b.learn.villeInvAlpha * b.learn.eValueDen ≤ b.learn.eValueNum ∧
    b.learn.bugInjectionMutantKilled = true ∧
    b.learn.groupAMasteryBps ≤ b.learn.groupBMasteryBps + b.learn.maxEquityGapBps ∧
    b.kernel6.smuggledCount = 0 ∧
    b.kernel6.forbiddenAxioms = 0 ∧
    b.kernel6.axiomStubs = 0 :=
  KeyTileFabric.keyTileFabric_end_to_end_certified_sound b h

/-- info: 'ConstellationCore.KeyTileFabric.osKeyTileAdmit_sound' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.KeyTileFabric.osKeyTileAdmit_sound

/-- info: 'ConstellationCore.KeyTileFabric.rs_mds_unique_decoding_contradiction' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.KeyTileFabric.rs_mds_unique_decoding_contradiction

/-- info: 'ConstellationCore.KeyTileFabric.isRevokedTrans_merge_comm' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.KeyTileFabric.isRevokedTrans_merge_comm

/-- info: 'ConstellationCore.KeyTileFabric.rekorTileAdmit_sound' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.KeyTileFabric.rekorTileAdmit_sound

/-- info: 'ConstellationCore.KeyTileFabric.eprocess_null_guessing_exact_conservation' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.KeyTileFabric.eprocess_null_guessing_exact_conservation

/-- info: 'ConstellationCore.KeyTileFabric.keyTileFabric_end_to_end_certified_sound' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.KeyTileFabric.keyTileFabric_end_to_end_certified_sound

-- ============================================================================
-- Pillar 36: ConstellationCore.PeerLeadFabric (5 Flagship Pins)
-- ============================================================================

example (c00 c01 c10 c11 : Int) :
    PeerLeadFabric.caSurplusRaw c00 c01 c10 c11 = PeerLeadFabric.caSurplusDet c00 c01 c10 c11 :=
  PeerLeadFabric.caSurplus_eq_two_det c00 c01 c10 c11

example (c10 c11 : Int) :
    PeerLeadFabric.caSurplusRaw 0 0 c10 c11 = 0 :=
  PeerLeadFabric.caSurplus_const_echo_zero c10 c11

example (q1 q2 n f : Nat)
    (hn : n = 3 * f + 1) (hq1 : q1 ≥ 2 * f + 1) (hq2 : q2 ≥ 2 * f + 1) :
    PeerLeadFabric.honestQuorumOverlap q1 q2 n f ≥ 1 :=
  PeerLeadFabric.honestQuorumOverlap_ge_one q1 q2 n f hn hq1 hq2

example (b : PeerLeadFabric.PeerLeadBundle) (h : PeerLeadFabric.peerLeadFabricAdmit b = true) :
    b.effectiveCap = PeerLeadFabric.attenuateCap b.parentCap b.policyCap ∧
    b.effectiveCap.writeHost = false ∧
    b.effectiveCap.privEsc = false ∧
    (0 : Int) < PeerLeadFabric.caSurplusDet b.c00 b.c01 b.c10 b.c11 ∧
    1 ≤ PeerLeadFabric.honestQuorumOverlap b.q1 b.q2 b.nNodes b.fByz ∧
    1 < b.qMod ∧
    0 < b.delta0 % b.qMod :=
  PeerLeadFabric.peerLeadFabricAdmit_sound b h

example :
    let parent : PeerLeadFabric.PeerCap :=
      { readSpec := true, execVerify := true, proposeClaim := true,
        delegateCap := true, writeHost := true, privEsc := false }
    let eff := PeerLeadFabric.attenuateCap parent PeerLeadFabric.safePeerPolicy
    let valid : PeerLeadFabric.PeerLeadBundle :=
      { parentCap := parent, policyCap := PeerLeadFabric.safePeerPolicy, effectiveCap := eff,
        c00 := 8, c01 := 2, c10 := 1, c11 := 9,
        nNodes := 7, fByz := 2, q1 := 5, q2 := 5,
        oldSecret := 42, delta0 := 19, qMod := 97 }
    PeerLeadFabric.peerLeadFabricAdmit valid = true ∧
    PeerLeadFabric.caSurplusRaw 8 2 1 9 = 140 ∧
    PeerLeadFabric.honestQuorumOverlap 5 5 7 2 = 1 ∧
    PeerLeadFabric.refreshSecretMod 42 19 97 = 61 ∧
    PeerLeadFabric.peerLeadFabricAdmit { valid with effectiveCap := { eff with writeHost := true } } = false ∧
    PeerLeadFabric.peerLeadFabricAdmit { valid with c00 := 0, c01 := 0 } = false ∧
    PeerLeadFabric.peerLeadFabricAdmit { valid with q1 := 4 } = false ∧
    PeerLeadFabric.peerLeadFabricAdmit { valid with delta0 := 97 } = false :=
  PeerLeadFabric.peerLeadFabric_concrete_witness

/-- info: 'ConstellationCore.PeerLeadFabric.caSurplus_eq_two_det' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.PeerLeadFabric.caSurplus_eq_two_det

/-- info: 'ConstellationCore.PeerLeadFabric.caSurplus_const_echo_zero' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.PeerLeadFabric.caSurplus_const_echo_zero

/-- info: 'ConstellationCore.PeerLeadFabric.honestQuorumOverlap_ge_one' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.PeerLeadFabric.honestQuorumOverlap_ge_one

/-- info: 'ConstellationCore.PeerLeadFabric.peerLeadFabricAdmit_sound' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.PeerLeadFabric.peerLeadFabricAdmit_sound

/-- info: 'ConstellationCore.PeerLeadFabric.peerLeadFabric_concrete_witness' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.PeerLeadFabric.peerLeadFabric_concrete_witness

-- Pillar 29: PeerLeadV2 (v2.11.0 Dynamic Peer Leadership Six-Pillar Canon)
example (h : PeerLeadV2.DynamicHandoffChain) (ha : PeerLeadV2.peerV2OsAdmit h = true) :
    h.rankC < h.rankA ∧ h.expiryC ≤ h.expiryA ∧ h.oldTombstoneEpoch < h.newActiveEpoch ∧
    h.activeLeaders ≤ 1 ∧ h.nnpEnabled = true ∧ h.seccompArchOk = true ∧ h.hostWrites = 0 :=
  PeerLeadV2.peerV2OsAdmit_sound h ha

example (d : PeerLeadV2.DpssReshare) (h : PeerLeadV2.peerV2DpssAdmit d = true) :
    d.dealerPresent = false ∧ d.t1 ≥ 2 ∧ d.t2 ≥ 2 ∧ d.qualOld ≥ d.t1 ∧ d.honestNew ≥ d.t2 ∧
    d.n2 - d.honestNew < d.t2 ∧ d.validD0Bindings = d.qualOld ∧ d.honestBlamed = 0 ∧
    d.oldSharesErased = true ∧ d.newSecret = d.oldSecret % d.qMod :=
  PeerLeadV2.peerV2DpssAdmit_sound d h

example (s : PeerLeadV2.LiquidIConfluenceState) (h : PeerLeadV2.peerV2DecenAdmit s = true) :
    s.delegateRank < s.voterRank ∧ s.totalPeers ≥ 3 ∧
    2 * s.effectiveWeight < s.totalPeers ∧ (s.directActed = true → s.proxyWeight = 0) :=
  PeerLeadV2.peerV2DecenAdmit_sound s h

example (r : PeerLeadV2.PeerV2LearnRound) (h : PeerLeadV2.peerV2LearnAdmit r = true) :
    PeerLeadV2.ca3Surplus r.c00 r.c01 r.c02 r.c10 r.c11 r.c12 r.c20 r.c21 r.c22 > 0 ∧
    r.truthfulReward - r.reviewCost > r.lazyReward :=
  PeerLeadV2.peerV2LearnAdmit_sound r h

example (p : PeerLeadV2.DynamicStewardTransition) (h : PeerLeadV2.peerV2OssAdmit p = true) :
    p.approvalsOld ≥ p.m1 ∧ p.candidateInApprovers = false ∧ p.m2 ≥ 2 ∧ p.n2 ≥ p.m2 ∧
    p.maxEffectiveWeight < p.m2 ∧ p.epochRootLinked = true ∧ p.rebuildersK ≥ 2 ∧ p.matchingDigests = true :=
  PeerLeadV2.peerV2OssAdmit_sound p h

example (s : PeerLeadV2.PeerLeadV2State) (h : PeerLeadV2.peerLeadV2Admit s = true) :
    s.osChain.rankC < s.osChain.rankA ∧ s.dpss.oldSharesErased = true ∧
    2 * s.decen.effectiveWeight < s.decen.totalPeers ∧
    PeerLeadV2.ca3Surplus s.learn.c00 s.learn.c01 s.learn.c02 s.learn.c10 s.learn.c11 s.learn.c12
      s.learn.c20 s.learn.c21 s.learn.c22 > 0 ∧
    s.teach.tComm < s.teach.wCollective - s.teach.wSolo ∧ s.oss.maxEffectiveWeight < s.oss.m2 :=
  PeerLeadV2.peerLeadV2_six_pillar_soundness s h

/-- info: 'ConstellationCore.PeerLeadV2.peerV2OsAdmit_sound' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.PeerLeadV2.peerV2OsAdmit_sound

/-- info: 'ConstellationCore.PeerLeadV2.peerV2DpssAdmit_sound' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.PeerLeadV2.peerV2DpssAdmit_sound

/-- info: 'ConstellationCore.PeerLeadV2.peerV2DecenAdmit_sound' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.PeerLeadV2.peerV2DecenAdmit_sound

/-- info: 'ConstellationCore.PeerLeadV2.peerV2LearnAdmit_sound' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.PeerLeadV2.peerV2LearnAdmit_sound

/-- info: 'ConstellationCore.PeerLeadV2.peerV2OssAdmit_sound' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.PeerLeadV2.peerV2OssAdmit_sound

/-- info: 'ConstellationCore.PeerLeadV2.peerLeadV2_six_pillar_soundness' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.PeerLeadV2.peerLeadV2_six_pillar_soundness

/-! ## Pillar 29: `ConstellationCore.WasmQuorumCert` (`v2.11.0`, 10 Flagship Theorems) -/

example (s : WasmQuorumCert.WasiCapState) (h : WasmQuorumCert.wasmCapStepAdmit s = true) :
    s.mem.base + s.mem.offset + s.mem.width ≤ s.mem.memLimit ∧
    s.handleAlive = true ∧
    (s.opDrop = true → s.activeBorrows = 0) ∧
    s.callSig = s.expectedSig ∧
    1 ≤ s.stepCost ∧
    s.stepCost ≤ s.fuel ∧
    s.fuel - s.stepCost < s.fuel :=
  WasmQuorumCert.wasmCapStepAdmit_sound s h

example {w : Nat} {m m' : List Nat} (h : WasmQuorumCert.WotsDigitsStrictInc w m m') :
    WasmQuorumCert.wotsChecksum w m' < WasmQuorumCert.wotsChecksum w m :=
  WasmQuorumCert.wotsChecksum_strict_decrease h

example (s : WasmQuorumCert.SlhDsaVerifyState) (h : WasmQuorumCert.slhDsaAdmit s = true) :
    2 ≤ s.w ∧
    1 ≤ s.msgDigits.length ∧
    s.claimedChecksum = WasmQuorumCert.wotsChecksum s.w s.msgDigits ∧
    s.adrsType = s.expectedAdrsType ∧
    1 ≤ s.forsTrees ∧
    s.forsVerifiedTrees = s.forsTrees ∧
    s.forsLeafIndex < 2 ^ s.forsTreeHeight ∧
    1 ≤ s.htLayers ∧
    s.htVerifiedLayers = s.htLayers ∧
    s.recomputedRootDigest = s.pkRootDigest :=
  WasmQuorumCert.slhDsaAdmit_sound s h

example (n t f qA qB overlap : Nat)
    (ht : 2 * n < 3 * t) (hf : 3 * f < n)
    (hqA : t ≤ qA) (hqB : t ≤ qB) (hov : qA + qB ≤ n + overlap) :
    f < overlap :=
  WasmQuorumCert.syncCommittee_honest_overlap n t f qA qB overlap ht hf hqA hqB hov

example (g : WasmQuorumCert.SlashingGuardState) (h : WasmQuorumCert.slashingGuardAdmit g = true) :
    g.sNew < g.tNew ∧
    ¬ (g.tNew = g.tOld ∧ g.rootNew ≠ g.rootOld) ∧
    ¬ ((g.sNew < g.sOld ∧ g.tOld < g.tNew) ∨ (g.sOld < g.sNew ∧ g.tNew < g.tOld)) :=
  WasmQuorumCert.slashingGuardAdmit_sound g h

example (a b c : Option WasmQuorumCert.OssLicense) :
    WasmQuorumCert.licenseBoundLe (WasmQuorumCert.licenseBoundJoin a b) c =
      (WasmQuorumCert.licenseBoundLe a c && WasmQuorumCert.licenseBoundLe b c) :=
  WasmQuorumCert.licenseBoundJoin_lub_iff a b c

example (b : WasmQuorumCert.SbomBundleState) (h : WasmQuorumCert.sbomBundleAdmit b = true) :
    1 ≤ b.depCount ∧
    b.pinnedDeps = b.depCount ∧
    b.depCount - b.pinnedDeps = 0 ∧
    b.unpatchedCves = 0 ∧
    b.cycleCount = 0 ∧
    WasmQuorumCert.licenseCompat b.depLicense b.targetLicense = true ∧
    b.topoDepthOk = true :=
  WasmQuorumCert.sbomBundleAdmit_sound b h

example (k : WasmQuorumCert.KstTransitionState) (h : WasmQuorumCert.kstAdmit k = true) :
    k.stateValid = true ∧
    k.itemNotMastered = true ∧
    k.allPrereqsInState = true ∧
    k.commitRound < k.revealRound ∧
    k.mutantCaught = true ∧
    k.piiLeaked = 0 :=
  WasmQuorumCert.kstAdmit_sound k h

example (k : WasmQuorumCert.KstTransitionState) :
    WasmQuorumCert.clampedKstCredit k ≤ k.maxCredit :=
  WasmQuorumCert.clampedKstCredit_le_max k

example (st : WasmQuorumCert.WasmQuorumCertState)
    (h : WasmQuorumCert.wasmQuorumCertAdmit st = true) :
    (st.os.mem.base + st.os.mem.offset + st.os.mem.width ≤ st.os.mem.memLimit ∧
     (st.os.opDrop = true → st.os.activeBorrows = 0) ∧
     st.os.fuel - st.os.stepCost < st.os.fuel) ∧
    (st.slh.claimedChecksum = WasmQuorumCert.wotsChecksum st.slh.w st.slh.msgDigits ∧
     st.slh.adrsType = st.slh.expectedAdrsType ∧
     st.slh.forsLeafIndex < 2 ^ st.slh.forsTreeHeight ∧
     st.slh.recomputedRootDigest = st.slh.pkRootDigest) ∧
    (2 * st.sync.committeeSize < 3 * st.sync.threshold ∧
     3 * st.sync.byzantineBound < st.sync.committeeSize ∧
     st.sync.threshold ≤ st.sync.signedCount ∧
     st.sync.slotOld < st.sync.slotNew) ∧
    (st.slash.sNew < st.slash.tNew ∧
     ¬ (st.slash.tNew = st.slash.tOld ∧ st.slash.rootNew ≠ st.slash.rootOld) ∧
     ¬ ((st.slash.sNew < st.slash.sOld ∧ st.slash.tOld < st.slash.tNew) ∨
        (st.slash.sOld < st.slash.sNew ∧ st.slash.tNew < st.slash.tOld))) ∧
    (st.sbom.depCount - st.sbom.pinnedDeps = 0 ∧
     st.sbom.unpatchedCves = 0 ∧
     st.sbom.cycleCount = 0 ∧
     WasmQuorumCert.licenseCompat st.sbom.depLicense st.sbom.targetLicense = true) ∧
    (st.kst.stateValid = true ∧
     st.kst.allPrereqsInState = true ∧
     st.kst.commitRound < st.kst.revealRound ∧
     st.kst.piiLeaked = 0 ∧
     WasmQuorumCert.clampedKstCredit st.kst ≤ st.kst.maxCredit) ∧
    (st.kernel6.smuggledCount = 0 ∧ st.kernel6.forbiddenAxioms = 0) :=
  WasmQuorumCert.wasmQuorumCert_end_to_end_sound st h

/-- info: 'ConstellationCore.WasmQuorumCert.wasmCapStepAdmit_sound' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.WasmQuorumCert.wasmCapStepAdmit_sound

/-- info: 'ConstellationCore.WasmQuorumCert.wotsChecksum_strict_decrease' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.WasmQuorumCert.wotsChecksum_strict_decrease

/-- info: 'ConstellationCore.WasmQuorumCert.slhDsaAdmit_sound' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.WasmQuorumCert.slhDsaAdmit_sound

/-- info: 'ConstellationCore.WasmQuorumCert.syncCommittee_honest_overlap' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.WasmQuorumCert.syncCommittee_honest_overlap

/-- info: 'ConstellationCore.WasmQuorumCert.slashingGuardAdmit_sound' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.WasmQuorumCert.slashingGuardAdmit_sound

/-- info: 'ConstellationCore.WasmQuorumCert.licenseBoundJoin_lub_iff' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.WasmQuorumCert.licenseBoundJoin_lub_iff

/-- info: 'ConstellationCore.WasmQuorumCert.sbomBundleAdmit_sound' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.WasmQuorumCert.sbomBundleAdmit_sound

/-- info: 'ConstellationCore.WasmQuorumCert.kstAdmit_sound' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.WasmQuorumCert.kstAdmit_sound

/-- info: 'ConstellationCore.WasmQuorumCert.clampedKstCredit_le_max' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.WasmQuorumCert.clampedKstCredit_le_max

/-- info: 'ConstellationCore.WasmQuorumCert.wasmQuorumCert_end_to_end_sound' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.WasmQuorumCert.wasmQuorumCert_end_to_end_sound

/-! ## Pillar 33: `ConstellationCore.VeriContinuum` (6 Flagship Theorems) -/

example (s : VeriContinuum.NapiPollState) (h : VeriContinuum.napiPollAdmit s = true) :
    1 ≤ s.budget ∧ s.budget ≤ 64 ∧ s.workDone ≤ s.budget ∧
    (s.completeDone = false ∨ s.workDone < s.budget) ∧
    (s.schedArmed = false ∨ s.irqEnabled = false) :=
  VeriContinuum.napi_poll_admit_sound s h

example (c : VeriContinuum.GaloisRsClaim) (h : VeriContinuum.galoisFoldedRsAdmit c = true) :
    c.elemModP2 % VeriContinuum.galoisRingPrime ≠ 0 ∧ 2 ≤ c.foldParamS ∧ c.dimK < c.blockLenN ∧
    (c.foldParamS + 1) * c.errorsT * c.blockLenN < c.foldParamS * (c.blockLenN - c.dimK) :=
  VeriContinuum.galois_folded_rs_admit_sound c h

example (r : VeriContinuum.R1csShardState) (h : VeriContinuum.r1csShardAdmit r = true) :
    r.epochPre < r.epochPost :=
  VeriContinuum.r1cs_shard_epoch_strict_increase r h

example (m : VeriContinuum.ContinualMctsState) (h : VeriContinuum.continualMctsAdmit m = true) :
    m.minPlastBp ≤ m.plastBp ∧ m.interfBp ≤ m.maxInterfBp ∧ m.forgetBp ≤ m.maxForgetBp ∧
    m.workflowCollision = false ∧ m.kernelAxiomAuditOk = true ∧ m.sorryAxCount = 0 ∧
    1 ≤ m.pabUsed ∧ m.pabUsed ≤ m.pabCap :=
  VeriContinuum.continual_mcts_admit_sound m h

example (f : VeriContinuum.FadingPedagogyState) (h : VeriContinuum.fadingStepAdmit f = true) :
    VeriContinuum.fadingNextScaffold f < f.scaffoldCur ∧
    VeriContinuum.fadingNextScaffold f + 1 = f.scaffoldCur :=
  VeriContinuum.fading_next_scaffold_strict_step_down f h

example (st : VeriContinuum.VeriContinuumState) (h : VeriContinuum.vericontinuumAdmit st = true) :
    (1 ≤ st.os.budget ∧ st.os.budget ≤ 64 ∧ st.os.workDone ≤ st.os.budget ∧
      (st.os.schedArmed = false ∨ st.os.irqEnabled = false)) ∧
    (st.grs.elemModP2 % VeriContinuum.galoisRingPrime ≠ 0 ∧ 2 ≤ st.grs.foldParamS ∧ st.grs.dimK < st.grs.blockLenN ∧
      (st.grs.foldParamS + 1) * st.grs.errorsT * st.grs.blockLenN < st.grs.foldParamS * (st.grs.blockLenN - st.grs.dimK)) ∧
    (st.noise.authLevel = 2 ∧ st.noise.transcriptBound = true ∧ st.noise.nonce < VeriContinuum.noiseU64Max ∧
      st.noise.rekeyRequired = false) ∧
    (st.r1csShard.unconstrainedWires = 0 ∧ st.r1csShard.cycleCount = 0 ∧
      st.r1csShard.epochPre < st.r1csShard.epochPost ∧ st.r1csShard.duplicateNullifiers = 0) ∧
    (st.learning.minPlastBp ≤ st.learning.plastBp ∧ st.learning.forgetBp ≤ st.learning.maxForgetBp ∧
      st.learning.workflowCollision = false ∧ st.learning.sorryAxCount = 0 ∧ st.learning.pabUsed ≤ st.learning.pabCap) ∧
    (VeriContinuum.fadingNextScaffold st.fading < st.fading.scaffoldCur ∧ st.fading.sorryAxCount = 0 ∧
      st.fading.forgetBp ≤ st.fading.maxForgetBp) ∧
    (st.oss.smuggledCount = 0 ∧ st.oss.forbiddenAxioms = 0 ∧ st.oss.tier1Loc * 20 ≤ st.oss.projLoc ∧
      st.oss.maxChunkBytes ≤ VeriContinuum.maxLeanExportChunkBytes) :=
  VeriContinuum.vericontinuum_six_pillar_soundness st h

/-- info: 'ConstellationCore.VeriContinuum.napi_poll_admit_sound' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.VeriContinuum.napi_poll_admit_sound

/-- info: 'ConstellationCore.VeriContinuum.galois_folded_rs_admit_sound' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.VeriContinuum.galois_folded_rs_admit_sound

/-- info: 'ConstellationCore.VeriContinuum.r1cs_shard_epoch_strict_increase' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.VeriContinuum.r1cs_shard_epoch_strict_increase

/-- info: 'ConstellationCore.VeriContinuum.continual_mcts_admit_sound' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.VeriContinuum.continual_mcts_admit_sound

/-- info: 'ConstellationCore.VeriContinuum.fading_next_scaffold_strict_step_down' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.VeriContinuum.fading_next_scaffold_strict_step_down

/-- info: 'ConstellationCore.VeriContinuum.vericontinuum_six_pillar_soundness' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.VeriContinuum.vericontinuum_six_pillar_soundness

-- ============================================================================
-- Pillar 40: ConstellationCore.VeriRefine (4 Flagship Pins)
-- ============================================================================

example (x : Int) :
    VeriRefine.refinesBool (VeriRefine.evalAddNswGtSrc x) (.val true) :=
  VeriRefine.alive2_nsw_refines_true x

example (s : VeriRefine.CheriStepState) (h : VeriRefine.cheriStepAdmit s = true) :
    s.parent.tag = true ∧ s.child.tag = true ∧
    s.parent.base ≤ s.addr ∧ s.addr < s.parent.top ∧
    VeriRefine.andBits s.parent.permWidth s.child.perms
      (VeriRefine.notBits s.parent.permWidth s.parent.perms) = 0 :=
  VeriRefine.cheriStepAdmit_sound s h

example (b : VeriRefine.VeriRefineBundle) (h : VeriRefine.verirefineAdmit b = true) :
    (b.alive2.x ≠ VeriRefine.int8Max ∧ b.alive2.x < b.alive2.sumVal) ∧
    (b.cheri.child.tag = true ∧ b.cheri.parent.base ≤ b.cheri.addr ∧
      b.cheri.addr < b.cheri.parent.top ∧
      VeriRefine.andBits b.cheri.parent.permWidth b.cheri.child.perms
        (VeriRefine.notBits b.cheri.parent.permWidth b.cheri.parent.perms) = 0) ∧
    (-b.mldsa.gamma1 < b.mldsa.y ∧ b.mldsa.y < b.mldsa.gamma1 ∧
      b.mldsa.hintWt ≤ b.mldsa.omega) ∧
    VeriRefine.packAdrs b.slh.layer1 b.slh.type1 b.slh.kp1 ≠
      VeriRefine.packAdrs b.slh.layer2 b.slh.type2 b.slh.kp2 ∧
    (1 ≤ b.hotstuff.overlap - b.hotstuff.byz ∧
      b.hotstuff.lockView ≤ b.hotstuff.qcHighView ∧
      b.hotstuff.f0 ≤ b.hotstuff.safeProp) ∧
    (b.opensource.forbidUnsafe = true ∧ b.opensource.unsafeBlocks = 0 ∧
      b.opensource.extCrates = 0 ∧ b.opensource.crBytes = 0) ∧
    (b.learning.ctxAfter = b.learning.ctxBefore ∧ b.learning.holeCount = 0 ∧
      b.learning.forbiddenAx = 0 ∧
      b.learning.localPrem + b.learning.globalPrem ≤ b.learning.premBudget) ∧
    (b.teaching.commitRound < b.teaching.revealRound ∧ b.teaching.mutantKilled = true ∧
      0 < VeriRefine.teachingMasteryGain b.teaching ∧
      VeriRefine.teachingMasteryGain b.teaching ≤ b.teaching.maxGain) ∧
    (b.kernel6.smuggledCount = 0 ∧ b.kernel6.forbiddenAxioms = 0) :=
  VeriRefine.verirefine_end_to_end_sound b h

example :
    let validAlive2 : VeriRefine.Alive2NswState :=
      { x := 42, sumVal := 43, tgtNonPoison := true, tgtVal := true }
    let parentCap : VeriRefine.CheriCap :=
      { tag := true, base := 1024, top := 4096, perms := 15, permWidth := 8 }
    let childCap : VeriRefine.CheriCap := VeriRefine.deriveCap parentCap 1536 3072 5
    let validCheri : VeriRefine.CheriStepState :=
      { parent := parentCap, child := childCap, addr := 2048 }
    let validMldsa : VeriRefine.MlDsaRejectState :=
      { y := 1000, cs1 := 50, z := 1050, gamma1 := 131072, beta := 78,
        r0 := 1200, gamma2 := 95232, ct0 := 4000, hintWt := 12, omega := 80 }
    let validSlh : VeriRefine.SlhAdrsPair :=
      { layer1 := 2, type1 := VeriRefine.adrsWotsHash, kp1 := 7,
        layer2 := 2, type2 := VeriRefine.adrsForsTree, kp2 := 7 }
    let validHotstuff : VeriRefine.HotStuffPdrState :=
      { f := 1, n := 4, byz := 1, q1 := 3, q2 := 3, overlap := 2,
        qcHighView := 9, lockView := 7, f0 := 1, f1 := 3, f2 := 5, safeProp := 10 }
    let validOs : VeriRefine.OpenSourceManifestState :=
      { forbidUnsafe := true, unsafeBlocks := 0, extCrates := 0,
        crBytes := 0, manifestVerified := true }
    let validLearn : VeriRefine.LearningOracleState :=
      { ctxBefore := 4096, ctxAfter := 4096, attempts := 12, pabCap := 64,
        kernelRc := 0, holeCount := 0, forbiddenAx := 0,
        localPrem := 8, globalPrem := 16, premBudget := 32 }
    let validTeach : VeriRefine.TeachingRepairState :=
      { commitRound := 1, revealRound := 2, mutantKilled := true,
        rawGain := 18, maxGain := 25 }
    let validK6 : TrustedClosure.QedLeafInputs :=
      ⟨39, 39, 0, 0, 0, 0, 0, 12, 100, 1, 1⟩
    let bundle : VeriRefine.VeriRefineBundle :=
      { alive2 := validAlive2, cheri := validCheri, mldsa := validMldsa,
        slh := validSlh, hotstuff := validHotstuff, opensource := validOs,
        learning := validLearn, teaching := validTeach, kernel6 := validK6 }
    VeriRefine.verirefineAdmit bundle = true ∧
    VeriRefine.verirefineAdmit { bundle with alive2 := { validAlive2 with x := 127, sumVal := -128 } } = false ∧
    VeriRefine.verirefineAdmit { bundle with cheri := { validCheri with child := { childCap with perms := 31 } } } = false ∧
    VeriRefine.verirefineAdmit { bundle with mldsa := { validMldsa with z := 130994 } } = false ∧
    VeriRefine.verirefineAdmit { bundle with slh := { validSlh with type2 := VeriRefine.adrsWotsHash } } = false ∧
    VeriRefine.verirefineAdmit { bundle with hotstuff := { validHotstuff with qcHighView := 6 } } = false ∧
    VeriRefine.verirefineAdmit { bundle with opensource := { validOs with unsafeBlocks := 1 } } = false ∧
    VeriRefine.verirefineAdmit { bundle with learning := { validLearn with holeCount := 1 } } = false ∧
    VeriRefine.verirefineAdmit { bundle with teaching := { validTeach with revealRound := 1 } } = false :=
  VeriRefine.verirefine_concrete_witness

/-- info: 'ConstellationCore.VeriRefine.alive2_nsw_refines_true' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.VeriRefine.alive2_nsw_refines_true

/-- info: 'ConstellationCore.VeriRefine.cheriStepAdmit_sound' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.VeriRefine.cheriStepAdmit_sound

/-- info: 'ConstellationCore.VeriRefine.verirefine_end_to_end_sound' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.VeriRefine.verirefine_end_to_end_sound

/-- info: 'ConstellationCore.VeriRefine.verirefine_concrete_witness' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.VeriRefine.verirefine_concrete_witness

/-! ## Pillar 36: `ConstellationCore.FoldWasmProof` (8 Flagship Theorems) -/

example (s : FoldWasmProof.WasmSandboxState) (h : FoldWasmProof.wasmSandboxAdmit s = true) :
    s.base + s.off + s.width ≤ s.pages * 65536 ∧
    0 < s.width ∧
    s.preopenRootValid = true ∧
    FoldWasmProof.wasiPathConfined s.path = true ∧
    0 < s.cost ∧
    s.cost ≤ s.fuel ∧
    s.fuel - s.cost < s.fuel :=
  FoldWasmProof.wasmSandboxAdmit_sound s h

example (a1 b1 c1 u1 e1 a2 b2 c2 u2 e2 r : Int)
    (h1 : FoldWasmProof.relaxedR1csHolds a1 b1 c1 u1 e1)
    (h2 : FoldWasmProof.relaxedR1csHolds a2 b2 c2 u2 e2) :
    FoldWasmProof.relaxedR1csHolds
      (FoldWasmProof.foldScalar a1 a2 r) (FoldWasmProof.foldScalar b1 b2 r)
      (FoldWasmProof.foldScalar c1 c2 r) (FoldWasmProof.foldScalar u1 u2 r)
      (FoldWasmProof.foldError e1 e2 (FoldWasmProof.novaCrossTerm a1 b1 c1 u1 a2 b2 c2 u2) r) :=
  FoldWasmProof.nova_scalar_folding_exact a1 b1 c1 u1 e1 a2 b2 c2 u2 e2 r h1 h2

example (a1 b1 c1 u1 e1 a2 b2 c2 u2 e2 T' r : Int)
    (h1 : FoldWasmProof.relaxedR1csHolds a1 b1 c1 u1 e1)
    (h2 : FoldWasmProof.relaxedR1csHolds a2 b2 c2 u2 e2)
    (hr : r ≠ 0)
    (hfold : FoldWasmProof.relaxedR1csHolds
      (FoldWasmProof.foldScalar a1 a2 r) (FoldWasmProof.foldScalar b1 b2 r)
      (FoldWasmProof.foldScalar c1 c2 r) (FoldWasmProof.foldScalar u1 u2 r)
      (FoldWasmProof.foldError e1 e2 T' r)) :
    T' = FoldWasmProof.novaCrossTerm a1 b1 c1 u1 a2 b2 c2 u2 :=
  FoldWasmProof.nova_crossterm_necessity a1 b1 c1 u1 e1 a2 b2 c2 u2 e2 T' r h1 h2 hr hfold

example (f n byz finVotes nulVotes finHonest nulHonest : Nat)
    (hn : n = 3 * f + 1) (hbyz : byz ≤ f)
    (hfin : 2 * f + 1 ≤ finVotes)
    (hfinSplit : finVotes ≤ finHonest + byz)
    (hnulSplit : nulVotes ≤ nulHonest + byz)
    (hHonestDisjoint : finHonest + nulHonest ≤ n - byz) :
    nulVotes < 2 * f + 1 :=
  FoldWasmProof.simplex_finalization_blocks_nullification
    f n byz finVotes nulVotes finHonest nulHonest hn hbyz hfin hfinSplit hnulSplit hHonestDisjoint

example (nCal alphaNum alphaDen : Nat) (hd : 0 < alphaDen) :
    (nCal + 1) * (alphaDen - alphaNum) ≤
      FoldWasmProof.splitConformalRank nCal alphaNum alphaDen * alphaDen :=
  FoldWasmProof.splitConformalRank_coverage_lb nCal alphaNum alphaDen hd

example (p : FoldWasmProof.SlsaL3Provenance) (h : FoldWasmProof.slsaL3Admit p = true) :
    p.builderId = p.pinnedBuilderId ∧
    p.internalParamsIsolated = true ∧
    p.unverifiedDeps = 0 ∧
    p.subjectDigest = p.expectedSubjectDigest ∧
    p.provenanceSigned = true ∧
    p.hermeticNetworkOff = true :=
  FoldWasmProof.slsaL3Admit_sound p h

example (b : FoldWasmProof.FoldWasmBundle) (h : FoldWasmProof.foldWasmBundleAdmit b = true) :
    b.wasm.base + b.wasm.off + b.wasm.width ≤ b.wasm.pages * 65536 ∧
    FoldWasmProof.wasiPathConfined b.wasm.path = true ∧
    b.wasm.fuel - b.wasm.cost < b.wasm.fuel ∧
    b.nova.crossTerm = FoldWasmProof.novaCrossTerm b.nova.a1 b.nova.b1 b.nova.c1 b.nova.u1
      b.nova.a2 b.nova.b2 b.nova.c2 b.nova.u2 ∧
    FoldWasmProof.relaxedR1csHolds
      (FoldWasmProof.foldScalar b.nova.a1 b.nova.a2 b.nova.r)
      (FoldWasmProof.foldScalar b.nova.b1 b.nova.b2 b.nova.r)
      (FoldWasmProof.foldScalar b.nova.c1 b.nova.c2 b.nova.r)
      (FoldWasmProof.foldScalar b.nova.u1 b.nova.u2 b.nova.r)
      (FoldWasmProof.foldError b.nova.e1 b.nova.e2 b.nova.crossTerm b.nova.r) ∧
    b.nova.transcriptDigest = b.nova.expectedTranscriptDigest ∧
    b.simplex.n = 3 * b.simplex.f + 1 ∧
    b.simplex.byz ≤ b.simplex.f ∧
    b.simplex.view < b.simplex.nextView ∧
    (b.zpd.nCal + 1) * (b.zpd.alphaDen - b.zpd.alphaNum) ≤ b.zpd.chosenRank * b.zpd.alphaDen ∧
    0 < FoldWasmProof.zpdMasteryGain b.zpd ∧
    b.slsa.builderId = b.slsa.pinnedBuilderId ∧
    b.slsa.internalParamsIsolated = true ∧
    b.slsa.unverifiedDeps = 0 ∧
    b.slsa.subjectDigest = b.slsa.expectedSubjectDigest ∧
    b.kernel6.smuggledCount = 0 ∧
    b.kernel6.forbiddenAxioms = 0 ∧
    b.kernel6.axiomStubs = 0 :=
  FoldWasmProof.foldWasmBundleAdmit_sound b h

example :
    let validWasm : FoldWasmProof.WasmSandboxState :=
      { base := 4096, off := 1024, width := 256, pages := 2, guardBytes := 65536,
        path := [.normal 1, .dot, .normal 2], preopenRootValid := true,
        fuel := 1000, cost := 25 }
    let validNova : FoldWasmProof.NovaFoldReceipt :=
      { a1 := 3, b1 := 5, c1 := 7, u1 := 2, e1 := 1,
        a2 := 4, b2 := 6, c2 := 5, u2 := 4, e2 := 4,
        crossTerm := 0, r := 7, modulus := 97,
        transcriptDigest := 4242, expectedTranscriptDigest := 4242,
        fsDerivedChallenge := 7, domainTag := FoldWasmProof.novaDomainTag }
    let validNovaNonzeroT : FoldWasmProof.NovaFoldReceipt :=
      { a1 := 3, b1 := 5, c1 := 7, u1 := 2, e1 := 1,
        a2 := 2, b2 := 9, c2 := 4, u2 := 4, e2 := 2,
        crossTerm := 1, r := 5, modulus := 97,
        transcriptDigest := 5151, expectedTranscriptDigest := 5151,
        fsDerivedChallenge := 5, domainTag := FoldWasmProof.novaDomainTag }
    let validSimplex : FoldWasmProof.SimplexView :=
      { f := 1, n := 4, byz := 1, notarizeVotes := 3, finalizeVotes := 3, nullifyVotes := 1,
        view := 10, nextView := 11, proposalMatchesHash := true }
    let validZpd : FoldWasmProof.ConformalZpdSession :=
      { nCal := 19, alphaNum := 1, alphaDen := 10, chosenRank := 18,
        errCount := 16, trials := 100, loNum := 10, loDen := 100, hiNum := 22, hiDen := 100,
        commitRound := 1, revealRound := 2, preCommitPeek := 0,
        mutantCaught := true, rawGain := 14, maxGain := 20 }
    let validSlsa : FoldWasmProof.SlsaL3Provenance :=
      { builderId := 3001, pinnedBuilderId := 3001, internalParamsIsolated := true,
        unverifiedDeps := 0, subjectDigest := 998877, expectedSubjectDigest := 998877,
        provenanceSigned := true, hermeticNetworkOff := true }
    let validK6 : TrustedClosure.QedLeafInputs :=
      ⟨40, 40, 0, 0, 0, 0, 0, 0, 100, 1, 1⟩
    let bundle : FoldWasmProof.FoldWasmBundle :=
      { wasm := validWasm, nova := validNovaNonzeroT, simplex := validSimplex,
        zpd := validZpd, slsa := validSlsa, kernel6 := validK6 }
    FoldWasmProof.foldWasmBundleAdmit bundle = true ∧
    FoldWasmProof.novaVerifyFold validNova = true ∧
    FoldWasmProof.wasmGuardTrap 131072 0 16 2 65536 = true ∧
    FoldWasmProof.foldWasmBundleAdmit { bundle with wasm := { validWasm with base := 131072 } } = false ∧
    FoldWasmProof.foldWasmBundleAdmit { bundle with wasm := { validWasm with path := [.normal 1, .dotDot] } } = false ∧
    FoldWasmProof.foldWasmBundleAdmit { bundle with nova := { validNovaNonzeroT with crossTerm := 0 } } = false ∧
    FoldWasmProof.foldWasmBundleAdmit { bundle with nova := { validNovaNonzeroT with transcriptDigest := 9999 } } = false ∧
    FoldWasmProof.foldWasmBundleAdmit { bundle with simplex := { validSimplex with finalizeVotes := 2 } } = false ∧
    FoldWasmProof.foldWasmBundleAdmit { bundle with zpd := { validZpd with preCommitPeek := 1 } } = false ∧
    FoldWasmProof.foldWasmBundleAdmit { bundle with slsa := { validSlsa with unverifiedDeps := 1 } } = false :=
  FoldWasmProof.foldWasmProof_concrete_witness

/-- info: 'ConstellationCore.FoldWasmProof.wasmSandboxAdmit_sound' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.FoldWasmProof.wasmSandboxAdmit_sound

/-- info: 'ConstellationCore.FoldWasmProof.nova_scalar_folding_exact' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.FoldWasmProof.nova_scalar_folding_exact

/-- info: 'ConstellationCore.FoldWasmProof.nova_crossterm_necessity' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.FoldWasmProof.nova_crossterm_necessity

/-- info: 'ConstellationCore.FoldWasmProof.simplex_finalization_blocks_nullification' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.FoldWasmProof.simplex_finalization_blocks_nullification

/-- info: 'ConstellationCore.FoldWasmProof.splitConformalRank_coverage_lb' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.FoldWasmProof.splitConformalRank_coverage_lb

/-- info: 'ConstellationCore.FoldWasmProof.slsaL3Admit_sound' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.FoldWasmProof.slsaL3Admit_sound

/-- info: 'ConstellationCore.FoldWasmProof.foldWasmBundleAdmit_sound' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.FoldWasmProof.foldWasmBundleAdmit_sound

/-- info: 'ConstellationCore.FoldWasmProof.foldWasmProof_concrete_witness' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.FoldWasmProof.foldWasmProof_concrete_witness

/-! ## Pillar 36: `ConstellationCore.ResiliCompress` (8 Flagship Theorems) -/

example (c : ResiliCompress.NttAbftCase) (h : ResiliCompress.nttAbftAdmit c = true) :
    c.cIn % c.qMod = c.cOut % c.qMod :=
  ResiliCompress.ntt_abft_checksum_congruence c h

example (c : ResiliCompress.VcmmFreeXorCase) (h : ResiliCompress.vcmmFreeXorAdmit c = true) :
    (c.c0 * c.muPlus + c.c1 * c.muMinus) % c.qMod = (c.y0 + c.y1 + c.y2 + c.y3) % c.qMod :=
  ResiliCompress.vcmm_abft_linear_checksum_exact c h

example (c : ResiliCompress.CompressionDebtCase)
    (hsw : c.sw = c.swRef) (hpu : c.pu = c.puRef)
    (hsw1 : c.sw ≥ 1) (hpu1 : c.pu ≥ 1) (hpw1 : c.pwNew ≥ 1)
    (hlt : c.pwNew < c.pwRef) :
    ResiliCompress.compressionDebtAdmit c = true :=
  ResiliCompress.compression_debt_matched_refactor_admits c hsw hpu hsw1 hpu1 hpw1 hlt

example (c : ResiliCompress.SCodeSkillCase) (h : ResiliCompress.scodeSkillAdmit c = true) :
    c.eval1Id ≠ c.pubId ∧ c.eval2Id ≠ c.pubId ∧ c.eval1Id ≠ c.eval2Id ∧
    c.eval1Pass = true ∧ c.eval2Pass = true :=
  ResiliCompress.scode_requires_two_distinct_nonpub_evaluators c h

example (c : ResiliCompress.OsMprotectCase) (h : ResiliCompress.osMprotectAdmit c = true) :
    c.protRead = true ∧ c.protWrite = false ∧ c.nnpEnabled = true ∧ c.seccompArchOk = true ∧
    c.rlimitOk = true ∧ c.envSanitized = true ∧ c.sigsegvCaught = true ∧ c.abftClean = true :=
  ResiliCompress.os_mprotect_requires_full_hardening c h

example (c : ResiliCompress.TfheQuorumCase) (h : ResiliCompress.tfheQuorumAdmit c = true) :
    c.tAgree > c.fByz ∧ c.nWorkers ≥ 3 * c.fByz + 1 :=
  ResiliCompress.tfhe_quorum_guarantees_honest_worker c h

example (b : ResiliCompress.ResiliCompressBundle)
    (h : ResiliCompress.resiliCompressBundleAdmit b = true) :
    b.ntt.cIn % b.ntt.qMod = b.ntt.cOut % b.ntt.qMod ∧
    b.vcmm.sigmaA + b.vcmm.sigmaB ≤ b.vcmm.sigmaMax ∧
    b.debt.pwNew * b.debt.pwNew * b.debt.swRef * b.debt.puRef <
      b.debt.pwRef * b.debt.pwRef * b.debt.sw * b.debt.pu ∧
    b.scode.eval1Id ≠ b.scode.pubId ∧
    b.scode.eval2Id ≠ b.scode.pubId ∧
    b.scode.eval1Id ≠ b.scode.eval2Id ∧
    b.os.protWrite = false ∧
    b.os.sigsegvCaught = true ∧
    b.quorum.tAgree > b.quorum.fByz ∧
    b.pedagogy.commitRound < b.pedagogy.revealRound :=
  ResiliCompress.resiliCompressBundleAdmit_sound b h

example :
    ResiliCompress.resiliCompressBundleAdmit ResiliCompress.wCleanBundle = true ∧
    ResiliCompress.evalGoldenVector (.bundle ResiliCompress.wCleanBundle) = true ∧
    ResiliCompress.resiliCompressBundleAdmit { ResiliCompress.wCleanBundle with ntt := ResiliCompress.wM01 } = false ∧
    ResiliCompress.resiliCompressBundleAdmit { ResiliCompress.wCleanBundle with vcmm := ResiliCompress.wM02 } = false ∧
    ResiliCompress.resiliCompressBundleAdmit { ResiliCompress.wCleanBundle with debt := ResiliCompress.wM03 } = false ∧
    ResiliCompress.resiliCompressBundleAdmit { ResiliCompress.wCleanBundle with scode := ResiliCompress.wM05 } = false ∧
    ResiliCompress.resiliCompressBundleAdmit { ResiliCompress.wCleanBundle with os := ResiliCompress.wM06 } = false ∧
    ResiliCompress.resiliCompressBundleAdmit { ResiliCompress.wCleanBundle with quorum := ResiliCompress.wM07 } = false ∧
    ResiliCompress.resiliCompressBundleAdmit { ResiliCompress.wCleanBundle with pedagogy := ResiliCompress.wM08 } = false :=
  ResiliCompress.resiliCompress_concrete_witness

/-- info: 'ConstellationCore.ResiliCompress.ntt_abft_checksum_congruence' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.ResiliCompress.ntt_abft_checksum_congruence

/-- info: 'ConstellationCore.ResiliCompress.vcmm_abft_linear_checksum_exact' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.ResiliCompress.vcmm_abft_linear_checksum_exact

/-- info: 'ConstellationCore.ResiliCompress.compression_debt_matched_refactor_admits' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.ResiliCompress.compression_debt_matched_refactor_admits

/-- info: 'ConstellationCore.ResiliCompress.scode_requires_two_distinct_nonpub_evaluators' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.ResiliCompress.scode_requires_two_distinct_nonpub_evaluators

/-- info: 'ConstellationCore.ResiliCompress.os_mprotect_requires_full_hardening' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.ResiliCompress.os_mprotect_requires_full_hardening

/-- info: 'ConstellationCore.ResiliCompress.tfhe_quorum_guarantees_honest_worker' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.ResiliCompress.tfhe_quorum_guarantees_honest_worker

/-- info: 'ConstellationCore.ResiliCompress.resiliCompressBundleAdmit_sound' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.ResiliCompress.resiliCompressBundleAdmit_sound

/-- info: 'ConstellationCore.ResiliCompress.resiliCompress_concrete_witness' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.ResiliCompress.resiliCompress_concrete_witness

/-! ## Pillar 36: `ConstellationCore.DecompVault` (6 Flagship Theorems — Grand Unification v3.0.0) -/

example (f : DecompVault.AbiLayoutFrame) (h : DecompVault.abiLayoutAdmit f = true) :
    0 < f.align ∧
    f.frameOffset % f.align = 0 ∧
    f.frameSize % f.align = 0 ∧
    (f.frameOffset + f.frameSize) % f.align = 0 ∧
    0 < f.frameSize ∧
    f.frameOffset + f.frameSize ≤ f.bufCap ∧
    f.spPre % 16 = 0 ∧
    f.spPre = f.spPost ∧
    f.calleeSavedPre = f.calleeSavedPost ∧
    f.lifterObsPre = f.lifterObsPost ∧
    f.checkedBoundsPass = true :=
  DecompVault.abiLayoutAdmit_sound f h

example (o : DecompVault.PathOramAccess) (h : DecompVault.pathOramAdmit o = true) :
    0 < o.numLeaves ∧
    0 < o.bucketCapZ ∧
    o.oldLeaf < o.numLeaves ∧
    o.fetchedLeaf = o.oldLeaf ∧
    o.newLeaf < o.numLeaves ∧
    o.newLeaf ≠ o.oldLeaf ∧
    o.stashCount ≤ o.stashCap ∧
    o.maxBucketFill ≤ o.bucketCapZ ∧
    o.posMapUpdated = true ∧
    o.freshRemapEntropy = true :=
  DecompVault.pathOramAdmit_sound o h

example (lo hi : Nat) (agreeAtMid : Bool) (hSpan : lo + 1 < hi) :
    let next := DecompVault.bisectNextSpan lo hi agreeAtMid
    next.1 < next.2 ∧
    next.2 - next.1 < hi - lo ∧
    2 * (next.2 - next.1) ≤ (hi - lo) + 1 :=
  DecompVault.bisect_strictly_halves_span lo hi agreeAtMid hSpan

example (t : DecompVault.TufFourRoleBundle) (h : DecompVault.tufFourRoleAdmit t = true) :
    0 < t.rootThresh ∧ t.rootThresh ≤ t.rootSigs ∧
    0 < t.tsThresh ∧ t.tsThresh ≤ t.tsSigs ∧
    0 < t.snapThresh ∧ t.snapThresh ≤ t.snapSigs ∧
    0 < t.tgtThresh ∧ t.tgtThresh ≤ t.tgtSigs ∧
    t.nowEpoch < t.tsExpiry ∧ t.nowEpoch < t.snapExpiry ∧ t.nowEpoch < t.tgtExpiry ∧
    t.prevTsVer ≤ t.currTsVer ∧ t.prevSnapVer ≤ t.currSnapVer ∧ t.prevTgtVer ≤ t.currTgtVer ∧
    t.tsPinnedSnapHash = t.actualSnapHash ∧
    t.snapPinnedTgtHash = t.actualTgtHash ∧
    t.downloadedBytes = t.tgtPinnedArtifactLen ∧
    t.metadataBytes ≤ t.maxMetadataBytes :=
  DecompVault.tufFourRoleAdmit_sound t h

example (mastered : List Nat) (prereqsOf : Nat → List Nat) (item : Nat)
    (hClosed : DecompVault.kstDownwardClosed mastered prereqsOf)
    (hFringe : DecompVault.kstInOuterFringe mastered item (prereqsOf item) = true) :
    DecompVault.kstDownwardClosed (item :: mastered) prereqsOf :=
  DecompVault.kst_outer_fringe_preserves_downward_closure mastered prereqsOf item hClosed hFringe

example (g : DecompVault.V300GrandUnificationBundle)
    (h : DecompVault.v300GrandUnificationAdmit g = true) :
    g.veritap.sel4.cnodeUserMapped = false ∧
    g.veritap.tap.sopCompliant = true ∧
    g.veritap.kem.concatOrder = VeriTapFabric.expectedConcatOrder g.veritap.kem.suite ∧
    g.veritap.dag.n = 3 * g.veritap.dag.f + 1 ∧
    g.veritap.repro.undeclaredHostInputs = 0 ∧
    g.keytile.os.ctBranchless = true ∧
    g.keytile.crypto.rsK + g.keytile.crypto.rsD = g.keytile.crypto.rsN + 1 ∧
    g.keytile.oss.leafDomainTag = 0 ∧
    g.keytile.oss.nodeDomainTag = 1 ∧
    g.keytile.learn.bugInjectionMutantKilled = true ∧
    ProofLedger.evalReleaseGate g.proofledger.release = .passed ∧
    g.proofledger.release.execLedger.unpermittedImplementedBy = 0 ∧
    g.proofledger.release.execLedger.unpermittedExtern = 0 ∧
    g.proofledger.release.execLedger.unpermittedUnsafe = 0 ∧
    g.proofledger.release.execLedger.unpermittedPartial = 0 ∧
    g.proofledger.release.execLedger.unpermittedInitialize = 0 ∧
    g.proofledger.sigstore.rawPiiBytes = 0 ∧
    g.proofledger.spqr.stateStolenAtEpoch < g.proofledger.spqr.epoch ∧
    g.kernel6.smuggledCount = 0 ∧
    g.kernel6.forbiddenAxioms = 0 ∧
    g.kernel6.axiomStubs = 0 ∧
    g.kernel6.incompleteCount = 0 ∧
    g.decompvault.abi.frameOffset + g.decompvault.abi.frameSize ≤ g.decompvault.abi.bufCap ∧
    g.decompvault.abi.calleeSavedPre = g.decompvault.abi.calleeSavedPost ∧
    g.decompvault.oram.fetchedLeaf = g.decompvault.oram.oldLeaf ∧
    g.decompvault.oram.newLeaf ≠ g.decompvault.oram.oldLeaf ∧
    g.decompvault.dispute.hi = g.decompvault.dispute.lo + 1 ∧
    g.decompvault.dispute.slashedAmount = g.decompvault.dispute.dishonestBond ∧
    g.decompvault.tuf.tsPinnedSnapHash = g.decompvault.tuf.actualSnapHash ∧
    g.decompvault.tuf.snapPinnedTgtHash = g.decompvault.tuf.actualTgtHash ∧
    g.decompvault.learning.pollack.parseRoundtripExact = true ∧
    DecompVault.kstMem g.decompvault.learning.targetItem g.decompvault.learning.mastered = false ∧
    DecompVault.kstAllMastered g.decompvault.learning.mastered g.decompvault.learning.targetPrereqs = true :=
  DecompVault.v300_grand_six_pillar_composition_sound g h

/-- info: 'ConstellationCore.DecompVault.abiLayoutAdmit_sound' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.DecompVault.abiLayoutAdmit_sound

/-- info: 'ConstellationCore.DecompVault.pathOramAdmit_sound' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.DecompVault.pathOramAdmit_sound

/-- info: 'ConstellationCore.DecompVault.bisect_strictly_halves_span' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.DecompVault.bisect_strictly_halves_span

/-- info: 'ConstellationCore.DecompVault.tufFourRoleAdmit_sound' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.DecompVault.tufFourRoleAdmit_sound

/-- info: 'ConstellationCore.DecompVault.kst_outer_fringe_preserves_downward_closure' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.DecompVault.kst_outer_fringe_preserves_downward_closure

/-- info: 'ConstellationCore.DecompVault.v300_grand_six_pillar_composition_sound' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.DecompVault.v300_grand_six_pillar_composition_sound

/-! ## Pillar 36: `ConstellationCore.CrossPillarFibration` (`v3.0.0`, 6 Flagship Theorems) -/

example (f1 f2 : CrossPillarFibration.SixPillarFiber)
    (h1 : CrossPillarFibration.fiberAdmit f1 = true)
    (h2 : CrossPillarFibration.fiberAdmit f2 = true) :
    CrossPillarFibration.fiberAdmit (CrossPillarFibration.composeFiber f1 f2) = true :=
  CrossPillarFibration.sixPillarFiber_compose_preserves_safety f1 f2 h1 h2

example (f : CrossPillarFibration.SixPillarFiber)
    (h : CrossPillarFibration.fiberAdmit f = true) :
    f.osSandbox.hostWrites = 0 :=
  CrossPillarFibration.sixPillarFiber_zero_host_write f h

example (env : List TrustedClosure.DeclNode) (inBugInj : Bool) (xs ys : List Nat)
    (hx : TrustedClosure.countSmuggled env inBugInj xs = 0)
    (hy : TrustedClosure.countSmuggled env inBugInj ys = 0) :
    TrustedClosure.countSmuggled env inBugInj (TrustedClosure.unionUnique xs ys) = 0 :=
  CrossPillarFibration.trustedClosure_compose_zero_smuggle env inBugInj xs ys hx hy

example (mutants : List Nat) (k1 k2 : Nat → Bool) :
    CrossPillarFibration.killCount mutants k1 ≤
      CrossPillarFibration.killCount mutants (CrossPillarFibration.killedUnion k1 k2) ∧
    CrossPillarFibration.killCount mutants k2 ≤
      CrossPillarFibration.killCount mutants (CrossPillarFibration.killedUnion k1 k2) :=
  CrossPillarFibration.bugCert_union_monotone_kill mutants k1 k2

example (cd : CrossPillarFibration.CounterexampleDetritus)
    (h : VeriTapFabric.socraticRepairAdmit (CrossPillarFibration.liftCounterexampleToDrill cd) = true) :
    BugCert.clausePassed cd.clause = false ∧
    BiomeCalculus.admitNutrient cd.detritus = true ∧
    cd.detritus.recycled + cd.detritus.leached = cd.detritus.deadBiomass ∧
    cd.detritus.recycled ≤ cd.detritus.deadBiomass ∧
    cd.commitRound < cd.revealRound ∧
    cd.preCommitPeek = 0 ∧
    0 < VeriTapFabric.socraticMasteryGain (CrossPillarFibration.liftCounterexampleToDrill cd) ∧
    VeriTapFabric.socraticMasteryGain (CrossPillarFibration.liftCounterexampleToDrill cd) ≤ cd.maxGain :=
  CrossPillarFibration.detritivore_counterexample_transport_sound cd h

example :
    let sb1 : CoopProof.SandboxEnvelope :=
      { memOuterMiB := 4096, memInnerMiB := 2048, cpuOuterSec := 120, cpuInnerSec := 60,
        landlockRo := true, nnpEnabled := true, seccompBlockSocket := true,
        seccompBlockPtraceMount := true, hostWrites := 0 }
    let sb2 : CoopProof.SandboxEnvelope :=
      { memOuterMiB := 2048, memInnerMiB := 1024, cpuOuterSec := 90, cpuInnerSec := 45,
        landlockRo := true, nnpEnabled := true, seccompBlockSocket := true,
        seccompBlockPtraceMount := true, hostWrites := 0 }
    let s4a : VeriTapFabric.SeL4CapState :=
      { capParent := 15, capMask := 7, capChild := 7, cnodeUserMapped := false,
        ipcGrant := false, badge := 11, expectedBadge := 11, cspaceRootValid := true }
    let s4b : VeriTapFabric.SeL4CapState :=
      { capParent := 13, capMask := 5, capChild := 5, cnodeUserMapped := false,
        ipcGrant := false, badge := 29, expectedBadge := 29, cspaceRootValid := true }
    let kemA : VeriTapFabric.HybridKemTranscript :=
      { suite := .x25519MLKEM768, concatOrder := .pqFirst, pqShareBytes := 32,
        clShareBytes := 32, outputBytes := 64, clAllZero := false,
        transcriptBoundHkdf := true, pqUnbroken := true, clUnbroken := true }
    let poolA : CoopProof.PoolSchedule :=
      { nEff := 8, tSerial := 100, tPar := 10000, tOverhead := 500,
        work1 := 300, work2 := 200, earned1 := 300, earned2 := 200, stakeFee := 5,
        isoWork := 400, cacheHits := 120, taintedEntries := 0 }
    let poolB : CoopProof.PoolSchedule :=
      { nEff := 16, tSerial := 200, tPar := 20000, tOverhead := 800,
        work1 := 500, work2 := 400, earned1 := 450, earned2 := 400, stakeFee := 5,
        isoWork := 600, cacheHits := 180, taintedEntries := 0 }
    let detA : BiomeCalculus.DetritusRecord := ⟨100, 30, 70, true, false⟩
    let detB : BiomeCalculus.DetritusRecord := ⟨80, 25, 55, true, false⟩
    let socA : VeriTapFabric.SocraticRepairSession :=
      { commitRound := 1, revealRound := 2, preCommitPeek := 0, mutantCaught := true,
        rawGain := 12, maxGain := 20, failedAttempts := 3, recycledNegControls := 3 }
    let socB : VeriTapFabric.SocraticRepairSession :=
      { commitRound := 2, revealRound := 4, preCommitPeek := 0, mutantCaught := true,
        rawGain := 15, maxGain := 25, failedAttempts := 4, recycledNegControls := 4 }
    let k6A : TrustedClosure.QedLeafInputs := ⟨120, 120, 0, 0, 0, 0, 0, 18, 100, 1, 2⟩
    let k6B : TrustedClosure.QedLeafInputs := ⟨180, 180, 0, 0, 0, 0, 0, 22, 100, 1, 2⟩
    let tcbA : BugCert.AntiGoodhartDualTcbSpec := ⟨true, true, false, true, true⟩
    let f1 : CrossPillarFibration.SixPillarFiber :=
      { osSandbox := sb1, landlockBase := [true, true, false],
        landlockLayers := [[true, false, true]], landlockReq := [true, false, false],
        landlockRoot := [47, 97], landlockPath := [47, 97, 47, 98],
        sel4 := s4a,
        pqShares := [⟨1, [3, -2], CryptoPrim.sha256IV⟩],
        pqCommits := [CryptoPrim.sha256IV], pqThreshold := 1, pqShareBound := 5, pqAggBound := 5,
        kem := kemA, crdtCounter := [2, 5, 1], pool := poolA, detritus := detA,
        cltIntrinsic := RatQ.ofInt 3, cltExtraneous := RatQ.ofInt 1,
        cltGermane := RatQ.ofInt 2, cltCap := RatQ.ofInt 7,
        socratic := socA, kernel6 := k6A, dualTcb := tcbA }
    let f2 : CrossPillarFibration.SixPillarFiber :=
      { osSandbox := sb2, landlockBase := [true, true, true],
        landlockLayers := [[true, true, false]], landlockReq := [true, false, false],
        landlockRoot := [47, 97], landlockPath := [47, 97, 47, 98],
        sel4 := s4b,
        pqShares := [⟨2, [-1, 4], CryptoPrim.sha256IV⟩],
        pqCommits := [CryptoPrim.sha256IV], pqThreshold := 1, pqShareBound := 5, pqAggBound := 5,
        kem := kemA, crdtCounter := [3, 4, 2], pool := poolB, detritus := detB,
        cltIntrinsic := RatQ.ofInt 2, cltExtraneous := RatQ.ofInt 1,
        cltGermane := RatQ.ofInt 3, cltCap := RatQ.ofInt 8,
        socratic := socB, kernel6 := k6B, dualTcb := tcbA }
    let cdGood : CrossPillarFibration.CounterexampleDetritus :=
      { clause := .fail 404, detritus := detA, commitRound := 1, revealRound := 3,
        preCommitPeek := 0, rawGain := 14, maxGain := 20 }
    let cdToxic : CrossPillarFibration.CounterexampleDetritus :=
      { cdGood with detritus := { detA with toxicFlag := true } }
    let cdPeek : CrossPillarFibration.CounterexampleDetritus :=
      { cdGood with revealRound := 1 }
    CrossPillarFibration.fiberAdmit f1 = true ∧
    CrossPillarFibration.fiberAdmit f2 = true ∧
    CrossPillarFibration.fiberAdmit (CrossPillarFibration.composeFiber f1 f2) = true ∧
    (CrossPillarFibration.composeFiber f1 f2).crdtCounter = [3, 5, 2] ∧
    CrossPillarFibration.fiberAdmit (CrossPillarFibration.composeFiber f1 { f2 with osSandbox := { sb2 with hostWrites := 1 } }) = false ∧
    CrossPillarFibration.fiberAdmit (CrossPillarFibration.composeFiber f1 { f2 with kernel6 := { k6B with smuggledCount := 1 } }) = false ∧
    VeriTapFabric.socraticRepairAdmit (CrossPillarFibration.liftCounterexampleToDrill cdGood) = true ∧
    VeriTapFabric.socraticRepairAdmit (CrossPillarFibration.liftCounterexampleToDrill cdToxic) = false ∧
    VeriTapFabric.socraticRepairAdmit (CrossPillarFibration.liftCounterexampleToDrill cdPeek) = false :=
  CrossPillarFibration.v3_mega_canon_concrete_witness

/-- info: 'ConstellationCore.CrossPillarFibration.sixPillarFiber_compose_preserves_safety' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.CrossPillarFibration.sixPillarFiber_compose_preserves_safety

/-- info: 'ConstellationCore.CrossPillarFibration.sixPillarFiber_zero_host_write' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.CrossPillarFibration.sixPillarFiber_zero_host_write

/-- info: 'ConstellationCore.CrossPillarFibration.trustedClosure_compose_zero_smuggle' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.CrossPillarFibration.trustedClosure_compose_zero_smuggle

/-- info: 'ConstellationCore.CrossPillarFibration.bugCert_union_monotone_kill' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.CrossPillarFibration.bugCert_union_monotone_kill

/-- info: 'ConstellationCore.CrossPillarFibration.detritivore_counterexample_transport_sound' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.CrossPillarFibration.detritivore_counterexample_transport_sound

/-- info: 'ConstellationCore.CrossPillarFibration.v3_mega_canon_concrete_witness' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.CrossPillarFibration.v3_mega_canon_concrete_witness

/-! ## Pillar 36: `ConstellationCore.GrandSynthesis` (`v3.0.0`, 8 Flagship Theorems) -/

example (u v : GrandSynthesis.MissionVerdict) :
    GrandSynthesis.meetVerdict u v = GrandSynthesis.meetVerdict v u :=
  GrandSynthesis.meetVerdict_comm u v

example (u v : GrandSynthesis.MissionVerdict) :
    GrandSynthesis.allAdmit (GrandSynthesis.meetVerdict u v) = true ↔
      GrandSynthesis.allAdmit u = true ∧ GrandSynthesis.allAdmit v = true :=
  GrandSynthesis.allAdmit_meet_iff u v

example (v : GrandSynthesis.MissionVerdict) :
    GrandSynthesis.allAdmit v = true ↔ GrandSynthesis.admittedCount v = 6 :=
  GrandSynthesis.allAdmit_iff_count_six v

example (u v : GrandSynthesis.MissionVerdict)
    (hle : GrandSynthesis.verdictLe u v = true) (hu : GrandSynthesis.allAdmit u = true) :
    GrandSynthesis.allAdmit v = true :=
  GrandSynthesis.verdictLe_allAdmit_mono u v hle hu

example (u v : GrandSynthesis.MissionVerdict)
    (hle : GrandSynthesis.verdictLe u v = true) :
    GrandSynthesis.admittedCount u ≤ GrandSynthesis.admittedCount v :=
  GrandSynthesis.verdictLe_admittedCount_mono u v hle

example (b : GrandSynthesis.GrandSynthesisBundle)
    (r' : VeriEpoch.RealmWasiState) (t' : ProofChainRSI.TideSandState) (f' : VeriStack.VeriFenceState) :
    let b' := { b with osRealm := r', osTide := t', osFence := f' }
    GrandSynthesis.learningMissionAdmit b' = GrandSynthesis.learningMissionAdmit b ∧
    GrandSynthesis.teachingMissionAdmit b' = GrandSynthesis.teachingMissionAdmit b ∧
    GrandSynthesis.cryptoMissionAdmit b' = GrandSynthesis.cryptoMissionAdmit b ∧
    GrandSynthesis.decentralizedMissionAdmit b' = GrandSynthesis.decentralizedMissionAdmit b ∧
    GrandSynthesis.openSourceMissionAdmit b' = GrandSynthesis.openSourceMissionAdmit b :=
  GrandSynthesis.zero_interference_os_frame b r' t' f'

example (b : GrandSynthesis.GrandSynthesisBundle)
    (h : GrandSynthesis.grandSynthesisAdmit b = true) :
    (VeriEpoch.realmWasiAdmit b.osRealm = true ∧
     ProofChainRSI.tidesandAdmit b.osTide = true ∧
     VeriStack.verifenceAdmit b.osFence = true) ∧
    (VeriEpoch.rlvrEProcessAdmit b.learnRlvr = true ∧
     ProofChainRSI.pescoAdmit b.learnPesco = true) ∧
    (VeriEpoch.teachingZpdAdmit b.teachZpd = true ∧
     ProofChainRSI.specAuditAdmit b.teachAudit = true) ∧
    (ProofLedger.spqrPqPcsAdmit b.cryptoSpqr = true ∧
     VeriStepFabric.latsecAdmit b.cryptoLatsec = true) ∧
    (VeriEpoch.c2spPeerDasAdmit b.decentC2sp = true ∧
     KeyTileFabric.rekorTileAdmit b.decentRekor = true) ∧
    (TrustedClosure.evalQedLeafGate b.ossKernel6 = true ∧
     ProofChainRSI.slsaProofAdmit b.ossSlsa = true ∧
     CertiTreeOS.tufSlsaAdmit b.ossTuf = true) :=
  GrandSynthesis.grandSynthesisAdmit_sound b h

example :
    let b := GrandSynthesis.canonicalGrandBundle
    let badOs := { b with osFence := { b.osFence with stlFenceInserted := false } }
    let badLearn := { b with learnPesco := { b.learnPesco with ring0DigestPost := 1234 } }
    let badTeach := { b with teachAudit := { b.teachAudit with revealRound := 1 } }
    let badCrypto := { b with cryptoSpqr := { b.cryptoSpqr with chunksVerified := 3 } }
    let badDecent := { b with decentRekor := { b.decentRekor with checkpointRootB := 888 } }
    let badOss := { b with ossKernel6 := { b.ossKernel6 with smuggledCount := 1 } }
    GrandSynthesis.grandSynthesisAdmit b = true ∧
    GrandSynthesis.admittedCount (GrandSynthesis.evalMissionVerdict b) = 6 ∧
    GrandSynthesis.grandSynthesisAdmit badOs = false ∧
    GrandSynthesis.admittedCount (GrandSynthesis.evalMissionVerdict badOs) = 5 ∧
    GrandSynthesis.grandSynthesisAdmit badLearn = false ∧
    GrandSynthesis.admittedCount (GrandSynthesis.evalMissionVerdict badLearn) = 5 ∧
    GrandSynthesis.grandSynthesisAdmit badTeach = false ∧
    GrandSynthesis.admittedCount (GrandSynthesis.evalMissionVerdict badTeach) = 5 ∧
    GrandSynthesis.grandSynthesisAdmit badCrypto = false ∧
    GrandSynthesis.admittedCount (GrandSynthesis.evalMissionVerdict badCrypto) = 5 ∧
    GrandSynthesis.grandSynthesisAdmit badDecent = false ∧
    GrandSynthesis.admittedCount (GrandSynthesis.evalMissionVerdict badDecent) = 5 ∧
    GrandSynthesis.grandSynthesisAdmit badOss = false ∧
    GrandSynthesis.admittedCount (GrandSynthesis.evalMissionVerdict badOss) = 5 :=
  GrandSynthesis.grand_synthesis_non_vacuous

/-- info: 'ConstellationCore.GrandSynthesis.meetVerdict_comm' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.GrandSynthesis.meetVerdict_comm

/-- info: 'ConstellationCore.GrandSynthesis.allAdmit_meet_iff' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.GrandSynthesis.allAdmit_meet_iff

/-- info: 'ConstellationCore.GrandSynthesis.allAdmit_iff_count_six' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.GrandSynthesis.allAdmit_iff_count_six

/-- info: 'ConstellationCore.GrandSynthesis.verdictLe_allAdmit_mono' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.GrandSynthesis.verdictLe_allAdmit_mono

/-- info: 'ConstellationCore.GrandSynthesis.verdictLe_admittedCount_mono' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.GrandSynthesis.verdictLe_admittedCount_mono

/-- info: 'ConstellationCore.GrandSynthesis.zero_interference_os_frame' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.GrandSynthesis.zero_interference_os_frame

/-- info: 'ConstellationCore.GrandSynthesis.grandSynthesisAdmit_sound' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.GrandSynthesis.grandSynthesisAdmit_sound

/-- info: 'ConstellationCore.GrandSynthesis.grand_synthesis_non_vacuous' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.GrandSynthesis.grand_synthesis_non_vacuous

/-! ## Pillar 37: `ConstellationCore.GrandUnification` (`v3.0.0`, 8 Flagship Theorems) -/

example (s : GrandUnification.GrandOSState) (h : GrandUnification.grandOSAdmit s = true) :
    s.effectiveCap = PeerLeadFabric.attenuateCap s.parentCap s.policyCap ∧
    s.effectiveCap.writeHost = false ∧
    s.effectiveCap.privEsc = false ∧
    CertiTreeOS.tnumValid s.tnumWidth (CertiTreeOS.tnumAdd s.tnumWidth s.tnumA s.tnumB) = true ∧
    VeriStepFabric.andBits s.ebpf.width s.ebpf.tnumV s.ebpf.tnumM = 0 ∧
    s.tidesand.activeLoad + s.tidesand.reqLoad ≤ s.tidesand.hostCap ∧
    s.tidesand.restoredDigest = s.tidesand.offloadedDigest ∧
    s.tidesand.activeLoad - s.tidesand.evictedLoad < s.tidesand.activeLoad :=
  GrandUnification.grand_os_safety s h

example (c : GrandUnification.GrandCryptoState) (h : GrandUnification.grandCryptoAdmit c = true) :
    c.treeKem.epochNext = c.treeKem.epoch + 1 ∧
    c.treeKem.regrownZombies = 0 ∧
    c.treeKem.oldKeyErased = true ∧
    c.treeKem.newSecret ≠ c.treeKem.oldSecret ∧
    KeyTileFabric.isRevokedTrans c.keyhive.revokedPeers c.keyhive.delegationEdges
      c.keyhive.revClosureFuel c.keyhive.peerId = false ∧
    c.keyhive.oldEpochKeyZeroized = true ∧
    c.keyhive.retainedOldKeys = 0 ∧
    c.gkr.chainCheck = true ∧
    (c.gkr.sOut + c.gkr.layerWireBudget) * c.gkr.securityFactor < ProofChainRSI.koalaBearExt4 ∧
    1 < c.qMod ∧
    0 < c.refreshDelta % c.qMod ∧
    c.refreshedSecret = PeerLeadFabric.refreshSecretMod c.oldSecret c.refreshDelta c.qMod :=
  GrandUnification.grand_crypto_pcs_safety c h

example (d : GrandUnification.GrandDecentralizedState)
    (h : GrandUnification.grandDecentralizedAdmit d = true) :
    1 ≤ PeerLeadFabric.honestQuorumOverlap d.q1 d.q2 d.nNodes d.fByz ∧
    (0 : Int) < PeerLeadFabric.caSurplusDet d.c00 d.c01 d.c10 d.c11 ∧
    d.merkle.prevTreeSize ≤ d.merkle.currTreeSize ∧
    ProofLedger.evalReleaseGate d.ledgerGate = .passed :=
  GrandUnification.grand_decentralized_bft_anti_echo_safety d h

example (l : GrandUnification.GrandLearningState)
    (h : GrandUnification.grandLearningAdmit l = true) :
    l.eproc.kernelReceiptOk = true ∧
    RatQ.le l.eproc.thresholdInvAlpha (CertiTreeOS.eProcessCredit l.eproc) ∧
    ProofChainRSI.saffronNextWealth l.pesco + l.pesco.alphaSpend =
      l.pesco.wealthCur + l.pesco.rejectGain ∧
    l.pesco.baseCompAccBp ≤ l.pesco.compAccBp ∧
    l.pesco.truncBp ≤ l.pesco.maxTruncBp ∧
    l.rlvr.mutantKilled = true ∧
    l.rlvr.kernel6Clean = true ∧
    l.rlvr.scale * l.rlvr.invAlpha ≤ VeriEpoch.rlvrWealthNext l.rlvr :=
  GrandUnification.grand_learning_eprocess_pesco_safety l h

example (t : GrandUnification.GrandTeachingState)
    (h : GrandUnification.grandTeachingAdmit t = true) :
    t.fading.expertS10 < t.fading.noviceS10 ∧
    CertiTreeOS.cltTransfer1000 t.fading.noviceE10 0 <
      CertiTreeOS.cltTransfer1000 t.fading.noviceE10 t.fading.noviceS10 ∧
    CertiTreeOS.cltTransfer1000 t.fading.expertE10 10 <
      CertiTreeOS.cltTransfer1000 t.fading.expertE10 t.fading.expertS10 ∧
    t.audit.commitRound < t.audit.revealRound ∧
    t.audit.mutantCaught = true ∧
    t.audit.smuggledCount = 0 ∧
    ProofChainRSI.specAuditMasteryGain t.audit ≤ t.audit.maxGain ∧
    VeriEpoch.missingPrereqMask t.zpd = 0 ∧
    t.zpd.mutantRepaired = true ∧
    t.zpd.answerNotLeaked = true ∧
    (0 : Int) < PeerLeadFabric.caSurplusDet t.c00 t.c01 t.c10 t.c11 :=
  GrandUnification.grand_teaching_sweller_pltl_safety t h

example (o : GrandUnification.GrandOpenSourceState)
    (h : GrandUnification.grandOpenSourceAdmit o = true) :
    o.tufSlsa.prevVersion < o.tufSlsa.newVersion ∧
    o.tufSlsa.nowTs < o.tufSlsa.expiresTs ∧
    o.tufSlsa.tier1Loc * 20 ≤ o.tufSlsa.totalExVendorLoc ∧
    o.slsa.tier1Loc * 20 ≤ o.slsa.projLoc ∧
    o.kernel6.smuggledCount = 0 ∧
    o.kernel6.forbiddenAxioms = 0 ∧
    o.kernel6.axiomStubs = 0 ∧
    o.execLedger.unpermittedImplementedBy = 0 ∧
    o.execLedger.unpermittedExtern = 0 ∧
    o.execLedger.unpermittedUnsafe = 0 ∧
    o.execLedger.unpermittedPartial = 0 ∧
    o.execLedger.unpermittedInitialize = 0 :=
  GrandUnification.grand_opensource_tuf_kernel6_safety o h

example (b : GrandUnification.GrandSixPillarBundle)
    (h : GrandUnification.grandSixPillarAdmit b = true) :
    (b.os.effectiveCap.writeHost = false ∧ b.os.effectiveCap.privEsc = false ∧
     CertiTreeOS.tnumValid b.os.tnumWidth
       (CertiTreeOS.tnumAdd b.os.tnumWidth b.os.tnumA b.os.tnumB) = true ∧
     b.os.tidesand.activeLoad + b.os.tidesand.reqLoad ≤ b.os.tidesand.hostCap) ∧
    (b.crypto.treeKem.regrownZombies = 0 ∧
     KeyTileFabric.isRevokedTrans b.crypto.keyhive.revokedPeers b.crypto.keyhive.delegationEdges
       b.crypto.keyhive.revClosureFuel b.crypto.keyhive.peerId = false ∧
     (b.crypto.gkr.sOut + b.crypto.gkr.layerWireBudget) * b.crypto.gkr.securityFactor <
       ProofChainRSI.koalaBearExt4 ∧
     b.crypto.refreshedSecret =
       PeerLeadFabric.refreshSecretMod b.crypto.oldSecret b.crypto.refreshDelta b.crypto.qMod) ∧
    (1 ≤ PeerLeadFabric.honestQuorumOverlap b.decentralized.q1 b.decentralized.q2
       b.decentralized.nNodes b.decentralized.fByz ∧
     (0 : Int) < PeerLeadFabric.caSurplusDet b.decentralized.c00 b.decentralized.c01
       b.decentralized.c10 b.decentralized.c11 ∧
     ProofLedger.evalReleaseGate b.decentralized.ledgerGate = .passed) ∧
    (b.learning.eproc.kernelReceiptOk = true ∧
     ProofChainRSI.saffronNextWealth b.learning.pesco + b.learning.pesco.alphaSpend =
       b.learning.pesco.wealthCur + b.learning.pesco.rejectGain ∧
     b.learning.rlvr.mutantKilled = true) ∧
    (b.teaching.fading.expertS10 < b.teaching.fading.noviceS10 ∧
     b.teaching.audit.commitRound < b.teaching.audit.revealRound ∧
     b.teaching.zpd.answerNotLeaked = true ∧
     (0 : Int) < PeerLeadFabric.caSurplusDet b.teaching.c00 b.teaching.c01
       b.teaching.c10 b.teaching.c11) ∧
    (b.openSource.tufSlsa.prevVersion < b.openSource.tufSlsa.newVersion ∧
     b.openSource.tufSlsa.tier1Loc * 20 ≤ b.openSource.tufSlsa.totalExVendorLoc ∧
     b.openSource.kernel6.smuggledCount = 0 ∧
     b.openSource.kernel6.forbiddenAxioms = 0 ∧
     b.openSource.execLedger.unpermittedImplementedBy = 0) :=
  GrandUnification.grand_six_pillar_unified_admission_sound b h

example :
    GrandUnification.grandSixPillarAdmit GrandUnification.canonicalGrandBundle = true ∧
    GrandUnification.grandSixPillarAdmit { GrandUnification.canonicalGrandBundle with
      os := { GrandUnification.canonicalGrandOS with
        effectiveCap := { GrandUnification.canonicalGrandOS.effectiveCap with writeHost := true } } } = false ∧
    GrandUnification.grandSixPillarAdmit { GrandUnification.canonicalGrandBundle with
      crypto := { GrandUnification.canonicalGrandCrypto with
        treeKem := { GrandUnification.canonicalGrandCrypto.treeKem with regrownZombies := 1 } } } = false ∧
    GrandUnification.grandSixPillarAdmit { GrandUnification.canonicalGrandBundle with
      decentralized := { GrandUnification.canonicalGrandDecentralized with c00 := 0, c01 := 0 } } = false ∧
    GrandUnification.grandSixPillarAdmit { GrandUnification.canonicalGrandBundle with
      learning := { GrandUnification.canonicalGrandLearning with
        rlvr := { GrandUnification.canonicalGrandLearning.rlvr with mutantKilled := false } } } = false ∧
    GrandUnification.grandSixPillarAdmit { GrandUnification.canonicalGrandBundle with
      teaching := { GrandUnification.canonicalGrandTeaching with
        fading := { GrandUnification.canonicalGrandTeaching.fading with expertS10 := 10 } } } = false ∧
    GrandUnification.grandSixPillarAdmit { GrandUnification.canonicalGrandBundle with
      openSource := { GrandUnification.canonicalGrandOpenSource with
        kernel6 := ⟨300, 300, 0, 0, 0, 0, 1, 12, 100, 1, 1⟩ } } = false :=
  GrandUnification.grand_unification_concrete_witness

/-- info: 'ConstellationCore.GrandUnification.grand_os_safety' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.GrandUnification.grand_os_safety

/-- info: 'ConstellationCore.GrandUnification.grand_crypto_pcs_safety' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.GrandUnification.grand_crypto_pcs_safety

/-- info: 'ConstellationCore.GrandUnification.grand_decentralized_bft_anti_echo_safety' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.GrandUnification.grand_decentralized_bft_anti_echo_safety

/-- info: 'ConstellationCore.GrandUnification.grand_learning_eprocess_pesco_safety' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.GrandUnification.grand_learning_eprocess_pesco_safety

/-- info: 'ConstellationCore.GrandUnification.grand_teaching_sweller_pltl_safety' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.GrandUnification.grand_teaching_sweller_pltl_safety

/-- info: 'ConstellationCore.GrandUnification.grand_opensource_tuf_kernel6_safety' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.GrandUnification.grand_opensource_tuf_kernel6_safety

/-- info: 'ConstellationCore.GrandUnification.grand_six_pillar_unified_admission_sound' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.GrandUnification.grand_six_pillar_unified_admission_sound

/-- info: 'ConstellationCore.GrandUnification.grand_unification_concrete_witness' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.GrandUnification.grand_unification_concrete_witness

-- ============================================================================
-- Pillar 47: ConstellationCore.VeriWorldControl (10 Flagship Pins)
-- ============================================================================

example (cap allow i : Nat) (hBit : VeriWorldControl.bitAt (VeriWorldControl.bitAnd16 cap allow) i = true) :
    VeriWorldControl.bitAt cap i = true :=
  VeriWorldControl.os_cap_attenuation_no_bit_escalation cap allow i hBit

example (st : VeriWorldControl.OsCapState) (allowMask reqMask : Nat) (hExh : st.maxRetries ≤ st.denials + 1) :
    VeriWorldControl.canExecuteSideEffect (VeriWorldControl.applyCapRewrite st allowMask true) reqMask = false :=
  VeriWorldControl.os_rewrite_exhaustion_blocks_side_effect st allowMask reqMask hExh

example (st : VeriWorldControl.PqPcsState) (msgEpoch : Nat)
    (hQ : st.dhCompromisedByQuantum = true) (hS : st.priorStateStolen = true)
    (hA : st.advKnowsKey = true) (hAdmit : VeriWorldControl.pqPcsTransitionAdmit st msgEpoch = true) :
    (VeriWorldControl.advanceChunkedKemRatchet st msgEpoch).advKnowsKey = false ∧
    (VeriWorldControl.advanceChunkedKemRatchet st msgEpoch).priorStateStolen = false ∧
    (VeriWorldControl.advanceChunkedKemRatchet st msgEpoch).epoch = st.epoch + 1 :=
  VeriWorldControl.pq_pcs_heals_after_quantum_compromise st msgEpoch hQ hS hA hAdmit

example (n f q1 q2 : Nat) (hN : n = 3 * f + 1) (hQ1 : 2 * f + 1 ≤ q1) (hQ2 : 2 * f + 1 ≤ q2) :
    1 ≤ VeriWorldControl.honestQuorumOverlap n f q1 q2 :=
  VeriWorldControl.bft_witness_quorum_honest_intersection n f q1 q2 hN hQ1 hQ2

example (st1 st2 : VeriWorldControl.PqcTLogState)
    (h1 : VeriWorldControl.pqcTLogAdmit st1 = true) (h2 : VeriWorldControl.pqcTLogAdmit st2 = true)
    (hSameF : st1.maxByzantine = st2.maxByzantine) :
    1 ≤ VeriWorldControl.honestQuorumOverlap st1.validatorCount st1.maxByzantine st1.witnessCount st2.witnessCount :=
  VeriWorldControl.pqc_tlog_two_quorums_share_honest_witness st1 st2 h1 h2 hSameF

example (st : VeriWorldControl.ClsRsiState) (h : VeriWorldControl.clsRsiDualAdmit st = true) :
    st.wakeRegressions < st.wakeFixes ∧
    st.mdlAfter + st.penaltyAfter < st.mdlBefore + st.penaltyBefore ∧
    st.anchorBefore ≤ st.anchorAfter ∧
    0 < st.anchorBefore :=
  VeriWorldControl.cls_rsi_dual_admit_sound st h

example (st : VeriWorldControl.WorldModelTutorState) (h : VeriWorldControl.worldModelTutorAdmit st = true) :
    st.errorMeasureAfter + 1 ≤ st.errorMeasureBefore ∧
    VeriWorldControl.stepWorldModelBudget st + 1 = st.stepsRemaining ∧
    2 ≤ st.fullProofLevel :=
  VeriWorldControl.world_model_tutor_strict_progress st h

example (art : VeriWorldControl.OssC3AArtifact) (h : VeriWorldControl.ossC3AAdmit art = true) :
    0 < art.buildHashA ∧ art.buildHashA = art.buildHashB ∧
    art.sorryCount = 0 ∧ art.customAxiomCount = 0 ∧
    art.nativeDecideCount = 0 ∧ art.comparatorPinned = true :=
  VeriWorldControl.oss_c3a_admit_sound art h

example (b : VeriWorldControl.VeriWorldBundle) (h : VeriWorldControl.veriWorldControlAdmit b = true) :
    (b.os.halted = false ∧ b.os.dirtyCaps = 0 ∧ b.os.liveRoot = b.os.cleanRoot) ∧
    ((VeriWorldControl.advanceChunkedKemRatchet b.crypto b.msgEpoch).advKnowsKey = false ∧
      (VeriWorldControl.advanceChunkedKemRatchet b.crypto b.msgEpoch).epoch = b.crypto.epoch + 1) ∧
    (b.decent.leafDigestBytes = 32 ∧ b.decent.leafDigestBytes < b.decent.pqcSigBytes ∧
      b.decent.duplicateWitnesses = 0 ∧
      1 ≤ VeriWorldControl.honestQuorumOverlap b.decent.validatorCount b.decent.maxByzantine
        b.decent.witnessCount b.decent.witnessCount) ∧
    (b.learning.wakeRegressions < b.learning.wakeFixes ∧
      b.learning.mdlAfter + b.learning.penaltyAfter < b.learning.mdlBefore + b.learning.penaltyBefore ∧
      b.learning.anchorBefore ≤ b.learning.anchorAfter) ∧
    (b.teaching.errorMeasureAfter < b.teaching.errorMeasureBefore ∧
      b.teaching.hintLevel < b.teaching.fullProofLevel ∧
      b.teaching.answerLeaked = false) ∧
    (0 < b.oss.buildHashA ∧ b.oss.buildHashA = b.oss.buildHashB ∧
      b.oss.sorryCount = 0 ∧ b.oss.customAxiomCount = 0 ∧ b.oss.nativeDecideCount = 0) :=
  VeriWorldControl.veriWorldControl_six_pillar_sound b h

example (b : VeriWorldControl.VeriWorldBundle)
    (inp : TrustedClosure.QedLeafInputs)
    (env : List TrustedClosure.DeclNode)
    (roots : List Nat) (fuel : Nat) (f : Nat → List Nat)
    (hAdmit : VeriWorldControl.veriWorldTrustedClosureAdmit b inp = true)
    (hClosZero : TrustedClosure.countSmuggled env false (TrustedClosure.stmtClosure env roots fuel) = 0) :
    (b.os.halted = false ∧ b.os.dirtyCaps = 0 ∧ b.os.liveRoot = b.os.cleanRoot) ∧
    ((VeriWorldControl.advanceChunkedKemRatchet b.crypto b.msgEpoch).advKnowsKey = false ∧
      (VeriWorldControl.advanceChunkedKemRatchet b.crypto b.msgEpoch).epoch = b.crypto.epoch + 1) ∧
    (b.decent.leafDigestBytes = 32 ∧ b.decent.duplicateWitnesses = 0) ∧
    (b.learning.wakeRegressions < b.learning.wakeFixes ∧
      b.learning.anchorBefore ≤ b.learning.anchorAfter) ∧
    (b.teaching.errorMeasureAfter < b.teaching.errorMeasureBefore ∧
      b.teaching.answerLeaked = false) ∧
    (b.oss.buildHashA = b.oss.buildHashB ∧ b.oss.sorryCount = 0 ∧
      b.oss.customAxiomCount = 0 ∧ b.oss.nativeDecideCount = 0) ∧
    (inp.smuggledCount = 0 ∧ inp.axiomStubs = 0 ∧
      inp.incompleteCount = 0 ∧ inp.forbiddenAxioms = 0) ∧
    (TrustedClosure.countSmuggled (TrustedClosure.replaceProofDeps f env) false
        (TrustedClosure.stmtClosure (TrustedClosure.replaceProofDeps f env) roots fuel) = 0 ∧
      ∀ id, TrustedClosure.memNat id (TrustedClosure.stmtClosure env roots fuel) = true →
        TrustedClosure.isTrustedStratum false (TrustedClosure.lookupStratum env id) = true) :=
  VeriWorldControl.veriWorld_trustedClosure_composition_sound b inp env roots fuel f hAdmit hClosZero

/-- info: 'ConstellationCore.VeriWorldControl.os_cap_attenuation_no_bit_escalation' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.VeriWorldControl.os_cap_attenuation_no_bit_escalation

/-- info: 'ConstellationCore.VeriWorldControl.os_rewrite_exhaustion_blocks_side_effect' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.VeriWorldControl.os_rewrite_exhaustion_blocks_side_effect

/-- info: 'ConstellationCore.VeriWorldControl.pq_pcs_heals_after_quantum_compromise' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.VeriWorldControl.pq_pcs_heals_after_quantum_compromise

/-- info: 'ConstellationCore.VeriWorldControl.bft_witness_quorum_honest_intersection' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.VeriWorldControl.bft_witness_quorum_honest_intersection

/-- info: 'ConstellationCore.VeriWorldControl.pqc_tlog_two_quorums_share_honest_witness' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.VeriWorldControl.pqc_tlog_two_quorums_share_honest_witness

/-- info: 'ConstellationCore.VeriWorldControl.cls_rsi_dual_admit_sound' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.VeriWorldControl.cls_rsi_dual_admit_sound

/-- info: 'ConstellationCore.VeriWorldControl.world_model_tutor_strict_progress' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.VeriWorldControl.world_model_tutor_strict_progress

/-- info: 'ConstellationCore.VeriWorldControl.oss_c3a_admit_sound' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.VeriWorldControl.oss_c3a_admit_sound

/-- info: 'ConstellationCore.VeriWorldControl.veriWorldControl_six_pillar_sound' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.VeriWorldControl.veriWorldControl_six_pillar_sound

/-- info: 'ConstellationCore.VeriWorldControl.veriWorld_trustedClosure_composition_sound' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.VeriWorldControl.veriWorld_trustedClosure_composition_sound

/-! ## Pillar 48: `ConstellationCore.ByteProofVM` (`v3.0.0`, 8 Flagship Theorems) -/

example (cfg : ByteProofVM.VmConfig) (code : List ByteProofVM.Instr)
    (hval : ByteProofVM.validateCode cfg code = true) :
    let stFinal := ByteProofVM.execFuel cfg code cfg.fuel (ByteProofVM.initVmState cfg)
    stFinal.trapped = false ∧
    (∀ c, c ∈ stFinal.capLog → ByteProofVM.capSubset c cfg.grantedCaps = true) ∧
    stFinal.memWords.length = cfg.memBytes / 4 :=
  ByteProofVM.byteProofVM_validated_exec_safe cfg code hval

example (cfg : ByteProofVM.VmConfig) (code : List ByteProofVM.Instr) (fuel : Nat)
    (hval : ByteProofVM.validateCode cfg code = true) (hf : code.length < fuel) :
    (ByteProofVM.execFuel cfg code fuel (ByteProofVM.initVmState cfg)).halted = true :=
  ByteProofVM.execFuel_halts_within_code_len cfg code fuel hval hf

example (w1 w2 : ByteProofVM.FoAeadWitness)
    (h1 : ByteProofVM.foAeadAdmit w1 = true) (h2 : ByteProofVM.foAeadAdmit w2 = true) :
    w1.obsStatusCode = w2.obsStatusCode :=
  ByteProofVM.foAeadAdmit_zero_cca2_oracle w1 w2 h1 h2

example (r : ByteProofVM.BisectRound)
    (h : ByteProofVM.bisectAdmit r = true) (hgt : 1 < r.hiStep - r.loStep) :
    r.nextLo < r.nextHi ∧
    r.nextHi - r.nextLo < r.hiStep - r.loStep ∧
    r.nextHi - r.nextLo ≤ (r.hiStep - r.loStep + 1) / 2 ∧
    ByteProofVM.bisectNextLoAgree r = true ∧
    ByteProofVM.bisectNextHiAgree r = false :=
  ByteProofVM.bisectAdmit_strict_shrink_and_invariant r h hgt

example (sys : List ByteProofVM.LinearIneq) (dualY : List Nat) (nVars : Nat)
    (hcert : ByteProofVM.checkFarkasCert sys dualY nVars = true) :
    ∀ x : List Int, x.length = nVars → ByteProofVM.allIneqsHold sys x → False :=
  ByteProofVM.checkFarkasCert_unsat_sound sys dualY nVars hcert

example (m : ByteProofVM.MasteryGateState)
    (hf : m.farkasCertOk = false) (hm : m.mutantCaught = false) :
    ByteProofVM.masteryAward m = 0 :=
  ByteProofVM.masteryAward_zero_without_cert_or_mutant m hf hm

example (b : ByteProofVM.ByteProofBundle) (h : ByteProofVM.byteProofBundleAdmit b = true) :
    let stFinal := ByteProofVM.execFuel b.cfg b.code b.cfg.fuel (ByteProofVM.initVmState b.cfg)
    (stFinal.trapped = false ∧
      (∀ c, c ∈ stFinal.capLog → ByteProofVM.capSubset c b.cfg.grantedCaps = true) ∧
      stFinal.memWords.length = b.cfg.memBytes / 4) ∧
    (b.foAead.obsStatusCode = 0 ∧
      b.foAead.selectedKey = ByteProofVM.foSelectKey b.foAead.reencMatch b.foAead.kGood b.foAead.kBar ∧
      b.foAead.nonceDistinct = true ∧ b.foAead.aadBound = true ∧ b.foAead.poly1305TagOk = true) ∧
    (b.bisect.loStep < b.bisect.hiStep ∧ b.bisect.loAgree = true ∧ b.bisect.hiAgree = false) ∧
    (∀ x : List Int, x.length = b.nVars → ByteProofVM.allIneqsHold b.sys x → False) ∧
    ((b.mastery.farkasCertOk = true ∨ b.mastery.mutantCaught = true) ∧
      0 < ByteProofVM.masteryAward b.mastery ∧ ByteProofVM.masteryAward b.mastery ≤ b.mastery.maxCredit) ∧
    (b.kernel6.smuggledCount = 0 ∧ b.kernel6.forbiddenAxioms = 0 ∧ b.kernel6.axiomStubs = 0) :=
  ByteProofVM.byteProofVM_end_to_end_verified_sound b h

example :
    let cfg : ByteProofVM.VmConfig := { memBytes := 64, grantedCaps := 7, fuel := 16 }
    let prog : List ByteProofVM.Instr :=
      [.push 10, .push 32, .add, .store32 0, .load32 0, .capCall 5, .halt]
    let foValid : ByteProofVM.FoAeadWitness :=
      { reencMatch := true, kGood := 9001, kBar := 4004, selectedKey := 9001,
        obsStatusCode := 0, nonceDistinct := true, aadBound := true, poly1305TagOk := true }
    let bis : ByteProofVM.BisectRound :=
      { loStep := 0, hiStep := 16, midStep := 8, loAgree := true, hiAgree := false,
        midAgree := true, nextLo := 8, nextHi := 16, singleStepOk := false }
    let sys : List ByteProofVM.LinearIneq :=
      [{ coeffs := [1, 1], rhs := 3 }, { coeffs := [-1, -1], rhs := -4 }]
    let mas : ByteProofVM.MasteryGateState :=
      { farkasCertOk := true, mutantCaught := true, proposedCredit := 15, maxCredit := 20 }
    let k6 : TrustedClosure.QedLeafInputs :=
      ⟨37, 37, 0, 0, 0, 0, 0, 12, 100, 1, 1⟩
    let bundle : ByteProofVM.ByteProofBundle :=
      { cfg := cfg, code := prog, foAead := foValid, bisect := bis,
        sys := sys, dualY := [1, 1], nVars := 2, mastery := mas, kernel6 := k6 }
    let stFinal := ByteProofVM.execFuel cfg prog cfg.fuel (ByteProofVM.initVmState cfg)
    ByteProofVM.byteProofBundleAdmit bundle = true ∧
    stFinal.halted = true ∧
    stFinal.trapped = false ∧
    stFinal.stack = [42] ∧
    stFinal.capLog = [5] ∧
    ByteProofVM.byteProofBundleAdmit { bundle with code := [.push 7, .store32 64, .halt] } = false ∧
    ByteProofVM.byteProofBundleAdmit { bundle with code := [.capCall 8, .halt] } = false ∧
    ByteProofVM.byteProofBundleAdmit { bundle with foAead := { foValid with obsStatusCode := 1 } } = false ∧
    ByteProofVM.byteProofBundleAdmit { bundle with foAead := { foValid with poly1305TagOk := false } } = false ∧
    ByteProofVM.byteProofBundleAdmit { bundle with dualY := [0, 0] } = false ∧
    ByteProofVM.byteProofBundleAdmit { bundle with mastery := { mas with farkasCertOk := false, mutantCaught := false } } = false :=
  ByteProofVM.byteProofVM_concrete_witness

/-- info: 'ConstellationCore.ByteProofVM.byteProofVM_validated_exec_safe' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.ByteProofVM.byteProofVM_validated_exec_safe

/-- info: 'ConstellationCore.ByteProofVM.execFuel_halts_within_code_len' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.ByteProofVM.execFuel_halts_within_code_len

/-- info: 'ConstellationCore.ByteProofVM.foAeadAdmit_zero_cca2_oracle' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.ByteProofVM.foAeadAdmit_zero_cca2_oracle

/-- info: 'ConstellationCore.ByteProofVM.bisectAdmit_strict_shrink_and_invariant' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.ByteProofVM.bisectAdmit_strict_shrink_and_invariant

/-- info: 'ConstellationCore.ByteProofVM.checkFarkasCert_unsat_sound' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.ByteProofVM.checkFarkasCert_unsat_sound

/-- info: 'ConstellationCore.ByteProofVM.masteryAward_zero_without_cert_or_mutant' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.ByteProofVM.masteryAward_zero_without_cert_or_mutant

/-- info: 'ConstellationCore.ByteProofVM.byteProofVM_end_to_end_verified_sound' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.ByteProofVM.byteProofVM_end_to_end_verified_sound

/-- info: 'ConstellationCore.ByteProofVM.byteProofVM_concrete_witness' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.ByteProofVM.byteProofVM_concrete_witness

/-! ## Pillar 49: `ConstellationCore.CertKernelMPC` (`v3.2.0`, 15 Flagship Theorems) -/

example (a b : Nat) : CertKernelMPC.andBits a b = CertKernelMPC.andBits b a :=
  CertKernelMPC.andBits_comm a b

example (mfdAllowSealing : Bool) (sealMask payloadLen maxLen : Nat)
    (h : CertKernelMPC.memfdCodePageAdmit mfdAllowSealing sealMask payloadLen maxLen = true) :
    CertKernelMPC.memfdWritePermitted sealMask = false ∧
    CertKernelMPC.memfdResizePermitted sealMask = false ∧
    CertKernelMPC.memfdResealPermitted sealMask = false :=
  CertKernelMPC.memfdCodePageAdmit_implies_immutable mfdAllowSealing sealMask payloadLen maxLen h

example (nodes : List CertKernelMPC.CdtNode) (targetId : Nat) :
    CertKernelMPC.cdtNoDanglingAliases (CertKernelMPC.cdtRevoke nodes targetId) targetId = true :=
  CertKernelMPC.cdtRevoke_zero_dangling nodes targetId

example (parent a b : CertKernelMPC.FrameRange)
    (hvalid : CertKernelMPC.retypeSplitValid parent a b = true) :
    a.size + b.size ≤ parent.size :=
  CertKernelMPC.retypeSplitValid_frame_conservation parent a b hvalid

example : CertKernelMPC.powMod CertKernelMPC.M61_LUCAS_ROOT (CertKernelMPC.M61 - 1) CertKernelMPC.M61 = 1 ∧
    CertKernelMPC.M61_TOTIENT_PRIMES.all
      (fun q => CertKernelMPC.powMod CertKernelMPC.M61_LUCAS_ROOT ((CertKernelMPC.M61 - 1) / q) CertKernelMPC.M61 != 1) = true :=
  CertKernelMPC.m61_lucas_witness_valid

example (secret partialSum : Nat) (hsec : secret < CertKernelMPC.M61) :
    CertKernelMPC.modAdd CertKernelMPC.M61 (partialSum % CertKernelMPC.M61)
      (CertKernelMPC.closingShare CertKernelMPC.M61 secret partialSum) = secret :=
  CertKernelMPC.spdz_privacy_bijection_m61 secret partialSum hsec

example (a b c x y : Nat) (hc : c % CertKernelMPC.M61 = (a * b) % CertKernelMPC.M61) :
    CertKernelMPC.beaverEvalMod CertKernelMPC.M61 a b c x y = (x * y) % CertKernelMPC.M61 :=
  CertKernelMPC.beaver_triple_m61_sound a b c x y hc

example (p alpha alphaInv x delta : Nat)
    (hp : 1 < p) (hunit : (alpha * alphaInv) % p = 1)
    (hdelta_pos : 0 < delta) (hdelta_lt : delta < p) :
    (alpha * ((x + delta) % p)) % p ≠ (alpha * x) % p :=
  CertKernelMPC.spdz_mac_forgery_detected p alpha alphaInv x delta hp hunit hdelta_pos hdelta_lt

example (trueVal altBid wOtherOut wOtherIn : Nat) (hle : wOtherIn ≤ wOtherOut) :
    CertKernelMPC.vcgUtilityInt trueVal altBid wOtherOut wOtherIn ≤
    CertKernelMPC.vcgUtilityInt trueVal trueVal wOtherOut wOtherIn :=
  CertKernelMPC.vcg_clarke_pivot_dsic trueVal altBid wOtherOut wOtherIn hle

example (bond bribe pNum pDen : Nat) (hsafe : CertKernelMPC.escrowBondSafe bond bribe pNum pDen = true) :
    CertKernelMPC.escrowDishonestNetScaled bond bribe pNum pDen < 0 :=
  CertKernelMPC.escrow_unique_honest_equilibrium bond bribe pNum pDen hsafe

example (goalsFinal : Nat) (kernelVerified : Bool)
    (h : CertKernelMPC.worldModelAdmitProof goalsFinal kernelVerified = true) :
    kernelVerified = true ∧ goalsFinal = 0 :=
  CertKernelMPC.worldModelAdmitProof_kernel_barrier goalsFinal kernelVerified h

example (eNum eDen alphaNum alphaDen : Nat)
    (h : CertKernelMPC.villeRejectAdmit eNum eDen alphaNum alphaDen = true) :
    eDen ≤ eNum :=
  CertKernelMPC.ville_evalue_optional_stopping_sound eNum eDen alphaNum alphaDen h

example (m : CertKernelMPC.MasteryClaim) (h : CertKernelMPC.theoremGraphMasteryAdmit m = true) :
    CertKernelMPC.dagEdgesAcyclic m.edges = true ∧
    m.prereqsDone = m.prereqsTotal ∧
    m.cexMutantCaught = true ∧
    m.proofKernelVerified = true :=
  CertKernelMPC.theoremGraphMastery_requires_prereqs_and_dag m h

example (inp : CertKernelMPC.QedLeafInput) :
    CertKernelMPC.qedLeafDecide { inp with advisorPassed := true } =
    CertKernelMPC.qedLeafDecide { inp with advisorPassed := false } :=
  CertKernelMPC.qedLeaf_advisor_non_interference inp

example (b : CertKernelMPC.SixPillarBundle) (h : CertKernelMPC.sixPillarGate b = true) :
    CertKernelMPC.memfdWritePermitted b.os.sealMask = false ∧
    CertKernelMPC.memfdResizePermitted b.os.sealMask = false ∧
    CertKernelMPC.memfdResealPermitted b.os.sealMask = false ∧
    b.os.childFrameA.size + b.os.childFrameB.size ≤ b.os.parentFrame.size ∧
    CertKernelMPC.cdtNoDanglingAliases (CertKernelMPC.cdtRevoke b.os.cdtNodes b.os.revokeTarget) b.os.revokeTarget = true ∧
    CertKernelMPC.m61LucasCertOk = true ∧
    b.crypto.pqValid = true ∧
    b.crypto.classicalValid = true ∧
    b.crypto.pqTranscriptHash = b.crypto.classicalTranscriptHash ∧
    0 ≤ CertKernelMPC.vcgUtilityInt b.decent.trueVal b.decent.trueVal b.decent.wOtherOut b.decent.wOtherIn ∧
    CertKernelMPC.escrowDishonestNetScaled b.decent.bond b.decent.bribe b.decent.pNum b.decent.pDen < 0 ∧
    b.learning.goalsAfter < b.learning.goalsBefore ∧
    b.learning.proofKernelVerified = true ∧
    b.learning.goalsFinal = 0 ∧
    b.learning.eDen ≤ b.learning.eNum ∧
    b.teaching.cexMutantCaught = true ∧
    b.teaching.prereqsDone = b.teaching.prereqsTotal ∧
    CertKernelMPC.qedLeafDecide { b.qedLeaf with advisorPassed := true } = CertKernelMPC.GateOutcome.passed ∧
    CertKernelMPC.qedLeafDecide { b.qedLeaf with advisorPassed := false } = CertKernelMPC.GateOutcome.passed :=
  CertKernelMPC.certkernel_mpc_six_pillar_sound b h

/-- info: 'ConstellationCore.CertKernelMPC.andBits_comm' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.CertKernelMPC.andBits_comm

/-- info: 'ConstellationCore.CertKernelMPC.memfdCodePageAdmit_implies_immutable' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.CertKernelMPC.memfdCodePageAdmit_implies_immutable

/-- info: 'ConstellationCore.CertKernelMPC.cdtRevoke_zero_dangling' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.CertKernelMPC.cdtRevoke_zero_dangling

/-- info: 'ConstellationCore.CertKernelMPC.retypeSplitValid_frame_conservation' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.CertKernelMPC.retypeSplitValid_frame_conservation

/-- info: 'ConstellationCore.CertKernelMPC.m61_lucas_witness_valid' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.CertKernelMPC.m61_lucas_witness_valid

/-- info: 'ConstellationCore.CertKernelMPC.spdz_privacy_bijection_m61' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.CertKernelMPC.spdz_privacy_bijection_m61

/-- info: 'ConstellationCore.CertKernelMPC.beaver_triple_m61_sound' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.CertKernelMPC.beaver_triple_m61_sound

/-- info: 'ConstellationCore.CertKernelMPC.spdz_mac_forgery_detected' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.CertKernelMPC.spdz_mac_forgery_detected

/-- info: 'ConstellationCore.CertKernelMPC.vcg_clarke_pivot_dsic' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.CertKernelMPC.vcg_clarke_pivot_dsic

/-- info: 'ConstellationCore.CertKernelMPC.escrow_unique_honest_equilibrium' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.CertKernelMPC.escrow_unique_honest_equilibrium

/-- info: 'ConstellationCore.CertKernelMPC.worldModelAdmitProof_kernel_barrier' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.CertKernelMPC.worldModelAdmitProof_kernel_barrier

/-- info: 'ConstellationCore.CertKernelMPC.ville_evalue_optional_stopping_sound' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.CertKernelMPC.ville_evalue_optional_stopping_sound

/-- info: 'ConstellationCore.CertKernelMPC.theoremGraphMastery_requires_prereqs_and_dag' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.CertKernelMPC.theoremGraphMastery_requires_prereqs_and_dag

/-- info: 'ConstellationCore.CertKernelMPC.qedLeaf_advisor_non_interference' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.CertKernelMPC.qedLeaf_advisor_non_interference

/-- info: 'ConstellationCore.CertKernelMPC.certkernel_mpc_six_pillar_sound' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.CertKernelMPC.certkernel_mpc_six_pillar_sound

/-! ## Pillar 50: `ConstellationCore.CoopPoolReciprocity` (`v4.0.0`, 12 Flagship Theorems) -/

example (k work overhead : Nat) (hk : 1 ≤ k) :
    work + k * overhead < k * work ↔ k * overhead < (k - 1) * work :=
  CoopPoolReciprocity.coopPool_solo_dominance_breakeven k work overhead hk

example :
    CoopPoolReciprocity.coopPoolBeatsSolo 4 100 75 = false ∧
    CoopPoolReciprocity.coopPoolBeatsSolo 4 100 74 = true :=
  CoopPoolReciprocity.coopPool_breakeven_failure_counterexample

example (r w1 w2 d : Nat) :
    (r * w1) / d + (r * w2) / d ≤ (r * (w1 + w2)) / d :=
  CoopPoolReciprocity.sybil_split_no_credit_amplification r w1 w2 d

example (r d : Nat) (ws : List Nat) :
    CoopPoolReciprocity.sybilSplitCredit r d ws ≤
      (r * CoopPoolReciprocity.sumWeights ws) / d :=
  CoopPoolReciprocity.sybil_split_nway_foldl_no_amplification r d ws

example (r1 r2 : CoopPoolReciprocity.ProofReceipt)
    (hk : r1.kernelVerified = r2.kernelVerified)
    (ha : r1.axiomsClean = r2.axiomsClean)
    (ht : r1.taskDigest = r2.taskDigest)
    (hv : r1.verifiedDigest = r2.verifiedDigest)
    (hb : r1.baseCredit = r2.baseCredit) :
    CoopPoolReciprocity.receiptCredit r1 = CoopPoolReciprocity.receiptCredit r2 :=
  CoopPoolReciprocity.receiptCredit_advisor_non_interference r1 r2 hk ha ht hv hb

example (rcpt : CoopPoolReciprocity.ProofReceipt) (h : rcpt.kernelVerified = false) :
    CoopPoolReciprocity.receiptCredit rcpt = 0 :=
  CoopPoolReciprocity.receiptCredit_zero_on_unverified rcpt h

example (rcpt : CoopPoolReciprocity.ProofReceipt) (h : rcpt.taskDigest ≠ rcpt.verifiedDigest) :
    CoopPoolReciprocity.receiptCredit rcpt = 0 :=
  CoopPoolReciprocity.receiptCredit_zero_on_digest_mismatch rcpt h

example (s1 s2 : CoopPoolReciprocity.Kernel7AuditState)
    (h1 : s1.phase1PreImportPassed = s2.phase1PreImportPassed)
    (h2 : s1.phase2CompiledScanned = s2.phase2CompiledScanned)
    (h3 : s1.trustCriticalViolations = s2.trustCriticalViolations)
    (h4 : s1.forbiddenAxioms = s2.forbiddenAxioms)
    (h5 : s1.missingTargets = s2.missingTargets) :
    CoopPoolReciprocity.decideQedLeafEq1 s1 = CoopPoolReciprocity.decideQedLeafEq1 s2 :=
  CoopPoolReciprocity.qedLeaf_eq1_advisor_non_interference s1 s2 h1 h2 h3 h4 h5

example (st : CoopPoolReciprocity.Kernel7AuditState) (h : st.phase1PreImportPassed = false) :
    CoopPoolReciprocity.decideQedLeafEq1 st = .failed :=
  CoopPoolReciprocity.qedLeaf_eq1_fail_closed_init st h

example (st : CoopPoolReciprocity.Kernel7AuditState) (h : 0 < st.trustCriticalViolations) :
    CoopPoolReciprocity.decideQedLeafEq1 st = .failed :=
  CoopPoolReciprocity.qedLeaf_eq1_fail_closed_exec st h

example (b : CoopPoolReciprocity.V400SuperConvergenceBundle)
    (h : CoopPoolReciprocity.v400SuperConvergenceAdmit b = true) :
    (b.memUsed ≤ b.memCap ∧ b.hostWrites = 0 ∧ b.landlockRo = true) ∧
    (b.rcpt.kernelVerified = true ∧ b.rcpt.axiomsClean = true ∧
      b.rcpt.taskDigest = b.rcpt.verifiedDigest ∧
      CoopPoolReciprocity.receiptCredit b.rcpt = b.rcpt.baseCredit) ∧
    (1 ≤ b.workers ∧ b.workers * b.overhead < (b.workers - 1) * b.work ∧
      CoopPoolReciprocity.sybilSplitCredit b.rewardPool b.poolDenom b.sybilWeights ≤ b.rewardPool) ∧
    (0 < CoopPoolReciprocity.receiptCredit b.rcpt ∧ b.oldMastery ≤ b.newMastery) ∧
    (b.cltIntrinsic + b.cltExtraneous + b.cltGermane ≤ b.cltCap ∧ b.peekCount = 0) ∧
    (TrustedClosure.evalQedLeafGate b.k6Inputs = true ∧
      CoopPoolReciprocity.decideQedLeafEq1 b.k7State = .passed) :=
  CoopPoolReciprocity.v400_all_six_pillars_super_convergence_sound b h

example :
    let cleanRcpt : CoopPoolReciprocity.ProofReceipt := ⟨0xA1B2, 0xA1B2, true, true, 120, 0, false⟩
    let cleanK6 : TrustedClosure.QedLeafInputs := ⟨47, 47, 0, 0, 0, 0, 0, 1, 10, 1, 1⟩
    let cleanK7 : CoopPoolReciprocity.Kernel7AuditState := ⟨true, true, 0, 0, 0, false, 0⟩
    let good : CoopPoolReciprocity.V400SuperConvergenceBundle :=
      ⟨256, 512, 0, true, cleanRcpt, 4, 100, 20, 1000, 100, [30, 30, 40],
        70, 85, 3, 1, 2, 10, 0, cleanK6, cleanK7⟩
    let badHost : CoopPoolReciprocity.V400SuperConvergenceBundle := { good with hostWrites := 1 }
    let badRcpt : CoopPoolReciprocity.V400SuperConvergenceBundle :=
      { good with rcpt := { cleanRcpt with kernelVerified := false, advisorHint := true } }
    let badPool : CoopPoolReciprocity.V400SuperConvergenceBundle := { good with overhead := 75 }
    let badK7 : CoopPoolReciprocity.V400SuperConvergenceBundle :=
      { good with k7State := { cleanK7 with phase1PreImportPassed := false, advisorVerdict := true } }
    CoopPoolReciprocity.v400SuperConvergenceAdmit good = true ∧
    CoopPoolReciprocity.v400SuperConvergenceAdmit badHost = false ∧
    CoopPoolReciprocity.v400SuperConvergenceAdmit badRcpt = false ∧
    CoopPoolReciprocity.v400SuperConvergenceAdmit badPool = false ∧
    CoopPoolReciprocity.v400SuperConvergenceAdmit badK7 = false :=
  CoopPoolReciprocity.v400_super_convergence_nonvacuity_witness

/-- info: 'ConstellationCore.CoopPoolReciprocity.coopPool_solo_dominance_breakeven' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.CoopPoolReciprocity.coopPool_solo_dominance_breakeven

/-- info: 'ConstellationCore.CoopPoolReciprocity.coopPool_breakeven_failure_counterexample' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.CoopPoolReciprocity.coopPool_breakeven_failure_counterexample

/-- info: 'ConstellationCore.CoopPoolReciprocity.sybil_split_no_credit_amplification' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.CoopPoolReciprocity.sybil_split_no_credit_amplification

/-- info: 'ConstellationCore.CoopPoolReciprocity.sybil_split_nway_foldl_no_amplification' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.CoopPoolReciprocity.sybil_split_nway_foldl_no_amplification

/-- info: 'ConstellationCore.CoopPoolReciprocity.receiptCredit_advisor_non_interference' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.CoopPoolReciprocity.receiptCredit_advisor_non_interference

/-- info: 'ConstellationCore.CoopPoolReciprocity.receiptCredit_zero_on_unverified' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.CoopPoolReciprocity.receiptCredit_zero_on_unverified

/-- info: 'ConstellationCore.CoopPoolReciprocity.receiptCredit_zero_on_digest_mismatch' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.CoopPoolReciprocity.receiptCredit_zero_on_digest_mismatch

/-- info: 'ConstellationCore.CoopPoolReciprocity.qedLeaf_eq1_advisor_non_interference' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.CoopPoolReciprocity.qedLeaf_eq1_advisor_non_interference

/-- info: 'ConstellationCore.CoopPoolReciprocity.qedLeaf_eq1_fail_closed_init' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.CoopPoolReciprocity.qedLeaf_eq1_fail_closed_init

/-- info: 'ConstellationCore.CoopPoolReciprocity.qedLeaf_eq1_fail_closed_exec' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.CoopPoolReciprocity.qedLeaf_eq1_fail_closed_exec

/-- info: 'ConstellationCore.CoopPoolReciprocity.v400_all_six_pillars_super_convergence_sound' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.CoopPoolReciprocity.v400_all_six_pillars_super_convergence_sound

/-- info: 'ConstellationCore.CoopPoolReciprocity.v400_super_convergence_nonvacuity_witness' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.CoopPoolReciprocity.v400_super_convergence_nonvacuity_witness

/-! ## Pillar 51: `ConstellationCore.UniversalSixPillarBridge` (`v4.0.0`, 12 Flagship Theorems) -/

example (n f q1 q2 overlap : Nat)
    (hSafe : 3 * f < n) (hq1 : 2 * n < 3 * q1) (hq2 : 2 * n < 3 * q2)
    (hInc : q1 + q2 ≤ n + overlap) : f < overlap :=
  UniversalSixPillarBridge.bft_two_thirds_quorum_intersection_honest n f q1 q2 overlap hSafe hq1 hq2 hInc

example (n f w : Nat) (hSafe : 3 * f < n) (hTrust : n < 3 * w) : f < w :=
  UniversalSixPillarBridge.bft_light_client_skipping_honest_overlap n f w hSafe hTrust

example (n q w inter : Nat) (hq : 2 * n < 3 * q) (hw : n < 3 * w) (hInc : q + w ≤ n + inter) :
    0 < inter :=
  UniversalSixPillarBridge.bft_quorum_and_trust_set_intersect n q w inter hq hw hInc

example (headerTime nowTime trustPeriod : Nat)
    (h : UniversalSixPillarBridge.trustPeriodValid headerTime nowTime trustPeriod = true) :
    headerTime ≤ nowTime ∧ nowTime < headerTime + trustPeriod :=
  UniversalSixPillarBridge.bft_trust_period_non_expiry_sound headerTime nowTime trustPeriod h

example (c : UniversalSixPillarBridge.BftLightClientCheck)
    (h : UniversalSixPillarBridge.bftLightClientAdmit c = true) :
    0 < c.totalPower ∧
    3 * c.byzPower < c.totalPower ∧
    2 * c.totalPower < 3 * c.q1Power ∧
    2 * c.totalPower < 3 * c.q2Power ∧
    c.byzPower < c.skipTrustPower ∧
    c.headerTime ≤ c.nowTime ∧
    c.nowTime < c.headerTime + c.trustPeriod :=
  UniversalSixPillarBridge.bft_light_client_admit_sound c h

example (payload leftHash rightHash : List Nat) :
    UniversalSixPillarBridge.merkleLeafPreimage payload ≠
      UniversalSixPillarBridge.merkleInnerPreimage leftHash rightHash :=
  UniversalSixPillarBridge.merkle_leaf_inner_preimage_disjoint payload leftHash rightHash

example :
    CryptoPrim.sha256Pad (UniversalSixPillarBridge.merkleLeafPreimage []) ≠
      CryptoPrim.sha256Pad (UniversalSixPillarBridge.merkleInnerPreimage [] []) :=
  UniversalSixPillarBridge.merkle_leaf_inner_sha256_pad_distinct

example (p : UniversalSixPillarBridge.PedagogyCommitReveal)
    (h : UniversalSixPillarBridge.pedagogyCommitBeforeRevealOk p = true) :
    p.commitRound < p.revealRound ∧
    p.attemptCommitDigest = p.expectedCommitDigest ∧
    p.preCommitHintPeeks = 0 ∧
    p.cltLoad ≤ p.cltBudget :=
  UniversalSixPillarBridge.pedagogy_commit_before_reveal_sound p h

example (p : UniversalSixPillarBridge.PedagogyCommitReveal)
    (hpeek : 0 < p.preCommitHintPeeks) :
    UniversalSixPillarBridge.pedagogyCommitBeforeRevealOk p = false ∧
    UniversalSixPillarBridge.pedagogyAwardedMastery p = 0 :=
  UniversalSixPillarBridge.pedagogy_rejects_peek_before_commit p hpeek

example (p : UniversalSixPillarBridge.PedagogyCommitReveal) :
    UniversalSixPillarBridge.pedagogyAwardedMastery p ≤ p.maxMasteryDelta :=
  UniversalSixPillarBridge.pedagogy_awarded_mastery_le_cap p

example (b : UniversalSixPillarBridge.UniversalSixPillarBundle)
    (h : UniversalSixPillarBridge.universalSixPillarAdmit b = true) :
    (CertiTreeOS.andBits b.os.tnumDepth b.os.tnum.val b.os.tnum.mask = 0 ∧
     b.os.wasmSandbox.base + b.os.wasmSandbox.off + b.os.wasmSandbox.width ≤ b.os.wasmSandbox.pages * 65536) ∧
    ((b.crypto.u64A + b.crypto.u64B).toNat = b.crypto.u64A.toNat + b.crypto.u64B.toNat ∧
     b.crypto.merkleLeafTag ≠ b.crypto.merkleInnerTag) ∧
    (3 * b.decentralized.bft.byzPower < b.decentralized.bft.totalPower ∧
     b.decentralized.bft.byzPower < b.decentralized.bft.skipTrustPower ∧
     b.decentralized.bft.nowTime < b.decentralized.bft.headerTime + b.decentralized.bft.trustPeriod) ∧
    (RatQ.le (RatQ.add (RatQ.add b.pedagogy.cltIntrinsic b.pedagogy.cltExtraneous) b.pedagogy.cltGermane) b.pedagogy.cltCap ∧
     b.pedagogy.commitReveal.commitRound < b.pedagogy.commitReveal.revealRound ∧
     b.pedagogy.commitReveal.preCommitHintPeeks = 0) ∧
    (PinnedRegistry.registryAllPinned b.openSource.registry = true ∧
     b.openSource.abiFrame.frameOffset + b.openSource.abiFrame.frameSize ≤ b.openSource.abiFrame.bufCap ∧
     b.openSource.grandOss.execLedger.unpermittedInitialize = 0) ∧
    (b.kernel6.smuggledCount = 0 ∧ b.kernel6.axiomStubs = 0 ∧ b.kernel6.forbiddenAxioms = 0) :=
  UniversalSixPillarBridge.universalSixPillarAdmit_sound b h

example :
    UniversalSixPillarBridge.universalSixPillarAdmit UniversalSixPillarBridge.canonicalUniversalBundle = true ∧
    UniversalSixPillarBridge.bftLightClientAdmit UniversalSixPillarBridge.canonicalUniversalBundle.decentralized.bft = true ∧
    UniversalSixPillarBridge.pedagogyAwardedMastery UniversalSixPillarBridge.canonicalUniversalBundle.pedagogy.commitReveal = 15 :=
  UniversalSixPillarBridge.universalSixPillar_concrete_witness

/-- info: 'ConstellationCore.UniversalSixPillarBridge.bft_two_thirds_quorum_intersection_honest' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.UniversalSixPillarBridge.bft_two_thirds_quorum_intersection_honest

/-- info: 'ConstellationCore.UniversalSixPillarBridge.bft_light_client_skipping_honest_overlap' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.UniversalSixPillarBridge.bft_light_client_skipping_honest_overlap

/-- info: 'ConstellationCore.UniversalSixPillarBridge.bft_quorum_and_trust_set_intersect' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.UniversalSixPillarBridge.bft_quorum_and_trust_set_intersect

/-- info: 'ConstellationCore.UniversalSixPillarBridge.bft_trust_period_non_expiry_sound' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.UniversalSixPillarBridge.bft_trust_period_non_expiry_sound

/-- info: 'ConstellationCore.UniversalSixPillarBridge.bft_light_client_admit_sound' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.UniversalSixPillarBridge.bft_light_client_admit_sound

/-- info: 'ConstellationCore.UniversalSixPillarBridge.merkle_leaf_inner_preimage_disjoint' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.UniversalSixPillarBridge.merkle_leaf_inner_preimage_disjoint

/-- info: 'ConstellationCore.UniversalSixPillarBridge.merkle_leaf_inner_sha256_pad_distinct' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.UniversalSixPillarBridge.merkle_leaf_inner_sha256_pad_distinct

/-- info: 'ConstellationCore.UniversalSixPillarBridge.pedagogy_commit_before_reveal_sound' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.UniversalSixPillarBridge.pedagogy_commit_before_reveal_sound

/-- info: 'ConstellationCore.UniversalSixPillarBridge.pedagogy_rejects_peek_before_commit' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.UniversalSixPillarBridge.pedagogy_rejects_peek_before_commit

/-- info: 'ConstellationCore.UniversalSixPillarBridge.pedagogy_awarded_mastery_le_cap' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.UniversalSixPillarBridge.pedagogy_awarded_mastery_le_cap

/-- info: 'ConstellationCore.UniversalSixPillarBridge.universalSixPillarAdmit_sound' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.UniversalSixPillarBridge.universalSixPillarAdmit_sound

/-- info: 'ConstellationCore.UniversalSixPillarBridge.universalSixPillar_concrete_witness' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.UniversalSixPillarBridge.universalSixPillar_concrete_witness

/-! ## Pillar 52: `ConstellationCore.RealCodeCvePedagogy` (`v4.0.0`, 10 Flagship Theorems) -/

example (a : RealCodeCvePedagogy.CveDrillAttempt)
    (h : RealCodeCvePedagogy.cveAntiPeekOk a = true) :
    a.commitReveal.commitRound < a.commitReveal.revealRound ∧
    a.commitReveal.attemptCommitDigest = a.commitReveal.expectedCommitDigest ∧
    a.commitReveal.preCommitHintPeeks = 0 ∧
    a.commitReveal.cltLoad ≤ a.commitReveal.cltBudget ∧
    a.sorryCount = 0 ∧
    a.bugClassCode = a.expectedBugClassCode ∧
    a.pillarPatchOk = true :=
  RealCodeCvePedagogy.cve_anti_peek_commit_before_reveal_sound a h

example (a : RealCodeCvePedagogy.CveDrillAttempt)
    (hpeek : 0 < a.commitReveal.preCommitHintPeeks) :
    RealCodeCvePedagogy.cveAntiPeekOk a = false ∧
    RealCodeCvePedagogy.cveAwardedMastery a = 0 :=
  RealCodeCvePedagogy.cve_anti_peek_rejects_hint_peek a hpeek

example (a : RealCodeCvePedagogy.CveDrillAttempt) (hsorry : 0 < a.sorryCount) :
    RealCodeCvePedagogy.cveAntiPeekOk a = false ∧
    RealCodeCvePedagogy.cveAwardedMastery a = 0 :=
  RealCodeCvePedagogy.cve_anti_peek_rejects_sorry a hsorry

example (a : RealCodeCvePedagogy.CveDrillAttempt) :
    RealCodeCvePedagogy.cveAwardedMastery a ≤ a.commitReveal.maxMasteryDelta :=
  RealCodeCvePedagogy.cve_mastery_bounded_by_cap a

example (calN alphaNum alphaDen : Nat) (hDen : 0 < alphaDen) :
    (alphaDen - alphaNum) * (calN + 1) ≤
      RealCodeCvePedagogy.conformalMinCovered calN alphaNum alphaDen * alphaDen :=
  RealCodeCvePedagogy.conformal_ceil_coverage_ge_target calN alphaNum alphaDen hDen

example (s : RealCodeCvePedagogy.OuterFringeSchedule)
    (h : RealCodeCvePedagogy.outerFringeZpdAdmit s = true) :
    RealCodeCvePedagogy.fringeMissingPrereqs s = 0 ∧
    0 < s.targetSkillBit ∧
    RealCodeCvePedagogy.fringeTargetMastered s = 0 ∧
    (s.alphaDen - s.alphaNum) * (s.calN + 1) ≤
      RealCodeCvePedagogy.conformalMinCovered s.calN s.alphaNum s.alphaDen * s.alphaDen ∧
    s.zpdMinBps ≤ s.pLoBps ∧ s.pLoBps ≤ s.pHatBps ∧ s.pHatBps ≤ s.pHiBps ∧ s.pHiBps ≤ s.zpdMaxBps :=
  RealCodeCvePedagogy.outer_fringe_schedule_sound s h

example (n f q1 q2 overlap leafTag innerTag : Nat)
    (payload leftHash rightHash : List Nat)
    (h : RealCodeCvePedagogy.cometBftQuorumMerkleOk n f q1 q2 leafTag innerTag = true)
    (hInc : q1 + q2 ≤ n + overlap) :
    f < overlap ∧
    leafTag = UniversalSixPillarBridge.merkleLeafPrefix ∧
    innerTag = UniversalSixPillarBridge.merkleInnerPrefix ∧
    UniversalSixPillarBridge.merkleLeafPreimage payload ≠
      UniversalSixPillarBridge.merkleInnerPreimage leftHash rightHash :=
  RealCodeCvePedagogy.cometBft_quorum_merkle_sound n f q1 q2 overlap leafTag innerTag payload leftHash rightHash h hInc

example (a : RealCodeCvePedagogy.CveDrillAttempt) (s : RealCodeCvePedagogy.OuterFringeSchedule)
    (h : RealCodeCvePedagogy.realCodeCveSessionAdmit a s = true) :
    RealCodeCvePedagogy.RealCodeCveSessionSpec a s :=
  RealCodeCvePedagogy.realCodeCveLab_full_admit_sound a s h

example (a : RealCodeCvePedagogy.CveDrillAttempt) (s : RealCodeCvePedagogy.OuterFringeSchedule)
    (inp : TrustedClosure.QedLeafInputs)
    (h : RealCodeCvePedagogy.realCodeCveTrustedReleaseAdmit a s inp = true) :
    RealCodeCvePedagogy.RealCodeCveSessionSpec a s ∧
    inp.smuggledCount = 0 ∧ inp.axiomStubs = 0 ∧
    inp.incompleteCount = 0 ∧ inp.forbiddenAxioms = 0 :=
  RealCodeCvePedagogy.realCodeCve_trusted_release_sound a s inp h

example :
    RealCodeCvePedagogy.realCodeCveSessionAdmit
      RealCodeCvePedagogy.canonicalLab10Attempt RealCodeCvePedagogy.canonicalLab10Schedule = true ∧
    RealCodeCvePedagogy.cveAwardedMastery RealCodeCvePedagogy.canonicalLab10Attempt = 15 ∧
    RealCodeCvePedagogy.ioUringCheriOk 64 2 5 32 1 = true ∧
    RealCodeCvePedagogy.openMlsTreeKemOk true true 0 7 8 = true ∧
    RealCodeCvePedagogy.cometBftQuorumMerkleOk 7 2 5 5 0 1 = true ∧
    RealCodeCvePedagogy.fsrsRetrievabilityOk 3 7 8800 7900 1400 100 36500 = true ∧
    RealCodeCvePedagogy.tufSnapshotPinOk 11 12 2000 1500 true = true :=
  RealCodeCvePedagogy.nonvac_lab10_real_code_cve_session

/-- info: 'ConstellationCore.RealCodeCvePedagogy.cve_anti_peek_commit_before_reveal_sound' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.RealCodeCvePedagogy.cve_anti_peek_commit_before_reveal_sound

/-- info: 'ConstellationCore.RealCodeCvePedagogy.cve_anti_peek_rejects_hint_peek' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.RealCodeCvePedagogy.cve_anti_peek_rejects_hint_peek

/-- info: 'ConstellationCore.RealCodeCvePedagogy.cve_anti_peek_rejects_sorry' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.RealCodeCvePedagogy.cve_anti_peek_rejects_sorry

/-- info: 'ConstellationCore.RealCodeCvePedagogy.cve_mastery_bounded_by_cap' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.RealCodeCvePedagogy.cve_mastery_bounded_by_cap

/-- info: 'ConstellationCore.RealCodeCvePedagogy.conformal_ceil_coverage_ge_target' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.RealCodeCvePedagogy.conformal_ceil_coverage_ge_target

/-- info: 'ConstellationCore.RealCodeCvePedagogy.outer_fringe_schedule_sound' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.RealCodeCvePedagogy.outer_fringe_schedule_sound

/-- info: 'ConstellationCore.RealCodeCvePedagogy.cometBft_quorum_merkle_sound' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.RealCodeCvePedagogy.cometBft_quorum_merkle_sound

/-- info: 'ConstellationCore.RealCodeCvePedagogy.realCodeCveLab_full_admit_sound' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.RealCodeCvePedagogy.realCodeCveLab_full_admit_sound

/-- info: 'ConstellationCore.RealCodeCvePedagogy.realCodeCve_trusted_release_sound' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.RealCodeCvePedagogy.realCodeCve_trusted_release_sound

/-- info: 'ConstellationCore.RealCodeCvePedagogy.nonvac_lab10_real_code_cve_session' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.RealCodeCvePedagogy.nonvac_lab10_real_code_cve_session

/-! ## Pillar 53: `ConstellationCore.ProofCarryingExecKernel` (`v4.1.0`, 26 Flagship Theorems) -/

example (parent child : Nat) :
    ProofCarryingExecKernel.effectiveCapMask parent child =
      RealCodeCvePedagogy.andBits 8 parent child := rfl

example (tag payload : List Nat) :
    ProofCarryingExecKernel.domainSeparatedPayload tag payload = tag ++ payload := rfl

example (b : ProofCarryingExecKernel.PcekBundle) :
    ProofCarryingExecKernel.pcekBundleAdmit b =
      (ProofCarryingExecKernel.osSandboxAdmit b.os &&
       ProofCarryingExecKernel.cryptoReceiptAdmit b.crypto &&
       ProofCarryingExecKernel.tlogQuorumAdmit b.tlog &&
       ProofCarryingExecKernel.learningMasteryAdmit b.learning &&
       ProofCarryingExecKernel.teachingGateAdmit b.teaching &&
       ProofCarryingExecKernel.ossPalomar7Admit b.oss) := rfl

example (parent child : Nat) :
    RealCodeCvePedagogy.andNotBits 8 (ProofCarryingExecKernel.effectiveCapMask parent child) parent = 0 ∧
    RealCodeCvePedagogy.andNotBits 8 (ProofCarryingExecKernel.effectiveCapMask parent child) child = 0 :=
  ProofCarryingExecKernel.osCapAttenuation_non_amplifying parent child

example {t1 t2 m1 m2 : List Nat} (hlen : t1.length = t2.length) (hne : t1 ≠ t2) :
    ProofCarryingExecKernel.domainSeparatedPayload t1 m1 ≠
      ProofCarryingExecKernel.domainSeparatedPayload t2 m2 :=
  ProofCarryingExecKernel.domain_separated_preimage_disjoint hlen hne

example (n f q1 q2 overlap : Nat)
    (hn : n = 3 * f + 1)
    (hq1 : 2 * f + 1 ≤ q1)
    (hq2 : 2 * f + 1 ≤ q2)
    (hinc : q1 + q2 ≤ n + overlap) :
    f + 1 ≤ overlap :=
  ProofCarryingExecKernel.tlog_witness_quorum_honest_overlap n f q1 q2 overlap hn hq1 hq2 hinc

example (s r1 r2 g : Nat) (h12 : r1 ≤ r2) (h2 : r2 ≤ 10000) :
    ProofCarryingExecKernel.fsrsNextStabilityBps s r2 g ≤
      ProofCarryingExecKernel.fsrsNextStabilityBps s r1 g :=
  ProofCarryingExecKernel.fsrsNextStabilityBps_desirable_difficulty s r1 r2 g h12 h2

example (b : ProofCarryingExecKernel.PcekBundle) (payload leftHash rightHash : List Nat)
    (h : ProofCarryingExecKernel.pcekBundleAdmit b = true) :
    (RealCodeCvePedagogy.andBits 4 b.os.seals ProofCarryingExecKernel.REQUIRED_SEALS =
       ProofCarryingExecKernel.REQUIRED_SEALS ∧
     RealCodeCvePedagogy.andNotBits 8 b.os.requestedCapMask
       (ProofCarryingExecKernel.effectiveCapMask b.os.parentCapMask b.os.childCapMask) = 0 ∧
     b.os.noNewPrivs = true ∧ b.os.seccompEnabled = true) ∧
    (b.crypto.sigLen = 64 ∧ b.crypto.pubKeyLen = 32 ∧
     b.crypto.domainTagOk = true ∧ b.crypto.sCanonical = true ∧
     b.crypto.ed25519Verified = true ∧ b.crypto.digestMatches = true) ∧
    (b.tlog.oldTreeSize ≤ b.tlog.newTreeSize ∧
     3 * b.tlog.maxByzantine + 1 ≤ b.tlog.totalWitnesses ∧
     2 * b.tlog.maxByzantine + 1 ≤ b.tlog.signedDistinctWitnesses ∧
     b.tlog.duplicateWitnessCount = 0 ∧
     UniversalSixPillarBridge.merkleLeafPreimage payload ≠
       UniversalSixPillarBridge.merkleInnerPreimage leftHash rightHash) ∧
    (RealCodeCvePedagogy.andNotBits 16 b.learning.prereqMask b.learning.masteredMask = 0 ∧
     b.learning.recalled = true ∧
     b.learning.stabBeforeBps ≤ b.learning.stabAfterBps ∧
     b.learning.stabAfterBps ≤ ProofCarryingExecKernel.fsrsMaxStabilityBps) ∧
    (b.teaching.counterexampleTriggered = true ∧
     b.teaching.counterexampleRound < b.teaching.proofCreditRound ∧
     b.teaching.solutionLeaked = false ∧
     ProofCarryingExecKernel.pcekTeachingCredit b.teaching ≤ b.teaching.maxCredit) ∧
    (b.oss.k1To5Passed = 5 ∧ b.oss.k6SmuggledCount = 0 ∧
     b.oss.k7InitHits = 0 ∧ b.oss.k7TrustCriticalViolations = 0 ∧
     b.oss.dualTcbBps ≤ 500 ∧ b.oss.mutantsCaught = b.oss.mutantsTotal ∧
     b.oss.externalDeps = 0) :=
  ProofCarryingExecKernel.pcekBundleAdmit_sound b payload leftHash rightHash h

example (b : ProofCarryingExecKernel.PcekBundle) (inp : TrustedClosure.QedLeafInputs)
    (h : ProofCarryingExecKernel.pcekTrustedReleaseAdmit b inp = true) :
    ProofCarryingExecKernel.pcekBundleAdmit b = true ∧
    1 ≤ inp.targetThms ∧
    inp.checkedThms = inp.targetThms ∧
    inp.missingThms = 0 ∧
    inp.axiomStubs = 0 ∧
    inp.incompleteCount = 0 ∧
    inp.forbiddenAxioms = 0 ∧
    inp.smuggledCount = 0 :=
  ProofCarryingExecKernel.pcekTrustedReleaseAdmit_sound b inp h

example :
    let b := { ProofCarryingExecKernel.canonicalPcekBundle with
               os := { ProofCarryingExecKernel.canonicalPcekBundle.os with seals := 7 } }
    ProofCarryingExecKernel.pcekBundleAdmit b = false ∧
    ProofCarryingExecKernel.osSandboxAdmit b.os = false ∧
    ProofCarryingExecKernel.cryptoReceiptAdmit b.crypto = true ∧
    ProofCarryingExecKernel.tlogQuorumAdmit b.tlog = true ∧
    ProofCarryingExecKernel.learningMasteryAdmit b.learning = true ∧
    ProofCarryingExecKernel.teachingGateAdmit b.teaching = true ∧
    ProofCarryingExecKernel.ossPalomar7Admit b.oss = true :=
  ProofCarryingExecKernel.ablation_disproof_1_os_unsealed

example :
    let b := { ProofCarryingExecKernel.canonicalPcekBundle with
               crypto := { ProofCarryingExecKernel.canonicalPcekBundle.crypto with sCanonical := false } }
    ProofCarryingExecKernel.pcekBundleAdmit b = false ∧
    ProofCarryingExecKernel.osSandboxAdmit b.os = true ∧
    ProofCarryingExecKernel.cryptoReceiptAdmit b.crypto = false ∧
    ProofCarryingExecKernel.tlogQuorumAdmit b.tlog = true ∧
    ProofCarryingExecKernel.learningMasteryAdmit b.learning = true ∧
    ProofCarryingExecKernel.teachingGateAdmit b.teaching = true ∧
    ProofCarryingExecKernel.ossPalomar7Admit b.oss = true :=
  ProofCarryingExecKernel.ablation_disproof_2_crypto_malleable

example :
    let b := { ProofCarryingExecKernel.canonicalPcekBundle with
               tlog := { ProofCarryingExecKernel.canonicalPcekBundle.tlog with duplicateWitnessCount := 1 } }
    ProofCarryingExecKernel.pcekBundleAdmit b = false ∧
    ProofCarryingExecKernel.osSandboxAdmit b.os = true ∧
    ProofCarryingExecKernel.cryptoReceiptAdmit b.crypto = true ∧
    ProofCarryingExecKernel.tlogQuorumAdmit b.tlog = false ∧
    ProofCarryingExecKernel.learningMasteryAdmit b.learning = true ∧
    ProofCarryingExecKernel.teachingGateAdmit b.teaching = true ∧
    ProofCarryingExecKernel.ossPalomar7Admit b.oss = true :=
  ProofCarryingExecKernel.ablation_disproof_3_decent_dup_witness

example :
    let b := { ProofCarryingExecKernel.canonicalPcekBundle with
               learning := { ProofCarryingExecKernel.canonicalPcekBundle.learning with masteredMask := 3 } }
    ProofCarryingExecKernel.pcekBundleAdmit b = false ∧
    ProofCarryingExecKernel.osSandboxAdmit b.os = true ∧
    ProofCarryingExecKernel.cryptoReceiptAdmit b.crypto = true ∧
    ProofCarryingExecKernel.tlogQuorumAdmit b.tlog = true ∧
    ProofCarryingExecKernel.learningMasteryAdmit b.learning = false ∧
    ProofCarryingExecKernel.teachingGateAdmit b.teaching = true ∧
    ProofCarryingExecKernel.ossPalomar7Admit b.oss = true :=
  ProofCarryingExecKernel.ablation_disproof_4_learning_missing_prereq

example :
    let b := { ProofCarryingExecKernel.canonicalPcekBundle with
               teaching := { ProofCarryingExecKernel.canonicalPcekBundle.teaching with counterexampleTriggered := false } }
    ProofCarryingExecKernel.pcekBundleAdmit b = false ∧
    ProofCarryingExecKernel.osSandboxAdmit b.os = true ∧
    ProofCarryingExecKernel.cryptoReceiptAdmit b.crypto = true ∧
    ProofCarryingExecKernel.tlogQuorumAdmit b.tlog = true ∧
    ProofCarryingExecKernel.learningMasteryAdmit b.learning = true ∧
    ProofCarryingExecKernel.teachingGateAdmit b.teaching = false ∧
    ProofCarryingExecKernel.pcekTeachingCredit b.teaching = 0 ∧
    ProofCarryingExecKernel.ossPalomar7Admit b.oss = true :=
  ProofCarryingExecKernel.ablation_disproof_5_teaching_skip_counterexample

example :
    let b := { ProofCarryingExecKernel.canonicalPcekBundle with
               oss := { ProofCarryingExecKernel.canonicalPcekBundle.oss with k6SmuggledCount := 1 } }
    ProofCarryingExecKernel.pcekBundleAdmit b = false ∧
    ProofCarryingExecKernel.osSandboxAdmit b.os = true ∧
    ProofCarryingExecKernel.cryptoReceiptAdmit b.crypto = true ∧
    ProofCarryingExecKernel.tlogQuorumAdmit b.tlog = true ∧
    ProofCarryingExecKernel.learningMasteryAdmit b.learning = true ∧
    ProofCarryingExecKernel.teachingGateAdmit b.teaching = true ∧
    ProofCarryingExecKernel.ossPalomar7Admit b.oss = false :=
  ProofCarryingExecKernel.ablation_disproof_6_oss_k6_smuggle

/-- info: 'ConstellationCore.ProofCarryingExecKernel.osCapAttenuation_non_amplifying' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.ProofCarryingExecKernel.osCapAttenuation_non_amplifying

/-- info: 'ConstellationCore.ProofCarryingExecKernel.domain_separated_preimage_disjoint' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.ProofCarryingExecKernel.domain_separated_preimage_disjoint

/-- info: 'ConstellationCore.ProofCarryingExecKernel.tlog_witness_quorum_honest_overlap' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.ProofCarryingExecKernel.tlog_witness_quorum_honest_overlap

/-- info: 'ConstellationCore.ProofCarryingExecKernel.fsrsNextStabilityBps_desirable_difficulty' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.ProofCarryingExecKernel.fsrsNextStabilityBps_desirable_difficulty

/-- info: 'ConstellationCore.ProofCarryingExecKernel.pcekBundleAdmit_sound' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.ProofCarryingExecKernel.pcekBundleAdmit_sound

/-- info: 'ConstellationCore.ProofCarryingExecKernel.pcekTrustedReleaseAdmit_sound' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.ProofCarryingExecKernel.pcekTrustedReleaseAdmit_sound

/-- info: 'ConstellationCore.ProofCarryingExecKernel.ablation_disproof_1_os_unsealed' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.ProofCarryingExecKernel.ablation_disproof_1_os_unsealed

/-- info: 'ConstellationCore.ProofCarryingExecKernel.ablation_disproof_2_crypto_malleable' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.ProofCarryingExecKernel.ablation_disproof_2_crypto_malleable

/-- info: 'ConstellationCore.ProofCarryingExecKernel.ablation_disproof_3_decent_dup_witness' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.ProofCarryingExecKernel.ablation_disproof_3_decent_dup_witness

/-- info: 'ConstellationCore.ProofCarryingExecKernel.ablation_disproof_4_learning_missing_prereq' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.ProofCarryingExecKernel.ablation_disproof_4_learning_missing_prereq

/-- info: 'ConstellationCore.ProofCarryingExecKernel.ablation_disproof_5_teaching_skip_counterexample' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.ProofCarryingExecKernel.ablation_disproof_5_teaching_skip_counterexample

/-- info: 'ConstellationCore.ProofCarryingExecKernel.ablation_disproof_6_oss_k6_smuggle' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.ProofCarryingExecKernel.ablation_disproof_6_oss_k6_smuggle

example (a b : Nat) :
    ProofCarryingExecKernel.feAdd a b = (a + b) % ProofCarryingExecKernel.P25519 := rfl

example (y s : Nat) :
    ProofCarryingExecKernel.ed25519StrictAdmit y s =
      (Nat.blt y ProofCarryingExecKernel.P25519 && Nat.blt s ProofCarryingExecKernel.ED25519_L) := rfl

example (payload : List Nat) :
    ProofCarryingExecKernel.merkleLeafHash payload =
      ProofCarryingExecKernel.digestToBytes (CryptoPrim.sha256Bytes (0 :: payload)) := rfl

example (s : ProofCarryingExecKernel.OsTripleJailState) :
    ProofCarryingExecKernel.osTripleJailAdmit s =
      (ProofCarryingExecKernel.osSandboxAdmit s.base && s.landlockFsRestricted && s.sealedCodeMmapReadOnly) := rfl

example (o : ProofCarryingExecKernel.OssPalomar8State) :
    ProofCarryingExecKernel.ossPalomar8Admit o =
      (ProofCarryingExecKernel.ossPalomar7Admit o.base && Nat.beq o.k8RefutoVacuityCount 0) := rfl

example :
    (121666 * ProofCarryingExecKernel.ED25519_D + 121665) % ProofCarryingExecKernel.P25519 = 0 :=
  ProofCarryingExecKernel.ed25519_d_defining_eq

example :
    ProofCarryingExecKernel.onEd25519Curve
      ProofCarryingExecKernel.ED25519_BX ProofCarryingExecKernel.ED25519_BY = true :=
  ProofCarryingExecKernel.ed25519_basepoint_on_curve

example (y s : Nat) (h : ProofCarryingExecKernel.ED25519_L ≤ s) :
    ProofCarryingExecKernel.ed25519StrictAdmit y s = false :=
  ProofCarryingExecKernel.ed25519StrictAdmit_rejects_malleable_s y s h

example (y s : Nat) (h : ProofCarryingExecKernel.P25519 ≤ y) :
    ProofCarryingExecKernel.ed25519StrictAdmit y s = false :=
  ProofCarryingExecKernel.ed25519StrictAdmit_rejects_noncanon_y y s h

example (i j : Fin 4) (h : i ≠ j) :
    ProofCarryingExecKernel.pcekDomainTagOf i ≠ ProofCarryingExecKernel.pcekDomainTagOf j :=
  ProofCarryingExecKernel.pcek_four_domain_tags_disjoint i j h

example :
    let leaf0 : List Nat := [97, 98, 99]
    let leaf1 : List Nat := [100, 101, 102]
    let root := ProofCarryingExecKernel.merkleNodeHash
      (ProofCarryingExecKernel.merkleLeafHash leaf0)
      (ProofCarryingExecKernel.merkleLeafHash leaf1)
    ProofCarryingExecKernel.verifyMerkleInclusion leaf0
      [(false, ProofCarryingExecKernel.merkleLeafHash leaf1)] root = true ∧
    ProofCarryingExecKernel.verifyMerkleInclusion leaf1
      [(true, ProofCarryingExecKernel.merkleLeafHash leaf0)] root = true :=
  ProofCarryingExecKernel.pcek_rfc6962_merkle_inclusion_verified

example :
    let leaf0 : List Nat := [97, 98, 99]
    let leaf1 : List Nat := [100, 101, 102]
    let root := ProofCarryingExecKernel.merkleNodeHash
      (ProofCarryingExecKernel.merkleLeafHash leaf0)
      (ProofCarryingExecKernel.merkleLeafHash leaf1)
    ProofCarryingExecKernel.verifyMerkleInclusion [97, 98, 100]
      [(false, ProofCarryingExecKernel.merkleLeafHash leaf1)] root = false :=
  ProofCarryingExecKernel.pcek_rfc6962_merkle_tamper_rejected

example (prog : List ProofCarryingExecKernel.PcekOp) (fuel val steps : Nat)
    (h : ProofCarryingExecKernel.pcekVmExec prog fuel = .ok val steps) :
    steps ≤ fuel ∧ val < 2^64 :=
  ProofCarryingExecKernel.pcek_vm_terminates_within_fuel prog fuel val steps h

example :
    ProofCarryingExecKernel.pcekVmExec
      [.push 7, .push 6, .mul, .push 11, .add, .dup, .xor, .push 42, .add, .halt] 32 =
      .ok 42 10 :=
  ProofCarryingExecKernel.pcek_vm_canonical_prog1

example :
    ProofCarryingExecKernel.pcekVmExec
      [.push 100, .push 37, .sub, .push 3, .mul, .push 5, .xor, .halt] 32 =
      .ok 184 8 :=
  ProofCarryingExecKernel.pcek_vm_canonical_prog2

example (s : ProofCarryingExecKernel.OsTripleJailState)
    (h : ProofCarryingExecKernel.osTripleJailAdmit s = true) :
    RealCodeCvePedagogy.andBits 4 s.base.seals ProofCarryingExecKernel.REQUIRED_SEALS =
      ProofCarryingExecKernel.REQUIRED_SEALS ∧
    RealCodeCvePedagogy.andNotBits 8 s.base.requestedCapMask
      (ProofCarryingExecKernel.effectiveCapMask s.base.parentCapMask s.base.childCapMask) = 0 ∧
    RealCodeCvePedagogy.andNotBits 8
      (ProofCarryingExecKernel.effectiveCapMask s.base.parentCapMask s.base.childCapMask)
      s.base.parentCapMask = 0 ∧
    RealCodeCvePedagogy.andNotBits 8
      (ProofCarryingExecKernel.effectiveCapMask s.base.parentCapMask s.base.childCapMask)
      s.base.childCapMask = 0 ∧
    s.base.noNewPrivs = true ∧
    s.base.seccompEnabled = true ∧
    s.base.deniedSyscallsBlocked = true ∧
    s.base.sealedWriteDenied = true ∧
    s.landlockFsRestricted = true ∧
    s.sealedCodeMmapReadOnly = true :=
  ProofCarryingExecKernel.pcek_os_triple_jail_sound s h

example (o : ProofCarryingExecKernel.OssPalomar8State)
    (h : ProofCarryingExecKernel.ossPalomar8Admit o = true) :
    o.base.k1To5Passed = 5 ∧
    o.base.k6SmuggledCount = 0 ∧
    o.base.k7InitHits = 0 ∧
    o.base.k7TrustCriticalViolations = 0 ∧
    o.base.dualTcbBps ≤ 500 ∧
    0 < o.base.mutantsTotal ∧
    o.base.mutantsCaught = o.base.mutantsTotal ∧
    o.base.externalDeps = 0 ∧
    o.k8RefutoVacuityCount = 0 :=
  ProofCarryingExecKernel.ossPalomar8Admit_sound o h

example (m : ProofCarryingExecKernel.PcekMasterState) (payload leftHash rightHash : List Nat)
    (h : ProofCarryingExecKernel.pcekMasterAdmit m = true) :
    (RealCodeCvePedagogy.andBits 4 m.os.base.seals ProofCarryingExecKernel.REQUIRED_SEALS =
       ProofCarryingExecKernel.REQUIRED_SEALS ∧
     RealCodeCvePedagogy.andNotBits 8 m.os.base.requestedCapMask
       (ProofCarryingExecKernel.effectiveCapMask m.os.base.parentCapMask m.os.base.childCapMask) = 0 ∧
     m.os.base.noNewPrivs = true ∧ m.os.base.seccompEnabled = true ∧
     m.os.landlockFsRestricted = true ∧ m.os.sealedCodeMmapReadOnly = true) ∧
    (m.crypto.sigLen = 64 ∧ m.crypto.pubKeyLen = 32 ∧
     m.crypto.domainTagOk = true ∧ m.crypto.sCanonical = true ∧
     m.crypto.ed25519Verified = true ∧ m.crypto.digestMatches = true ∧
     m.edY < ProofCarryingExecKernel.P25519 ∧ m.edS < ProofCarryingExecKernel.ED25519_L ∧
     ProofCarryingExecKernel.onEd25519Curve m.curveX m.curveY = true) ∧
    (m.tlog.oldTreeSize ≤ m.tlog.newTreeSize ∧
     3 * m.tlog.maxByzantine + 1 ≤ m.tlog.totalWitnesses ∧
     2 * m.tlog.maxByzantine + 1 ≤ m.tlog.signedDistinctWitnesses ∧
     m.tlog.duplicateWitnessCount = 0 ∧
     UniversalSixPillarBridge.merkleLeafPreimage payload ≠
       UniversalSixPillarBridge.merkleInnerPreimage leftHash rightHash) ∧
    (RealCodeCvePedagogy.andNotBits 16 m.learning.prereqMask m.learning.masteredMask = 0 ∧
     m.learning.recalled = true ∧
     m.learning.stabBeforeBps ≤ m.learning.stabAfterBps ∧
     m.learning.stabAfterBps ≤ ProofCarryingExecKernel.fsrsMaxStabilityBps) ∧
    (m.teaching.counterexampleTriggered = true ∧
     m.teaching.counterexampleRound < m.teaching.proofCreditRound ∧
     m.teaching.solutionLeaked = false ∧
     ProofCarryingExecKernel.pcekTeachingCredit m.teaching ≤ m.teaching.maxCredit) ∧
    (m.oss.base.k1To5Passed = 5 ∧ m.oss.base.k6SmuggledCount = 0 ∧
     m.oss.base.k7InitHits = 0 ∧ m.oss.base.k7TrustCriticalViolations = 0 ∧
     m.oss.base.dualTcbBps ≤ 500 ∧ m.oss.base.mutantsCaught = m.oss.base.mutantsTotal ∧
     m.oss.base.externalDeps = 0 ∧ m.oss.k8RefutoVacuityCount = 0) ∧
    (∃ steps, ProofCarryingExecKernel.pcekVmExec m.vmProg m.vmFuel = .ok m.vmExpectedVal steps ∧
     steps ≤ m.vmFuel ∧ m.vmExpectedVal < 2^64) :=
  ProofCarryingExecKernel.pcek_six_pillar_master_sound m payload leftHash rightHash h

example :
    ProofCarryingExecKernel.pcekMasterAdmit ProofCarryingExecKernel.canonicalPcekMaster = true ∧
    ProofCarryingExecKernel.osTripleJailAdmit ProofCarryingExecKernel.canonicalPcekMaster.os = true ∧
    ProofCarryingExecKernel.ed25519StrictAdmit
      ProofCarryingExecKernel.canonicalPcekMaster.edY ProofCarryingExecKernel.canonicalPcekMaster.edS = true ∧
    ProofCarryingExecKernel.onEd25519Curve
      ProofCarryingExecKernel.canonicalPcekMaster.curveX ProofCarryingExecKernel.canonicalPcekMaster.curveY = true ∧
    ProofCarryingExecKernel.ossPalomar8Admit ProofCarryingExecKernel.canonicalPcekMaster.oss = true ∧
    ProofCarryingExecKernel.pcekVmExec
      ProofCarryingExecKernel.canonicalPcekMaster.vmProg ProofCarryingExecKernel.canonicalPcekMaster.vmFuel =
      .ok 42 10 :=
  ProofCarryingExecKernel.pcek_nonvacuous_canonical

/-- info: 'ConstellationCore.ProofCarryingExecKernel.ed25519_d_defining_eq' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.ProofCarryingExecKernel.ed25519_d_defining_eq

/-- info: 'ConstellationCore.ProofCarryingExecKernel.ed25519_basepoint_on_curve' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.ProofCarryingExecKernel.ed25519_basepoint_on_curve

/-- info: 'ConstellationCore.ProofCarryingExecKernel.ed25519StrictAdmit_rejects_malleable_s' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.ProofCarryingExecKernel.ed25519StrictAdmit_rejects_malleable_s

/-- info: 'ConstellationCore.ProofCarryingExecKernel.ed25519StrictAdmit_rejects_noncanon_y' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.ProofCarryingExecKernel.ed25519StrictAdmit_rejects_noncanon_y

/-- info: 'ConstellationCore.ProofCarryingExecKernel.pcek_four_domain_tags_disjoint' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.ProofCarryingExecKernel.pcek_four_domain_tags_disjoint

/-- info: 'ConstellationCore.ProofCarryingExecKernel.pcek_rfc6962_merkle_inclusion_verified' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.ProofCarryingExecKernel.pcek_rfc6962_merkle_inclusion_verified

/-- info: 'ConstellationCore.ProofCarryingExecKernel.pcek_rfc6962_merkle_tamper_rejected' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.ProofCarryingExecKernel.pcek_rfc6962_merkle_tamper_rejected

/-- info: 'ConstellationCore.ProofCarryingExecKernel.pcek_vm_terminates_within_fuel' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.ProofCarryingExecKernel.pcek_vm_terminates_within_fuel

/-- info: 'ConstellationCore.ProofCarryingExecKernel.pcek_vm_canonical_prog1' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.ProofCarryingExecKernel.pcek_vm_canonical_prog1

/-- info: 'ConstellationCore.ProofCarryingExecKernel.pcek_vm_canonical_prog2' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.ProofCarryingExecKernel.pcek_vm_canonical_prog2

/-- info: 'ConstellationCore.ProofCarryingExecKernel.pcek_os_triple_jail_sound' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.ProofCarryingExecKernel.pcek_os_triple_jail_sound

/-- info: 'ConstellationCore.ProofCarryingExecKernel.ossPalomar8Admit_sound' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.ProofCarryingExecKernel.ossPalomar8Admit_sound

/-- info: 'ConstellationCore.ProofCarryingExecKernel.pcek_six_pillar_master_sound' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.ProofCarryingExecKernel.pcek_six_pillar_master_sound

/-- info: 'ConstellationCore.ProofCarryingExecKernel.pcek_nonvacuous_canonical' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.ProofCarryingExecKernel.pcek_nonvacuous_canonical

/-! ## Pillar 54 (`v4.2.0`): `ConstellationCore.ProofCarryingPqcAttest` (10 Flagship Theorems) -/

example (w : ProofCarryingPqcAttest.PqcCompressWidth) (x : Nat) (hx : x < ProofCarryingPqcAttest.PQC_MLKEM_Q) :
    ProofCarryingPqcAttest.pqcCompressBarrettCT w x = ProofCarryingPqcAttest.pqcCompressExact w x :=
  ProofCarryingPqcAttest.pqc_barrett_compress_exact_all_d w x hx

example (w : ProofCarryingPqcAttest.PqcCompressWidth) (x : Nat) (hx : x < ProofCarryingPqcAttest.PQC_MLKEM_Q) :
    ProofCarryingPqcAttest.pqcCircDistModQ x
      (ProofCarryingPqcAttest.pqcDecompress w (ProofCarryingPqcAttest.pqcCompressBarrettCT w x)) ≤
      ProofCarryingPqcAttest.pqcDistortionCap w :=
  ProofCarryingPqcAttest.pqc_decompress_compress_distortion_bound w x hx

example (eShift : Nat) (he : eShift ≤ 1663) :
    ProofCarryingPqcAttest.pqcCompressExact .d1 ((ProofCarryingPqcAttest.PQC_MLKEM_Q + eShift - 832) % ProofCarryingPqcAttest.PQC_MLKEM_Q) = 0 ∧
    ProofCarryingPqcAttest.pqcCompressExact .d1 ((1665 + ProofCarryingPqcAttest.PQC_MLKEM_Q + eShift - 832) % ProofCarryingPqcAttest.PQC_MLKEM_Q) = 1 :=
  ProofCarryingPqcAttest.pqc_noise_margin_recovery eShift he

example (cs : List Nat) :
    ProofCarryingPqcAttest.pqcEkAllCanonicalB cs = true ↔ ProofCarryingPqcAttest.PqcEkAllCanonical cs :=
  ProofCarryingPqcAttest.pqc_ek_canonical_iff_lt_3329 cs

example (ct ctPrime kBar kRej : List Nat) (hne : ct ≠ ctPrime) :
    ProofCarryingPqcAttest.pqcFoSelect ct ctPrime kBar kRej = kRej :=
  ProofCarryingPqcAttest.pqc_fo_select_tampered_returns_implicit_reject ct ctPrime kBar kRej hne

example (leaf left right : List Nat) :
    ProofCarryingPqcAttest.pqcRfc6962LeafPreimage leaf ≠ ProofCarryingPqcAttest.pqcRfc6962NodePreimage left right :=
  ProofCarryingPqcAttest.pqc_rfc6962_leaf_node_disjoint leaf left right

example (f n q1 q2 : Nat) (hn : 3 * f + 1 ≤ n) (hq1 : n ≤ q1 + f) (hq2 : n ≤ q2 + f) :
    n + (f + 1) ≤ q1 + q2 :=
  ProofCarryingPqcAttest.pqc_bft_distinct_witness_quorum_overlap f n q1 q2 hn hq1 hq2

example (m : Nat) (att : ProofCarryingPqcAttest.PqcSocraticAttempt) (hpeek : att.peekedBeforeCommit = true) :
    ProofCarryingPqcAttest.pqcSocraticCredit att = false ∧ ProofCarryingPqcAttest.pqcSocraticMasteryStep m att = m :=
  ProofCarryingPqcAttest.pqc_socratic_peek_forfeits_credit m att hpeek

example (b : ProofCarryingPqcAttest.PqcAttestMasterBundle) (leaf left right : List Nat)
    (h : ProofCarryingPqcAttest.pqcMasterBundleAdmit b = true) :
    (b.attest.elfDivInstructions = 0 ∧ b.attest.k8RefutoVacuous = 0 ∧ 1 ≤ b.attest.landlockAbi) ∧
    (b.attest.totalWitnesses + (b.attest.maxByzantine + 1) ≤
      b.attest.validDistinctSigners + b.attest.validDistinctSigners) ∧
    ProofCarryingPqcAttest.pqcRfc6962LeafPreimage leaf ≠ ProofCarryingPqcAttest.pqcRfc6962NodePreimage left right ∧
    ProofCarryingPqcAttest.PqcEkAllCanonical b.ekCoeffs ∧
    ProofCarryingPqcAttest.pqcSocraticCredit b.socratic = true :=
  ProofCarryingPqcAttest.pqc_master_bundle_sound b leaf left right h

example :
    ProofCarryingPqcAttest.pqcMasterBundleAdmit ProofCarryingPqcAttest.canonicalPqcMasterBundle = true ∧
    ProofCarryingPqcAttest.pqcAttestAdmit ProofCarryingPqcAttest.canonicalPqcAttestState = true :=
  ProofCarryingPqcAttest.pqc_master_nonvacuous_canonical

/-- info: 'ConstellationCore.ProofCarryingPqcAttest.pqc_barrett_compress_exact_all_d' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.ProofCarryingPqcAttest.pqc_barrett_compress_exact_all_d

/-- info: 'ConstellationCore.ProofCarryingPqcAttest.pqc_decompress_compress_distortion_bound' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.ProofCarryingPqcAttest.pqc_decompress_compress_distortion_bound

/-- info: 'ConstellationCore.ProofCarryingPqcAttest.pqc_noise_margin_recovery' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.ProofCarryingPqcAttest.pqc_noise_margin_recovery

/-- info: 'ConstellationCore.ProofCarryingPqcAttest.pqc_ek_canonical_iff_lt_3329' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.ProofCarryingPqcAttest.pqc_ek_canonical_iff_lt_3329

/-- info: 'ConstellationCore.ProofCarryingPqcAttest.pqc_fo_select_tampered_returns_implicit_reject' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.ProofCarryingPqcAttest.pqc_fo_select_tampered_returns_implicit_reject

/-- info: 'ConstellationCore.ProofCarryingPqcAttest.pqc_rfc6962_leaf_node_disjoint' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.ProofCarryingPqcAttest.pqc_rfc6962_leaf_node_disjoint

/-- info: 'ConstellationCore.ProofCarryingPqcAttest.pqc_bft_distinct_witness_quorum_overlap' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.ProofCarryingPqcAttest.pqc_bft_distinct_witness_quorum_overlap

/-- info: 'ConstellationCore.ProofCarryingPqcAttest.pqc_socratic_peek_forfeits_credit' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.ProofCarryingPqcAttest.pqc_socratic_peek_forfeits_credit

/-- info: 'ConstellationCore.ProofCarryingPqcAttest.pqc_master_bundle_sound' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.ProofCarryingPqcAttest.pqc_master_bundle_sound

/-- info: 'ConstellationCore.ProofCarryingPqcAttest.pqc_master_nonvacuous_canonical' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.ProofCarryingPqcAttest.pqc_master_nonvacuous_canonical

/-! ## Pillar 55 (`v4.3.0`): `ConstellationCore.CertifiedSparseKvSkip` (10 Flagship Theorems) -/

example (init tau s : Int) (seedScores allScores : List Int)
    (hsub : ∀ x, x ∈ seedScores → x ∈ allScores)
    (hskip : s ≤ CertifiedSparseKvSkip.skListMax init seedScores - tau) :
    CertifiedSparseKvSkip.skListMax init seedScores ≤ CertifiedSparseKvSkip.skListMax init allScores ∧
    s ≤ CertifiedSparseKvSkip.skListMax init allScores - tau :=
  CertifiedSparseKvSkip.sk_splitk_seed_monotonicity init tau s seedScores allScores hsub hskip

example (epsW vMax : Int) (kept omitted : List (Int × Int))
    (hv : 0 ≤ vMax)
    (hkept_b : CertifiedSparseKvSkip.SkAllBounded vMax kept)
    (homit_b : CertifiedSparseKvSkip.SkAllBounded vMax omitted)
    (homit_c : CertifiedSparseKvSkip.SkAllWeightCapped epsW omitted)
    (hz_pos : 0 < CertifiedSparseKvSkip.skWeightTotal kept) :
    let nKeep := CertifiedSparseKvSkip.skWeightedSum kept
    let nSkip := CertifiedSparseKvSkip.skWeightedSum omitted
    let zKeep := CertifiedSparseKvSkip.skWeightTotal kept
    let wSkip := CertifiedSparseKvSkip.skWeightTotal omitted
    CertifiedSparseKvSkip.skAbsInt (nKeep * (zKeep + wSkip) - (nKeep + nSkip) * zKeep)
      ≤ 2 * ((omitted.length : Int) * epsW) * zKeep * vMax :=
  CertifiedSparseKvSkip.sk_omitted_mass_and_output_perturbation_exact epsW vMax kept omitted hv hkept_b homit_b homit_c hz_pos

example (G : Nat) (tau : Int) (blockMax mSeed mTrue : Nat → Int)
    (hseed : ∀ g, g < G → mSeed g ≤ mTrue g)
    (hgate : ∀ g, g < G → blockMax g ≤ mSeed g - tau) :
    ∀ g, g < G → ∀ s, s ≤ blockMax g → s ≤ mTrue g - tau :=
  CertifiedSparseKvSkip.sk_gqa_union_page_skip_sound G tau blockMax mSeed mTrue hseed hgate

example (bits : List Bool) :
    CertifiedSparseKvSkip.skBallotMask bits = 0 ↔ ∀ b, b ∈ bits → b = false :=
  CertifiedSparseKvSkip.sk_ballotMask_zero_iff_all_false bits

example (bits : List Bool) :
    CertifiedSparseKvSkip.skBallotMask bits < 2 ^ bits.length :=
  CertifiedSparseKvSkip.sk_ballotMask_lt_pow2 bits

example :
    CertifiedSparseKvSkip.skBallotMask (List.replicate 32 true) = CertifiedSparseKvSkip.SK_DENSE_WARP_MASK :=
  CertifiedSparseKvSkip.sk_ballotMask_replicate32_true

example (mask : Nat) (h : mask ≤ CertifiedSparseKvSkip.SK_DENSE_WARP_MASK) :
    (CertifiedSparseKvSkip.skWarpExecMode mask = 0 ∧ mask = 0) ∨
    (CertifiedSparseKvSkip.skWarpExecMode mask = 1 ∧ mask = CertifiedSparseKvSkip.SK_DENSE_WARP_MASK) ∨
    (CertifiedSparseKvSkip.skWarpExecMode mask = 2 ∧ 0 < mask ∧ mask < CertifiedSparseKvSkip.SK_DENSE_WARP_MASK) :=
  CertifiedSparseKvSkip.sk_warp_three_way_partition mask h

example (q k c : List Int) (rSq : Int)
    (hr : LinAlg.normSqIntList (CertifiedSparseKvSkip.skVecSubList k c) ≤ rSq) :
    LinAlg.dotIntList q (CertifiedSparseKvSkip.skVecSubList k c) *
      LinAlg.dotIntList q (CertifiedSparseKvSkip.skVecSubList k c) ≤
      LinAlg.normSqIntList q * rSq :=
  CertifiedSparseKvSkip.sk_page_envelope_cs_sq_sound q k c rSq hr

example (s : CertifiedSparseKvSkip.SparseKvSkipState)
    (h : CertifiedSparseKvSkip.sparseKvSkipAdmit s = true) :
    s.seedIsSubset = true ∧
    s.gqaAllHeadsDominated = true ∧
    s.cardinalityCounted = true ∧
    s.tauPositive = true ∧
    s.warpLaneCount = 32 ∧
    s.warpMask = 0 ∧
    s.k8RefutoVacuous = 0 :=
  CertifiedSparseKvSkip.sk_sparseKvSkipAdmit_sound s h

example :
    CertifiedSparseKvSkip.sparseKvSkipAdmit CertifiedSparseKvSkip.canonicalSparseKvSkipState = true ∧
    CertifiedSparseKvSkip.sparseKvSkipAdmit CertifiedSparseKvSkip.canonicalSparseKvDenseState = false ∧
    CertifiedSparseKvSkip.sparseKvExecModeAdmit CertifiedSparseKvSkip.canonicalSparseKvDenseState = true ∧
    CertifiedSparseKvSkip.skWarpExecMode CertifiedSparseKvSkip.canonicalSparseKvSkipState.warpMask = 0 ∧
    CertifiedSparseKvSkip.skWarpExecMode CertifiedSparseKvSkip.canonicalSparseKvDenseState.warpMask = 1 ∧
    CertifiedSparseKvSkip.skWarpExecMode CertifiedSparseKvSkip.canonicalSparseKvPartialState.warpMask = 2 ∧
    CertifiedSparseKvSkip.skListMax (-100) [20, 18] ≤ CertifiedSparseKvSkip.skListMax (-100) [20, 18, 4, 2, 19] :=
  CertifiedSparseKvSkip.sk_sparseKvSkip_nonvacuous_canonical

/-- info: 'ConstellationCore.CertifiedSparseKvSkip.sk_splitk_seed_monotonicity' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.CertifiedSparseKvSkip.sk_splitk_seed_monotonicity

/-- info: 'ConstellationCore.CertifiedSparseKvSkip.sk_omitted_mass_and_output_perturbation_exact' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.CertifiedSparseKvSkip.sk_omitted_mass_and_output_perturbation_exact

/-- info: 'ConstellationCore.CertifiedSparseKvSkip.sk_gqa_union_page_skip_sound' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.CertifiedSparseKvSkip.sk_gqa_union_page_skip_sound

/-- info: 'ConstellationCore.CertifiedSparseKvSkip.sk_ballotMask_zero_iff_all_false' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.CertifiedSparseKvSkip.sk_ballotMask_zero_iff_all_false

/-- info: 'ConstellationCore.CertifiedSparseKvSkip.sk_ballotMask_lt_pow2' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.CertifiedSparseKvSkip.sk_ballotMask_lt_pow2

/-- info: 'ConstellationCore.CertifiedSparseKvSkip.sk_ballotMask_replicate32_true' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.CertifiedSparseKvSkip.sk_ballotMask_replicate32_true

/-- info: 'ConstellationCore.CertifiedSparseKvSkip.sk_warp_three_way_partition' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.CertifiedSparseKvSkip.sk_warp_three_way_partition

/-- info: 'ConstellationCore.CertifiedSparseKvSkip.sk_page_envelope_cs_sq_sound' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.CertifiedSparseKvSkip.sk_page_envelope_cs_sq_sound

/-- info: 'ConstellationCore.CertifiedSparseKvSkip.sk_sparseKvSkipAdmit_sound' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.CertifiedSparseKvSkip.sk_sparseKvSkipAdmit_sound

/-- info: 'ConstellationCore.CertifiedSparseKvSkip.sk_sparseKvSkip_nonvacuous_canonical' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ConstellationCore.CertifiedSparseKvSkip.sk_sparseKvSkip_nonvacuous_canonical

end ConstellationCore.Challenge
