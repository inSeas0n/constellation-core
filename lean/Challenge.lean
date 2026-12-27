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

end ConstellationCore.Challenge
