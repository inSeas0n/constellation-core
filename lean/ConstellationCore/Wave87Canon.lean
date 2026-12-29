/-
  ConstellationCore.Wave87Canon — Pillar 27: Wave 87 Four-Pillar Synthesis Canon
  OS: VeriFence Lightweight Spectre-PHT/STL Defenses for eBPF (Gerhorst et al., arXiv:2405.00078) ·
  Crypto: LaTSEC Threshold Signatures (Arzaki et al., arXiv:2611.30063) +
          FROST2 TS-SUF-4 Group-PK Binding Factor (Wang et al., arXiv:2610.02805) ·
  Learning & Teaching: SBD Memory Model (Schill, arXiv:2610.10548) +
                       Unbounded Human Learning Leitner Queues (Reddy et al., arXiv:1602.07032) +
                       CRM Clipped-IPS LCB Policy Gate (Swaminathan & Joachims, arXiv:1502.02362) ·
  Decentralized: Universal Semidirect Product of Op-Based CRDTs (Weidner et al., arXiv:2004.04303)

  Pure-Init Lean 4.37.0 | 0 Mathlib | 0 Classical.choice | 0 Quot.sound | 0 sorryAx | <= {propext}
-/

namespace ConstellationCore.Wave87Canon

/-! ### Shared Constructive Zero-Axiom Helpers (Private, Never Exposed in Public Types) -/

private theorem bool_and_elim {a b : Bool} (h : (a && b) = true) : a = true ∧ b = true := by
  cases a with
  | false => cases h
  | true =>
      cases b with
      | false => cases h
      | true => exact ⟨rfl, rfl⟩

private theorem nat_lt_of_blt {a b : Nat} (h : Nat.blt a b = true) : a < b :=
  Nat.le_of_ble_eq_true h

private theorem nat_blt_of_lt {a b : Nat} (h : a < b) : Nat.blt a b = true :=
  Nat.ble_eq_true_of_le h

private theorem nat_blt_irrefl (a : Nat) : Nat.blt a a = false := by
  cases h : Nat.blt a a with
  | false => rfl
  | true => exact False.elim (Nat.lt_irrefl a (nat_lt_of_blt h))

private theorem nat_blt_asym {a b : Nat} (h : Nat.blt a b = true) : Nat.blt b a = false := by
  cases h2 : Nat.blt b a with
  | false => rfl
  | true => exact False.elim (Nat.lt_asymm (nat_lt_of_blt h) (nat_lt_of_blt h2))

private theorem nat_beq_false_of_blt {a b : Nat} (h : Nat.blt a b = true) : Nat.beq a b = false := by
  cases h2 : Nat.beq a b with
  | false => rfl
  | true =>
      have heq := Nat.eq_of_beq_eq_true h2
      subst heq
      exact False.elim (Nat.lt_irrefl a (nat_lt_of_blt h))

private theorem nat_beq_symm (a b : Nat) : Nat.beq a b = Nat.beq b a := by
  cases h : Nat.beq a b with
  | true =>
      have heq := Nat.eq_of_beq_eq_true h
      subst heq
      rw [Nat.beq_refl]
  | false =>
      cases h2 : Nat.beq b a with
      | false => rfl
      | true =>
          have heq := Nat.eq_of_beq_eq_true h2
          subst heq
          rw [Nat.beq_refl] at h
          cases h

private theorem nat_blt_trans {a b c : Nat}
    (h1 : Nat.blt a b = true) (h2 : Nat.blt b c = true) : Nat.blt a c = true :=
  nat_blt_of_lt (Nat.lt_trans (nat_lt_of_blt h1) (nat_lt_of_blt h2))

private theorem nat_gt_of_not_blt_not_beq {a b : Nat}
    (hlt : Nat.blt a b = false) (heq : Nat.beq a b = false) : Nat.blt b a = true := by
  have h1 : ¬ (a < b) := by
    intro h
    have ht := nat_blt_of_lt h
    rw [hlt] at ht
    cases ht
  have h2 : a ≠ b := by
    intro h
    subst h
    rw [Nat.beq_refl] at heq
    cases heq
  cases Nat.lt_trichotomy a b with
  | inl h => exact False.elim (h1 h)
  | inr h =>
      cases h with
      | inl h => exact False.elim (h2 h)
      | inr h => exact nat_blt_of_lt h

private theorem nat_add4_rearrange (a b c d : Nat) :
    (a + b) + (c + d) = (a + c) + (b + d) := by
  rw [Nat.add_assoc, ← Nat.add_assoc b c d, Nat.add_comm b c, Nat.add_assoc c b d, ← Nat.add_assoc]

private theorem int_add_sub_cancel_left (a b : Int) : (a + b) - a = b := by
  rw [Int.add_comm a b, Int.add_sub_cancel]

private theorem int_add4_rearrange (a b c d : Int) :
    (a + b) + (c + d) = (a + c) + (b + d) := by
  rw [Int.add_assoc, ← Int.add_assoc b c d, Int.add_comm b c, Int.add_assoc c b d, ← Int.add_assoc]

private theorem int_add_sub_add (a b c d : Int) :
    (a + b) - (c + d) = (a - c) + (b - d) := by
  rw [Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.sub_eq_add_neg,
      Int.neg_add, int_add4_rearrange]

private theorem nat_beq_zero_false_of_two_le {q : Nat} (hq : 2 ≤ q) : (q == 0) = false := by
  cases h : (q == 0) with
  | false => rfl
  | true =>
      have h0 : q = 0 := Nat.eq_of_beq_eq_true h
      subst h0
      cases hq

private theorem nat_eq_of_div_mod_eq (d a b : Nat)
    (hd : a / d = b / d) (hm : a % d = b % d) : a = b := by
  rw [← Nat.div_add_mod a d, ← Nat.div_add_mod b d, hd, hm]

private theorem nat_div_lt_of_lt_mul {a b c : Nat} (h : a < c * b) : a / b < c := by
  cases Nat.lt_or_ge (a / b) c with
  | inl hlt => exact hlt
  | inr hge =>
      have hm : c * b ≤ (a / b) * b := Nat.mul_le_mul_right b hge
      rw [Nat.mul_comm (a / b) b] at hm
      have hle : b * (a / b) ≤ a :=
        calc b * (a / b) ≤ b * (a / b) + a % b := Nat.le_add_right _ _
          _ = a := Nat.div_add_mod a b
      exact False.elim (Nat.not_le_of_gt h (Nat.le_trans hm hle))

/-! ==========================================================================
    SECTION 1: OS — VeriFence Lightweight Spectre-PHT/STL Defenses
    (Gerhorst et al., RAID 2024, arXiv:2405.00078)
    ========================================================================== -/

/-- Abstract eBPF stack-slot / register value classification. -/
inductive ValKind where
  | uninit
  | scalar
  | ptr
  deriving Repr, DecidableEq, BEq

/-- Architecture-agnostic VeriFence barrier distinction (`nospec_v1` vs `nospec_v4`). -/
inductive BarrierKind where
  | pht
  | stl
  deriving Repr, DecidableEq, BEq

/-- Core eBPF instruction AST modeling Spectre-PHT, Spectre-STL, and architectural safety. -/
inductive BpfInstr where
  | condBranch (branchId : Nat)
  | lfence (kind : BarrierKind)
  | maskedLoad (idx mask arrLen : Nat)
  | rawLoad (idx arrLen : Nat)
  | stackStore (prev next : ValKind)
  | ptrDeref (archIsPtr specScalarConfusion : Bool)
  | uninitRead
  deriving Repr, DecidableEq, BEq

abbrev BpfProg := List BpfInstr

/-- Pure structural bitwise AND (`0 Classical.choice`, bit-exact to `a &&& b`). -/
def bitAndAux : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | fuel + 1, a, b =>
      if a == 0 || b == 0 then 0
      else
        let bit := if a % 2 == 1 && b % 2 == 1 then 1 else 0
        bit + 2 * bitAndAux fuel (a / 2) (b / 2)

/-- Branchless bitwise index mask clamping: `idx &&& mask`. -/
def clampIdx (idx mask : Nat) : Nat :=
  bitAndAux mask idx mask

/-- A BPF stack store is critical under Spectre-STL unless a scalar overwrites a scalar. -/
def isCriticalStore (prev next : ValKind) : Bool :=
  !(prev == .scalar && next == .scalar)

/-- Structural checker ensuring every critical stack store is immediately fenced by `lfence`. -/
def allCriticalStoresFencedAux (needFence : Bool) : BpfProg → Bool
  | [] => !needFence
  | ins :: rest =>
      match ins with
      | .lfence _ => allCriticalStoresFencedAux false rest
      | .stackStore prev next =>
          if needFence then false
          else allCriticalStoresFencedAux (isCriticalStore prev next) rest
      | .condBranch _ => if needFence then false else allCriticalStoresFencedAux false rest
      | .maskedLoad _ _ _ => if needFence then false else allCriticalStoresFencedAux false rest
      | .rawLoad _ _ => if needFence then false else allCriticalStoresFencedAux false rest
      | .ptrDeref _ _ => if needFence then false else allCriticalStoresFencedAux false rest
      | .uninitRead => if needFence then false else allCriticalStoresFencedAux false rest

def allCriticalStoresFenced (prog : BpfProg) : Bool :=
  allCriticalStoresFencedAux false prog

def fenceWeight : BpfInstr → Nat
  | .lfence _ => 1
  | .condBranch _ => 0
  | .maskedLoad _ _ _ => 0
  | .rawLoad _ _ => 0
  | .stackStore _ _ => 0
  | .ptrDeref _ _ => 0
  | .uninitRead => 0

def countFences : BpfProg → Nat
  | [] => 0
  | ins :: rest => fenceWeight ins + countFences rest

def instrArchSafe : BpfInstr → Bool
  | .condBranch _ => true
  | .lfence _ => true
  | .maskedLoad _ mask arrLen => decide (mask < arrLen)
  | .rawLoad idx arrLen => decide (idx < arrLen)
  | .stackStore _ _ => true
  | .ptrDeref archIsPtr _ => archIsPtr
  | .uninitRead => false

def archSafe : BpfProg → Bool
  | [] => true
  | ins :: rest => instrArchSafe ins && archSafe rest

structure SpecState where
  specWindow : Nat
  leaked : Bool
  oobCount : Nat
  typeConfusionCount : Nat
  stlBypassCount : Nat
  fencesExecuted : Nat
  pendingCriticalStl : Bool
  deriving Repr, DecidableEq, BEq

def initSpecState : SpecState :=
  { specWindow := 0
  , leaked := false
  , oobCount := 0
  , typeConfusionCount := 0
  , stlBypassCount := 0
  , fencesExecuted := 0
  , pendingCriticalStl := false }

def flushStlViolation (st : SpecState) : SpecState :=
  if st.pendingCriticalStl then
    { st with
      leaked := true
      stlBypassCount := st.stlBypassCount + 1
      pendingCriticalStl := false }
  else
    st

def specStep (st : SpecState) (ins : BpfInstr) : SpecState :=
  match ins with
  | .lfence _ =>
      { st with
        specWindow := 0
        fencesExecuted := st.fencesExecuted + 1
        pendingCriticalStl := false }
  | .condBranch _ =>
      let s := flushStlViolation st
      { s with specWindow := s.specWindow + 1 }
  | .maskedLoad idx mask arrLen =>
      let s := flushStlViolation st
      if clampIdx idx mask < arrLen then s
      else { s with leaked := true, oobCount := s.oobCount + 1 }
  | .rawLoad idx arrLen =>
      let s := flushStlViolation st
      if s.specWindow == 0 && idx < arrLen then s
      else { s with leaked := true, oobCount := s.oobCount + 1 }
  | .stackStore prev next =>
      let s := flushStlViolation st
      if isCriticalStore prev next then { s with pendingCriticalStl := true } else s
  | .ptrDeref archIsPtr specScalarConfusion =>
      let s := flushStlViolation st
      if !archIsPtr || (s.specWindow > 0 && specScalarConfusion) then
        { s with leaked := true, typeConfusionCount := s.typeConfusionCount + 1 }
      else s
  | .uninitRead =>
      let s := flushStlViolation st
      { s with leaked := true, typeConfusionCount := s.typeConfusionCount + 1 }

def evalSpecAux (st : SpecState) : BpfProg → SpecState
  | [] => flushStlViolation st
  | ins :: rest => evalSpecAux (specStep st ins) rest

def evalSpec (prog : BpfProg) : SpecState :=
  evalSpecAux initSpecState prog

/-- VeriFence lazy instrumentation: fences only speculatively unsafe ops & critical STL stores. -/
def instrumentVeriFenceAux (inSpec : Bool) : BpfProg → BpfProg
  | [] => []
  | .condBranch bid :: rest =>
      .condBranch bid :: instrumentVeriFenceAux true rest
  | .lfence k :: rest =>
      .lfence k :: instrumentVeriFenceAux false rest
  | .maskedLoad idx mask arrLen :: rest =>
      .maskedLoad idx mask arrLen :: instrumentVeriFenceAux inSpec rest
  | .rawLoad idx arrLen :: rest =>
      if inSpec then .lfence .pht :: .rawLoad idx arrLen :: instrumentVeriFenceAux false rest
      else .rawLoad idx arrLen :: instrumentVeriFenceAux false rest
  | .stackStore prev next :: rest =>
      if isCriticalStore prev next then
        .stackStore prev next :: .lfence .stl :: instrumentVeriFenceAux false rest
      else
        .stackStore prev next :: instrumentVeriFenceAux inSpec rest
  | .ptrDeref archIsPtr specConf :: rest =>
      if inSpec && specConf then
        .lfence .pht :: .ptrDeref archIsPtr specConf :: instrumentVeriFenceAux false rest
      else
        .ptrDeref archIsPtr specConf :: instrumentVeriFenceAux inSpec rest
  | .uninitRead :: rest =>
      .uninitRead :: instrumentVeriFenceAux inSpec rest

def instrumentVeriFence (prog : BpfProg) : BpfProg :=
  instrumentVeriFenceAux false prog

def instrumentStlOnly : BpfProg → BpfProg
  | [] => []
  | ins :: rest =>
      match ins with
      | .stackStore prev next =>
          if isCriticalStore prev next then
            .stackStore prev next :: .lfence .stl :: instrumentStlOnly rest
          else
            .stackStore prev next :: instrumentStlOnly rest
      | .condBranch bid => .condBranch bid :: instrumentStlOnly rest
      | .lfence k => .lfence k :: instrumentStlOnly rest
      | .maskedLoad idx mask arrLen => .maskedLoad idx mask arrLen :: instrumentStlOnly rest
      | .rawLoad idx arrLen => .rawLoad idx arrLen :: instrumentStlOnly rest
      | .ptrDeref a s => .ptrDeref a s :: instrumentStlOnly rest
      | .uninitRead => .uninitRead :: instrumentStlOnly rest

def instrumentNaiveFence : BpfProg → BpfProg
  | [] => []
  | ins :: rest =>
      match ins with
      | .condBranch bid => .condBranch bid :: .lfence .pht :: instrumentNaiveFence rest
      | .stackStore prev next => .stackStore prev next :: .lfence .stl :: instrumentNaiveFence rest
      | .lfence k => .lfence k :: instrumentNaiveFence rest
      | .maskedLoad idx mask arrLen => .maskedLoad idx mask arrLen :: instrumentNaiveFence rest
      | .rawLoad idx arrLen => .rawLoad idx arrLen :: instrumentNaiveFence rest
      | .ptrDeref a s => .ptrDeref a s :: instrumentNaiveFence rest
      | .uninitRead => .uninitRead :: instrumentNaiveFence rest

def countVeriFence (prog : BpfProg) : Nat :=
  countFences (instrumentVeriFence prog)

def countNaiveFence (prog : BpfProg) : Nat :=
  countFences (instrumentNaiveFence prog)

structure VeriFenceCaseResult where
  archSafe : Bool
  leaked : Bool
  finalWindow : Nat
  oobCount : Nat
  typeConfusionCount : Nat
  stlBypassCount : Nat
  allCriticalFenced : Bool
  verifenceFences : Nat
  naiveFences : Nat
  dominanceOk : Bool
  accept : Bool
  deriving Repr, DecidableEq, BEq

def evalVeriFenceCase (prog : BpfProg) (applyVerifence : Bool) : VeriFenceCaseResult :=
  let aSafe := archSafe prog
  let execProg := if applyVerifence then instrumentVeriFence prog else prog
  let st := evalSpec execProg
  let allCrit := allCriticalStoresFenced execProg
  let vfFences := countFences execProg
  let nFences := countNaiveFence prog
  let domOk := decide (vfFences ≤ nFences)
  let acc := aSafe && (!st.leaked) && allCrit && domOk
  { archSafe := aSafe
  , leaked := st.leaked
  , finalWindow := st.specWindow
  , oobCount := st.oobCount
  , typeConfusionCount := st.typeConfusionCount
  , stlBypassCount := st.stlBypassCount
  , allCriticalFenced := allCrit
  , verifenceFences := vfFences
  , naiveFences := nFences
  , dominanceOk := domOk
  , accept := acc }

def verifenceAccepts (prog : BpfProg) : Bool :=
  (evalVeriFenceCase prog true).accept

def upstreamAccepts (prog : BpfProg) : Bool :=
  let inst := instrumentStlOnly prog
  archSafe prog && !(evalSpec inst).leaked && allCriticalStoresFenced inst

def fig2Prog : BpfProg :=
  [.condBranch 1, .ptrDeref true true]

def safeTemplateProg : BpfProg :=
  [.stackStore .scalar .scalar, .condBranch 1, .maskedLoad 200 15 16]

def mixedPhtStlProg : BpfProg :=
  [ .stackStore .uninit .ptr
  , .stackStore .scalar .scalar
  , .condBranch 1
  , .maskedLoad 1029 63 64
  , .condBranch 2
  , .ptrDeref true true ]

private theorem two_pow_pos : ∀ k : Nat, 0 < 2 ^ k
  | 0 => Nat.zero_lt_one
  | k + 1 => by
      have ih := two_pow_pos k
      have h : 2 ^ (k + 1) = 2 ^ k * 2 := Nat.pow_succ 2 k
      rw [h]
      exact Nat.mul_pos ih (Nat.succ_pos 1)

private theorem bit_le_mod2 (a b : Nat) :
    (if (a % 2 == 1 && b % 2 == 1) = true then 1 else 0) ≤ b % 2 := by
  cases h : (b % 2 == 1)
  · rw [Bool.and_false]; exact Nat.zero_le _
  · have h1 : b % 2 = 1 := Nat.eq_of_beq_eq_true h
    rw [h1]
    cases (a % 2 == 1)
    · exact Nat.zero_le 1
    · exact Nat.le_refl 1

private theorem bitAndAux_le_right : ∀ (fuel a b : Nat),
    bitAndAux fuel a b ≤ b
  | 0, _, b => Nat.zero_le b
  | fuel + 1, a, b => by
      change (if (a == 0 || b == 0) = true then 0 else
          (if (a % 2 == 1 && b % 2 == 1) = true then 1 else 0) +
            2 * bitAndAux fuel (a / 2) (b / 2)) ≤ b
      cases (a == 0 || b == 0)
      · change (if (a % 2 == 1 && b % 2 == 1) = true then 1 else 0) +
            2 * bitAndAux fuel (a / 2) (b / 2) ≤ b
        have hbit : (if (a % 2 == 1 && b % 2 == 1) = true then 1 else 0) ≤ b % 2 :=
          bit_le_mod2 a b
        have ih : bitAndAux fuel (a / 2) (b / 2) ≤ b / 2 :=
          bitAndAux_le_right fuel (a / 2) (b / 2)
        have h2 : 2 * bitAndAux fuel (a / 2) (b / 2) ≤ 2 * (b / 2) :=
          Nat.mul_le_mul_left 2 ih
        have hsum :
            (if (a % 2 == 1 && b % 2 == 1) = true then 1 else 0) +
              2 * bitAndAux fuel (a / 2) (b / 2) ≤ b % 2 + 2 * (b / 2) :=
          Nat.add_le_add hbit h2
        have hdiv : b % 2 + 2 * (b / 2) = b := by
          rw [Nat.add_comm]; exact Nat.div_add_mod b 2
        rw [hdiv] at hsum
        exact hsum
      · exact Nat.zero_le b

private theorem two_mul_inj : ∀ d q : Nat, 2 * d = 2 * q → d = q
  | 0, 0, _ => rfl
  | 0, _ + 1, h => nomatch h
  | _ + 1, 0, h => nomatch h
  | d + 1, q + 1, h => by
      have h' : 2 * d = 2 * q := Nat.succ.inj (Nat.succ.inj h)
      rw [two_mul_inj d q h']

private theorem bit_add_two_mul_mod2 (bit q : Nat) (hbit : bit = 0 ∨ bit = 1) :
    (bit + 2 * q) % 2 = bit := by
  rcases hbit with rfl | rfl
  · rw [Nat.zero_add, Nat.mul_mod_right]
  · rw [Nat.add_comm, Nat.mul_add_mod]

private theorem bit_add_two_mul_div2 (bit q : Nat) (hbit : bit = 0 ∨ bit = 1) :
    (bit + 2 * q) / 2 = q := by
  rcases hbit with rfl | rfl
  · rw [Nat.zero_add, Nat.mul_div_right q (Nat.succ_pos 1)]
  · rw [Nat.add_comm 1 (2 * q)]
    have hmod : (2 * q + 1) % 2 = 1 := Nat.mul_add_mod 2 q 1
    have hdm : 2 * ((2 * q + 1) / 2) + (2 * q + 1) % 2 = 2 * q + 1 :=
      Nat.div_add_mod (2 * q + 1) 2
    rw [hmod] at hdm
    have h2 : 2 * ((2 * q + 1) / 2) = 2 * q := Nat.succ.inj hdm
    exact two_mul_inj ((2 * q + 1) / 2) q h2

private theorem bit_and_mask_bit (x y : Bool) :
    (if ((if (x && y) = true then 1 else 0) == 1 && y) = true then 1 else 0) =
      (if (x && y) = true then 1 else 0) := by
  cases x <;> cases y <;> rfl

private theorem bitAndAux_idemp_right : ∀ (fuel a b : Nat),
    bitAndAux fuel (bitAndAux fuel a b) b = bitAndAux fuel a b
  | 0, _, _ => rfl
  | fuel + 1, a, b => by
      cases hzero : (a == 0 || b == 0)
      · have hbne : (b == 0) = false := by
          cases hb : (b == 0)
          · rfl
          · rw [hb, Bool.or_true] at hzero; cases hzero
        let bit : Nat := if (a % 2 == 1 && b % 2 == 1) = true then 1 else 0
        let q : Nat := bitAndAux fuel (a / 2) (b / 2)
        have hinner : bitAndAux (fuel + 1) a b = bit + 2 * q := by
          change (if (a == 0 || b == 0) = true then 0 else bit + 2 * q) = bit + 2 * q
          rw [hzero]; rfl
        rw [hinner]
        change (if ((bit + 2 * q == 0) || (b == 0)) = true then 0 else
            (if ((bit + 2 * q) % 2 == 1 && b % 2 == 1) = true then 1 else 0) +
              2 * bitAndAux fuel ((bit + 2 * q) / 2) (b / 2)) = bit + 2 * q
        have hbit_cases : bit = 0 ∨ bit = 1 := by
          dsimp [bit]
          cases (a % 2 == 1 && b % 2 == 1)
          · exact Or.inl rfl
          · exact Or.inr rfl
        cases hx0 : (bit + 2 * q == 0)
        · simp only [hbne, Bool.or_false, Bool.false_eq_true, ↓reduceIte]
          have hmod : (bit + 2 * q) % 2 = bit := bit_add_two_mul_mod2 bit q hbit_cases
          have hdiv : (bit + 2 * q) / 2 = q := bit_add_two_mul_div2 bit q hbit_cases
          rw [hmod, hdiv]
          have hbit_eq : (if (bit == 1 && b % 2 == 1) = true then 1 else 0) = bit :=
            bit_and_mask_bit (a % 2 == 1) (b % 2 == 1)
          rw [hbit_eq]
          rw [bitAndAux_idemp_right fuel (a / 2) (b / 2)]
        · simp only [Bool.true_or, ↓reduceIte]
          exact (Nat.eq_of_beq_eq_true hx0).symm
      · have hinner : bitAndAux (fuel + 1) a b = 0 := by
          change (if (a == 0 || b == 0) = true then 0 else _) = 0
          rw [hzero]; rfl
        rw [hinner]; rfl

/-- 1. Branchless bitmask clamping upper bound: `clampIdx idx mask ≤ mask`. -/
theorem clampIdx_le_mask (idx mask : Nat) :
    clampIdx idx mask ≤ mask :=
  bitAndAux_le_right mask idx mask

/-- 2. Branchless bitmask clamping stays strictly inside `arrLen` whenever `mask < arrLen`. -/
theorem clampIdx_lt_arrLen (idx mask arrLen : Nat) (hmask : mask < arrLen) :
    clampIdx idx mask < arrLen :=
  Nat.lt_of_le_of_lt (clampIdx_le_mask idx mask) hmask

/-- 3. Power-of-two array mask `2^k - 1` unconditionally clamps into `[0, 2^k)`. -/
theorem clampIdx_pow2_lt (idx k : Nat) :
    clampIdx idx (2 ^ k - 1) < 2 ^ k := by
  have hpos : 0 < 2 ^ k := two_pow_pos k
  have hlt : 2 ^ k - 1 < 2 ^ k := Nat.sub_lt hpos Nat.zero_lt_one
  exact clampIdx_lt_arrLen idx (2 ^ k - 1) (2 ^ k) hlt

/-- 4. Branchless bitmask clamping is idempotent. -/
theorem clampIdx_idempotent (idx mask : Nat) :
    clampIdx (clampIdx idx mask) mask = clampIdx idx mask :=
  bitAndAux_idemp_right mask idx mask

/-- 5. Speculation barrier `lfence` resets `specWindow` to `0`. -/
theorem lfence_resets_specWindow (st : SpecState) (k : BarrierKind) :
    (specStep st (.lfence k)).specWindow = 0 :=
  rfl

/-- 6. Speculation barrier `lfence` clears any pending critical Spectre-STL store. -/
theorem lfence_clears_pendingStl (st : SpecState) (k : BarrierKind) :
    (specStep st (.lfence k)).pendingCriticalStl = false :=
  rfl

/-- 7. Masked PHT loads never leak or increment OOB count when `mask < arrLen`. -/
theorem maskedLoad_spec_safe (st : SpecState) (idx mask arrLen : Nat)
    (hpending : st.pendingCriticalStl = false) (hmask : mask < arrLen) :
    (specStep st (.maskedLoad idx mask arrLen)).leaked = st.leaked ∧
    (specStep st (.maskedLoad idx mask arrLen)).oobCount = st.oobCount := by
  have hlt : clampIdx idx mask < arrLen := clampIdx_lt_arrLen idx mask arrLen hmask
  unfold specStep flushStlViolation
  rw [hpending]
  simp [hlt]

private theorem instrumentVeriFenceAux_allCriticalStoresFenced :
    ∀ (prog : BpfProg) (inSpec : Bool),
      allCriticalStoresFencedAux false (instrumentVeriFenceAux inSpec prog) = true
  | [], _ => rfl
  | .condBranch _ :: rest, _ => instrumentVeriFenceAux_allCriticalStoresFenced rest true
  | .lfence _ :: rest, _ => instrumentVeriFenceAux_allCriticalStoresFenced rest false
  | .maskedLoad _ _ _ :: rest, inSpec => instrumentVeriFenceAux_allCriticalStoresFenced rest inSpec
  | .rawLoad _ _ :: rest, inSpec => by
      cases inSpec
      · exact instrumentVeriFenceAux_allCriticalStoresFenced rest false
      · exact instrumentVeriFenceAux_allCriticalStoresFenced rest false
  | .stackStore prev next :: rest, inSpec => by
      cases hcrit : isCriticalStore prev next
      · simp only [instrumentVeriFenceAux, hcrit, Bool.false_eq_true, ↓reduceIte,
                   allCriticalStoresFencedAux]
        exact instrumentVeriFenceAux_allCriticalStoresFenced rest inSpec
      · simp only [instrumentVeriFenceAux, hcrit, ↓reduceIte, allCriticalStoresFencedAux]
        exact instrumentVeriFenceAux_allCriticalStoresFenced rest false
  | .ptrDeref _ specConf :: rest, inSpec => by
      cases inSpec <;> cases specConf
      · exact instrumentVeriFenceAux_allCriticalStoresFenced rest false
      · exact instrumentVeriFenceAux_allCriticalStoresFenced rest false
      · exact instrumentVeriFenceAux_allCriticalStoresFenced rest true
      · exact instrumentVeriFenceAux_allCriticalStoresFenced rest false
  | .uninitRead :: rest, inSpec => instrumentVeriFenceAux_allCriticalStoresFenced rest inSpec

/-- 8. Spectre-STL critical-store fencing soundness for all VeriFence-instrumented programs. -/
theorem instrumentVeriFence_allCriticalStoresFenced (prog : BpfProg) :
    allCriticalStoresFenced (instrumentVeriFence prog) = true :=
  instrumentVeriFenceAux_allCriticalStoresFenced prog false

private theorem evalSpecAux_instrumentVeriFenceAux_clean :
    ∀ (prog : BpfProg) (inSpec : Bool) (st : SpecState),
      archSafe prog = true →
      st.leaked = false →
      st.oobCount = 0 →
      st.typeConfusionCount = 0 →
      st.stlBypassCount = 0 →
      st.pendingCriticalStl = false →
      (inSpec = false → st.specWindow = 0) →
      let res := evalSpecAux st (instrumentVeriFenceAux inSpec prog)
      res.leaked = false ∧
      res.oobCount = 0 ∧
      res.typeConfusionCount = 0 ∧
      res.stlBypassCount = 0 ∧
      res.pendingCriticalStl = false
  | [], _, st, _, hleak, hoob, htc, hstl, hpend, _ => by
      simp only [instrumentVeriFenceAux, evalSpecAux, flushStlViolation, hpend,
                 Bool.false_eq_true, ↓reduceIte]
      exact ⟨hleak, hoob, htc, hstl, trivial⟩
  | .condBranch bid :: rest, _, st, hsafe, hleak, hoob, htc, hstl, hpend, _ => by
      simp only [archSafe, instrArchSafe, Bool.true_and] at hsafe
      simp only [instrumentVeriFenceAux, evalSpecAux]
      have hstep : specStep st (.condBranch bid) = { st with specWindow := st.specWindow + 1 } := by
        simp only [specStep, flushStlViolation, hpend, Bool.false_eq_true, ↓reduceIte]
      rw [hstep]
      exact evalSpecAux_instrumentVeriFenceAux_clean rest true
        { st with specWindow := st.specWindow + 1 }
        hsafe hleak hoob htc hstl hpend (by intro h; cases h)
  | .lfence k :: rest, _, st, hsafe, hleak, hoob, htc, hstl, _, _ => by
      simp only [archSafe, instrArchSafe, Bool.true_and] at hsafe
      simp only [instrumentVeriFenceAux, evalSpecAux, specStep]
      exact evalSpecAux_instrumentVeriFenceAux_clean rest false
        { st with specWindow := 0, fencesExecuted := st.fencesExecuted + 1, pendingCriticalStl := false }
        hsafe hleak hoob htc hstl rfl (fun _ => rfl)
  | .maskedLoad idx mask arrLen :: rest, inSpec, st, hsafe, hleak, hoob, htc, hstl, hpend, hwin => by
      simp only [archSafe, instrArchSafe, Bool.and_eq_true, decide_eq_true_eq] at hsafe
      rcases hsafe with ⟨hmask, hrest⟩
      have hlt : clampIdx idx mask < arrLen := clampIdx_lt_arrLen idx mask arrLen hmask
      simp only [instrumentVeriFenceAux, evalSpecAux]
      have hstep : specStep st (.maskedLoad idx mask arrLen) = st := by
        simp only [specStep, flushStlViolation, hpend, Bool.false_eq_true, ↓reduceIte, hlt]
      rw [hstep]
      exact evalSpecAux_instrumentVeriFenceAux_clean rest inSpec st
        hrest hleak hoob htc hstl hpend hwin
  | .rawLoad idx arrLen :: rest, inSpec, st, hsafe, hleak, hoob, htc, hstl, hpend, hwin => by
      simp only [archSafe, instrArchSafe, Bool.and_eq_true, decide_eq_true_eq] at hsafe
      rcases hsafe with ⟨hidx, hrest⟩
      have hidxb : decide (idx < arrLen) = true := decide_eq_true hidx
      cases inSpec
      · have hw0 : st.specWindow = 0 := hwin rfl
        simp only [instrumentVeriFenceAux, Bool.false_eq_true, ↓reduceIte, evalSpecAux]
        have hstep : specStep st (.rawLoad idx arrLen) = st := by
          have hz : (0 == 0) = true := rfl
          simp only [specStep, flushStlViolation, hpend, hw0, hz,
                     Bool.true_and, hidxb, Bool.false_eq_true, ↓reduceIte]
        rw [hstep]
        exact evalSpecAux_instrumentVeriFenceAux_clean rest false st
          hrest hleak hoob htc hstl hpend (fun _ => hw0)
      · simp only [instrumentVeriFenceAux, ↓reduceIte, evalSpecAux]
        let st1 : SpecState :=
          { st with specWindow := 0, fencesExecuted := st.fencesExecuted + 1, pendingCriticalStl := false }
        have hstep1 : specStep st (.lfence .pht) = st1 := rfl
        have hstep2 : specStep st1 (.rawLoad idx arrLen) = st1 := by
          have hz : (0 == 0) = true := rfl
          simp only [st1, specStep, flushStlViolation, hz,
                     Bool.true_and, hidxb, Bool.false_eq_true, ↓reduceIte]
        rw [hstep1, hstep2]
        exact evalSpecAux_instrumentVeriFenceAux_clean rest false st1
          hrest hleak hoob htc hstl rfl (fun _ => rfl)
  | .stackStore prev next :: rest, inSpec, st, hsafe, hleak, hoob, htc, hstl, hpend, hwin => by
      simp only [archSafe, instrArchSafe, Bool.true_and] at hsafe
      cases hcrit : isCriticalStore prev next
      · simp only [instrumentVeriFenceAux, hcrit, Bool.false_eq_true, ↓reduceIte, evalSpecAux]
        have hstep : specStep st (.stackStore prev next) = st := by
          simp only [specStep, flushStlViolation, hpend, hcrit, Bool.false_eq_true, ↓reduceIte]
        rw [hstep]
        exact evalSpecAux_instrumentVeriFenceAux_clean rest inSpec st
          hsafe hleak hoob htc hstl hpend hwin
      · simp only [instrumentVeriFenceAux, hcrit, ↓reduceIte, evalSpecAux]
        let st1 : SpecState := { st with pendingCriticalStl := true }
        let st2 : SpecState :=
          { st1 with specWindow := 0, fencesExecuted := st1.fencesExecuted + 1, pendingCriticalStl := false }
        have hstep1 : specStep st (.stackStore prev next) = st1 := by
          simp only [st1, specStep, flushStlViolation, hpend, hcrit, Bool.false_eq_true, ↓reduceIte]
        have hstep2 : specStep st1 (.lfence .stl) = st2 := rfl
        rw [hstep1, hstep2]
        exact evalSpecAux_instrumentVeriFenceAux_clean rest false st2
          hsafe hleak hoob htc hstl rfl (fun _ => rfl)
  | .ptrDeref archIsPtr specConf :: rest, inSpec, st, hsafe, hleak, hoob, htc, hstl, hpend, hwin => by
      simp only [archSafe, instrArchSafe, Bool.and_eq_true] at hsafe
      rcases hsafe with ⟨hptr, hrest⟩
      subst hptr
      cases inSpec <;> cases specConf
      · have hw0 : st.specWindow = 0 := hwin rfl
        simp only [instrumentVeriFenceAux, Bool.and_self, Bool.false_eq_true, ↓reduceIte, evalSpecAux]
        have hstep : specStep st (.ptrDeref true false) = st := by
          simp only [specStep, flushStlViolation, hpend, Bool.not_true, Bool.and_false,
                     Bool.or_self, Bool.false_eq_true, ↓reduceIte]
        rw [hstep]
        exact evalSpecAux_instrumentVeriFenceAux_clean rest false st
          hrest hleak hoob htc hstl hpend (fun _ => hw0)
      · have hw0 : st.specWindow = 0 := hwin rfl
        simp only [instrumentVeriFenceAux, Bool.false_and, Bool.false_eq_true, ↓reduceIte, evalSpecAux]
        have h0 : decide (0 > 0) = false := rfl
        have hstep : specStep st (.ptrDeref true true) = st := by
          simp only [specStep, flushStlViolation, hpend, hw0, h0, Bool.not_true,
                     Bool.false_and, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
        rw [hstep]
        exact evalSpecAux_instrumentVeriFenceAux_clean rest false st
          hrest hleak hoob htc hstl hpend (fun _ => hw0)
      · simp only [instrumentVeriFenceAux, Bool.and_false, Bool.false_eq_true, ↓reduceIte, evalSpecAux]
        have hstep : specStep st (.ptrDeref true false) = st := by
          simp only [specStep, flushStlViolation, hpend, Bool.not_true, Bool.and_false,
                     Bool.or_self, Bool.false_eq_true, ↓reduceIte]
        rw [hstep]
        exact evalSpecAux_instrumentVeriFenceAux_clean rest true st
          hrest hleak hoob htc hstl hpend hwin
      · simp only [instrumentVeriFenceAux, Bool.and_self, ↓reduceIte, evalSpecAux]
        let st1 : SpecState :=
          { st with specWindow := 0, fencesExecuted := st.fencesExecuted + 1, pendingCriticalStl := false }
        have hstep1 : specStep st (.lfence .pht) = st1 := rfl
        have h0 : decide (0 > 0) = false := rfl
        have hstep2 : specStep st1 (.ptrDeref true true) = st1 := by
          simp only [st1, specStep, flushStlViolation, h0, Bool.not_true,
                     Bool.false_and, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
        rw [hstep1, hstep2]
        exact evalSpecAux_instrumentVeriFenceAux_clean rest false st1
          hrest hleak hoob htc hstl rfl (fun _ => rfl)
  | .uninitRead :: _, _, _, hsafe, _, _, _, _, _, _ => by
      simp only [archSafe, instrArchSafe, Bool.false_and] at hsafe
      cases hsafe

private theorem countFences_verifenceAux_le_naive :
    ∀ (prog : BpfProg) (inSpec : Bool),
      countFences (instrumentVeriFenceAux inSpec prog) ≤
        countFences (instrumentNaiveFence prog) + (if inSpec then 1 else 0)
  | [], inSpec => by
      cases inSpec <;> exact Nat.zero_le _
  | .condBranch _ :: rest, inSpec => by
      have ih := countFences_verifenceAux_le_naive rest true
      simp only [instrumentVeriFenceAux, instrumentNaiveFence, countFences, fenceWeight,
                 Nat.zero_add, ↓reduceIte] at ih ⊢
      cases inSpec
      · simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
        rw [Nat.add_comm 1]
        exact ih
      · simp only [↓reduceIte]
        rw [Nat.add_comm 1]
        exact Nat.le_trans ih (Nat.le_add_right _ 1)
  | .lfence _ :: rest, inSpec => by
      have ih := countFences_verifenceAux_le_naive rest false
      simp only [instrumentVeriFenceAux, instrumentNaiveFence, countFences, fenceWeight,
                 Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at ih ⊢
      have h1 := Nat.add_le_add_left ih 1
      cases inSpec
      · simpa using h1
      · simp only [↓reduceIte]
        exact Nat.le_trans h1 (Nat.le_add_right _ 1)
  | .maskedLoad _ _ _ :: rest, inSpec => by
      have ih := countFences_verifenceAux_le_naive rest inSpec
      simpa [instrumentVeriFenceAux, instrumentNaiveFence, countFences, fenceWeight] using ih
  | .rawLoad _ _ :: rest, inSpec => by
      have ih := countFences_verifenceAux_le_naive rest false
      simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at ih
      cases inSpec
      · simpa [instrumentVeriFenceAux, instrumentNaiveFence, countFences, fenceWeight] using ih
      · simp only [instrumentVeriFenceAux, instrumentNaiveFence, countFences, fenceWeight,
                   Nat.zero_add, ↓reduceIte]
        rw [Nat.add_comm 1]
        exact Nat.add_le_add_right ih 1
  | .stackStore prev next :: rest, inSpec => by
      cases hcrit : isCriticalStore prev next
      · have ih := countFences_verifenceAux_le_naive rest inSpec
        simp only [instrumentVeriFenceAux, hcrit, Bool.false_eq_true, ↓reduceIte,
                   instrumentNaiveFence, countFences, fenceWeight, Nat.zero_add]
        exact Nat.le_trans ih (Nat.add_le_add_right (Nat.le_add_left _ 1) _)
      · have ih := countFences_verifenceAux_le_naive rest false
        simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at ih
        simp only [instrumentVeriFenceAux, hcrit, ↓reduceIte,
                   instrumentNaiveFence, countFences, fenceWeight, Nat.zero_add]
        have h1 := Nat.add_le_add_left ih 1
        cases inSpec
        · simpa using h1
        · simp only [↓reduceIte]
          exact Nat.le_trans h1 (Nat.le_add_right _ 1)
  | .ptrDeref _ specConf :: rest, inSpec => by
      cases inSpec <;> cases specConf
      · simpa [instrumentVeriFenceAux, instrumentNaiveFence, countFences, fenceWeight] using
          countFences_verifenceAux_le_naive rest false
      · simpa [instrumentVeriFenceAux, instrumentNaiveFence, countFences, fenceWeight] using
          countFences_verifenceAux_le_naive rest false
      · simpa [instrumentVeriFenceAux, instrumentNaiveFence, countFences, fenceWeight] using
          countFences_verifenceAux_le_naive rest true
      · have ih := countFences_verifenceAux_le_naive rest false
        simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at ih
        simp only [instrumentVeriFenceAux, Bool.and_self, ↓reduceIte,
                   instrumentNaiveFence, countFences, fenceWeight, Nat.zero_add]
        rw [Nat.add_comm 1]
        exact Nat.add_le_add_right ih 1
  | .uninitRead :: rest, inSpec => by
      simpa [instrumentVeriFenceAux, instrumentNaiveFence, countFences, fenceWeight] using
        countFences_verifenceAux_le_naive rest inSpec

/-- 9. VeriFence fence-count dominance: `countVeriFence prog ≤ countNaiveFence prog`. -/
theorem verifence_dominates_naive (prog : BpfProg) :
    countVeriFence prog ≤ countNaiveFence prog := by
  have h := countFences_verifenceAux_le_naive prog false
  simpa [countVeriFence, countNaiveFence, instrumentVeriFence] using h

/-- 10. VeriFence arch-safe zero-rejection & speculative non-leakage guarantee. -/
theorem archSafe_implies_verifenceAccepts (prog : BpfProg) (hsafe : archSafe prog = true) :
    verifenceAccepts prog = true := by
  unfold verifenceAccepts evalVeriFenceCase
  have hleak : (evalSpec (instrumentVeriFence prog)).leaked = false :=
    (evalSpecAux_instrumentVeriFenceAux_clean prog false initSpecState
      hsafe rfl rfl rfl rfl rfl (fun _ => rfl)).1
  have hcrit : allCriticalStoresFenced (instrumentVeriFence prog) = true :=
    instrumentVeriFence_allCriticalStoresFenced prog
  have hdom : decide (countFences (instrumentVeriFence prog) ≤ countNaiveFence prog) = true :=
    decide_eq_true (verifence_dominates_naive prog)
  simp only [↓reduceIte, hsafe, hleak, hcrit, hdom, Bool.not_false, Bool.and_self]

/-! ==========================================================================
    SECTION 2: Cryptography — LaTSEC (arXiv:2611.30063) +
               FROST2 TS-SUF-4 Binding Factor (arXiv:2610.02805)
    ========================================================================== -/

abbrev VecZ := List Int
abbrev MatZ := List VecZ
abbrev ByteSeq := List Nat

def qDilithium : Nat := 8380417
def u32Limit : Nat := 4294967296

def vecZero (d : Nat) : VecZ := List.replicate d 0

def vecAdd : VecZ → VecZ → VecZ
  | [], _ => []
  | _, [] => []
  | x :: xs, y :: ys => (x + y) :: vecAdd xs ys

def vecSub : VecZ → VecZ → VecZ
  | [], _ => []
  | _, [] => []
  | x :: xs, y :: ys => (x - y) :: vecSub xs ys

def vecScale (k : Int) (v : VecZ) : VecZ :=
  v.map (fun x => k * x)

def dotProd : VecZ → VecZ → Int
  | [], _ => 0
  | _, [] => 0
  | a :: as, b :: bs => a * b + dotProd as bs

def matVecMul (A : MatZ) (x : VecZ) : VecZ :=
  A.map (fun row => dotProd row x)

def vecL1Norm : VecZ → Nat
  | [] => 0
  | x :: xs => x.natAbs + vecL1Norm xs

def modPos (x : Int) (q : Nat) : Int :=
  if q == 0 then x else x % Int.ofNat q

def allZeroMod (q : Nat) : VecZ → Bool
  | [] => true
  | x :: xs => decide (modPos x q = 0) && allZeroMod q xs

structure HonestSignerInput where
  partyId : Nat
  lam     : Int
  s       : VecZ
  r       : VecZ
  deriving Repr, DecidableEq

def honestAggS (dim : Nat) : List HonestSignerInput → VecZ
  | [] => vecZero dim
  | x :: xs => vecAdd (vecScale x.lam x.s) (honestAggS dim xs)

def honestAggZ (c : Int) (dim : Nat) : List HonestSignerInput → VecZ
  | [] => vecZero dim
  | x :: xs => vecAdd (vecScale x.lam (vecAdd (vecScale c x.s) x.r)) (honestAggZ c dim xs)

def honestAggW (A : MatZ) : List HonestSignerInput → VecZ
  | [] => vecZero A.length
  | x :: xs => vecAdd (vecScale x.lam (matVecMul A x.r)) (honestAggW A xs)

def AllHonestDim (dim : Nat) : List HonestSignerInput → Prop
  | [] => True
  | x :: xs => x.s.length = dim ∧ x.r.length = dim ∧ AllHonestDim dim xs

structure PartialSig where
  partyId : Nat
  lam     : Int
  t_i     : VecZ
  w_i     : VecZ
  z_i     : VecZ
  deriving Repr, DecidableEq

def mkHonestPartial (pid : Nat) (lam : Int) (A : MatZ) (c : Int) (s r : VecZ) : PartialSig :=
  { partyId := pid
    lam := lam
    t_i := matVecMul A s
    w_i := matVecMul A r
    z_i := vecAdd (vecScale c s) r }

def weightInvertibleModQ (lam : Int) (q : Nat) : Bool :=
  Nat.ble 2 q && !(decide (modPos lam q = 0))

def weightAdmissible (lam : Int) (q : Nat) : Bool :=
  Nat.ble 2 q && Nat.blt 0 lam.natAbs && Nat.blt lam.natAbs q

def partialResidualVec (A : MatZ) (c : Int) (p : PartialSig) : VecZ :=
  vecSub (vecSub (matVecMul A p.z_i) (vecScale c p.t_i)) p.w_i

def partialResidualOk (A : MatZ) (c : Int) (q : Nat) (p : PartialSig) : Bool :=
  Nat.beq p.t_i.length A.length &&
  Nat.beq p.w_i.length A.length &&
  allZeroMod q (partialResidualVec A c p)

def partialNormOk (b1 : Nat) (p : PartialSig) : Bool :=
  Nat.ble (vecL1Norm p.z_i) b1

def blameParty (A : MatZ) (c : Int) (q : Nat) (b1 : Nat) (p : PartialSig) : Bool :=
  !(weightInvertibleModQ p.lam q) || !(partialResidualOk A c q p) || !(partialNormOk b1 p)

def identifyCheaters (A : MatZ) (c : Int) (q : Nat) (b1 : Nat) : List PartialSig → List Nat
  | [] => []
  | p :: ps =>
      if blameParty A c q b1 p then
        p.partyId :: identifyCheaters A c q b1 ps
      else
        identifyCheaters A c q b1 ps

def aggregateZ (partials : List PartialSig) (dim : Nat) : VecZ :=
  partials.foldr (fun p acc => vecAdd (vecScale p.lam p.z_i) acc) (vecZero dim)

def aggregateT (partials : List PartialSig) (rows : Nat) : VecZ :=
  partials.foldr (fun p acc => vecAdd (vecScale p.lam p.t_i) acc) (vecZero rows)

def aggregateW (partials : List PartialSig) (rows : Nat) : VecZ :=
  partials.foldr (fun p acc => vecAdd (vecScale p.lam p.w_i) acc) (vecZero rows)

def totalWeightL1 : List PartialSig → Nat
  | [] => 0
  | p :: ps => p.lam.natAbs + totalWeightL1 ps

def AllDimEq (dim : Nat) : List PartialSig → Prop
  | [] => True
  | p :: ps => p.z_i.length = dim ∧ AllDimEq dim ps

def AllNormBounded (b1 : Nat) : List PartialSig → Prop
  | [] => True
  | p :: ps => vecL1Norm p.z_i ≤ b1 ∧ AllNormBounded b1 ps

def frost2DomainTag : ByteSeq :=
  [70, 82, 79, 83, 84, 50, 45, 84, 83, 45, 83, 85, 70, 45, 52]

def legacyFrost2TsSuf2Tag : ByteSeq :=
  [70, 82, 79, 83, 84, 50, 45, 84, 83, 45, 83, 85, 70, 45, 50]

def encodeU32Be (n : Nat) : ByteSeq :=
  [(n / 16777216) % 256, (n / 65536) % 256, (n / 256) % 256, n % 256]

def lenPrefix (xs : ByteSeq) : ByteSeq :=
  encodeU32Be xs.length ++ xs

def frost2BindingTranscript (pk msg commitList : ByteSeq) : ByteSeq :=
  frost2DomainTag ++ lenPrefix pk ++ lenPrefix msg ++ lenPrefix commitList

def legacyFrost2TsSuf2Transcript (msg commitList : ByteSeq) : ByteSeq :=
  legacyFrost2TsSuf2Tag ++ lenPrefix msg ++ lenPrefix commitList

def mutatedOmitPkTranscript (msg commitList : ByteSeq) : ByteSeq :=
  frost2DomainTag ++ lenPrefix msg ++ lenPrefix commitList

def frost2PkBoundOk (pk msg commitList claimedTranscript : ByteSeq) : Bool :=
  Nat.blt 0 pk.length && (claimedTranscript == frost2BindingTranscript pk msg commitList)

structure LatsecSession where
  q                 : Nat
  b1                : Nat
  dim               : Nat
  c                 : Int
  matA              : MatZ
  pk                : ByteSeq
  altPk             : ByteSeq
  msg               : ByteSeq
  commitList        : ByteSeq
  claimedTranscript : ByteSeq
  partials          : List PartialSig
  deriving Repr, DecidableEq

structure SessionVerdict where
  accept            : Bool
  cheaters          : List Nat
  pkBoundOk         : Bool
  altPkDistinct     : Bool
  aggResidualOk     : Bool
  aggNormOk         : Bool
  aggZL1            : Nat
  aggL1Bound        : Nat
  deriving Repr, DecidableEq

def evaluateLatsecSession (s : LatsecSession) : SessionVerdict :=
  let cheaters := identifyCheaters s.matA s.c s.q s.b1 s.partials
  let tr := frost2BindingTranscript s.pk s.msg s.commitList
  let altTr := frost2BindingTranscript s.altPk s.msg s.commitList
  let pkBoundOk := frost2PkBoundOk s.pk s.msg s.commitList s.claimedTranscript
  let altPkDistinct := !(tr == altTr)
  let aggZ := aggregateZ s.partials s.dim
  let aggT := aggregateT s.partials s.matA.length
  let aggW := aggregateW s.partials s.matA.length
  let aggResVec := vecSub (vecSub (matVecMul s.matA aggZ) (vecScale s.c aggT)) aggW
  let aggResidualOk := allZeroMod s.q aggResVec
  let aggZL1 := vecL1Norm aggZ
  let aggL1Bound := totalWeightL1 s.partials * s.b1
  let aggNormOk := Nat.ble aggZL1 aggL1Bound
  let accept :=
    Nat.blt 0 s.partials.length &&
    cheaters.isEmpty &&
    pkBoundOk &&
    aggResidualOk &&
    aggNormOk
  { accept := accept
    cheaters := cheaters
    pkBoundOk := pkBoundOk
    altPkDistinct := altPkDistinct
    aggResidualOk := aggResidualOk
    aggNormOk := aggNormOk
    aggZL1 := aggZL1
    aggL1Bound := aggL1Bound }

def witnessPk1 : ByteSeq := [11, 22, 33, 44]
def witnessPk2 : ByteSeq := [55, 66, 77, 88]
def witnessMsg : ByteSeq := [104, 101, 108, 108, 111]
def witnessB : ByteSeq := [1, 2, 3, 4, 5, 6]

def witnessHonestSession : LatsecSession :=
  let matA : MatZ := [[5, -2, 1], [3, 4, -1]]
  let c : Int := 3
  let p1 := mkHonestPartial 1 1 matA c [2, -1, 1] [4, -3, 2]
  let p2 := mkHonestPartial 2 (-2) matA c [-1, 2, 0] [2, 1, -2]
  let p3 := mkHonestPartial 3 1 matA c [1, 1, -1] [-2, 3, 1]
  { q := qDilithium
    b1 := 25
    dim := 3
    c := c
    matA := matA
    pk := witnessPk1
    altPk := witnessPk2
    msg := witnessMsg
    commitList := witnessB
    claimedTranscript := frost2BindingTranscript witnessPk1 witnessMsg witnessB
    partials := [p1, p2, p3] }

def witnessForgedPartial : PartialSig :=
  let matA : MatZ := [[3, 1], [2, 5]]
  let h := mkHonestPartial 1 1 matA 2 [1, 2] [3, -1]
  { h with z_i := vecAdd h.z_i [1, 0] }

private theorem vecZero_length (d : Nat) : (vecZero d).length = d := List.length_replicate
private theorem vecScale_length (k : Int) (v : VecZ) : (vecScale k v).length = v.length := List.length_map _
private theorem matVecMul_length (A : MatZ) (x : VecZ) : (matVecMul A x).length = A.length := List.length_map _
private theorem vecZero_succ (d : Nat) : vecZero (d + 1) = 0 :: vecZero d := rfl
private theorem vecScale_cons (k x : Int) (xs : VecZ) : vecScale k (x :: xs) = (k * x) :: vecScale k xs := rfl
private theorem matVecMul_cons (row : VecZ) (rows : MatZ) (x : VecZ) :
    matVecMul (row :: rows) x = dotProd row x :: matVecMul rows x := rfl
private theorem aggregateZ_cons (p : PartialSig) (ps : List PartialSig) (dim : Nat) :
    aggregateZ (p :: ps) dim = vecAdd (vecScale p.lam p.z_i) (aggregateZ ps dim) := rfl

private theorem vecAdd_length {u v : VecZ} (h : u.length = v.length) :
    (vecAdd u v).length = u.length := by
  induction u generalizing v with
  | nil => rfl
  | cons x xs ih =>
      cases v with
      | nil => cases h
      | cons y ys =>
          simp only [vecAdd, List.length_cons] at h ⊢
          exact congrArg Nat.succ (ih (Nat.succ.inj h))

private theorem vecScale_zero (k : Int) (d : Nat) :
    vecScale k (vecZero d) = vecZero d := by
  induction d with
  | zero => rfl
  | succ d' ih =>
      simp only [vecZero, List.replicate, vecScale, List.map, Int.mul_zero]
      exact congrArg (0 :: ·) ih

private theorem vecScale_add (k : Int) {u v : VecZ} (h : u.length = v.length) :
    vecScale k (vecAdd u v) = vecAdd (vecScale k u) (vecScale k v) := by
  induction u generalizing v with
  | nil => rfl
  | cons x xs ih =>
      cases v with
      | nil => cases h
      | cons y ys =>
          simp only [vecScale, vecAdd, List.map, Int.mul_add]
          exact congrArg _ (ih (Nat.succ.inj h))

private theorem vecScale_mul (a b : Int) (v : VecZ) :
    vecScale a (vecScale b v) = vecScale (a * b) v := by
  induction v with
  | nil => rfl
  | cons x xs ih => rw [vecScale_cons, vecScale_cons, vecScale_cons, ← Int.mul_assoc, ih]

private theorem vecScale_comm (a b : Int) (v : VecZ) :
    vecScale a (vecScale b v) = vecScale b (vecScale a v) := by
  rw [vecScale_mul, vecScale_mul, Int.mul_comm]

private theorem vecSub_add_cancel {u v : VecZ} (h : u.length = v.length) :
    vecSub (vecAdd u v) u = v := by
  induction u generalizing v with
  | nil =>
      cases v with
      | nil => rfl
      | cons _ _ => cases h
  | cons x xs ih =>
      cases v with
      | nil => cases h
      | cons y ys =>
          simp only [vecAdd, vecSub]
          rw [int_add_sub_cancel_left x y, ih (Nat.succ.inj h)]

private theorem vecSub_self (u : VecZ) : vecSub u u = vecZero u.length := by
  induction u with
  | nil => rfl
  | cons x xs ih =>
      simp only [vecSub, vecZero, List.length_cons, List.replicate, Int.sub_self]
      exact congrArg (0 :: ·) ih

private theorem vecSub_add_dist {a1 a2 b1 b2 : VecZ}
    (ha : a1.length = a2.length) (hb : b1.length = b2.length) (hab : a1.length = b1.length) :
    vecSub (vecAdd a1 a2) (vecAdd b1 b2) = vecAdd (vecSub a1 b1) (vecSub a2 b2) := by
  induction a1 generalizing a2 b1 b2 with
  | nil =>
      cases a2 with
      | cons _ _ => cases ha
      | nil =>
          cases b1 with
          | cons _ _ => cases hab
          | nil =>
              cases b2 with
              | cons _ _ => cases hb
              | nil => rfl
  | cons x1 xs1 ih =>
      cases a2 with
      | nil => cases ha
      | cons x2 xs2 =>
          cases b1 with
          | nil => cases hab
          | cons y1 ys1 =>
              cases b2 with
              | nil => cases hb
              | cons y2 ys2 =>
                  simp only [vecAdd, vecSub]
                  rw [int_add_sub_add x1 x2 y1 y2,
                      ih (Nat.succ.inj ha) (Nat.succ.inj hb) (Nat.succ.inj hab)]

private theorem dotProd_zero_right (row : VecZ) (d : Nat) :
    dotProd row (vecZero d) = 0 := by
  induction row generalizing d with
  | nil => rfl
  | cons a as ih =>
      cases d with
      | zero => rfl
      | succ d' =>
          simp only [vecZero, List.replicate, dotProd, Int.mul_zero, Int.zero_add]
          exact ih d'

private theorem matVecMul_zero (A : MatZ) (d : Nat) :
    matVecMul A (vecZero d) = vecZero A.length := by
  induction A with
  | nil => rfl
  | cons row rows ih =>
      rw [matVecMul_cons, dotProd_zero_right, List.length_cons, vecZero_succ, ih]

private theorem dotProd_scale_right (row x : VecZ) (k : Int) :
    dotProd row (vecScale k x) = k * dotProd row x := by
  induction row generalizing x with
  | nil => simp only [dotProd, Int.mul_zero]
  | cons a as ih =>
      cases x with
      | nil => simp only [vecScale, List.map, dotProd, Int.mul_zero]
      | cons b bs =>
          rw [vecScale_cons, dotProd, dotProd, ih bs, Int.mul_add]
          have h1 : a * (k * b) = k * (a * b) := by
            rw [← Int.mul_assoc, Int.mul_comm a k, Int.mul_assoc]
          rw [h1]

private theorem dotProd_add_right (row x y : VecZ) (hxy : x.length = y.length) :
    dotProd row (vecAdd x y) = dotProd row x + dotProd row y := by
  induction row generalizing x y with
  | nil => simp only [dotProd, Int.add_zero]
  | cons a as ih =>
      cases x with
      | nil =>
          cases y with
          | nil => simp only [vecAdd, dotProd, Int.add_zero]
          | cons _ _ => cases hxy
      | cons b bs =>
          cases y with
          | nil => cases hxy
          | cons d ds =>
              simp only [vecAdd, dotProd, ih bs ds (Nat.succ.inj hxy), Int.mul_add]
              exact int_add4_rearrange (a * b) (a * d) (dotProd as bs) (dotProd as ds)

private theorem matVecMul_scale (A : MatZ) (k : Int) (x : VecZ) :
    matVecMul A (vecScale k x) = vecScale k (matVecMul A x) := by
  induction A with
  | nil => rfl
  | cons row rows ih =>
      rw [matVecMul_cons, matVecMul_cons, vecScale_cons, dotProd_scale_right, ih]

private theorem matVecMul_add (A : MatZ) {x y : VecZ} (hxy : x.length = y.length) :
    matVecMul A (vecAdd x y) = vecAdd (matVecMul A x) (matVecMul A y) := by
  induction A with
  | nil => rfl
  | cons row rows ih =>
      simp only [matVecMul, vecAdd, List.map, dotProd_add_right row x y hxy]
      exact congrArg _ ih

private theorem honestAggS_length (dim : Nat) (xs : List HonestSignerInput)
    (h : AllHonestDim dim xs) : (honestAggS dim xs).length = dim := by
  induction xs with
  | nil => exact vecZero_length dim
  | cons x rest ih =>
      unfold AllHonestDim at h
      unfold honestAggS
      have h1 : (vecScale x.lam x.s).length = dim := by rw [vecScale_length, h.1]
      have h2 : (honestAggS dim rest).length = dim := ih h.2.2
      rw [vecAdd_length (Eq.trans h1 h2.symm), h1]

private theorem honestAggZ_length (c : Int) (dim : Nat) (xs : List HonestSignerInput)
    (h : AllHonestDim dim xs) : (honestAggZ c dim xs).length = dim := by
  induction xs with
  | nil => exact vecZero_length dim
  | cons x rest ih =>
      unfold AllHonestDim at h
      unfold honestAggZ
      have hs : (vecScale c x.s).length = x.r.length := by rw [vecScale_length, h.1, h.2.1]
      have hz : (vecAdd (vecScale c x.s) x.r).length = dim := by
        rw [vecAdd_length hs, vecScale_length, h.1]
      have h1 : (vecScale x.lam (vecAdd (vecScale c x.s) x.r)).length = dim := by
        rw [vecScale_length, hz]
      have h2 : (honestAggZ c dim rest).length = dim := ih h.2.2
      rw [vecAdd_length (Eq.trans h1 h2.symm), h1]

private theorem aggregateZ_length (dim : Nat) (partials : List PartialSig)
    (h : AllDimEq dim partials) : (aggregateZ partials dim).length = dim := by
  induction partials with
  | nil => exact vecZero_length dim
  | cons p ps ih =>
      unfold AllDimEq at h
      rw [aggregateZ_cons]
      have h1 : (vecScale p.lam p.z_i).length = dim := by rw [vecScale_length, h.1]
      have h2 : (aggregateZ ps dim).length = dim := ih h.2
      rw [vecAdd_length (Eq.trans h1 h2.symm), h1]

private theorem vecL1Norm_zero (d : Nat) : vecL1Norm (vecZero d) = 0 := by
  induction d with
  | zero => rfl
  | succ d' ih => rw [vecZero_succ, vecL1Norm, ih]; rfl

private theorem vecL1Norm_scale (k : Int) (v : VecZ) :
    vecL1Norm (vecScale k v) = k.natAbs * vecL1Norm v := by
  induction v with
  | nil => simp only [vecScale, List.map, vecL1Norm, Nat.mul_zero]
  | cons x xs ih => rw [vecScale_cons, vecL1Norm, vecL1Norm, Int.natAbs_mul, ih, Nat.mul_add]

private theorem vecL1Norm_add_le (u v : VecZ) (h : u.length = v.length) :
    vecL1Norm (vecAdd u v) ≤ vecL1Norm u + vecL1Norm v := by
  induction u generalizing v with
  | nil =>
      cases v with
      | nil => exact Nat.le_refl 0
      | cons _ _ => cases h
  | cons x xs ih =>
      cases v with
      | nil => cases h
      | cons y ys =>
          simp only [vecAdd, vecL1Norm]
          have hSum := Nat.add_le_add (Int.natAbs_add_le x y) (ih ys (Nat.succ.inj h))
          rw [nat_add4_rearrange] at hSum
          exact hSum

private theorem modPos_zero (q : Nat) : modPos 0 q = 0 := by
  unfold modPos
  cases h : (q == 0) with
  | true => rfl
  | false => simp only [Bool.false_eq_true, ↓reduceIte, Int.zero_emod]

private theorem allZeroMod_vecZero (q d : Nat) : allZeroMod q (vecZero d) = true := by
  induction d with
  | zero => rfl
  | succ d' ih =>
      simp only [vecZero, List.replicate, allZeroMod, modPos_zero, decide_true, Bool.true_and]
      exact ih

private theorem encodeU32Be_inj {a b : Nat} (ha : a < u32Limit) (hb : b < u32Limit)
    (heq : encodeU32Be a = encodeU32Be b) : a = b := by
  unfold u32Limit at ha hb
  unfold encodeU32Be at heq
  injection heq with h0 t1
  injection t1 with h1 t2
  injection t2 with h2 t3
  injection t3 with h3 _
  have ha3 : a / 16777216 < 256 := nat_div_lt_of_lt_mul ha
  have hb3 : b / 16777216 < 256 := nat_div_lt_of_lt_mul hb
  have hd3 : a / 16777216 = b / 16777216 := by
    rw [Nat.mod_eq_of_lt ha3, Nat.mod_eq_of_lt hb3] at h0
    exact h0
  have hd2 : a / 65536 = b / 65536 := by
    apply nat_eq_of_div_mod_eq 256
    · rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul]; exact hd3
    · exact h1
  have hd1 : a / 256 = b / 256 := by
    apply nat_eq_of_div_mod_eq 256
    · rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul]; exact hd2
    · exact h2
  exact nat_eq_of_div_mod_eq 256 a b hd1 h3

private theorem list_append_eq_left_inj {α : Type} {l1 l2 r1 r2 : List α}
    (hlen : l1.length = l2.length) (heq : l1 ++ r1 = l2 ++ r2) : l1 = l2 ∧ r1 = r2 := by
  induction l1 generalizing l2 with
  | nil =>
      cases l2 with
      | nil => exact ⟨rfl, heq⟩
      | cons _ _ => cases hlen
  | cons x xs ih =>
      cases l2 with
      | nil => cases hlen
      | cons y ys =>
          simp only [List.cons_append] at heq
          injection heq with hxy hrest
          have ⟨hxs, hr⟩ := ih (Nat.succ.inj hlen) hrest
          exact ⟨by rw [hxy, hxs], hr⟩

private theorem lenPrefix_append_inj {xs ys r1 r2 : ByteSeq}
    (hx : xs.length < u32Limit) (hy : ys.length < u32Limit)
    (heq : lenPrefix xs ++ r1 = lenPrefix ys ++ r2) : xs = ys ∧ r1 = r2 := by
  unfold lenPrefix at heq
  rw [List.append_assoc, List.append_assoc] at heq
  have ⟨hEnc, hRest⟩ := list_append_eq_left_inj
    (by rfl : (encodeU32Be xs.length).length = (encodeU32Be ys.length).length) heq
  have hLen := encodeU32Be_inj hx hy hEnc
  exact list_append_eq_left_inj hLen hRest

/-- 11. LaTSEC Eq. (1) exact scalar 2-party linear reconstruction-as-aggregation. -/
theorem eq1_scalar_two_party (A c s1 s2 r1 r2 l1 l2 : Int) :
    A * (l1 * (c * s1 + r1) + l2 * (c * s2 + r2)) - c * (A * (l1 * s1 + l2 * s2)) =
    l1 * (A * r1) + l2 * (A * r2) := by
  have h1 : A * (l1 * (c * s1 + r1) + l2 * (c * s2 + r2)) =
      c * (A * (l1 * s1 + l2 * s2)) + (l1 * (A * r1) + l2 * (A * r2)) := by
    rw [Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_add]
    have e1 : A * (l1 * (c * s1)) = c * (A * (l1 * s1)) := by
      rw [← Int.mul_assoc, ← Int.mul_assoc, Int.mul_comm (A * l1) c, Int.mul_assoc, Int.mul_assoc]
    have e2 : A * (l2 * (c * s2)) = c * (A * (l2 * s2)) := by
      rw [← Int.mul_assoc, ← Int.mul_assoc, Int.mul_comm (A * l2) c, Int.mul_assoc, Int.mul_assoc]
    have e3 : A * (l1 * r1) = l1 * (A * r1) := by
      rw [← Int.mul_assoc, Int.mul_comm A l1, Int.mul_assoc]
    have e4 : A * (l2 * r2) = l2 * (A * r2) := by
      rw [← Int.mul_assoc, Int.mul_comm A l2, Int.mul_assoc]
    rw [e1, e2, e3, e4, int_add4_rearrange]
  rw [h1, int_add_sub_cancel_left]

/-- 12. LaTSEC Eq. (1) arbitrary k-party matrix-vector linear reconstruction-as-aggregation. -/
theorem eq1_matrix_list_lifting (A : MatZ) (c : Int) (dim : Nat)
    (signers : List HonestSignerInput) (hDim : AllHonestDim dim signers) :
    vecSub (matVecMul A (honestAggZ c dim signers)) (vecScale c (matVecMul A (honestAggS dim signers))) =
    honestAggW A signers := by
  induction signers with
  | nil =>
      simp only [honestAggZ, honestAggS, honestAggW, matVecMul_zero, vecScale_zero]
      rw [vecSub_self, vecZero_length]
  | cons x xs ih =>
      unfold AllHonestDim at hDim
      simp only [honestAggZ, honestAggS, honestAggW]
      have hsr : (vecScale c x.s).length = x.r.length := by rw [vecScale_length, hDim.1, hDim.2.1]
      have hzLen : (vecAdd (vecScale c x.s) x.r).length = dim := by
        rw [vecAdd_length hsr, vecScale_length, hDim.1]
      have hRestZ := honestAggZ_length c dim xs hDim.2.2
      have hRestS := honestAggS_length dim xs hDim.2.2
      have hZpair : (vecScale x.lam (vecAdd (vecScale c x.s) x.r)).length = (honestAggZ c dim xs).length := by
        rw [vecScale_length, hzLen, hRestZ]
      have hSpair : (vecScale x.lam x.s).length = (honestAggS dim xs).length := by
        rw [vecScale_length, hDim.1, hRestS]
      rw [matVecMul_add A hZpair, matVecMul_scale, matVecMul_add A hsr, matVecMul_scale,
          vecScale_add x.lam (by rw [vecScale_length, matVecMul_length, matVecMul_length]),
          matVecMul_add A hSpair, matVecMul_scale,
          vecScale_add c (by rw [vecScale_length, matVecMul_length, matVecMul_length]),
          vecScale_comm c x.lam]
      have hLenA : (vecAdd (vecScale x.lam (vecScale c (matVecMul A x.s))) (vecScale x.lam (matVecMul A x.r))).length =
                   (matVecMul A (honestAggZ c dim xs)).length := by
        rw [vecAdd_length (by rw [vecScale_length, vecScale_length, vecScale_length, matVecMul_length, matVecMul_length]),
            vecScale_length, vecScale_length, matVecMul_length, matVecMul_length]
      have hLenB : (vecScale x.lam (vecScale c (matVecMul A x.s))).length =
                   (vecScale c (matVecMul A (honestAggS dim xs))).length := by
        rw [vecScale_length, vecScale_length, vecScale_length, matVecMul_length, matVecMul_length]
      have hLenAB : (vecAdd (vecScale x.lam (vecScale c (matVecMul A x.s))) (vecScale x.lam (matVecMul A x.r))).length =
                    (vecScale x.lam (vecScale c (matVecMul A x.s))).length := by
        rw [vecAdd_length (by rw [vecScale_length, vecScale_length, vecScale_length, matVecMul_length, matVecMul_length])]
      rw [vecSub_add_dist hLenA hLenB hLenAB,
          vecSub_add_cancel (by rw [vecScale_length, vecScale_length, vecScale_length, matVecMul_length, matVecMul_length]),
          ih hDim.2.2]

/-- 13. LaTSEC scalar 2-party L1 aggregate norm bound `|l1*z1 + l2*z2| ≤ (|l1| + |l2|) * B1`. -/
theorem l1_scalar_two_party_bound (l1 l2 z1 z2 : Int) (b1 : Nat)
    (h1 : z1.natAbs ≤ b1) (h2 : z2.natAbs ≤ b1) :
    (l1 * z1 + l2 * z2).natAbs ≤ (l1.natAbs + l2.natAbs) * b1 := by
  have hTri : (l1 * z1 + l2 * z2).natAbs ≤ (l1 * z1).natAbs + (l2 * z2).natAbs :=
    Int.natAbs_add_le (l1 * z1) (l2 * z2)
  rw [Int.natAbs_mul, Int.natAbs_mul] at hTri
  have hSum := Nat.add_le_add (Nat.mul_le_mul_left l1.natAbs h1) (Nat.mul_le_mul_left l2.natAbs h2)
  rw [← Nat.add_mul] at hSum
  exact Nat.le_trans hTri hSum

/-- 14. LaTSEC arbitrary k-party vector L1 aggregate norm bound `‖∑ λ_i z_i‖_1 ≤ (∑ |λ_i|) * B1`. -/
theorem l1_vector_list_aggregate_bound (dim b1 : Nat) (partials : List PartialSig)
    (hDim : AllDimEq dim partials) (hNorm : AllNormBounded b1 partials) :
    vecL1Norm (aggregateZ partials dim) ≤ totalWeightL1 partials * b1 := by
  induction partials with
  | nil =>
      simp only [aggregateZ, List.foldr, totalWeightL1, vecL1Norm_zero, Nat.zero_mul]
      exact Nat.le_refl 0
  | cons p ps ih =>
      unfold AllDimEq at hDim
      unfold AllNormBounded at hNorm
      rw [aggregateZ_cons, totalWeightL1]
      have hLen : (vecScale p.lam p.z_i).length = (aggregateZ ps dim).length := by
        rw [vecScale_length, hDim.1, aggregateZ_length dim ps hDim.2]
      have hTri := vecL1Norm_add_le (vecScale p.lam p.z_i) (aggregateZ ps dim) hLen
      rw [vecL1Norm_scale] at hTri
      have hSum := Nat.add_le_add (Nat.mul_le_mul_left p.lam.natAbs hNorm.1) (ih hDim.2 hNorm.2)
      rw [← Nat.add_mul] at hSum
      exact Nat.le_trans hTri hSum

/-- 15. Native NI-IA zero false-blame: honest short signer with invertible weight is never blamed. -/
theorem niia_zero_false_blame (pid : Nat) (lam : Int) (A : MatZ) (c : Int) (q b1 : Nat)
    (s r : VecZ) (hlen : s.length = r.length)
    (hShort : vecL1Norm (vecAdd (vecScale c s) r) ≤ b1)
    (hWeight : weightInvertibleModQ lam q = true) :
    blameParty A c q b1 (mkHonestPartial pid lam A c s r) = false := by
  have hResVec : partialResidualVec A c (mkHonestPartial pid lam A c s r) = vecZero A.length := by
    unfold partialResidualVec mkHonestPartial
    simp only []
    have hsr : (vecScale c s).length = r.length := by rw [vecScale_length, hlen]
    rw [matVecMul_add A hsr, matVecMul_scale,
        vecSub_add_cancel (by rw [vecScale_length, matVecMul_length, matVecMul_length]),
        vecSub_self, matVecMul_length]
  have hRes : partialResidualOk A c q (mkHonestPartial pid lam A c s r) = true := by
    unfold partialResidualOk
    rw [hResVec, allZeroMod_vecZero]
    unfold mkHonestPartial
    simp only [matVecMul_length, Nat.beq_refl, Bool.and_self]
  have hNorm : partialNormOk b1 (mkHonestPartial pid lam A c s r) = true := by
    unfold partialNormOk mkHonestPartial
    exact Nat.ble_eq_true_of_le hShort
  unfold blameParty
  have hW : weightInvertibleModQ (mkHonestPartial pid lam A c s r).lam q = true := hWeight
  rw [hW, hRes, hNorm]
  rfl

/-- 16. Native NI-IA cheater completeness: corrupted Eq. (1) residual is deterministically blamed. -/
theorem niia_cheater_completeness_residual (A : MatZ) (c : Int) (q b1 : Nat) (p : PartialSig)
    (hBad : partialResidualOk A c q p = false) :
    blameParty A c q b1 p = true := by
  unfold blameParty
  rw [hBad]
  cases weightInvertibleModQ p.lam q <;> cases partialNormOk b1 p <;> rfl

/-- 17. Native NI-IA cheater completeness: L1 norm overflow is deterministically blamed. -/
theorem niia_cheater_completeness_norm (A : MatZ) (c : Int) (q b1 : Nat) (p : PartialSig)
    (hOver : b1 < vecL1Norm p.z_i) :
    blameParty A c q b1 p = true := by
  unfold blameParty partialNormOk
  have hBle : Nat.ble (vecL1Norm p.z_i) b1 = false := by
    cases h : Nat.ble (vecL1Norm p.z_i) b1 with
    | false => rfl
    | true => exact False.elim (Nat.not_le_of_gt hOver (Nat.le_of_ble_eq_true h))
  rw [hBle]
  cases weightInvertibleModQ p.lam q <;> cases partialResidualOk A c q p <;> rfl

/-- 18. Deterministic cheater pinpointing: any blamed partial appears in `identifyCheaters`. -/
theorem niia_cheater_in_blame_list (A : MatZ) (c : Int) (q b1 : Nat)
    (p : PartialSig) (partials : List PartialSig)
    (hMem : p ∈ partials) (hBlame : blameParty A c q b1 p = true) :
    p.partyId ∈ identifyCheaters A c q b1 partials := by
  induction partials with
  | nil => cases hMem
  | cons hd tl ih =>
      simp only [identifyCheaters]
      cases hMem with
      | head _ =>
          rw [hBlame]
          simp only [↓reduceIte]
          exact List.Mem.head _
      | tail _ hTail =>
          cases blameParty A c q b1 hd with
          | true =>
              simp only [↓reduceIte]
              exact List.Mem.tail _ (ih hTail)
          | false =>
              simp only [Bool.false_eq_true, ↓reduceIte]
              exact ih hTail

/-- 19. Corollary 2 mod-q weight invertibility: `1 ≤ lam < q → lam % q ≠ 0`. -/
theorem corollary2_pos_weight_nonzero_mod_q (lam q : Nat) (hPos : 1 ≤ lam) (hLt : lam < q) :
    lam % q ≠ 0 := by
  rw [Nat.mod_eq_of_lt hLt]
  intro h0
  subst h0
  cases hPos

/-- 20. Signed admissible SEC weight `0 < |lam| < q` implies `weightInvertibleModQ = true`. -/
theorem corollary2_admissible_implies_invertible (lam : Int) (q : Nat)
    (h : weightAdmissible lam q = true) :
    weightInvertibleModQ lam q = true := by
  unfold weightAdmissible at h
  have ⟨hQPos, hLt⟩ := bool_and_elim h
  have ⟨hQ, hPos⟩ := bool_and_elim hQPos
  have hqGe : 2 ≤ q := Nat.le_of_ble_eq_true hQ
  have hPosNat : 0 < lam.natAbs := Nat.le_of_ble_eq_true hPos
  have hLtNat : lam.natAbs < q := Nat.le_of_ble_eq_true hLt
  have hNe : modPos lam q ≠ 0 := by
    unfold modPos
    rw [nat_beq_zero_false_of_two_le hqGe]
    simp only [Bool.false_eq_true, ↓reduceIte]
    intro hZero
    have ⟨k, hk⟩ : Int.ofNat q ∣ lam := Int.dvd_of_emod_eq_zero hZero
    have hAbs : lam.natAbs = q * k.natAbs := by
      have h1 := congrArg Int.natAbs hk
      rw [Int.natAbs_mul] at h1
      exact h1
    cases hkn : k.natAbs with
    | zero =>
        rw [hkn, Nat.mul_zero] at hAbs
        rw [hAbs] at hPosNat
        cases hPosNat
    | succ m =>
        rw [hkn] at hAbs
        have hGe : q ≤ q * (m + 1) := Nat.le_mul_of_pos_right q (Nat.succ_pos m)
        rw [← hAbs] at hGe
        exact Nat.not_le_of_gt hLtNat hGe
  unfold weightInvertibleModQ
  rw [hQ]
  simp only [Bool.true_and]
  cases hDec : decide (modPos lam q = 0) with
  | false => rfl
  | true => exact False.elim (hNe (of_decide_eq_true hDec))

/-- 21. FROST2 TS-SUF-4 group-PK binding factor transcript full injectivity over `(pk, msg, B)`. -/
theorem frost2_transcript_injective (pk1 pk2 msg1 msg2 b1 b2 : ByteSeq)
    (hpk1 : pk1.length < u32Limit) (hpk2 : pk2.length < u32Limit)
    (hm1 : msg1.length < u32Limit) (hm2 : msg2.length < u32Limit)
    (hb1 : b1.length < u32Limit) (hb2 : b2.length < u32Limit)
    (heq : frost2BindingTranscript pk1 msg1 b1 = frost2BindingTranscript pk2 msg2 b2) :
    pk1 = pk2 ∧ msg1 = msg2 ∧ b1 = b2 := by
  unfold frost2BindingTranscript at heq
  rw [List.append_assoc, List.append_assoc, List.append_assoc, List.append_assoc] at heq
  have hAfterTag := List.append_cancel_left heq
  have ⟨hPk, hAfterPk⟩ := lenPrefix_append_inj hpk1 hpk2 hAfterTag
  have ⟨hMsg, hAfterMsg⟩ := lenPrefix_append_inj hm1 hm2 hAfterPk
  have hAfterMsgNil : lenPrefix b1 ++ [] = lenPrefix b2 ++ [] := by
    simpa only [List.append_nil] using hAfterMsg
  have ⟨hB, _⟩ := lenPrefix_append_inj hb1 hb2 hAfterMsgNil
  exact ⟨hPk, hMsg, hB⟩

/-- 22. Distinct group PKs produce distinct FROST2 TS-SUF-4 binding transcripts. -/
theorem frost2_distinct_pk_distinct_transcript (pk1 pk2 msg b : ByteSeq)
    (hpk1 : pk1.length < u32Limit) (hpk2 : pk2.length < u32Limit)
    (hm : msg.length < u32Limit) (hb : b.length < u32Limit)
    (hne : pk1 ≠ pk2) :
    frost2BindingTranscript pk1 msg b ≠ frost2BindingTranscript pk2 msg b := by
  intro heq
  have ⟨hPk, _, _⟩ := frost2_transcript_injective pk1 pk2 msg msg b b hpk1 hpk2 hm hm hb hb heq
  exact hne hPk

/-- 23. Domain separation: FROST2 TS-SUF-4 transcript never collides with legacy TS-SUF-2. -/
theorem frost2_domain_separation_from_ts_suf2 (pk msg b : ByteSeq) :
    frost2BindingTranscript pk msg b ≠ legacyFrost2TsSuf2Transcript msg b := by
  intro heq
  unfold frost2BindingTranscript legacyFrost2TsSuf2Transcript frost2DomainTag legacyFrost2TsSuf2Tag at heq
  simp only [List.cons_append, List.nil_append] at heq
  injection heq with _ t1
  injection t1 with _ t2
  injection t2 with _ t3
  injection t3 with _ t4
  injection t4 with _ t5
  injection t5 with _ t6
  injection t6 with _ t7
  injection t7 with _ t8
  injection t8 with _ t9
  injection t9 with _ t10
  injection t10 with _ t11
  injection t11 with _ t12
  injection t12 with _ t13
  injection t13 with _ t14
  injection t14 with h52 _
  cases h52

/-! ==========================================================================
    SECTION 3: Learning & Teaching — SBD (arXiv:2610.10548) +
               Unbounded Human Learning (arXiv:1602.07032) +
               CRM Clipped-IPS LCB Policy Gate (arXiv:1502.02362)
    ========================================================================== -/

/-- Proof-free exact rational `num / (denMinus1 + 1)` with strictly positive denominator,
    `DecidableEq`, and zero `Quot.sound` / `Classical.choice`. -/
structure PedQ where
  num : Int
  denMinus1 : Nat
  deriving Repr, DecidableEq

namespace PedQ

def den (q : PedQ) : Nat := q.denMinus1 + 1
def denI (q : PedQ) : Int := (q.den : Int)
def denMulMinus1 (a b : Nat) : Nat := a * b + a + b

def fromFrac (n : Int) (d : Nat) : PedQ :=
  match d with
  | 0 => ⟨n, 0⟩
  | k + 1 => ⟨n, k⟩

def ofInt (n : Int) : PedQ := ⟨n, 0⟩
def ofNat (n : Nat) : PedQ := ⟨(n : Int), 0⟩
def zero : PedQ := ⟨0, 0⟩
def one : PedQ := ⟨1, 0⟩
def two : PedQ := ⟨2, 0⟩

def eqv (a b : PedQ) : Prop := a.num * b.denI = b.num * a.denI
def le (a b : PedQ) : Prop := a.num * b.denI ≤ b.num * a.denI
def lt (a b : PedQ) : Prop := a.num * b.denI < b.num * a.denI

instance (a b : PedQ) : Decidable (PedQ.eqv a b) :=
  inferInstanceAs (Decidable (a.num * b.denI = b.num * a.denI))
instance (a b : PedQ) : Decidable (PedQ.le a b) :=
  inferInstanceAs (Decidable (a.num * b.denI ≤ b.num * a.denI))
instance (a b : PedQ) : Decidable (PedQ.lt a b) :=
  inferInstanceAs (Decidable (a.num * b.denI < b.num * a.denI))

def eqvB (a b : PedQ) : Bool := decide (a.num * b.denI = b.num * a.denI)
def leB (a b : PedQ) : Bool := decide (a.num * b.denI ≤ b.num * a.denI)
def ltB (a b : PedQ) : Bool := decide (a.num * b.denI < b.num * a.denI)

def add (a b : PedQ) : PedQ :=
  ⟨a.num * b.denI + b.num * a.denI, denMulMinus1 a.denMinus1 b.denMinus1⟩

def sub (a b : PedQ) : PedQ :=
  ⟨a.num * b.denI - b.num * a.denI, denMulMinus1 a.denMinus1 b.denMinus1⟩

def mul (a b : PedQ) : PedQ :=
  ⟨a.num * b.num, denMulMinus1 a.denMinus1 b.denMinus1⟩

def divPos (a b : PedQ) : PedQ :=
  if b.num > 0 then
    fromFrac (a.num * b.denI) (a.den * b.num.natAbs)
  else
    zero

def min (a b : PedQ) : PedQ :=
  if leB a b then a else b

end PedQ

structure SbdState where
  s : PedQ
  b : PedQ
  d : PedQ
  deriving Repr, DecidableEq

def sbdPass (s age : PedQ) : PedQ := PedQ.add s age
def sbdPassMultiplier (s age : PedQ) : PedQ := PedQ.add PedQ.one (PedQ.divPos age s)
def sbdLapse (s surprise : PedQ) : PedQ := PedQ.mul s surprise

def sbdDiffDelta (rating : Nat) : PedQ :=
  match rating with
  | 0 => PedQ.two
  | 1 => PedQ.two
  | 2 => PedQ.one
  | _ => PedQ.zero

def sbdDiffUpdate (d : PedQ) (rating : Nat) : PedQ :=
  PedQ.add d (sbdDiffDelta rating)

def sbdBrittleness (w4 w5 : PedQ) (rating : Nat) : PedQ :=
  match rating with
  | 0 => w4
  | 1 => w4
  | 2 => PedQ.divPos w4 w5
  | 3 => PedQ.divPos w4 (PedQ.mul w5 w5)
  | _ => PedQ.divPos w4 (PedQ.mul (PedQ.mul w5 w5) w5)

def sbdStep (st : SbdState) (rating : Nat) (age surprise w4 w5 : PedQ) : SbdState :=
  let s' := if rating == 1 then sbdLapse st.s surprise else sbdPass st.s age
  let b' := sbdBrittleness w4 w5 rating
  let d' := sbdDiffUpdate st.d rating
  { s := s', b := b', d := d' }

def sbdStepValid (st : SbdState) (rating : Nat) (age surprise w4 w5 : PedQ) : Bool :=
  PedQ.ltB PedQ.zero st.s &&
  PedQ.leB PedQ.zero st.b &&
  PedQ.ltB PedQ.zero st.d &&
  (rating ≥ 1 && rating ≤ 4) &&
  PedQ.ltB PedQ.zero age &&
  PedQ.ltB PedQ.zero surprise &&
  PedQ.ltB surprise PedQ.one &&
  PedQ.ltB PedQ.zero w4 &&
  PedQ.ltB PedQ.one w5

def leitnerAdmit (lamNew lamCrit : PedQ) : Bool :=
  PedQ.ltB PedQ.zero lamNew && PedQ.ltB lamNew lamCrit

def leitnerUtil (lamNew lamCrit : PedQ) : PedQ :=
  PedQ.divPos lamNew lamCrit

def leitnerMeanRecall (mu lam theta : PedQ) (deck : Nat) : PedQ :=
  let slack := PedQ.sub mu lam
  let rate := PedQ.divPos theta (PedQ.ofNat deck)
  PedQ.divPos slack (PedQ.add slack rate)

structure CrmSample where
  piNew : PedQ
  piLog : PedQ
  reward : PedQ
  deriving Repr, DecidableEq

def crmWeight (piNew piLog : PedQ) : PedQ := PedQ.divPos piNew piLog
def crmClipWeight (capM w : PedQ) : PedQ := PedQ.min w capM
def crmClippedReward (reward capM w : PedQ) : PedQ := PedQ.mul reward (crmClipWeight capM w)

def crmSampleContribution (capM : PedQ) (sample : CrmSample) : PedQ :=
  crmClippedReward sample.reward capM (crmWeight sample.piNew sample.piLog)

def crmSumContributions (capM : PedQ) : List CrmSample → PedQ
  | [] => PedQ.zero
  | s :: rest => PedQ.add (crmSampleContribution capM s) (crmSumContributions capM rest)

def crmIpsMean (capM : PedQ) (samples : List CrmSample) : PedQ :=
  match samples with
  | [] => PedQ.zero
  | s :: rest => PedQ.divPos (crmSumContributions capM (s :: rest)) (PedQ.ofNat (s :: rest).length)

def crmLcb (ipsMean rad : PedQ) : PedQ := PedQ.sub ipsMean rad

def crmAdmitPolicy (ipsMean rad incumbent : PedQ) : Bool :=
  PedQ.leB PedQ.zero rad && PedQ.ltB incumbent (crmLcb ipsMean rad)

private theorem pedQ_denI_pos (q : PedQ) : (0 : Int) < q.denI :=
  Int.natCast_pos.mpr (Nat.succ_pos q.denMinus1)

private theorem pedQ_denMul_nat (a b : Nat) : PedQ.denMulMinus1 a b + 1 = (a + 1) * (b + 1) := by
  unfold PedQ.denMulMinus1
  rw [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul, Nat.add_assoc (a * b + a) b 1]

private theorem pedQ_denMul_int (a b : PedQ) :
    ((PedQ.denMulMinus1 a.denMinus1 b.denMinus1 + 1 : Nat) : Int) = a.denI * b.denI := by
  unfold PedQ.denI PedQ.den
  rw [pedQ_denMul_nat, Int.natCast_mul]

private theorem pedQ_add_denI (a b : PedQ) : (PedQ.add a b).denI = a.denI * b.denI := pedQ_denMul_int a b
private theorem pedQ_sub_denI (a b : PedQ) : (PedQ.sub a b).denI = a.denI * b.denI := pedQ_denMul_int a b
private theorem pedQ_mul_denI (a b : PedQ) : (PedQ.mul a b).denI = a.denI * b.denI := pedQ_denMul_int a b

private theorem pedQ_mk_num (n : Int) (d : Nat) : (PedQ.fromFrac n d).num = n := by
  cases d <;> rfl

private theorem pedQ_mk_den_of_pos (n : Int) {d : Nat} (hd : 0 < d) : (PedQ.fromFrac n d).den = d := by
  cases d with
  | zero => cases hd
  | succ _ => rfl

private theorem pedQ_zero_lt_iff (q : PedQ) : PedQ.lt PedQ.zero q ↔ (0 : Int) < q.num := by
  unfold PedQ.lt PedQ.zero PedQ.denI PedQ.den; simp

private theorem pedQ_zero_le_iff (q : PedQ) : PedQ.le PedQ.zero q ↔ (0 : Int) ≤ q.num := by
  unfold PedQ.le PedQ.zero PedQ.denI PedQ.den; simp

private theorem pedQ_lt_one_iff (q : PedQ) : PedQ.lt q PedQ.one ↔ q.num < q.denI := by
  unfold PedQ.lt PedQ.one PedQ.denI PedQ.den; simp

private theorem pedQ_le_one_iff (q : PedQ) : PedQ.le q PedQ.one ↔ q.num ≤ q.denI := by
  unfold PedQ.le PedQ.one PedQ.denI PedQ.den; simp

private theorem pedQ_leB_iff (a b : PedQ) : PedQ.leB a b = true ↔ PedQ.le a b := by
  unfold PedQ.leB PedQ.le; exact decide_eq_true_iff

private theorem pedQ_ltB_iff (a b : PedQ) : PedQ.ltB a b = true ↔ PedQ.lt a b := by
  unfold PedQ.ltB PedQ.lt; exact decide_eq_true_iff

private theorem pedQ_le_trans {a b c : PedQ} (h1 : PedQ.le a b) (h2 : PedQ.le b c) : PedQ.le a c := by
  unfold PedQ.le at h1 h2 ⊢
  have hda := pedQ_denI_pos a
  have hdb := pedQ_denI_pos b
  have hdc := pedQ_denI_pos c
  have m1 := Int.mul_le_mul_of_nonneg_right h1 (Int.le_of_lt hdc)
  have m2 := Int.mul_le_mul_of_nonneg_right h2 (Int.le_of_lt hda)
  have eq1 : b.num * a.denI * c.denI = b.num * c.denI * a.denI := by
    rw [Int.mul_assoc, Int.mul_comm a.denI c.denI, ← Int.mul_assoc]
  have eq2 : a.num * b.denI * c.denI = a.num * c.denI * b.denI := by
    rw [Int.mul_assoc, Int.mul_comm b.denI c.denI, ← Int.mul_assoc]
  have eq3 : c.num * b.denI * a.denI = c.num * a.denI * b.denI := by
    rw [Int.mul_assoc, Int.mul_comm b.denI a.denI, ← Int.mul_assoc]
  have comb : a.num * c.denI * b.denI ≤ c.num * a.denI * b.denI := by
    rw [← eq2, ← eq3]
    exact Int.le_trans m1 (eq1 ▸ m2)
  exact Int.le_of_mul_le_mul_right comb hdb

private theorem pedQ_lt_of_lt_of_le {a b c : PedQ} (h1 : PedQ.lt a b) (h2 : PedQ.le b c) : PedQ.lt a c := by
  unfold PedQ.lt at h1 ⊢
  unfold PedQ.le at h2
  have hda := pedQ_denI_pos a
  have hdb := pedQ_denI_pos b
  have hdc := pedQ_denI_pos c
  have m1 := Int.mul_lt_mul_of_pos_right h1 hdc
  have m2 := Int.mul_le_mul_of_nonneg_right h2 (Int.le_of_lt hda)
  have eq1 : b.num * a.denI * c.denI = b.num * c.denI * a.denI := by
    rw [Int.mul_assoc, Int.mul_comm a.denI c.denI, ← Int.mul_assoc]
  have eq2 : a.num * b.denI * c.denI = a.num * c.denI * b.denI := by
    rw [Int.mul_assoc, Int.mul_comm b.denI c.denI, ← Int.mul_assoc]
  have eq3 : c.num * b.denI * a.denI = c.num * a.denI * b.denI := by
    rw [Int.mul_assoc, Int.mul_comm b.denI a.denI, ← Int.mul_assoc]
  have comb : a.num * c.denI * b.denI < c.num * a.denI * b.denI := by
    rw [← eq2, ← eq3]
    exact Int.lt_of_lt_of_le m1 (eq1 ▸ m2)
  exact Int.lt_of_mul_lt_mul_right comb (Int.le_of_lt hdb)

private theorem pedQ_divPos_eq_mk (a b : PedQ) (hb : (0 : Int) < b.num) :
    PedQ.divPos a b = PedQ.fromFrac (a.num * b.denI) (a.den * b.num.natAbs) := by
  unfold PedQ.divPos; simp [hb]

private theorem pedQ_divPos_num (a b : PedQ) (hb : (0 : Int) < b.num) :
    (PedQ.divPos a b).num = a.num * b.denI := by
  rw [pedQ_divPos_eq_mk a b hb, pedQ_mk_num]

private theorem pedQ_divPos_denI (a b : PedQ) (hb : (0 : Int) < b.num) :
    (PedQ.divPos a b).denI = a.denI * b.num := by
  rw [pedQ_divPos_eq_mk a b hb]
  unfold PedQ.denI
  have hda : 0 < a.den := Nat.succ_pos a.denMinus1
  have hbn : 0 < b.num.natAbs := by
    cases hb' : b.num with
    | ofNat n =>
        cases n with
        | zero => rw [hb'] at hb; exact False.elim (Int.lt_irrefl 0 hb)
        | succ k => exact Nat.succ_pos k
    | negSucc _ => rw [hb'] at hb; cases hb
  rw [pedQ_mk_den_of_pos _ (Nat.mul_pos hda hbn), Int.natCast_mul]
  rw [Int.natAbs_of_nonneg (Int.le_of_lt hb)]

private theorem pedQ_divPos_pos (a b : PedQ) (ha : PedQ.lt PedQ.zero a) (hb : PedQ.lt PedQ.zero b) :
    PedQ.lt PedQ.zero (PedQ.divPos a b) := by
  have han := (pedQ_zero_lt_iff a).mp ha
  have hbn := (pedQ_zero_lt_iff b).mp hb
  rw [pedQ_zero_lt_iff, pedQ_divPos_num a b hbn]
  exact Int.mul_pos han (pedQ_denI_pos b)

private theorem pedQ_divPos_in_unit (a b : PedQ) (ha : PedQ.lt PedQ.zero a) (hab : PedQ.lt a b) :
    PedQ.lt PedQ.zero (PedQ.divPos a b) ∧ PedQ.lt (PedQ.divPos a b) PedQ.one := by
  have han := (pedQ_zero_lt_iff a).mp ha
  have had := pedQ_denI_pos a
  have hbd := pedQ_denI_pos b
  have hbn : (0 : Int) < b.num := by
    have hmul : (0 : Int) * a.denI < b.num * a.denI := by
      simpa using Int.lt_trans (Int.mul_pos han hbd) hab
    exact Int.lt_of_mul_lt_mul_right hmul (Int.le_of_lt had)
  constructor
  · exact pedQ_divPos_pos a b ha ((pedQ_zero_lt_iff b).mpr hbn)
  · rw [pedQ_lt_one_iff, pedQ_divPos_num a b hbn, pedQ_divPos_denI a b hbn,
        Int.mul_comm a.denI b.num]
    exact hab

private theorem pedQ_sub_pos_of_lt {a b : PedQ} (h : PedQ.lt a b) : PedQ.lt PedQ.zero (PedQ.sub b a) := by
  rw [pedQ_zero_lt_iff]; unfold PedQ.sub; exact Int.sub_pos.mpr h

private theorem pedQ_add_gt_left (a b : PedQ) (hb : PedQ.lt PedQ.zero b) : PedQ.lt a (PedQ.add a b) := by
  have hbn := (pedQ_zero_lt_iff b).mp hb
  have had := pedQ_denI_pos a
  unfold PedQ.lt
  rw [pedQ_add_denI]
  change a.num * (a.denI * b.denI) < (a.num * b.denI + b.num * a.denI) * a.denI
  rw [Int.add_mul]
  have hcomm : a.num * (a.denI * b.denI) = a.num * b.denI * a.denI := by
    rw [Int.mul_comm a.denI b.denI, Int.mul_assoc]
  rw [hcomm]
  have hpos : (0 : Int) < b.num * a.denI * a.denI := Int.mul_pos (Int.mul_pos hbn had) had
  simpa using Int.add_lt_add_left hpos (a.num * b.denI * a.denI)

private theorem sbd_diff_monotone (d : PedQ) (q : Nat) : PedQ.le d (sbdDiffUpdate d q) := by
  unfold sbdDiffUpdate sbdDiffDelta
  cases q with
  | zero =>
      exact Int.le_of_lt (pedQ_add_gt_left d PedQ.two (by unfold PedQ.lt PedQ.zero PedQ.two PedQ.denI PedQ.den; decide))
  | succ k =>
      cases k with
      | zero =>
          exact Int.le_of_lt (pedQ_add_gt_left d PedQ.two (by unfold PedQ.lt PedQ.zero PedQ.two PedQ.denI PedQ.den; decide))
      | succ m =>
          cases m with
          | zero =>
              exact Int.le_of_lt (pedQ_add_gt_left d PedQ.one (by unfold PedQ.lt PedQ.zero PedQ.one PedQ.denI PedQ.den; decide))
          | succ _ =>
              change d.num * (((d.denMinus1 * 0 + d.denMinus1 + 0) + 1 : Nat) : Int) ≤
                     (d.num * 1 + 0 * d.denI) * d.denI
              rw [Nat.mul_zero, Nat.zero_add, Nat.add_zero, Int.mul_one, Int.zero_mul, Int.add_zero]
              exact Int.le_refl _

/-- 24. Exact SBD Gamma-conjugate Bayesian pass identity: `s * (1 + a / s) == s + a`. -/
theorem sbd_gamma_conjugate_pass_identity (s a : PedQ) (hs : PedQ.lt PedQ.zero s) :
    PedQ.eqv (PedQ.mul s (sbdPassMultiplier s a)) (sbdPass s a) := by
  have hsn := (pedQ_zero_lt_iff s).mp hs
  unfold PedQ.eqv sbdPassMultiplier sbdPass
  rw [pedQ_mul_denI, pedQ_add_denI, pedQ_add_denI]
  change (s.num * (1 * (PedQ.divPos a s).denI + (PedQ.divPos a s).num * 1)) * (s.denI * a.denI) =
         (s.num * a.denI + a.num * s.denI) * (s.denI * (1 * (PedQ.divPos a s).denI))
  rw [pedQ_divPos_num a s hsn, pedQ_divPos_denI a s hsn, Int.one_mul, Int.mul_one,
      Int.mul_comm a.denI s.num]
  simp [Int.mul_comm, Int.mul_left_comm]

/-- 25. SBD pass strictly grows stability: `0 < a → s < s + a`. -/
theorem sbd_pass_strictly_increases (s a : PedQ) (ha : PedQ.lt PedQ.zero a) :
    PedQ.lt s (sbdPass s a) :=
  pedQ_add_gt_left s a ha

/-- 26. SBD lapse strict contraction sandwich: `0 < s * u < s` for `s > 0, u ∈ (0, 1)`. -/
theorem sbd_lapse_sandwich (s u : PedQ)
    (hs : PedQ.lt PedQ.zero s) (hu0 : PedQ.lt PedQ.zero u) (hu1 : PedQ.lt u PedQ.one) :
    PedQ.lt PedQ.zero (sbdLapse s u) ∧ PedQ.lt (sbdLapse s u) s := by
  have hsn := (pedQ_zero_lt_iff s).mp hs
  have hsd := pedQ_denI_pos s
  have hun0 := (pedQ_zero_lt_iff u).mp hu0
  have hun1 := (pedQ_lt_one_iff u).mp hu1
  constructor
  · rw [pedQ_zero_lt_iff]; unfold sbdLapse PedQ.mul; exact Int.mul_pos hsn hun0
  · unfold PedQ.lt sbdLapse
    rw [pedQ_mul_denI]
    change (s.num * u.num) * s.denI < s.num * (s.denI * u.denI)
    have hmul := Int.mul_lt_mul_of_pos_right hun1 (Int.mul_pos hsn hsd)
    have hl : (s.num * u.num) * s.denI = u.num * (s.num * s.denI) := by
      rw [Int.mul_comm s.num u.num, Int.mul_assoc]
    have hr : s.num * (s.denI * u.denI) = u.denI * (s.num * s.denI) := by
      rw [Int.mul_comm s.denI u.denI, ← Int.mul_assoc, Int.mul_comm s.num u.denI, Int.mul_assoc]
    rw [hl, hr]
    exact hmul

/-- 27. SBD lapse strictly escalates card difficulty: `d' == d + 2` and `d < d'`. -/
theorem sbd_diff_lapse_escalates (d : PedQ) :
    PedQ.eqv (sbdDiffUpdate d 1) (PedQ.add d PedQ.two) ∧ PedQ.lt d (sbdDiffUpdate d 1) := by
  have hupd : sbdDiffUpdate d 1 = PedQ.add d PedQ.two := rfl
  rw [hupd]
  exact ⟨rfl, pedQ_add_gt_left d PedQ.two (by unfold PedQ.lt PedQ.zero PedQ.two PedQ.denI PedQ.den; decide)⟩

/-- 28. End-to-end SBD review transition soundness (lapse contracts & raises d; pass grows & preserves d). -/
theorem sbd_step_soundness (st : SbdState) (rating : Nat) (age surprise w4 w5 : PedQ)
    (hvalid : sbdStepValid st rating age surprise w4 w5 = true) :
    (rating = 1 →
      PedQ.lt PedQ.zero (sbdStep st rating age surprise w4 w5).s ∧
      PedQ.lt (sbdStep st rating age surprise w4 w5).s st.s ∧
      PedQ.lt st.d (sbdStep st rating age surprise w4 w5).d) ∧
    (rating ≥ 2 →
      PedQ.lt st.s (sbdStep st rating age surprise w4 w5).s ∧
      PedQ.le st.d (sbdStep st rating age surprise w4 w5).d) := by
  unfold sbdStepValid at hvalid
  simp only [Bool.and_eq_true] at hvalid
  rcases hvalid with ⟨⟨⟨⟨⟨⟨⟨⟨hsB, _⟩, _⟩, _⟩, hageB⟩, hu0B⟩, hu1B⟩, _⟩, _⟩
  have hs := (pedQ_ltB_iff PedQ.zero st.s).mp hsB
  have hage := (pedQ_ltB_iff PedQ.zero age).mp hageB
  have hu0 := (pedQ_ltB_iff PedQ.zero surprise).mp hu0B
  have hu1 := (pedQ_ltB_iff surprise PedQ.one).mp hu1B
  constructor
  · intro hr1
    subst hr1
    have hsw := sbd_lapse_sandwich st.s surprise hs hu0 hu1
    have hdl := (sbd_diff_lapse_escalates st.d).2
    exact ⟨hsw.1, hsw.2, hdl⟩
  · intro hr2
    have hne : (rating == 1) = false := by
      cases rating with
      | zero => cases hr2
      | succ k =>
          cases k with
          | zero => exact False.elim (Nat.not_succ_le_zero 0 (Nat.le_of_succ_le_succ hr2))
          | succ _ => rfl
    unfold sbdStep
    simp only [hne]
    exact ⟨sbd_pass_strictly_increases st.s age hage, sbd_diff_monotone st.d rating⟩

/-- 29. Unbounded Human Learning: Leitner subcritical arrival guarantees utilization in `(0, 1)`. -/
theorem leitner_subcritical_utilization_lt_one (lamNew lamCrit : PedQ)
    (hadmit : leitnerAdmit lamNew lamCrit = true) :
    PedQ.lt PedQ.zero (leitnerUtil lamNew lamCrit) ∧ PedQ.lt (leitnerUtil lamNew lamCrit) PedQ.one := by
  unfold leitnerAdmit at hadmit
  rw [Bool.and_eq_true, pedQ_ltB_iff, pedQ_ltB_iff] at hadmit
  exact pedQ_divPos_in_unit lamNew lamCrit hadmit.1 hadmit.2

/-- 30. Leitner supercritical arrival rates (`lamCrit ≤ lamNew`) are unconditionally rejected. -/
theorem leitner_supercritical_rejected (lamNew lamCrit : PedQ) (hsuper : PedQ.le lamCrit lamNew) :
    leitnerAdmit lamNew lamCrit = false := by
  unfold leitnerAdmit
  have hnot : ¬ PedQ.lt lamNew lamCrit := Int.not_lt.mpr hsuper
  have hltF : PedQ.ltB lamNew lamCrit = false := decide_eq_false hnot
  rw [hltF, Bool.and_false]

/-- 31. Jackson M/M/1 Leitner mean-recall probability `P_k` lies strictly in `(0, 1)`. -/
theorem leitner_mean_recall_in_unit_interval (mu lam theta : PedQ) (deck : Nat)
    (hdeck : deck ≥ 1) (herg : PedQ.lt lam mu) (htheta : PedQ.lt PedQ.zero theta) :
    PedQ.lt PedQ.zero (leitnerMeanRecall mu lam theta deck) ∧
    PedQ.lt (leitnerMeanRecall mu lam theta deck) PedQ.one := by
  unfold leitnerMeanRecall
  have hslack := pedQ_sub_pos_of_lt herg
  have hdeckPos : PedQ.lt PedQ.zero (PedQ.ofNat deck) := by
    rw [pedQ_zero_lt_iff]; exact Int.natCast_pos.mpr hdeck
  have hrate := pedQ_divPos_pos theta (PedQ.ofNat deck) htheta hdeckPos
  have hlt := pedQ_add_gt_left (PedQ.sub mu lam) (PedQ.divPos theta (PedQ.ofNat deck)) hrate
  exact pedQ_divPos_in_unit _ _ hslack hlt

/-- 32. CRM Clipped-IPS sample contribution lies in `[0, M]` for rewards in `[0, 1]`. -/
theorem crm_clipped_reward_bounded (reward capM w : PedQ)
    (hr0 : PedQ.le PedQ.zero reward) (hr1 : PedQ.le reward PedQ.one)
    (hm : PedQ.le PedQ.zero capM) (hw : PedQ.le PedQ.zero w) :
    PedQ.le PedQ.zero (crmClippedReward reward capM w) ∧
    PedQ.le (crmClippedReward reward capM w) capM := by
  have hcw0 : PedQ.le PedQ.zero (crmClipWeight capM w) := by
    unfold crmClipWeight PedQ.min
    cases PedQ.leB w capM <;> simpa
  have hcwM : PedQ.le (crmClipWeight capM w) capM := by
    unfold crmClipWeight PedQ.min
    cases h : PedQ.leB w capM
    · simp; exact Int.le_refl _
    · simp; exact (pedQ_leB_iff w capM).mp h
  have hrn0 := (pedQ_zero_le_iff reward).mp hr0
  have hrn1 := (pedQ_le_one_iff reward).mp hr1
  have hwn0 := (pedQ_zero_le_iff _).mp hcw0
  constructor
  · rw [pedQ_zero_le_iff]; unfold crmClippedReward PedQ.mul; exact Int.mul_nonneg hrn0 hwn0
  · have hstep1 : PedQ.le (crmClippedReward reward capM w) (crmClipWeight capM w) := by
      unfold PedQ.le crmClippedReward
      rw [pedQ_mul_denI]
      change (reward.num * (crmClipWeight capM w).num) * (crmClipWeight capM w).denI ≤
             (crmClipWeight capM w).num * (reward.denI * (crmClipWeight capM w).denI)
      have hwd := pedQ_denI_pos (crmClipWeight capM w)
      have hm1 := Int.mul_le_mul_of_nonneg_right hrn1 (Int.mul_nonneg hwn0 (Int.le_of_lt hwd))
      have hl : (reward.num * (crmClipWeight capM w).num) * (crmClipWeight capM w).denI =
                reward.num * ((crmClipWeight capM w).num * (crmClipWeight capM w).denI) :=
        Int.mul_assoc _ _ _
      have hr : (crmClipWeight capM w).num * (reward.denI * (crmClipWeight capM w).denI) =
                reward.denI * ((crmClipWeight capM w).num * (crmClipWeight capM w).denI) := by
        rw [← Int.mul_assoc, Int.mul_comm (crmClipWeight capM w).num reward.denI, Int.mul_assoc]
      rw [hl, hr]; exact hm1
    exact pedQ_le_trans hstep1 hcwM

/-- 33. CRM Clipped-IPS LCB policy promotion gate soundness (`0 ≤ rad`, `incumbent < lcb ≤ ipsMean`). -/
theorem crm_admit_certifies_margin (ipsMean rad incumbent : PedQ)
    (hadmit : crmAdmitPolicy ipsMean rad incumbent = true) :
    PedQ.le PedQ.zero rad ∧
    PedQ.lt incumbent (crmLcb ipsMean rad) ∧
    PedQ.le (crmLcb ipsMean rad) ipsMean ∧
    PedQ.lt incumbent ipsMean := by
  unfold crmAdmitPolicy at hadmit
  rw [Bool.and_eq_true, pedQ_leB_iff, pedQ_ltB_iff] at hadmit
  rcases hadmit with ⟨hrad, hlcb⟩
  have hradN := (pedQ_zero_le_iff rad).mp hrad
  have hmd := pedQ_denI_pos ipsMean
  have hlcbLe : PedQ.le (crmLcb ipsMean rad) ipsMean := by
    unfold PedQ.le crmLcb
    rw [pedQ_sub_denI]
    change (ipsMean.num * rad.denI - rad.num * ipsMean.denI) * ipsMean.denI ≤
           ipsMean.num * (ipsMean.denI * rad.denI)
    rw [Int.sub_mul]
    have hcomm : ipsMean.num * (ipsMean.denI * rad.denI) =
                 ipsMean.num * rad.denI * ipsMean.denI := by
      rw [Int.mul_comm ipsMean.denI rad.denI, Int.mul_assoc]
    rw [hcomm]
    have hnonneg : (0 : Int) ≤ rad.num * ipsMean.denI * ipsMean.denI :=
      Int.mul_nonneg (Int.mul_nonneg hradN (Int.le_of_lt hmd)) (Int.le_of_lt hmd)
    simpa [Int.sub_zero] using Int.sub_le_sub_left hnonneg (ipsMean.num * rad.denI * ipsMean.denI)
  exact ⟨hrad, hlcb, hlcbLe, pedQ_lt_of_lt_of_le hlcb hlcbLe⟩

/-- 34. CRM fail-closed gate unconditionally rejects negative radius or `lcb ≤ incumbent`. -/
theorem crm_reject_negative_rad_or_insufficient_lcb (ipsMean rad incumbent : PedQ)
    (hfail : PedQ.lt rad PedQ.zero ∨ PedQ.le (crmLcb ipsMean rad) incumbent) :
    crmAdmitPolicy ipsMean rad incumbent = false := by
  unfold crmAdmitPolicy
  cases hfail with
  | inl hneg =>
      have hnot : ¬ PedQ.le PedQ.zero rad := Int.not_le.mpr hneg
      have hf : PedQ.leB PedQ.zero rad = false := decide_eq_false hnot
      rw [hf, Bool.false_and]
  | inr hle =>
      have hnot : ¬ PedQ.lt incumbent (crmLcb ipsMean rad) := Int.not_lt.mpr hle
      have hf : PedQ.ltB incumbent (crmLcb ipsMean rad) = false := decide_eq_false hnot
      rw [hf, Bool.and_false]

/-! ==========================================================================
    SECTION 4: Decentralized — Universal Semidirect Product of Op-Based CRDTs
    (Weidner, Miller, Meiklejohn, arXiv:2004.04303)
    ========================================================================== -/

abbrev VectorClock := List Nat

def vcZero (n : Nat) : VectorClock := List.replicate n 0

def vcLe : VectorClock → VectorClock → Bool
  | [] => fun b => match b with | [] => true | _ :: _ => false
  | x :: xs => fun b => match b with | [] => false | y :: ys => Nat.ble x y && vcLe xs ys

def vcConcurrent (a b : VectorClock) : Bool :=
  !(vcLe a b) && !(vcLe b a)

def vcJoin : VectorClock → VectorClock → VectorClock
  | [] => fun b => b
  | x :: xs => fun b => match b with | [] => x :: xs | y :: ys => Nat.max x y :: vcJoin xs ys

structure SemidirectOps where
  State : Type
  Op1 : Type
  Op2 : Type
  eff1 : Op1 → State → State
  eff2 : Op2 → State → State
  act : Op2 → Op1 → Op1

def SatisfiesSemidirect (ops : SemidirectOps) : Prop :=
  (∀ (a b : ops.Op1) (s : ops.State), ops.eff1 a (ops.eff1 b s) = ops.eff1 b (ops.eff1 a s)) ∧
  (∀ (x y : ops.Op2) (s : ops.State), ops.eff2 x (ops.eff2 y s) = ops.eff2 y (ops.eff2 x s)) ∧
  (∀ (x y : ops.Op2) (a : ops.Op1), ops.act x (ops.act y a) = ops.act y (ops.act x a)) ∧
  (∀ (m2 : ops.Op2) (m1 : ops.Op1) (s : ops.State),
    ops.eff2 m2 (ops.eff1 m1 s) = ops.eff1 (ops.act m2 m1) (ops.eff2 m2 s))

structure SemidirectSystem extends SemidirectOps where
  comm1 : ∀ (a b : Op1) (s : State), eff1 a (eff1 b s) = eff1 b (eff1 a s)
  comm2 : ∀ (x y : Op2) (s : State), eff2 x (eff2 y s) = eff2 y (eff2 x s)
  actComp : ∀ (x y : Op2) (a : Op1), act x (act y a) = act y (act x a)
  transposition : ∀ (m2 : Op2) (m1 : Op1) (s : State),
    eff2 m2 (eff1 m1 s) = eff1 (act m2 m1) (eff2 m2 s)

inductive TaggedOp (Op1 Op2 : Type) where
  | op1 (m : Op1) (vc : VectorClock)
  | op2 (m : Op2) (vc : VectorClock)
  deriving Repr, DecidableEq

def taggedOpVc {Op1 Op2 : Type} : TaggedOp Op1 Op2 → VectorClock
  | .op1 _ vc => vc
  | .op2 _ vc => vc

structure SemidirectState (ops : SemidirectOps) where
  state : ops.State
  clock : VectorClock
  op2History : List (ops.Op2 × VectorClock)

def initSemidirectState (ops : SemidirectOps) (s0 : ops.State) (numReplicas : Nat) :
    SemidirectState ops :=
  { state := s0, clock := vcZero numReplicas, op2History := [] }

def transformOp1 (ops : SemidirectOps) (m1 : ops.Op1) (vc1 : VectorClock)
    (hist : List (ops.Op2 × VectorClock)) : ops.Op1 :=
  hist.foldl (fun acc entry =>
    if vcConcurrent entry.2 vc1 then ops.act entry.1 acc else acc) m1

def deliverSemidirectOps (ops : SemidirectOps)
    (st : SemidirectState ops) (op : TaggedOp ops.Op1 ops.Op2) : SemidirectState ops :=
  match op with
  | .op1 m1 vc1 =>
      let mAct := transformOp1 ops m1 vc1 st.op2History
      { state := ops.eff1 mAct st.state
        clock := vcJoin st.clock vc1
        op2History := st.op2History }
  | .op2 m2 vc2 =>
      { state := ops.eff2 m2 st.state
        clock := vcJoin st.clock vc2
        op2History := st.op2History ++ [(m2, vc2)] }

def deliverSemidirect (sys : SemidirectSystem)
    (st : SemidirectState sys.toSemidirectOps)
    (op : TaggedOp sys.Op1 sys.Op2) : SemidirectState sys.toSemidirectOps :=
  deliverSemidirectOps sys.toSemidirectOps st op

def deliverAllOps (ops : SemidirectOps)
    (st : SemidirectState ops) (trace : List (TaggedOp ops.Op1 ops.Op2)) : SemidirectState ops :=
  trace.foldl (deliverSemidirectOps ops) st

def deliverAll (sys : SemidirectSystem)
    (st : SemidirectState sys.toSemidirectOps)
    (trace : List (TaggedOp sys.Op1 sys.Op2)) : SemidirectState sys.toSemidirectOps :=
  deliverAllOps sys.toSemidirectOps st trace

def HistoryEquiv (ops : SemidirectOps) (h1 h2 : List (ops.Op2 × VectorClock)) : Prop :=
  ∀ (m1 : ops.Op1) (vc1 : VectorClock),
    transformOp1 ops m1 vc1 h1 = transformOp1 ops m1 vc1 h2

def SemidirectEquiv (ops : SemidirectOps) (s1 s2 : SemidirectState ops) : Prop :=
  s1.state = s2.state ∧ s1.clock = s2.clock ∧ HistoryEquiv ops s1.op2History s2.op2History

def AllConcurrentWith {Op1 Op2 : Type} (vc : VectorClock) : List (TaggedOp Op1 Op2) → Prop
  | [] => True
  | op :: rest => vcConcurrent vc (taggedOpVc op) = true ∧ AllConcurrentWith vc rest

def AllPairwiseConcurrent {Op1 Op2 : Type} :
    List (TaggedOp Op1 Op2) → List (TaggedOp Op1 Op2) → Prop
  | [], _ => True
  | a :: rest, bs => AllConcurrentWith (taggedOpVc a) bs ∧ AllPairwiseConcurrent rest bs

def interleave {α : Type} : List Bool → List α → List α → List α
  | [], xs, ys => xs ++ ys
  | _ :: _, [], ys => ys
  | _ :: _, xs, [] => xs
  | false :: sched, x :: xs, ys => x :: interleave sched xs ys
  | true :: sched, xs, y :: ys => y :: interleave sched xs ys

/-- Canonical sorted Nat set (zero quotients). -/
def allGtNat (x : Nat) : List Nat → Bool
  | [] => true
  | y :: ys => Nat.blt x y && allGtNat x ys

def isSortedNat : List Nat → Bool
  | [] => true
  | x :: xs => allGtNat x xs && isSortedNat xs

def insertNatList (x : Nat) : List Nat → List Nat
  | [] => [x]
  | y :: ys =>
      match Nat.blt x y with
      | true => x :: y :: ys
      | false =>
          match Nat.beq x y with
          | true => y :: ys
          | false => y :: insertNatList x ys

def memNatList (x : Nat) : List Nat → Bool
  | [] => false
  | y :: ys => Nat.beq x y || memNatList x ys

private theorem allGtNat_mono {a b : Nat} {xs : List Nat}
    (hab : Nat.blt a b = true) (h : allGtNat b xs = true) : allGtNat a xs = true := by
  induction xs with
  | nil => rfl
  | cons y ys ih =>
      unfold allGtNat at h ⊢
      have ⟨h1, h2⟩ := bool_and_elim h
      rw [nat_blt_trans hab h1, ih h2]; rfl

private theorem allGtNat_insert {a x : Nat} {xs : List Nat}
    (hax : Nat.blt a x = true) (h : allGtNat a xs = true) :
    allGtNat a (insertNatList x xs) = true := by
  induction xs with
  | nil => simp only [insertNatList, allGtNat, hax]; rfl
  | cons y ys ih =>
      unfold allGtNat at h
      have ⟨hay, hays⟩ := bool_and_elim h
      unfold insertNatList
      cases Nat.blt x y with
      | true => simp only [allGtNat, hax, hay, hays]; rfl
      | false =>
          cases Nat.beq x y with
          | true => simp only [allGtNat, hay, hays]; rfl
          | false => simp only [allGtNat, hay, ih hays]; rfl

private theorem isSortedNat_insert (x : Nat) (xs : List Nat) (h : isSortedNat xs = true) :
    isSortedNat (insertNatList x xs) = true := by
  induction xs with
  | nil => rfl
  | cons y ys ih =>
      unfold isSortedNat at h
      have ⟨hgt, hsort⟩ := bool_and_elim h
      unfold insertNatList
      cases hxy : Nat.blt x y with
      | true => simp only [isSortedNat, allGtNat, hxy, allGtNat_mono hxy hgt, hgt, hsort]; rfl
      | false =>
          cases heq : Nat.beq x y with
          | true => simp only [isSortedNat, hgt, hsort]; rfl
          | false =>
              have hyx := nat_gt_of_not_blt_not_beq hxy heq
              simp only [isSortedNat, allGtNat_insert hyx hgt, ih hsort]; rfl

structure SortedNatSet where
  elems : List Nat
  sorted : isSortedNat elems = true
  deriving Repr

def snEmpty : SortedNatSet := ⟨[], rfl⟩
def snInsert (x : Nat) (s : SortedNatSet) : SortedNatSet :=
  ⟨insertNatList x s.elems, isSortedNat_insert x s.elems s.sorted⟩
def snMem (x : Nat) (s : SortedNatSet) : Bool := memNatList x s.elems
def snInsertAll (xs : List Nat) (s : SortedNatSet) : SortedNatSet :=
  xs.foldl (fun acc x => snInsert x acc) s

/-- Concrete CRDT #1: AddMultReg (`add ⋊ mult`, Section 3.1 of arXiv:2004.04303). -/
abbrev addMultOps : SemidirectOps where
  State := Int
  Op1 := Int
  Op2 := Int
  eff1 m s := m + s
  eff2 n s := n * s
  act n m := n * m

def paperCycleInit : SemidirectState addMultOps :=
  initSemidirectState addMultOps (1 : Int) 2
def paperCycleTraceA : List (TaggedOp Int Int) := [.op2 2 [1, 0], .op1 1 [2, 0]]
def paperCycleTraceB : List (TaggedOp Int Int) := [.op2 3 [0, 1], .op1 4 [0, 2]]

/-- Concrete CRDT #2: AddWinsSet (`Remove ⋊ Add`, Section 5.2 of arXiv:2004.04303). -/
structure AddToken where
  elem : Nat
  tag : Nat
  deriving Repr, DecidableEq

def addTokLt (a b : AddToken) : Bool :=
  Nat.blt a.elem b.elem || (Nat.beq a.elem b.elem && Nat.blt a.tag b.tag)

def addTokEq (a b : AddToken) : Bool :=
  Nat.beq a.elem b.elem && Nat.beq a.tag b.tag

def allGtTok (x : AddToken) : List AddToken → Bool
  | [] => true
  | y :: ys => addTokLt x y && allGtTok x ys

def isSortedTok : List AddToken → Bool
  | [] => true
  | x :: xs => allGtTok x xs && isSortedTok xs

def insertTokList (x : AddToken) : List AddToken → List AddToken
  | [] => [x]
  | y :: ys =>
      match addTokLt x y with
      | true => x :: y :: ys
      | false =>
          match addTokEq x y with
          | true => y :: ys
          | false => y :: insertTokList x ys

def memTokList (x : AddToken) : List AddToken → Bool
  | [] => false
  | y :: ys => addTokEq x y || memTokList x ys

def filterTok (p : AddToken → Bool) : List AddToken → List AddToken
  | [] => []
  | x :: xs => match p x with | true => x :: filterTok p xs | false => filterTok p xs

def anyTok (p : AddToken → Bool) : List AddToken → Bool
  | [] => false
  | x :: xs => p x || anyTok p xs

private theorem addTokLt_trans {a b c : AddToken}
    (h1 : addTokLt a b = true) (h2 : addTokLt b c = true) : addTokLt a c = true := by
  cases a with | mk ae atag =>
  cases b with | mk be btag =>
  cases c with | mk ce ctag =>
  unfold addTokLt at h1 h2 ⊢
  cases hab : Nat.blt ae be with
  | true =>
      cases hbc : Nat.blt be ce with
      | true => rw [nat_blt_trans hab hbc]; rfl
      | false =>
          rw [hbc] at h2
          have ⟨hbe, _⟩ := bool_and_elim h2
          have heq := Nat.eq_of_beq_eq_true hbe
          subst heq; rw [hab]; rfl
  | false =>
      rw [hab] at h1
      have ⟨habe, htag1⟩ := bool_and_elim h1
      have heq1 := Nat.eq_of_beq_eq_true habe
      subst heq1
      cases hbc : Nat.blt ae ce with
      | true => rfl
      | false =>
          rw [hbc] at h2
          have ⟨hace, htag2⟩ := bool_and_elim h2
          rw [hace, nat_blt_trans htag1 htag2]; rfl

private theorem addTokGt_of_not_lt_not_eq {a b : AddToken}
    (hlt : addTokLt a b = false) (heq : addTokEq a b = false) : addTokLt b a = true := by
  cases a with | mk ae atag =>
  cases b with | mk be btag =>
  unfold addTokLt at hlt ⊢
  unfold addTokEq at heq
  cases hab : Nat.blt ae be with
  | true => rw [hab] at hlt; cases hlt
  | false =>
      cases habe : Nat.beq ae be with
      | true =>
          have h1 := Nat.eq_of_beq_eq_true habe
          subst h1
          rw [hab, Nat.beq_refl] at hlt
          rw [Nat.beq_refl] at heq
          simp only [Bool.false_or, Bool.true_and] at hlt heq
          have hbaTag := nat_gt_of_not_blt_not_beq hlt heq
          rw [Nat.beq_refl, hbaTag]
          simp only [Bool.true_and, Bool.or_true]
      | false =>
          rw [nat_gt_of_not_blt_not_beq hab habe]; rfl

private theorem allGtTok_mono {a b : AddToken} {xs : List AddToken}
    (hab : addTokLt a b = true) (h : allGtTok b xs = true) : allGtTok a xs = true := by
  induction xs with
  | nil => rfl
  | cons y ys ih =>
      unfold allGtTok at h ⊢
      have ⟨h1, h2⟩ := bool_and_elim h
      rw [addTokLt_trans hab h1, ih h2]; rfl

private theorem allGtTok_insert {a x : AddToken} {xs : List AddToken}
    (hax : addTokLt a x = true) (h : allGtTok a xs = true) :
    allGtTok a (insertTokList x xs) = true := by
  induction xs with
  | nil => simp only [insertTokList, allGtTok, hax]; rfl
  | cons y ys ih =>
      unfold allGtTok at h
      have ⟨hay, hays⟩ := bool_and_elim h
      unfold insertTokList
      cases addTokLt x y with
      | true => simp only [allGtTok, hax, hay, hays]; rfl
      | false =>
          cases addTokEq x y with
          | true => simp only [allGtTok, hay, hays]; rfl
          | false => simp only [allGtTok, hay, ih hays]; rfl

private theorem isSortedTok_insert (x : AddToken) (xs : List AddToken) (h : isSortedTok xs = true) :
    isSortedTok (insertTokList x xs) = true := by
  induction xs with
  | nil => rfl
  | cons y ys ih =>
      unfold isSortedTok at h
      have ⟨hgt, hsort⟩ := bool_and_elim h
      unfold insertTokList
      cases hxy : addTokLt x y with
      | true => simp only [isSortedTok, allGtTok, hxy, allGtTok_mono hxy hgt, hgt, hsort]; rfl
      | false =>
          cases heq : addTokEq x y with
          | true => simp only [isSortedTok, hgt, hsort]; rfl
          | false =>
              have hyx := addTokGt_of_not_lt_not_eq hxy heq
              simp only [isSortedTok, allGtTok_insert hyx hgt, ih hsort]; rfl

private theorem allGtTok_filter (p : AddToken → Bool) (a : AddToken) (xs : List AddToken)
    (h : allGtTok a xs = true) : allGtTok a (filterTok p xs) = true := by
  induction xs with
  | nil => rfl
  | cons y ys ih =>
      unfold allGtTok at h
      have ⟨h1, h2⟩ := bool_and_elim h
      dsimp only [filterTok]
      cases p y with
      | false => exact ih h2
      | true => simp only [allGtTok, h1, ih h2]; rfl

private theorem isSortedTok_filter (p : AddToken → Bool) (xs : List AddToken)
    (h : isSortedTok xs = true) : isSortedTok (filterTok p xs) = true := by
  induction xs with
  | nil => rfl
  | cons y ys ih =>
      unfold isSortedTok at h
      have ⟨hgt, hsort⟩ := bool_and_elim h
      dsimp only [filterTok]
      cases p y with
      | false => exact ih hsort
      | true => simp only [isSortedTok, allGtTok_filter p y ys hgt, ih hsort]; rfl

structure SortedTokSet where
  tokens : List AddToken
  sorted : isSortedTok tokens = true
  deriving Repr

def tokEmpty : SortedTokSet := ⟨[], rfl⟩
def tokInsert (t : AddToken) (s : SortedTokSet) : SortedTokSet :=
  ⟨insertTokList t s.tokens, isSortedTok_insert t s.tokens s.sorted⟩
def tokFilter (p : AddToken → Bool) (s : SortedTokSet) : SortedTokSet :=
  ⟨filterTok p s.tokens, isSortedTok_filter p s.tokens s.sorted⟩
def tokMem (t : AddToken) (s : SortedTokSet) : Bool := memTokList t s.tokens

structure RemOp where
  elem : Nat
  keepTags : SortedTokSet
  deriving Repr

def mkRemOp (elem : Nat) : RemOp := { elem := elem, keepTags := tokEmpty }

abbrev addWinsOps : SemidirectOps where
  State := SortedTokSet
  Op1 := RemOp
  Op2 := AddToken
  eff1 rem s := tokFilter (fun z => !(Nat.beq z.elem rem.elem) || tokMem z rem.keepTags) s
  eff2 tok s := tokInsert tok s
  act tok rem :=
    if Nat.beq tok.elem rem.elem then
      { rem with keepTags := tokInsert tok rem.keepTags }
    else
      rem

def addWinsContains (elem : Nat) (s : SortedTokSet) : Bool :=
  anyTok (fun z => Nat.beq z.elem elem) s.tokens

/-- Concrete CRDT #3: HigherOrderMap / Fig. 1 Slack Channels (Section 4 of arXiv:2004.04303). -/
abbrev ChannelId := Nat
abbrev UserId := Nat

def chGeneral : ChannelId := 0
def chRandom : ChannelId := 1
def chMemes : ChannelId := 2

def uAlice : UserId := 1
def uBob : UserId := 2
def uCharlie : UserId := 3
def uDave : UserId := 4

def allGtKey (k : ChannelId) : List (ChannelId × SortedNatSet) → Bool
  | [] => true
  | (k', _) :: rest => Nat.blt k k' && allGtKey k rest

def isSortedKeys : List (ChannelId × SortedNatSet) → Bool
  | [] => true
  | (k, _) :: rest => allGtKey k rest && isSortedKeys rest

def mapApplyList (k : ChannelId) (v : UserId) (pending : SortedNatSet) :
    List (ChannelId × SortedNatSet) → List (ChannelId × SortedNatSet)
  | [] => [(k, snInsert v pending)]
  | (k', s) :: rest =>
      match Nat.blt k k' with
      | true => (k, snInsert v pending) :: (k', s) :: rest
      | false =>
          match Nat.beq k k' with
          | true => (k', snInsert v (snInsertAll pending.elems s)) :: rest
          | false => (k', s) :: mapApplyList k v pending rest

def mapHomapList (u : UserId) :
    List (ChannelId × SortedNatSet) → List (ChannelId × SortedNatSet)
  | [] => []
  | (k', s) :: rest => (k', snInsert u s) :: mapHomapList u rest

private theorem allGtKey_mono {a b : ChannelId} {xs : List (ChannelId × SortedNatSet)}
    (hab : Nat.blt a b = true) (h : allGtKey b xs = true) : allGtKey a xs = true := by
  induction xs with
  | nil => rfl
  | cons hd tl ih =>
      cases hd with | mk k s =>
      unfold allGtKey at h ⊢
      have ⟨h1, h2⟩ := bool_and_elim h
      rw [nat_blt_trans hab h1, ih h2]; rfl

private theorem allGtKey_apply {a k : ChannelId} {v : UserId} {pending : SortedNatSet}
    {xs : List (ChannelId × SortedNatSet)}
    (hak : Nat.blt a k = true) (h : allGtKey a xs = true) :
    allGtKey a (mapApplyList k v pending xs) = true := by
  induction xs with
  | nil => simp only [mapApplyList, allGtKey, hak]; rfl
  | cons hd tl ih =>
      cases hd with | mk k' s =>
      unfold allGtKey at h
      have ⟨hak', hatl⟩ := bool_and_elim h
      unfold mapApplyList
      cases Nat.blt k k' with
      | true => simp only [allGtKey, hak, hak', hatl]; rfl
      | false =>
          cases Nat.beq k k' with
          | true => simp only [allGtKey, hak', hatl]; rfl
          | false => simp only [allGtKey, hak', ih hatl]; rfl

private theorem isSortedKeys_apply (k : ChannelId) (v : UserId) (pending : SortedNatSet)
    (xs : List (ChannelId × SortedNatSet)) (h : isSortedKeys xs = true) :
    isSortedKeys (mapApplyList k v pending xs) = true := by
  induction xs with
  | nil => rfl
  | cons hd tl ih =>
      cases hd with | mk k' s =>
      unfold isSortedKeys at h
      have ⟨hgt, hsort⟩ := bool_and_elim h
      unfold mapApplyList
      cases hkk' : Nat.blt k k' with
      | true => simp only [isSortedKeys, allGtKey, hkk', allGtKey_mono hkk' hgt, hgt, hsort]; rfl
      | false =>
          cases heq : Nat.beq k k' with
          | true => simp only [isSortedKeys, hgt, hsort]; rfl
          | false =>
              have hk'k := nat_gt_of_not_blt_not_beq hkk' heq
              simp only [isSortedKeys, allGtKey_apply hk'k hgt, ih hsort]; rfl

private theorem allGtKey_homap (u : UserId) (a : ChannelId) (xs : List (ChannelId × SortedNatSet))
    (h : allGtKey a xs = true) : allGtKey a (mapHomapList u xs) = true := by
  induction xs with
  | nil => rfl
  | cons hd tl ih =>
      cases hd with | mk k' s =>
      unfold allGtKey at h
      have ⟨h1, h2⟩ := bool_and_elim h
      simp only [mapHomapList, allGtKey, h1, ih h2]; rfl

private theorem isSortedKeys_homap (u : UserId) (xs : List (ChannelId × SortedNatSet))
    (h : isSortedKeys xs = true) : isSortedKeys (mapHomapList u xs) = true := by
  induction xs with
  | nil => rfl
  | cons hd tl ih =>
      cases hd with | mk k' s =>
      unfold isSortedKeys at h
      have ⟨hgt, hsort⟩ := bool_and_elim h
      simp only [mapHomapList, isSortedKeys, allGtKey_homap u k' tl hgt, ih hsort]; rfl

structure SortedMap where
  entries : List (ChannelId × SortedNatSet)
  sorted : isSortedKeys entries = true
  deriving Repr

def mapEmpty : SortedMap := ⟨[], rfl⟩
def mapApply (k : ChannelId) (v : UserId) (pending : SortedNatSet) (m : SortedMap) : SortedMap :=
  ⟨mapApplyList k v pending m.entries, isSortedKeys_apply k v pending m.entries m.sorted⟩
def mapHomap (u : UserId) (m : SortedMap) : SortedMap :=
  ⟨mapHomapList u m.entries, isSortedKeys_homap u m.entries m.sorted⟩

def mapLookupList (k : ChannelId) : List (ChannelId × SortedNatSet) → Option SortedNatSet
  | [] => none
  | (k', s) :: rest => if Nat.beq k k' then some s else mapLookupList k rest

def homapHasUser (k : ChannelId) (u : UserId) (m : SortedMap) : Bool :=
  match mapLookupList k m.entries with
  | none => false
  | some s => snMem u s

structure MapApplyOp where
  key : ChannelId
  user : UserId
  pending : SortedNatSet
  deriving Repr

def mkMapApplyOp (key : ChannelId) (user : UserId) : MapApplyOp :=
  { key := key, user := user, pending := snEmpty }

abbrev higherOrderMapOps : SemidirectOps where
  State := SortedMap
  Op1 := MapApplyOp
  Op2 := UserId
  eff1 op m := mapApply op.key op.user op.pending m
  eff2 u m := mapHomap u m
  act u op := { op with pending := snInsert u op.pending }

def slackInitMap : SortedMap :=
  mapApply chRandom uCharlie snEmpty
    (mapApply chRandom uAlice snEmpty
      (mapApply chGeneral uBob snEmpty
        (mapApply chGeneral uAlice snEmpty mapEmpty)))

def slackInitState : SemidirectState higherOrderMapOps :=
  initSemidirectState higherOrderMapOps slackInitMap 2

def slackOpA : TaggedOp MapApplyOp UserId := .op1 (mkMapApplyOp chMemes uAlice) [1, 0]
def slackOpB : TaggedOp MapApplyOp UserId := .op2 uDave [0, 1]

private theorem vcConcurrent_symm (a b : VectorClock) : vcConcurrent a b = vcConcurrent b a := by
  unfold vcConcurrent; exact Bool.and_comm _ _

private theorem natMax_comm (a b : Nat) : Nat.max a b = Nat.max b a :=
  Nat.max_comm a b

private theorem natMax_assoc (a b c : Nat) :
    Nat.max (Nat.max a b) c = Nat.max a (Nat.max b c) :=
  Nat.max_assoc a b c

private theorem vcJoin_comm (a b : VectorClock) : vcJoin a b = vcJoin b a := by
  induction a generalizing b with
  | nil => cases b <;> rfl
  | cons x xs ih =>
      cases b with
      | nil => rfl
      | cons y ys => simp only [vcJoin]; rw [natMax_comm x y, ih ys]

private theorem vcJoin_assoc (a b c : VectorClock) :
    vcJoin (vcJoin a b) c = vcJoin a (vcJoin b c) := by
  induction a generalizing b c with
  | nil => cases b <;> cases c <;> rfl
  | cons x xs ih =>
      cases b with
      | nil => cases c <;> rfl
      | cons y ys =>
          cases c with
          | nil => rfl
          | cons z zs => simp only [vcJoin]; rw [natMax_assoc x y z, ih ys zs]

private theorem vcJoin_right_comm (c a b : VectorClock) :
    vcJoin (vcJoin c a) b = vcJoin (vcJoin c b) a := by
  rw [vcJoin_assoc, vcJoin_comm a b, ← vcJoin_assoc]

private theorem foldl_append {α β : Type} (f : α → β → α) (init : α) (xs ys : List β) :
    (xs ++ ys).foldl f init = ys.foldl f (xs.foldl f init) := by
  induction xs generalizing init with
  | nil => rfl
  | cons x rest ih => exact ih (f init x)

private theorem transformOp1_append (ops : SemidirectOps) (m1 : ops.Op1) (vc1 : VectorClock)
    (h1 h2 : List (ops.Op2 × VectorClock)) :
    transformOp1 ops m1 vc1 (h1 ++ h2) =
      transformOp1 ops (transformOp1 ops m1 vc1 h1) vc1 h2 := by
  unfold transformOp1; exact foldl_append _ m1 h1 h2

private theorem transformOp1_singleton (ops : SemidirectOps) (m1 : ops.Op1) (vc1 : VectorClock)
    (m2 : ops.Op2) (vc2 : VectorClock) :
    transformOp1 ops m1 vc1 [(m2, vc2)] =
      if vcConcurrent vc2 vc1 then ops.act m2 m1 else m1 := rfl

private theorem semidirectEquiv_refl (ops : SemidirectOps) (s : SemidirectState ops) :
    SemidirectEquiv ops s s := ⟨rfl, rfl, fun _ _ => rfl⟩

private theorem semidirectEquiv_trans (ops : SemidirectOps) {s1 s2 s3 : SemidirectState ops}
    (h12 : SemidirectEquiv ops s1 s2) (h23 : SemidirectEquiv ops s2 s3) :
    SemidirectEquiv ops s1 s3 :=
  ⟨Eq.trans h12.1 h23.1, Eq.trans h12.2.1 h23.2.1,
   fun m1 vc1 => Eq.trans (h12.2.2 m1 vc1) (h23.2.2 m1 vc1)⟩

private theorem deliverSemidirect_respects_equiv (sys : SemidirectSystem)
    {s1 s2 : SemidirectState sys.toSemidirectOps}
    (h : SemidirectEquiv sys.toSemidirectOps s1 s2)
    (op : TaggedOp sys.Op1 sys.Op2) :
    SemidirectEquiv sys.toSemidirectOps (deliverSemidirect sys s1 op) (deliverSemidirect sys s2 op) := by
  cases op with
  | op1 m1 vc1 =>
      unfold SemidirectEquiv HistoryEquiv deliverSemidirect deliverSemidirectOps
      simp only []
      exact ⟨by rw [h.1, h.2.2 m1 vc1], by rw [h.2.1], h.2.2⟩
  | op2 m2 vc2 =>
      unfold SemidirectEquiv HistoryEquiv deliverSemidirect deliverSemidirectOps
      simp only []
      refine ⟨by rw [h.1], by rw [h.2.1], fun m1 vc1 => ?_⟩
      rw [transformOp1_append, transformOp1_append, h.2.2 m1 vc1]

private theorem deliverAll_respects_equiv (sys : SemidirectSystem)
    {s1 s2 : SemidirectState sys.toSemidirectOps}
    (h : SemidirectEquiv sys.toSemidirectOps s1 s2)
    (trace : List (TaggedOp sys.Op1 sys.Op2)) :
    SemidirectEquiv sys.toSemidirectOps (deliverAll sys s1 trace) (deliverAll sys s2 trace) := by
  induction trace generalizing s1 s2 with
  | nil => exact h
  | cons op rest ih => exact ih (deliverSemidirect_respects_equiv sys h op)

private theorem deliverAll_append (sys : SemidirectSystem)
    (st : SemidirectState sys.toSemidirectOps)
    (t1 t2 : List (TaggedOp sys.Op1 sys.Op2)) :
    deliverAll sys st (t1 ++ t2) = deliverAll sys (deliverAll sys st t1) t2 := by
  unfold deliverAll deliverAllOps; exact foldl_append _ st t1 t2

/-- 35. Semidirect right-action transposition for AddMultReg: `mult(n)(add(m)(s)) = add(n*m)(mult(n)(s))`. -/
theorem addMult_transposition (n m s : Int) :
    addMultOps.eff2 n (addMultOps.eff1 m s) =
    addMultOps.eff1 (addMultOps.act n m) (addMultOps.eff2 n s) :=
  Int.mul_add n m s

/-- 36. Universal semidirect transposition convergence for any concurrent `op1` / `op2`. -/
theorem semidirect_transposition_converges (sys : SemidirectSystem)
    (st : SemidirectState sys.toSemidirectOps)
    (m1 : sys.Op1) (vc1 : VectorClock)
    (m2 : sys.Op2) (vc2 : VectorClock)
    (hConc : vcConcurrent vc1 vc2 = true) :
    deliverSemidirect sys (deliverSemidirect sys st (.op1 m1 vc1)) (.op2 m2 vc2) =
    deliverSemidirect sys (deliverSemidirect sys st (.op2 m2 vc2)) (.op1 m1 vc1) := by
  unfold deliverSemidirect deliverSemidirectOps
  simp only []
  have hConc21 : vcConcurrent vc2 vc1 = true := by rw [vcConcurrent_symm]; exact hConc
  have hTrans :
      transformOp1 sys.toSemidirectOps m1 vc1 (st.op2History ++ [(m2, vc2)]) =
      sys.act m2 (transformOp1 sys.toSemidirectOps m1 vc1 st.op2History) := by
    rw [transformOp1_append, transformOp1_singleton, hConc21]; rfl
  rw [hTrans, sys.transposition m2 (transformOp1 sys.toSemidirectOps m1 vc1 st.op2History) st.state,
      vcJoin_right_comm st.clock vc1 vc2]

private theorem deliverSemidirect_comm_concurrent (sys : SemidirectSystem)
    (st : SemidirectState sys.toSemidirectOps)
    (a b : TaggedOp sys.Op1 sys.Op2)
    (hConc : vcConcurrent (taggedOpVc a) (taggedOpVc b) = true) :
    SemidirectEquiv sys.toSemidirectOps
      (deliverSemidirect sys (deliverSemidirect sys st a) b)
      (deliverSemidirect sys (deliverSemidirect sys st b) a) := by
  cases a with
  | op1 ma vca =>
      cases b with
      | op1 mb vcb =>
          have h1 : deliverSemidirect sys (deliverSemidirect sys st (.op1 ma vca)) (.op1 mb vcb) =
                    deliverSemidirect sys (deliverSemidirect sys st (.op1 mb vcb)) (.op1 ma vca) := by
            unfold deliverSemidirect deliverSemidirectOps; simp only []
            rw [sys.comm1, vcJoin_right_comm st.clock vca vcb]
          rw [h1]; exact semidirectEquiv_refl _ _
      | op2 mb vcb =>
          rw [semidirect_transposition_converges sys st ma vca mb vcb hConc]
          exact semidirectEquiv_refl _ _
  | op2 ma vca =>
      cases b with
      | op1 mb vcb =>
          have hSym : vcConcurrent vcb vca = true := by rw [vcConcurrent_symm]; exact hConc
          rw [← semidirect_transposition_converges sys st mb vcb ma vca hSym]
          exact semidirectEquiv_refl _ _
      | op2 mb vcb =>
          unfold SemidirectEquiv HistoryEquiv deliverSemidirect deliverSemidirectOps
          simp only []
          refine ⟨sys.comm2 mb ma st.state, vcJoin_right_comm st.clock vca vcb, fun m1 vc1 => ?_⟩
          rw [transformOp1_append, transformOp1_append, transformOp1_append, transformOp1_append]
          simp only [transformOp1_singleton]
          cases vcConcurrent vca vc1 <;> cases vcConcurrent vcb vc1 <;> simp only [Bool.false_eq_true, ↓reduceIte]
          exact sys.actComp mb ma _

private theorem deliverAll_swap_single (sys : SemidirectSystem)
    (st : SemidirectState sys.toSemidirectOps)
    (op : TaggedOp sys.Op1 sys.Op2)
    (xs : List (TaggedOp sys.Op1 sys.Op2))
    (hConc : AllConcurrentWith (taggedOpVc op) xs) :
    SemidirectEquiv sys.toSemidirectOps
      (deliverAll sys (deliverSemidirect sys st op) xs)
      (deliverSemidirect sys (deliverAll sys st xs) op) := by
  induction xs generalizing st with
  | nil => exact semidirectEquiv_refl _ _
  | cons x rest ih =>
      unfold AllConcurrentWith at hConc
      have hLift := deliverAll_respects_equiv sys (deliverSemidirect_comm_concurrent sys st op x hConc.1) rest
      exact semidirectEquiv_trans _ hLift (ih (deliverSemidirect sys st x) hConc.2)

private theorem allConcurrentWith_of_pairwise_head {Op1 Op2 : Type}
    (xs : List (TaggedOp Op1 Op2)) (b : TaggedOp Op1 Op2) (bs : List (TaggedOp Op1 Op2))
    (h : AllPairwiseConcurrent xs (b :: bs)) :
    AllConcurrentWith (taggedOpVc b) xs := by
  induction xs with
  | nil => trivial
  | cons x rest ih =>
      unfold AllPairwiseConcurrent at h
      unfold AllConcurrentWith at h ⊢
      exact ⟨by rw [vcConcurrent_symm]; exact h.1.1, ih h.2⟩

private theorem allPairwiseConcurrent_tail_right {Op1 Op2 : Type}
    (xs : List (TaggedOp Op1 Op2)) (b : TaggedOp Op1 Op2) (bs : List (TaggedOp Op1 Op2))
    (h : AllPairwiseConcurrent xs (b :: bs)) :
    AllPairwiseConcurrent xs bs := by
  induction xs with
  | nil => trivial
  | cons x rest ih =>
      unfold AllPairwiseConcurrent at h ⊢
      unfold AllConcurrentWith at h
      exact ⟨h.1.2, ih h.2⟩

/-- 37. Universal Strong Eventual Consistency (SEC) for arbitrary pairwise-concurrent traces. -/
theorem semidirect_two_replica_sec (sys : SemidirectSystem)
    (st : SemidirectState sys.toSemidirectOps)
    (traceA traceB : List (TaggedOp sys.Op1 sys.Op2))
    (hConc : AllPairwiseConcurrent traceA traceB) :
    SemidirectEquiv sys.toSemidirectOps
      (deliverAll sys st (traceA ++ traceB))
      (deliverAll sys st (traceB ++ traceA)) := by
  induction traceA generalizing st with
  | nil =>
      simp only [List.nil_append, List.append_nil]
      exact semidirectEquiv_refl _ _
  | cons a rest ih =>
      unfold AllPairwiseConcurrent at hConc
      have hIH := ih (deliverSemidirect sys st a) hConc.2
      rw [deliverAll_append sys (deliverSemidirect sys st a) traceB rest] at hIH
      have hLift := deliverAll_respects_equiv sys (deliverAll_swap_single sys st a traceB hConc.1) rest
      have hTarget :
          deliverAll sys (deliverSemidirect sys (deliverAll sys st traceB) a) rest =
          deliverAll sys st (traceB ++ (a :: rest)) := by
        rw [deliverAll_append]; rfl
      rw [hTarget] at hLift
      exact semidirectEquiv_trans _ hIH hLift

private theorem semidirect_interleave_sec (sys : SemidirectSystem)
    (st : SemidirectState sys.toSemidirectOps)
    (sched : List Bool)
    (traceA traceB : List (TaggedOp sys.Op1 sys.Op2))
    (hConc : AllPairwiseConcurrent traceA traceB) :
    SemidirectEquiv sys.toSemidirectOps
      (deliverAll sys st (interleave sched traceA traceB))
      (deliverAll sys st (traceA ++ traceB)) := by
  induction sched generalizing st traceA traceB with
  | nil => exact semidirectEquiv_refl _ _
  | cons pick rest ih =>
      cases traceA with
      | nil => simp only [interleave, List.nil_append]; exact semidirectEquiv_refl _ _
      | cons a as =>
          cases traceB with
          | nil => simp only [interleave, List.append_nil]; exact semidirectEquiv_refl _ _
          | cons b bs =>
              cases pick with
              | false =>
                  unfold AllPairwiseConcurrent at hConc
                  exact ih (deliverSemidirect sys st a) as (b :: bs) hConc.2
              | true =>
                  have hAllWithB := allConcurrentWith_of_pairwise_head (a :: as) b bs hConc
                  have hRestConc := allPairwiseConcurrent_tail_right (a :: as) b bs hConc
                  have hIH := ih (deliverSemidirect sys st b) (a :: as) bs hRestConc
                  rw [deliverAll_append sys (deliverSemidirect sys st b) (a :: as) bs] at hIH
                  have hLift := deliverAll_respects_equiv sys (deliverAll_swap_single sys st b (a :: as) hAllWithB) bs
                  have hEq :
                      deliverAll sys (deliverSemidirect sys (deliverAll sys st (a :: as)) b) bs =
                      deliverAll sys st ((a :: as) ++ (b :: bs)) := by
                    rw [deliverAll_append]; rfl
                  rw [hEq] at hLift
                  exact semidirectEquiv_trans _ hIH hLift

/-- 38. AddMultReg satisfies all four semidirect product algebraic laws. -/
theorem addMultReg_semidirect_laws : SatisfiesSemidirect addMultOps :=
  ⟨fun a b s => Int.add_left_comm a b s,
   fun x y s => Int.mul_left_comm x y s,
   fun x y a => Int.mul_left_comm x y a,
   fun m2 m1 s => Int.mul_add m2 m1 s⟩

/-- 39. AddMultReg paper cycle converges to `17 == 17` across both replica orderings. -/
theorem addMultReg_paper_cycle_converges_to_17 :
    (deliverAllOps addMultOps paperCycleInit (paperCycleTraceA ++ paperCycleTraceB)).state = 17 ∧
    (deliverAllOps addMultOps paperCycleInit (paperCycleTraceB ++ paperCycleTraceA)).state = 17 ∧
    (deliverAllOps addMultOps paperCycleInit (paperCycleTraceA ++ paperCycleTraceB)).state =
    (deliverAllOps addMultOps paperCycleInit (paperCycleTraceB ++ paperCycleTraceA)).state :=
  ⟨rfl, rfl, rfl⟩

/-- 40. AddMultReg paper cycle converges to `17` under EVERY arbitrary interleaving schedule. -/
theorem addMultReg_arbitrary_interleaving_17 (sched : List Bool) :
    (deliverAllOps addMultOps paperCycleInit
      (interleave sched paperCycleTraceA paperCycleTraceB)).state = 17 := by
  have hLaws := addMultReg_semidirect_laws
  let sys : SemidirectSystem :=
    { toSemidirectOps := addMultOps
      comm1 := hLaws.1
      comm2 := hLaws.2.1
      actComp := hLaws.2.2.1
      transposition := hLaws.2.2.2 }
  have hConc : AllPairwiseConcurrent paperCycleTraceA paperCycleTraceB := by
    unfold paperCycleTraceA paperCycleTraceB AllPairwiseConcurrent AllConcurrentWith
    exact ⟨⟨rfl, rfl, trivial⟩, ⟨rfl, rfl, trivial⟩, trivial⟩
  have hSec := semidirect_interleave_sec sys paperCycleInit sched
    paperCycleTraceA paperCycleTraceB hConc
  exact Eq.trans hSec.1 addMultReg_paper_cycle_converges_to_17.1

private theorem addTokEq_refl (a : AddToken) : addTokEq a a = true := by
  cases a; unfold addTokEq; rw [Nat.beq_refl, Nat.beq_refl]; rfl

private theorem addTokEq_sound {a b : AddToken} (h : addTokEq a b = true) : a = b := by
  cases a; cases b
  unfold addTokEq at h
  have ⟨h1, h2⟩ := bool_and_elim h
  have e1 := Nat.eq_of_beq_eq_true h1
  have e2 := Nat.eq_of_beq_eq_true h2
  subst e1; subst e2; rfl

private theorem addTokEq_symm (a b : AddToken) : addTokEq a b = addTokEq b a := by
  cases a with | mk ae atag =>
  cases b with | mk be btag =>
  unfold addTokEq; simp only []; rw [nat_beq_symm ae be, nat_beq_symm atag btag]

private theorem addTokLt_irrefl (a : AddToken) : addTokLt a a = false := by
  cases a with | mk ae atag =>
  unfold addTokLt; simp only [nat_blt_irrefl, Bool.and_false, Bool.or_false]

private theorem addTokLt_asym {a b : AddToken} (h : addTokLt a b = true) : addTokLt b a = false := by
  cases h2 : addTokLt b a with
  | false => rfl
  | true =>
      have h3 := addTokLt_trans h h2
      rw [addTokLt_irrefl] at h3; cases h3

private theorem addTokEq_false_of_lt {a b : AddToken} (h : addTokLt a b = true) :
    addTokEq a b = false := by
  cases h2 : addTokEq a b with
  | false => rfl
  | true =>
      have heq := addTokEq_sound h2
      subst heq; rw [addTokLt_irrefl] at h; cases h

private theorem sortedTokSet_eq {a b : SortedTokSet} (h : a.tokens = b.tokens) : a = b := by
  cases a; cases b; simp only at h; subst h; rfl

private theorem insertTokList_comm (x y : AddToken) (xs : List AddToken) :
    insertTokList x (insertTokList y xs) = insertTokList y (insertTokList x xs) := by
  induction xs with
  | nil =>
      simp only [insertTokList]
      cases hxy : addTokLt x y with
      | true =>
          have hyx := addTokLt_asym hxy
          have hne := addTokEq_false_of_lt hxy
          rw [addTokEq_symm] at hne
          simp only [hyx, hne]
      | false =>
          cases heq : addTokEq x y with
          | true =>
              have h := addTokEq_sound heq; subst h
              simp only [addTokLt_irrefl, addTokEq_refl]
          | false =>
              simp only [addTokGt_of_not_lt_not_eq hxy heq]
  | cons z zs ih =>
      simp only [insertTokList]
      cases hyz : addTokLt y z with
      | true =>
          cases hxz : addTokLt x z with
          | true =>
              cases hxy : addTokLt x y with
              | true =>
                  have hyx := addTokLt_asym hxy
                  have hne := addTokEq_false_of_lt hxy
                  rw [addTokEq_symm] at hne
                  simp only [insertTokList, hxy, hyx, hne, hyz]
              | false =>
                  cases hxyeq : addTokEq x y with
                  | true =>
                      have h := addTokEq_sound hxyeq; subst h
                      simp only [insertTokList, addTokLt_irrefl, addTokEq_refl]
                  | false =>
                      simp only [insertTokList, hxy, hxyeq, addTokGt_of_not_lt_not_eq hxy hxyeq, hxz]
          | false =>
              have hyx : addTokLt y x = true := by
                cases hxzeq : addTokEq x z with
                | true => have h := addTokEq_sound hxzeq; subst h; exact hyz
                | false => exact addTokLt_trans hyz (addTokGt_of_not_lt_not_eq hxz hxzeq)
              have hxyf := addTokLt_asym hyx
              have hxyeqf := addTokEq_false_of_lt hyx
              rw [addTokEq_symm] at hxyeqf
              cases hxzeq : addTokEq x z <;> simp only [insertTokList, hxyf, hxyeqf, hyz, hxz, hxzeq]
      | false =>
          cases hyzeq : addTokEq y z with
          | true =>
              cases hxz : addTokLt x z with
              | true =>
                  have hyz' := addTokEq_sound hyzeq; subst hyz'
                  have hzx := addTokLt_asym hxz
                  have hne := addTokEq_false_of_lt hxz
                  rw [addTokEq_symm] at hne
                  simp only [insertTokList, hxz, hyz, hyzeq, hzx, hne]
              | false =>
                  cases hxzeq : addTokEq x z <;> simp only [insertTokList, hxz, hxzeq, hyz, hyzeq]
          | false =>
              have hzy := addTokGt_of_not_lt_not_eq hyz hyzeq
              cases hxz : addTokLt x z with
              | true =>
                  have hxy := addTokLt_trans hxz hzy
                  have hyxf := addTokLt_asym hxy
                  have hyxeq := addTokEq_false_of_lt hxy
                  rw [addTokEq_symm] at hyxeq
                  simp only [insertTokList, hxz, hyz, hyzeq, hyxf, hyxeq]
              | false =>
                  cases hxzeq : addTokEq x z with
                  | true => simp only [insertTokList, hxz, hxzeq, hyz, hyzeq]
                  | false => simp only [insertTokList, hxz, hxzeq, hyz, hyzeq]; rw [ih]

private theorem memTokList_insert_self (x : AddToken) (xs : List AddToken) :
    memTokList x (insertTokList x xs) = true := by
  induction xs with
  | nil => simp only [insertTokList, memTokList, addTokEq_refl]; rfl
  | cons y ys ih =>
      unfold insertTokList
      cases addTokLt x y with
      | true => simp only [memTokList, addTokEq_refl]; rfl
      | false =>
          cases heq : addTokEq x y with
          | true => simp only [memTokList, heq]; rfl
          | false => simp only [memTokList, heq, ih]; rfl

private theorem memTokList_insert_ne {x z : AddToken} (hne : z ≠ x) (xs : List AddToken) :
    memTokList z (insertTokList x xs) = memTokList z xs := by
  have hzx : addTokEq z x = false := by
    cases h : addTokEq z x with
    | false => rfl
    | true => exact False.elim (hne (addTokEq_sound h))
  induction xs with
  | nil => simp only [insertTokList, memTokList, hzx]; rfl
  | cons y ys ih =>
      unfold insertTokList
      cases addTokLt x y with
      | true => simp only [memTokList, hzx]; rfl
      | false =>
          cases addTokEq x y with
          | true => rfl
          | false => simp only [memTokList, ih]

private theorem filter_congr_allGt {tok : AddToken} {p1 p2 : AddToken → Bool} {xs : List AddToken}
    (hGt : allGtTok tok xs = true)
    (hAgree : ∀ z, z ≠ tok → p2 z = p1 z) :
    filterTok p2 xs = filterTok p1 xs := by
  induction xs with
  | nil => rfl
  | cons y ys ih =>
      unfold allGtTok at hGt
      have ⟨hty, hgtys⟩ := bool_and_elim hGt
      have hne : y ≠ tok := by intro h; subst h; rw [addTokLt_irrefl] at hty; cases hty
      dsimp only [filterTok]
      rw [hAgree y hne, ih hgtys]

private theorem insertTokList_of_allGt {tok : AddToken} {xs : List AddToken}
    (hGt : allGtTok tok xs = true) : insertTokList tok xs = tok :: xs := by
  cases xs with
  | nil => rfl
  | cons y ys =>
      unfold allGtTok at hGt
      have ⟨hty, _⟩ := bool_and_elim hGt
      simp only [insertTokList, hty]

private theorem insertTokList_filter_transpose (tok : AddToken) (p1 p2 : AddToken → Bool)
    (xs : List AddToken) (hSort : isSortedTok xs = true)
    (hP2Tok : p2 tok = true) (hAgree : ∀ z, z ≠ tok → p2 z = p1 z) :
    insertTokList tok (filterTok p1 xs) = filterTok p2 (insertTokList tok xs) := by
  induction xs with
  | nil => dsimp only [filterTok, insertTokList]; rw [hP2Tok]
  | cons y ys ih =>
      unfold isSortedTok at hSort
      have ⟨hGtY, hSortYs⟩ := bool_and_elim hSort
      cases hty : addTokLt tok y with
      | true =>
          have hGtAll : allGtTok tok (y :: ys) = true := by
            unfold allGtTok; rw [hty]
            clear ih hSort hSortYs hP2Tok hAgree
            induction ys with
            | nil => rfl
            | cons z zs ihz =>
                unfold allGtTok at hGtY ⊢
                have ⟨hyz, hgtz⟩ := bool_and_elim hGtY
                rw [addTokLt_trans hty hyz, ihz hgtz]; rfl
          have hRhs : insertTokList tok (y :: ys) = tok :: y :: ys := by
            simp only [insertTokList, hty]
          rw [hRhs]
          have hFilt : filterTok p2 (tok :: y :: ys) = tok :: filterTok p2 (y :: ys) := by
            dsimp only [filterTok]; rw [hP2Tok]
          rw [hFilt, insertTokList_of_allGt (allGtTok_filter p1 tok (y :: ys) hGtAll),
              filter_congr_allGt hGtAll hAgree]
      | false =>
          cases hteq : addTokEq tok y with
          | true =>
              have hEq := addTokEq_sound hteq; subst hEq
              have hRhs : insertTokList tok (tok :: ys) = tok :: ys := by
                simp only [insertTokList, addTokLt_irrefl, addTokEq_refl]
              rw [hRhs]
              dsimp only [filterTok]
              rw [hP2Tok, filter_congr_allGt hGtY hAgree]
              cases p1 tok with
              | true => simp only [insertTokList, addTokLt_irrefl, addTokEq_refl]
              | false => exact insertTokList_of_allGt (allGtTok_filter p1 tok ys hGtY)
          | false =>
              have hyt := addTokGt_of_not_lt_not_eq hty hteq
              have hne : y ≠ tok := by intro h; subst h; rw [addTokLt_irrefl] at hyt; cases hyt
              have hRhs : insertTokList tok (y :: ys) = y :: insertTokList tok ys := by
                simp only [insertTokList, hty, hteq]
              rw [hRhs]
              dsimp only [filterTok]
              rw [hAgree y hne]
              cases p1 y with
              | false => exact ih hSortYs
              | true => simp only [insertTokList, hty, hteq]; rw [ih hSortYs]

private theorem filterTok_comm (p q : AddToken → Bool) (xs : List AddToken) :
    filterTok q (filterTok p xs) = filterTok p (filterTok q xs) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
      dsimp only [filterTok]
      cases hp : p x <;> cases hq : q x <;> dsimp only [filterTok] <;> simp only [hp, hq, ih]

private theorem anyTok_insertTokList_self (tok : AddToken) (xs : List AddToken) :
    anyTok (fun z => Nat.beq z.elem tok.elem) (insertTokList tok xs) = true := by
  induction xs with
  | nil => dsimp only [insertTokList, anyTok]; rw [Nat.beq_refl]; rfl
  | cons y ys ih =>
      unfold insertTokList
      cases addTokLt tok y with
      | true => dsimp only [anyTok]; rw [Nat.beq_refl]; rfl
      | false =>
          cases heq : addTokEq tok y with
          | true =>
              have h := addTokEq_sound heq; subst h
              dsimp only [anyTok]; rw [Nat.beq_refl]; rfl
          | false => dsimp only [anyTok]; rw [ih, Bool.or_true]

/-- 41. AddWinsSet satisfies all four semidirect product algebraic laws (`Remove ⋊ Add`). -/
theorem addWinsSet_semidirect_laws : SatisfiesSemidirect addWinsOps := by
  unfold SatisfiesSemidirect
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a b s; apply sortedTokSet_eq; exact filterTok_comm _ _ s.tokens
  · intro x y s; apply sortedTokSet_eq; exact insertTokList_comm x y s.tokens
  · intro x y a
    simp only []
    cases hx : Nat.beq x.elem a.elem <;> cases hy : Nat.beq y.elem a.elem <;>
      simp only [hx, hy, Bool.false_eq_true, ↓reduceIte]
    have hEq : tokInsert x (tokInsert y a.keepTags) = tokInsert y (tokInsert x a.keepTags) := by
      apply sortedTokSet_eq; exact insertTokList_comm x y a.keepTags.tokens
    rw [hEq]
  · intro tok rem s
    apply sortedTokSet_eq
    dsimp only [tokInsert, tokFilter, tokMem]
    apply insertTokList_filter_transpose tok _ _ s.tokens s.sorted
    · cases hEq : Nat.beq tok.elem rem.elem with
      | false => simp only [Bool.false_eq_true, ↓reduceIte, hEq, Bool.not_false, Bool.true_or]
      | true => simp only [↓reduceIte, memTokList_insert_self tok rem.keepTags.tokens, Bool.or_true]
    · intro z hne
      cases Nat.beq tok.elem rem.elem with
      | false => simp only [Bool.false_eq_true, ↓reduceIte]
      | true => simp only [↓reduceIte, memTokList_insert_ne hne rem.keepTags.tokens]

/-- 42. AddWinsSet concurrent add/remove converges order-independently with add winning. -/
theorem addWinsSet_semidirect_converges (st : SemidirectState addWinsOps)
    (elem tag : Nat) (vcAdd vcRem : VectorClock)
    (hConc : vcConcurrent vcRem vcAdd = true) :
    let opRem : TaggedOp RemOp AddToken := .op1 (mkRemOp elem) vcRem
    let opAdd : TaggedOp RemOp AddToken := .op2 { elem := elem, tag := tag } vcAdd
    let rA := deliverAllOps addWinsOps st [opRem, opAdd]
    let rB := deliverAllOps addWinsOps st [opAdd, opRem]
    rA = rB ∧ addWinsContains elem rA.state = true ∧ addWinsContains elem rB.state = true := by
  have hLaws := addWinsSet_semidirect_laws
  let sys : SemidirectSystem :=
    { toSemidirectOps := addWinsOps
      comm1 := hLaws.1, comm2 := hLaws.2.1, actComp := hLaws.2.2.1, transposition := hLaws.2.2.2 }
  have hEq :
      deliverAllOps addWinsOps st
        [.op1 (mkRemOp elem) vcRem, .op2 { elem := elem, tag := tag } vcAdd] =
      deliverAllOps addWinsOps st
        [.op2 { elem := elem, tag := tag } vcAdd, .op1 (mkRemOp elem) vcRem] :=
    semidirect_transposition_converges sys st
      (mkRemOp elem) vcRem { elem := elem, tag := tag } vcAdd hConc
  have hContainsA : addWinsContains elem (deliverAllOps addWinsOps st
      [.op1 (mkRemOp elem) vcRem, .op2 { elem := elem, tag := tag } vcAdd]).state = true := by
    dsimp only [addWinsContains, deliverAllOps, List.foldl, deliverSemidirectOps, tokInsert]
    exact anyTok_insertTokList_self { elem := elem, tag := tag } _
  refine ⟨hEq, hContainsA, ?_⟩
  rw [← hEq]; exact hContainsA

private theorem sortedNatSet_eq {a b : SortedNatSet} (h : a.elems = b.elems) : a = b := by
  cases a; cases b; simp only at h; subst h; rfl

private theorem sortedMap_eq {a b : SortedMap} (h : a.entries = b.entries) : a = b := by
  cases a; cases b; simp only at h; subst h; rfl

private theorem insertNatList_comm (x y : Nat) (xs : List Nat) :
    insertNatList x (insertNatList y xs) = insertNatList y (insertNatList x xs) := by
  induction xs with
  | nil =>
      simp only [insertNatList]
      cases hxy : Nat.blt x y with
      | true =>
          have hyx := nat_blt_asym hxy
          have hne := nat_beq_false_of_blt hxy
          rw [nat_beq_symm] at hne
          simp only [hyx, hne]
      | false =>
          cases heq : Nat.beq x y with
          | true =>
              have h := Nat.eq_of_beq_eq_true heq; subst h
              simp only [nat_blt_irrefl, Nat.beq_refl]
          | false => simp only [nat_gt_of_not_blt_not_beq hxy heq]
  | cons z zs ih =>
      simp only [insertNatList]
      cases hyz : Nat.blt y z with
      | true =>
          cases hxz : Nat.blt x z with
          | true =>
              cases hxy : Nat.blt x y with
              | true =>
                  have hyx := nat_blt_asym hxy
                  have hne := nat_beq_false_of_blt hxy
                  rw [nat_beq_symm] at hne
                  simp only [insertNatList, hxy, hyx, hne, hyz]
              | false =>
                  cases hxyeq : Nat.beq x y with
                  | true =>
                      have h := Nat.eq_of_beq_eq_true hxyeq; subst h
                      simp only [insertNatList, nat_blt_irrefl, Nat.beq_refl]
                  | false =>
                      simp only [insertNatList, hxy, hxyeq, nat_gt_of_not_blt_not_beq hxy hxyeq, hxz]
          | false =>
              have hyx : Nat.blt y x = true := by
                cases hxzeq : Nat.beq x z with
                | true => have h := Nat.eq_of_beq_eq_true hxzeq; subst h; exact hyz
                | false => exact nat_blt_trans hyz (nat_gt_of_not_blt_not_beq hxz hxzeq)
              have hxyf := nat_blt_asym hyx
              have hxyeqf := nat_beq_false_of_blt hyx
              rw [nat_beq_symm] at hxyeqf
              cases hxzeq : Nat.beq x z <;> simp only [insertNatList, hxyf, hxyeqf, hyz, hxz, hxzeq]
      | false =>
          cases hyzeq : Nat.beq y z with
          | true =>
              cases hxz : Nat.blt x z with
              | true =>
                  have hyz' := Nat.eq_of_beq_eq_true hyzeq; subst hyz'
                  have hzx := nat_blt_asym hxz
                  have hne := nat_beq_false_of_blt hxz
                  rw [nat_beq_symm] at hne
                  simp only [insertNatList, hxz, hyz, hyzeq, hzx, hne]
              | false =>
                  cases hxzeq : Nat.beq x z <;> simp only [insertNatList, hxz, hxzeq, hyz, hyzeq]
          | false =>
              have hzy := nat_gt_of_not_blt_not_beq hyz hyzeq
              cases hxz : Nat.blt x z with
              | true =>
                  have hxy := nat_blt_trans hxz hzy
                  have hyxf := nat_blt_asym hxy
                  have hyxeq := nat_beq_false_of_blt hxy
                  rw [nat_beq_symm] at hyxeq
                  simp only [insertNatList, hxz, hyz, hyzeq, hyxf, hyxeq]
              | false =>
                  cases hxzeq : Nat.beq x z with
                  | true => simp only [insertNatList, hxz, hxzeq, hyz, hyzeq]
                  | false => simp only [insertNatList, hxz, hxzeq, hyz, hyzeq]; rw [ih]

private theorem insertNatList_idem (x : Nat) (xs : List Nat) :
    insertNatList x (insertNatList x xs) = insertNatList x xs := by
  induction xs with
  | nil => simp only [insertNatList, nat_blt_irrefl, Nat.beq_refl]
  | cons y ys ih =>
      simp only [insertNatList]
      cases hxy : Nat.blt x y with
      | true => simp only [insertNatList, nat_blt_irrefl, Nat.beq_refl]
      | false =>
          cases heq : Nat.beq x y with
          | true => simp only [insertNatList, hxy, heq]
          | false => simp only [insertNatList, hxy, heq]; rw [ih]

private theorem snInsert_comm (x y : Nat) (s : SortedNatSet) :
    snInsert x (snInsert y s) = snInsert y (snInsert x s) :=
  sortedNatSet_eq (insertNatList_comm x y s.elems)

private theorem snInsert_idem (x : Nat) (s : SortedNatSet) :
    snInsert x (snInsert x s) = snInsert x s :=
  sortedNatSet_eq (insertNatList_idem x s.elems)

private theorem snInsertAll_cons (x : Nat) (xs : List Nat) (s : SortedNatSet) :
    snInsertAll (x :: xs) s = snInsertAll xs (snInsert x s) := rfl

private theorem snInsert_insertAll_comm (x : Nat) (xs : List Nat) (s : SortedNatSet) :
    snInsert x (snInsertAll xs s) = snInsertAll xs (snInsert x s) := by
  induction xs generalizing s with
  | nil => rfl
  | cons y ys ih =>
      rw [snInsertAll_cons, snInsertAll_cons, ih (snInsert y s), snInsert_comm x y s]

private theorem snInsertAll_comm (xs ys : List Nat) (s : SortedNatSet) :
    snInsertAll xs (snInsertAll ys s) = snInsertAll ys (snInsertAll xs s) := by
  induction xs generalizing s with
  | nil => rfl
  | cons x rest ih =>
      rw [snInsertAll_cons, snInsertAll_cons, snInsert_insertAll_comm x ys s, ih (snInsert x s)]

private theorem snInsertAll_insert_absorb (u : Nat) (xs : List Nat) (s : SortedNatSet) :
    snInsertAll (insertNatList u xs) (snInsert u s) = snInsert u (snInsertAll xs s) := by
  induction xs generalizing s with
  | nil => rw [insertNatList, snInsertAll_cons]; exact snInsert_idem u s
  | cons y ys ih =>
      unfold insertNatList
      cases Nat.blt u y with
      | true =>
          rw [snInsertAll_cons, snInsertAll_cons, snInsertAll_cons,
              snInsert_idem u s, snInsert_comm y u s, ← snInsert_insertAll_comm u ys (snInsert y s)]
      | false =>
          cases heq : Nat.beq u y with
          | true =>
              have h := Nat.eq_of_beq_eq_true heq; subst h
              rw [snInsertAll_cons, snInsertAll_cons,
                  snInsert_idem u s, snInsert_insertAll_comm u ys (snInsert u s), snInsert_idem u s]
          | false =>
              rw [snInsertAll_cons, snInsertAll_cons, snInsert_comm y u s, ih (snInsert y s)]

private theorem insertNatList_of_allGt {x : Nat} {xs : List Nat}
    (hGt : allGtNat x xs = true) : insertNatList x xs = x :: xs := by
  cases xs with
  | nil => rfl
  | cons y ys =>
      unfold allGtNat at hGt
      have ⟨hxy, _⟩ := bool_and_elim hGt
      simp only [insertNatList, hxy]

private theorem snInsertAll_empty (s : SortedNatSet) : snInsertAll s.elems snEmpty = s := by
  cases s with | mk elems hSort =>
  induction elems with
  | nil => rfl
  | cons x xs ih =>
      unfold isSortedNat at hSort
      have ⟨hGt, hSortXs⟩ := bool_and_elim hSort
      rw [snInsertAll_cons, ← snInsert_insertAll_comm x xs snEmpty, ih hSortXs]
      apply sortedNatSet_eq; exact insertNatList_of_allGt hGt

private theorem snInsertAll_symm (a b : SortedNatSet) :
    snInsertAll a.elems b = snInsertAll b.elems a := by
  calc
    snInsertAll a.elems b = snInsertAll a.elems (snInsertAll b.elems snEmpty) := by
      rw [snInsertAll_empty b]
    _ = snInsertAll b.elems (snInsertAll a.elems snEmpty) := snInsertAll_comm a.elems b.elems snEmpty
    _ = snInsertAll b.elems a := by rw [snInsertAll_empty a]

private theorem mapApplyList_comm (k1 k2 : ChannelId) (v1 v2 : UserId)
    (l1 l2 : SortedNatSet) (xs : List (ChannelId × SortedNatSet)) :
    mapApplyList k1 v1 l1 (mapApplyList k2 v2 l2 xs) =
    mapApplyList k2 v2 l2 (mapApplyList k1 v1 l1 xs) := by
  induction xs with
  | nil =>
      simp only [mapApplyList]
      cases h12 : Nat.blt k1 k2 with
      | true =>
          have h21 := nat_blt_asym h12
          have hne := nat_beq_false_of_blt h12
          rw [nat_beq_symm] at hne
          simp only [h21, hne]
      | false =>
          cases heq : Nat.beq k1 k2 with
          | true =>
              have h := Nat.eq_of_beq_eq_true heq; subst h
              simp only [nat_blt_irrefl, Nat.beq_refl]
              have hInner :
                  snInsert v1 (snInsertAll l1.elems (snInsert v2 l2)) =
                  snInsert v2 (snInsertAll l2.elems (snInsert v1 l1)) := by
                rw [← snInsert_insertAll_comm v2 l1.elems l2,
                    ← snInsert_insertAll_comm v1 l2.elems l1,
                    snInsert_comm v1 v2, snInsertAll_symm l1 l2]
              rw [hInner]
          | false => simp only [nat_gt_of_not_blt_not_beq h12 heq]
  | cons hd tl ih =>
      cases hd with | mk k s =>
      simp only [mapApplyList]
      cases h2k : Nat.blt k2 k with
      | true =>
          cases h1k : Nat.blt k1 k with
          | true =>
              cases h12 : Nat.blt k1 k2 with
              | true =>
                  have h21 := nat_blt_asym h12
                  have hne := nat_beq_false_of_blt h12
                  rw [nat_beq_symm] at hne
                  simp only [mapApplyList, h12, h21, hne, h2k]
              | false =>
                  cases h12eq : Nat.beq k1 k2 with
                  | true =>
                      have h := Nat.eq_of_beq_eq_true h12eq; subst h
                      simp only [mapApplyList, nat_blt_irrefl, Nat.beq_refl]
                      have hInner :
                          snInsert v1 (snInsertAll l1.elems (snInsert v2 l2)) =
                          snInsert v2 (snInsertAll l2.elems (snInsert v1 l1)) := by
                        rw [← snInsert_insertAll_comm v2 l1.elems l2,
                            ← snInsert_insertAll_comm v1 l2.elems l1,
                            snInsert_comm v1 v2, snInsertAll_symm l1 l2]
                      rw [hInner]
                  | false =>
                      simp only [mapApplyList, h12, h12eq, nat_gt_of_not_blt_not_beq h12 h12eq, h1k]
          | false =>
              have h21 : Nat.blt k2 k1 = true := by
                cases h1keq : Nat.beq k1 k with
                | true => have h := Nat.eq_of_beq_eq_true h1keq; subst h; exact h2k
                | false => exact nat_blt_trans h2k (nat_gt_of_not_blt_not_beq h1k h1keq)
              have h12f := nat_blt_asym h21
              have h12eqf := nat_beq_false_of_blt h21
              rw [nat_beq_symm] at h12eqf
              cases h1keq : Nat.beq k1 k <;> simp only [mapApplyList, h12f, h12eqf, h2k, h1k, h1keq]
      | false =>
          cases h2keq : Nat.beq k2 k with
          | true =>
              cases h1k : Nat.blt k1 k with
              | true =>
                  have h2k' := Nat.eq_of_beq_eq_true h2keq; subst h2k'
                  have hk1 := nat_blt_asym h1k
                  have hne := nat_beq_false_of_blt h1k
                  rw [nat_beq_symm] at hne
                  simp only [mapApplyList, h1k, h2k, h2keq, hk1, hne]
              | false =>
                  cases h1keq : Nat.beq k1 k with
                  | true =>
                      simp only [mapApplyList, h1k, h1keq, h2k, h2keq]
                      have hInner :
                          snInsert v1 (snInsertAll l1.elems (snInsert v2 (snInsertAll l2.elems s))) =
                          snInsert v2 (snInsertAll l2.elems (snInsert v1 (snInsertAll l1.elems s))) := by
                        rw [← snInsert_insertAll_comm v2 l1.elems,
                            ← snInsert_insertAll_comm v1 l2.elems,
                            snInsert_comm v1 v2, snInsertAll_comm l1.elems l2.elems]
                      rw [hInner]
                  | false => simp only [mapApplyList, h1k, h1keq, h2k, h2keq]
          | false =>
              have hk2 := nat_gt_of_not_blt_not_beq h2k h2keq
              cases h1k : Nat.blt k1 k with
              | true =>
                  have h12 := nat_blt_trans h1k hk2
                  have h21f := nat_blt_asym h12
                  have h21eq := nat_beq_false_of_blt h12
                  rw [nat_beq_symm] at h21eq
                  simp only [mapApplyList, h1k, h2k, h2keq, h21f, h21eq]
              | false =>
                  cases h1keq : Nat.beq k1 k with
                  | true => simp only [mapApplyList, h1k, h1keq, h2k, h2keq]
                  | false => simp only [mapApplyList, h1k, h1keq, h2k, h2keq]; rw [ih]

private theorem mapHomapList_comm (u1 u2 : UserId) (xs : List (ChannelId × SortedNatSet)) :
    mapHomapList u1 (mapHomapList u2 xs) = mapHomapList u2 (mapHomapList u1 xs) := by
  induction xs with
  | nil => rfl
  | cons hd tl ih =>
      cases hd with | mk k s =>
      simp only [mapHomapList]; rw [snInsert_comm u1 u2 s, ih]

private theorem mapHomapList_apply_transpose (u : UserId) (k : ChannelId) (v : UserId)
    (pending : SortedNatSet) (xs : List (ChannelId × SortedNatSet)) :
    mapHomapList u (mapApplyList k v pending xs) =
    mapApplyList k v (snInsert u pending) (mapHomapList u xs) := by
  induction xs with
  | nil => simp only [mapApplyList, mapHomapList, snInsert_comm u v pending]
  | cons hd tl ih =>
      cases hd with | mk k' s =>
      simp only [mapApplyList, mapHomapList]
      cases hkk' : Nat.blt k k' with
      | true => simp only [mapHomapList, snInsert_comm u v pending]
      | false =>
          cases heq : Nat.beq k k' with
          | true =>
              simp only [mapHomapList]
              have hEq :
                  snInsert u (snInsert v (snInsertAll pending.elems s)) =
                  snInsert v (snInsertAll (snInsert u pending).elems (snInsert u s)) := by
                rw [snInsert_comm u v, ← snInsertAll_insert_absorb u pending.elems s]; rfl
              rw [hEq]
          | false => simp only [mapHomapList]; rw [ih]

/-- 43. HigherOrderMap satisfies all four semidirect product algebraic laws. -/
theorem higherOrderMap_semidirect_laws : SatisfiesSemidirect higherOrderMapOps := by
  unfold SatisfiesSemidirect
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a b m; apply sortedMap_eq
    exact mapApplyList_comm a.key b.key a.user b.user a.pending b.pending m.entries
  · intro x y m; apply sortedMap_eq; exact mapHomapList_comm x y m.entries
  · intro x y op; cases op with | mk k v pending => simp only []; rw [snInsert_comm x y pending]
  · intro u op m; apply sortedMap_eq
    exact mapHomapList_apply_transpose u op.key op.user op.pending m.entries

/-- 44. HigherOrderMap Fig. 1 Slack concurrent channel-creation & homap(Dave) converges identically. -/
theorem higherOrderMap_fig1_slack_converges :
    let repA := deliverAllOps higherOrderMapOps slackInitState [slackOpA, slackOpB]
    let repB := deliverAllOps higherOrderMapOps slackInitState [slackOpB, slackOpA]
    repA.state = repB.state ∧
    homapHasUser chMemes uDave repA.state = true ∧
    homapHasUser chMemes uDave repB.state = true ∧
    homapHasUser chMemes uAlice repA.state = true ∧
    homapHasUser chGeneral uDave repA.state = true ∧
    homapHasUser chRandom uDave repA.state = true :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ==========================================================================
    SECTION 5: Unified Wave 87 Four-Pillar Synthesis & Concrete Non-Vacuity
    ========================================================================== -/

/-- Unified Wave 87 four-pillar golden-vector evaluation record. -/
structure Wave87VectorVerdict where
  osOk : Bool
  cryptoOk : Bool
  learningOk : Bool
  crdtOk : Bool
  bundleOk : Bool
  metric : Int
  deriving Repr, DecidableEq

/-- Constructive zero-axiom integer equality (`0 Classical.choice`, `0 Quot.sound`). -/
def intEqB : Int → Int → Bool
  | Int.ofNat a, Int.ofNat b => Nat.beq a b
  | Int.negSucc a, Int.negSucc b => Nat.beq a b
  | Int.ofNat _, Int.negSucc _ => false
  | Int.negSucc _, Int.ofNat _ => false

/-- Unified four-pillar synthesis gate combining VeriFence, LaTSEC+FROST2, SBD+Leitner+CRM, and SemidirectCRDT. -/
def wave87BundleAdmit (osOk cryptoOk learningOk crdtOk : Bool) : Bool :=
  osOk && cryptoOk && learningOk && crdtOk

/-- 45. Wave 87 unified four-pillar synthesis gate soundness. -/
theorem wave87BundleAdmit_sound (osOk cryptoOk learningOk crdtOk : Bool)
    (h : wave87BundleAdmit osOk cryptoOk learningOk crdtOk = true) :
    osOk = true ∧ cryptoOk = true ∧ learningOk = true ∧ crdtOk = true := by
  unfold wave87BundleAdmit at h
  have h1 := bool_and_elim h
  have h2 := bool_and_elim h1.1
  have h3 := bool_and_elim h2.1
  exact ⟨h3.1, h3.2, h2.2, h1.2⟩

/-- 46. Non-vacuity witness certifying all 4 Wave 87 pillars and adversarial rejections. -/
theorem wave87_concrete_witness :
    let vfFig2 := evalVeriFenceCase fig2Prog true
    let vfMixed := evalVeriFenceCase mixedPhtStlProg true
    let vfUnfenced := evalVeriFenceCase [.stackStore .scalar .ptr] false
    let latOk := evaluateLatsecSession witnessHonestSession
    let sbdSt : SbdState := { s := PedQ.ofNat 5, b := PedQ.fromFrac 1 4, d := PedQ.ofNat 3 }
    let crmSamples : List CrmSample :=
      [ { piNew := PedQ.fromFrac 3 4, piLog := PedQ.fromFrac 1 2, reward := PedQ.fromFrac 4 5 }
      , { piNew := PedQ.fromFrac 9 10, piLog := PedQ.fromFrac 1 5, reward := PedQ.fromFrac 7 10 } ]
    let crmIps := crmIpsMean (PedQ.ofNat 2) crmSamples
    let crdt17A := (deliverAllOps addMultOps paperCycleInit (paperCycleTraceA ++ paperCycleTraceB)).state
    let crdt17B := (deliverAllOps addMultOps paperCycleInit (paperCycleTraceB ++ paperCycleTraceA)).state
    let slackA := deliverAllOps higherOrderMapOps slackInitState [slackOpA, slackOpB]
    let slackB := deliverAllOps higherOrderMapOps slackInitState [slackOpB, slackOpA]
    let awA := deliverAllOps addWinsOps (initSemidirectState addWinsOps tokEmpty 2)
      [.op1 (mkRemOp 7) [0, 1], .op2 { elem := 7, tag := 1 } [1, 0]]
    let awB := deliverAllOps addWinsOps (initSemidirectState addWinsOps tokEmpty 2)
      [.op2 { elem := 7, tag := 1 } [1, 0], .op1 (mkRemOp 7) [0, 1]]
    vfFig2.accept = true ∧
    upstreamAccepts fig2Prog = false ∧
    vfMixed.accept = true ∧
    vfUnfenced.accept = false ∧
    latOk.accept = true ∧
    latOk.cheaters = [] ∧
    blameParty [[3, 1], [2, 5]] 2 97 20 witnessForgedPartial = true ∧
    frost2PkBoundOk witnessPk1 witnessMsg witnessB (mutatedOmitPkTranscript witnessMsg witnessB) = false ∧
    sbdStepValid sbdSt 3 (PedQ.fromFrac 3 2) (PedQ.fromFrac 2 5) (PedQ.fromFrac 9 25) (PedQ.ofNat 4) = true ∧
    leitnerAdmit (PedQ.fromFrac 1 5) (PedQ.fromFrac 1 2) = true ∧
    leitnerAdmit (PedQ.fromFrac 3 2) PedQ.one = false ∧
    crmAdmitPolicy crmIps (PedQ.fromFrac 1 10) PedQ.one = true ∧
    crmAdmitPolicy (PedQ.fromFrac 4 5) (PedQ.fromFrac 1 5) (PedQ.fromFrac 7 10) = false ∧
    crdt17A = 17 ∧
    crdt17B = 17 ∧
    homapHasUser chMemes uDave slackA.state = true ∧
    homapHasUser chMemes uDave slackB.state = true ∧
    addWinsContains 7 awA.state = true ∧
    addWinsContains 7 awB.state = true ∧
    wave87BundleAdmit vfFig2.accept latOk.accept (crmAdmitPolicy crmIps (PedQ.fromFrac 1 10) PedQ.one) (intEqB crdt17A crdt17B) = true :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end ConstellationCore.Wave87Canon
