/-
  ConstellationCore.VeriStack — Pillar 27: VeriStack-2026 Six-Pillar Synthesis Canon
  OS: VeriFence Spectre-PHT/STL (arXiv:2405.00078) ·
  Crypto A: LaTSEC NI-IA PQ Threshold Signatures (arXiv:2611.30063) ·
  Crypto B: Signal PQXDH / Triple-Ratchet / SPQR (arXiv:2612.26424) ·
  Learning: Jolt Atlas zkML Lookup-Sumcheck (arXiv:2602.17452) ·
  Decentralized: LaTSEC-Certified Semidirect-CRDT AddMultReg (arXiv:2004.04303) ·
  Teaching: SBD Gamma-Conjugate + Pythagoras-ALF Anti-Peek Mastery (arXiv:2610.10548, 2606.12594) ·
  Open Source: QED_LEAF Proved Release Gate (arXiv:2612.17783)
  Pure-Init Lean 4.37.0 | 0 Mathlib | 0 Classical.choice | 0 Quot.sound | 0 sorryAx | <= {propext}

  Reuses `ConstellationCore.TrustedClosure` (Palomar Kernel #6) and `ConstellationCore.VeriTapFabric.andBits`
  (constructive bit-exact structural bitwise AND with zero `Classical.choice` and zero `Quot.sound`).
-/
import ConstellationCore.TrustedClosure
import ConstellationCore.VeriTapFabric

namespace ConstellationCore.VeriStack

/-! ### Constructive Zero-Axiom Boolean & Nat Helpers -/

private theorem bool_and_elim {a b : Bool} (h : (a && b) = true) : a = true ∧ b = true := by
  cases a with
  | false => cases h
  | true =>
    cases b with
    | false => cases h
    | true => exact ⟨rfl, rfl⟩

private theorem bool_or_elim {a b : Bool} (h : (a || b) = true) : a = true ∨ b = true := by
  cases a with
  | true => exact Or.inl rfl
  | false =>
    cases b with
    | true => exact Or.inr rfl
    | false => cases h

private theorem bool_not_elim {a : Bool} (h : (!a) = true) : a = false := by
  cases a with
  | false => rfl
  | true => cases h

private theorem bool_and_false_right : ∀ (a : Bool), (a && false) = false
  | true => rfl
  | false => rfl

private theorem nat_lt_of_blt : ∀ (a b : Nat), Nat.blt a b = true → a < b
  | _, _, h => Nat.le_of_ble_eq_true h

private theorem nat_beq_false_of_pos : ∀ (n : Nat), 0 < n → Nat.beq n 0 = false
  | 0, h => nomatch h
  | _ + 1, _ => rfl

private theorem nat_beq_false_of_ne (a b : Nat) (h : a ≠ b) : Nat.beq a b = false := by
  cases heq : Nat.beq a b with
  | false => rfl
  | true =>
    exfalso
    exact h (Nat.eq_of_beq_eq_true heq)

private theorem nat_ble_false_of_gt (a b : Nat) (h : b < a) : Nat.ble a b = false := by
  cases hle : Nat.ble a b with
  | false => rfl
  | true =>
    exfalso
    exact Nat.not_lt_of_ge (Nat.le_of_ble_eq_true hle) h

private theorem nat_blt_true_of_lt (a b : Nat) (h : a < b) : Nat.blt a b = true :=
  Nat.ble_eq_true_of_le h

private theorem nat_beq_self : ∀ (n : Nat), Nat.beq n n = true
  | 0 => rfl
  | n + 1 => nat_beq_self n

private theorem mod2_le_one (n : Nat) : n % 2 ≤ 1 := by
  have hlt : n % 2 < 2 := Nat.mod_lt n Nat.zero_lt_two
  exact Nat.le_of_lt_succ hlt

private theorem mul_mod2_le_right (a b : Nat) : (a % 2) * (b % 2) ≤ b % 2 := by
  have ha : a % 2 ≤ 1 := mod2_le_one a
  calc
    (a % 2) * (b % 2) ≤ 1 * (b % 2) := Nat.mul_le_mul_right (b % 2) ha
    _ = b % 2 := Nat.one_mul (b % 2)

private theorem andBits_le_right_aux : ∀ (d a b : Nat), VeriTapFabric.andBits d a b ≤ b
  | 0, _, _ => Nat.zero_le _
  | d + 1, a, b => by
    unfold VeriTapFabric.andBits
    have hbit : (a % 2) * (b % 2) ≤ b % 2 := mul_mod2_le_right a b
    have hrec : VeriTapFabric.andBits d (a / 2) (b / 2) ≤ b / 2 :=
      andBits_le_right_aux d (a / 2) (b / 2)
    have h2 : 2 * VeriTapFabric.andBits d (a / 2) (b / 2) ≤ 2 * (b / 2) :=
      Nat.mul_le_mul_left 2 hrec
    have hsum : (a % 2) * (b % 2) + 2 * VeriTapFabric.andBits d (a / 2) (b / 2) ≤
        b % 2 + 2 * (b / 2) := Nat.add_le_add hbit h2
    rw [Nat.add_comm (b % 2) (2 * (b / 2)), Nat.div_add_mod b 2] at hsum
    exact hsum

/-! ### 1. OS Pillar — VeriFence Spectre-PHT / STL (`arXiv:2405.00078`) -/

/-- Constructive 16-bit speculative array-index masking (`idx &&& mask`, zero `Classical.choice`). -/
def maskIndex (idx mask : Nat) : Nat :=
  VeriTapFabric.andBits 16 idx mask

/-- VeriFence Spectre-PHT (v1) and Spectre-STL (v4) microarchitectural hardening witness. -/
structure VeriFenceState where
  untrustedIdx : Nat
  indexMask : Nat
  arrayBound : Nat
  maskedIdx : Nat
  phtFenceInserted : Bool
  stlStoreBypassed : Bool
  stlFenceInserted : Bool
  secretTaintLeaked : Bool
  deriving DecidableEq, Repr

/-- Fail-closed VeriFence admission gate enforcing:
    valid mask strictly below `arrayBound`, exact masked speculative index, Spectre-PHT barrier,
    mandatory Spectre-STL fence whenever a store-to-load bypass hazard exists, and zero secret leak. -/
def verifenceAdmit (s : VeriFenceState) : Bool :=
  Nat.blt s.indexMask s.arrayBound &&
  Nat.beq s.maskedIdx (maskIndex s.untrustedIdx s.indexMask) &&
  s.phtFenceInserted &&
  ((!s.stlStoreBypassed) || s.stlFenceInserted) &&
  (!s.secretTaintLeaked)

theorem maskIndex_le_mask (idx mask : Nat) :
    maskIndex idx mask ≤ mask :=
  andBits_le_right_aux 16 idx mask

theorem maskIndex_lt_bound (idx mask bound : Nat) (h : mask < bound) :
    maskIndex idx mask < bound :=
  Nat.lt_of_le_of_lt (maskIndex_le_mask idx mask) h

theorem verifenceAdmit_sound (s : VeriFenceState) (h : verifenceAdmit s = true) :
    s.indexMask < s.arrayBound ∧
    s.maskedIdx = maskIndex s.untrustedIdx s.indexMask ∧
    s.maskedIdx < s.arrayBound ∧
    s.phtFenceInserted = true ∧
    (s.stlStoreBypassed = false ∨ s.stlFenceInserted = true) ∧
    s.secretTaintLeaked = false := by
  unfold verifenceAdmit at h
  have h1 := bool_and_elim h
  have h2 := bool_and_elim h1.1
  have h3 := bool_and_elim h2.1
  have h4 := bool_and_elim h3.1
  have hMaskLt : s.indexMask < s.arrayBound := nat_lt_of_blt _ _ h4.1
  have hMaskedEq : s.maskedIdx = maskIndex s.untrustedIdx s.indexMask :=
    Nat.eq_of_beq_eq_true h4.2
  have hMaskedLt : s.maskedIdx < s.arrayBound := by
    rw [hMaskedEq]
    exact maskIndex_lt_bound s.untrustedIdx s.indexMask s.arrayBound hMaskLt
  have hStl : s.stlStoreBypassed = false ∨ s.stlFenceInserted = true :=
    match bool_or_elim h2.2 with
    | Or.inl hNotByp => Or.inl (bool_not_elim hNotByp)
    | Or.inr hFence => Or.inr hFence
  exact ⟨hMaskLt, hMaskedEq, hMaskedLt, h3.2, hStl, bool_not_elim h1.2⟩

theorem verifenceAdmit_rejects_skip_stl (s : VeriFenceState)
    (hb : s.stlStoreBypassed = true) (hf : s.stlFenceInserted = false) :
    verifenceAdmit s = false := by
  unfold verifenceAdmit
  rw [hb, hf]
  simp only [Bool.not_true, Bool.false_or, bool_and_false_right]
  rfl

theorem verifenceAdmit_rejects_unmasked_oob (s : VeriFenceState)
    (h : s.arrayBound ≤ s.maskedIdx) :
    verifenceAdmit s = false := by
  cases hadm : verifenceAdmit s with
  | false => rfl
  | true =>
    exfalso
    have hlt := (verifenceAdmit_sound s hadm).2.2.1
    exact Nat.not_lt_of_ge h hlt

/-! ### 2. Crypto A Pillar — LaTSEC NI-IA PQ Threshold Signatures (`arXiv:2611.30063`) -/

/-- Constructive `Int` magnitude in `Nat` (matches `Int.natAbs`, zero `Classical.choice`). -/
def intAbsNat : Int → Nat
  | Int.ofNat n => n
  | Int.negSucc n => n + 1

/-- Constructive L1 norm of an integer response vector. -/
def vecL1Norm : List Int → Nat
  | [] => 0
  | x :: xs => intAbsNat x + vecL1Norm xs

/-- Coordinate-wise integer vector addition (zero-padded on mismatched tail). -/
def vecAddInt : List Int → List Int → List Int
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys => (x + y) :: vecAddInt xs ys

/-- Aggregate sum of a list of partial signature response vectors. -/
def aggVecInt : List (List Int) → List Int
  | [] => []
  | v :: vs => vecAddInt v (aggVecInt vs)

private theorem intAbsNat_add_le (x y : Int) :
    intAbsNat (x + y) ≤ intAbsNat x + intAbsNat y := by
  cases x with
  | ofNat a =>
    cases y with
    | ofNat b => exact Nat.le_refl (a + b)
    | negSucc b =>
      change intAbsNat (Int.subNatNat a (b + 1)) ≤ a + (b + 1)
      unfold Int.subNatNat
      cases h : (b + 1) - a with
      | zero =>
        change a - (b + 1) ≤ a + (b + 1)
        exact Nat.le_trans (Nat.sub_le a (b + 1)) (Nat.le_add_right a (b + 1))
      | succ k =>
        change k + 1 ≤ a + (b + 1)
        have hk : k + 1 = (b + 1) - a := h.symm
        rw [hk]
        exact Nat.le_trans (Nat.sub_le (b + 1) a) (Nat.le_add_left (b + 1) a)
  | negSucc a =>
    cases y with
    | ofNat b =>
      change intAbsNat (Int.subNatNat b (a + 1)) ≤ (a + 1) + b
      unfold Int.subNatNat
      cases h : (a + 1) - b with
      | zero =>
        change b - (a + 1) ≤ (a + 1) + b
        exact Nat.le_trans (Nat.sub_le b (a + 1)) (Nat.le_add_left b (a + 1))
      | succ k =>
        change k + 1 ≤ (a + 1) + b
        have hk : k + 1 = (a + 1) - b := h.symm
        rw [hk]
        exact Nat.le_trans (Nat.sub_le (a + 1) b) (Nat.le_add_right (a + 1) b)
    | negSucc b =>
      change (a + b + 1) + 1 ≤ (a + 1) + (b + 1)
      rw [Nat.add_assoc a 1 (b + 1), Nat.add_comm 1 (b + 1)]
      simp only [Nat.add_assoc]
      exact Nat.le_refl _

private theorem vecL1Norm_add_le : ∀ (u v : List Int),
    vecL1Norm (vecAddInt u v) ≤ vecL1Norm u + vecL1Norm v
  | [], ys => by
    unfold vecAddInt vecL1Norm
    rw [Nat.zero_add]
    exact Nat.le_refl _
  | x :: xs, [] => by
    unfold vecAddInt vecL1Norm
    rw [Nat.add_zero]
    exact Nat.le_refl _
  | x :: xs, y :: ys => by
    unfold vecAddInt vecL1Norm
    have hhead : intAbsNat (x + y) ≤ intAbsNat x + intAbsNat y := intAbsNat_add_le x y
    have htail : vecL1Norm (vecAddInt xs ys) ≤ vecL1Norm xs + vecL1Norm ys :=
      vecL1Norm_add_le xs ys
    have hcomb := Nat.add_le_add hhead htail
    have hrearr :
        (intAbsNat x + intAbsNat y) + (vecL1Norm xs + vecL1Norm ys) =
        (intAbsNat x + vecL1Norm xs) + (intAbsNat y + vecL1Norm ys) := by
      simp only [Nat.add_assoc, Nat.add_left_comm]
    rw [hrearr] at hcomb
    exact hcomb

/-- Single LaTSEC signer partial-signature transcript and modular verification witness. -/
structure LaTsecShare where
  signerId : Nat
  lhsMod : Nat
  rhsMod : Nat
  modulus : Nat
  zVec : List Int
  shareL1Bound : Nat
  deriving DecidableEq, Repr

/-- Decidable non-interactive share validity predicate (positive modulus, modular equation, L1 bound). -/
def latsecShareValid (s : LaTsecShare) : Bool :=
  Nat.blt 0 s.modulus &&
  Nat.beq (s.lhsMod % s.modulus) (s.rhsMod % s.modulus) &&
  Nat.ble (vecL1Norm s.zVec) s.shareL1Bound

/-- Non-interactive identifiable abort (NI-IA) blame indicator for a partial signature share. -/
def latsecBlame (s : LaTsecShare) : Bool :=
  !(latsecShareValid s)

/-- All shares match session parameters `(modulus, shareL1Bound)` and pass non-interactive verification. -/
def latsecAllSharesValid (modulus shareL1Bound : Nat) : List LaTsecShare → Bool
  | [] => true
  | s :: rest =>
    Nat.beq s.modulus modulus &&
    Nat.beq s.shareL1Bound shareL1Bound &&
    latsecShareValid s &&
    latsecAllSharesValid modulus shareL1Bound rest

/-- LaTSEC threshold aggregation session witness. -/
structure LaTsecSession where
  threshold : Nat
  modulus : Nat
  shareL1Bound : Nat
  aggL1Bound : Nat
  shares : List LaTsecShare
  deriving DecidableEq, Repr

/-- Fail-closed LaTSEC NI-IA PQ threshold signature admission gate. -/
def latsecAdmit (st : LaTsecSession) : Bool :=
  Nat.ble 1 st.threshold &&
  Nat.ble st.threshold st.shares.length &&
  Nat.blt 0 st.modulus &&
  latsecAllSharesValid st.modulus st.shareL1Bound st.shares &&
  Nat.ble (vecL1Norm (aggVecInt (st.shares.map (·.zVec)))) st.aggL1Bound

theorem latsec_mod_eq_add (q a1 b1 a2 b2 : Nat)
    (h1 : a1 % q = b1 % q) (h2 : a2 % q = b2 % q) :
    (a1 + a2) % q = (b1 + b2) % q := by
  rw [Nat.add_mod, h1, h2, ← Nat.add_mod]

theorem latsec_agg_l1_bound (B : Nat) :
    ∀ (vs : List (List Int)),
      (∀ v, v ∈ vs → vecL1Norm v ≤ B) →
      vecL1Norm (aggVecInt vs) ≤ vs.length * B
  | [], _ => by
    simp only [aggVecInt, vecL1Norm, List.length_nil, Nat.zero_mul]
    exact Nat.le_refl 0
  | v :: vs, hall => by
    unfold aggVecInt
    have hv : vecL1Norm v ≤ B := hall v (List.Mem.head vs)
    have hrest : vecL1Norm (aggVecInt vs) ≤ vs.length * B :=
      latsec_agg_l1_bound B vs (fun w hw => hall w (List.Mem.tail v hw))
    have hadd : vecL1Norm (vecAddInt v (aggVecInt vs)) ≤ vecL1Norm v + vecL1Norm (aggVecInt vs) :=
      vecL1Norm_add_le v (aggVecInt vs)
    have hle : vecL1Norm v + vecL1Norm (aggVecInt vs) ≤ B + vs.length * B :=
      Nat.add_le_add hv hrest
    have hlen : (v :: vs).length * B = B + vs.length * B := by
      simp only [List.length_cons, Nat.add_mul, Nat.one_mul, Nat.add_comm]
    rw [hlen]
    exact Nat.le_trans hadd hle

theorem latsec_zero_false_blame (s : LaTsecShare)
    (hq : 0 < s.modulus)
    (hmod : s.lhsMod % s.modulus = s.rhsMod % s.modulus)
    (hnorm : vecL1Norm s.zVec ≤ s.shareL1Bound) :
    latsecBlame s = false := by
  unfold latsecBlame latsecShareValid
  rw [nat_blt_true_of_lt 0 s.modulus hq, hmod, nat_beq_self, Nat.ble_eq_true_of_le hnorm]
  rfl

private theorem latsecAllSharesValid_sound (q B : Nat) :
    ∀ (xs : List LaTsecShare),
      latsecAllSharesValid q B xs = true →
      ∀ s, s ∈ xs →
        s.modulus = q ∧ s.shareL1Bound = B ∧
        latsecBlame s = false ∧ vecL1Norm s.zVec ≤ B
  | [], _, _, hmem => nomatch hmem
  | hd :: tl, h, s, hmem => by
    unfold latsecAllSharesValid at h
    have h1 := bool_and_elim h
    have h2 := bool_and_elim h1.1
    have h3 := bool_and_elim h2.1
    cases hmem with
    | head _ =>
      have hVal : latsecShareValid hd = true := h2.2
      unfold latsecShareValid at hVal
      have hv1 := bool_and_elim hVal
      have hB : hd.shareL1Bound = B := Nat.eq_of_beq_eq_true h3.2
      have hNorm : vecL1Norm hd.zVec ≤ B := by
        rw [← hB]
        exact Nat.le_of_ble_eq_true hv1.2
      have hBlame : latsecBlame hd = false := by
        unfold latsecBlame
        rw [h2.2]
        rfl
      exact ⟨Nat.eq_of_beq_eq_true h3.1, hB, hBlame, hNorm⟩
    | tail _ htl =>
      exact latsecAllSharesValid_sound q B tl h1.2 s htl

private theorem map_zVec_bound (B : Nat) :
    ∀ (shares : List LaTsecShare),
      (∀ s, s ∈ shares → vecL1Norm s.zVec ≤ B) →
      ∀ v, v ∈ shares.map (·.zVec) → vecL1Norm v ≤ B
  | [], _, _, hv => nomatch hv
  | hd :: tl, hall, v, hv => by
    simp only [List.map_cons] at hv
    cases hv with
    | head _ => exact hall hd (List.Mem.head tl)
    | tail _ hmem =>
      exact map_zVec_bound B tl (fun s hs => hall s (List.Mem.tail hd hs)) v hmem

theorem latsecAdmit_sound (st : LaTsecSession) (h : latsecAdmit st = true) :
    1 ≤ st.threshold ∧
    st.threshold ≤ st.shares.length ∧
    0 < st.modulus ∧
    (∀ s, s ∈ st.shares → latsecBlame s = false ∧ vecL1Norm s.zVec ≤ st.shareL1Bound) ∧
    vecL1Norm (aggVecInt (st.shares.map (·.zVec))) ≤ st.aggL1Bound ∧
    vecL1Norm (aggVecInt (st.shares.map (·.zVec))) ≤ st.shares.length * st.shareL1Bound := by
  unfold latsecAdmit at h
  have h1 := bool_and_elim h
  have h2 := bool_and_elim h1.1
  have h3 := bool_and_elim h2.1
  have h4 := bool_and_elim h3.1
  have hAll := latsecAllSharesValid_sound st.modulus st.shareL1Bound st.shares h2.2
  have hPerShare : ∀ s, s ∈ st.shares → latsecBlame s = false ∧ vecL1Norm s.zVec ≤ st.shareL1Bound :=
    fun s hs => let r := hAll s hs; ⟨r.2.2.1, r.2.2.2⟩
  have hAggThm : vecL1Norm (aggVecInt (st.shares.map (·.zVec))) ≤ st.shares.length * st.shareL1Bound := by
    have hMapLen : (st.shares.map (·.zVec)).length = st.shares.length := List.length_map _
    rw [← hMapLen]
    exact latsec_agg_l1_bound st.shareL1Bound (st.shares.map (·.zVec))
      (map_zVec_bound st.shareL1Bound st.shares (fun s hs => (hPerShare s hs).2))
  exact ⟨Nat.le_of_ble_eq_true h4.1, Nat.le_of_ble_eq_true h4.2,
    nat_lt_of_blt _ _ h3.2, hPerShare, Nat.le_of_ble_eq_true h1.2, hAggThm⟩

/-! ### 3. Crypto B Pillar — Signal PQXDH / Triple-Ratchet / SPQR (`arXiv:2612.26424`) -/

/-- Signal PQXDH + Triple-Ratchet + Sparse Post-Quantum Ratchet (SPQR) session state. -/
structure SpqrState where
  pqxdhBound : Bool
  epoch : Nat
  chainKeyId : Nat
  prevKeyVal : Nat
  compromised : Bool
  lastHealEpoch : Nat
  pqChunkCount : Nat
  pqChunkTarget : Nat
  deriving DecidableEq, Repr

/-- Incoming SPQR ratchet network frame (authenticated AEAD + sequence bounds + PQ KEM refresh). -/
structure SpqrFrame where
  frameMacValid : Bool
  frameSeqValid : Bool
  isPqKemRefresh : Bool
  newChainKeyId : Nat
  deriving DecidableEq, Repr

/-- Deterministic SPQR ratchet transition enforcing:
    exact state invariance on malformed frames, forward-secrecy key erasure (`prevKeyVal := 0`),
    and post-compromise security (PCS) heal upon fresh PQ-KEM refresh. -/
def spqrStep (s : SpqrState) (f : SpqrFrame) : SpqrState :=
  match f.frameMacValid && f.frameSeqValid with
  | false => s
  | true =>
    match f.isPqKemRefresh with
    | true =>
      { s with
        epoch := s.epoch + 1
        chainKeyId := f.newChainKeyId
        prevKeyVal := 0
        compromised := false
        lastHealEpoch := s.epoch + 1
        pqChunkCount := s.pqChunkTarget }
    | false =>
      { s with
        epoch := s.epoch + 1
        chainKeyId := f.newChainKeyId
        prevKeyVal := 0 }

/-- Fail-closed Signal PQXDH/Triple-Ratchet/SPQR session admission gate. -/
def spqrAdmit (s : SpqrState) : Bool :=
  s.pqxdhBound &&
  Nat.beq s.prevKeyVal 0 &&
  (!s.compromised) &&
  Nat.ble 1 s.epoch &&
  Nat.ble 1 s.pqChunkTarget &&
  Nat.ble s.pqChunkTarget s.pqChunkCount

theorem spqrStep_fs_key_erasure (s : SpqrState) (f : SpqrFrame)
    (hm : f.frameMacValid = true) (hs : f.frameSeqValid = true) :
    (spqrStep s f).prevKeyVal = 0 ∧ (spqrStep s f).epoch = s.epoch + 1 := by
  unfold spqrStep
  rw [hm, hs]
  cases f.isPqKemRefresh <;> exact ⟨rfl, rfl⟩

theorem spqrStep_pcs_heal (s : SpqrState) (f : SpqrFrame)
    (hm : f.frameMacValid = true) (hs : f.frameSeqValid = true)
    (hpq : f.isPqKemRefresh = true) :
    (spqrStep s f).compromised = false ∧
    s.epoch < (spqrStep s f).lastHealEpoch ∧
    (spqrStep s f).pqChunkCount = s.pqChunkTarget := by
  unfold spqrStep
  rw [hm, hs, hpq]
  exact ⟨rfl, Nat.lt_succ_self s.epoch, rfl⟩

theorem spqrStep_malformed_frame_invariant (s : SpqrState) (f : SpqrFrame)
    (hbad : f.frameMacValid = false ∨ f.frameSeqValid = false) :
    spqrStep s f = s := by
  unfold spqrStep
  cases hbad with
  | inl hm => rw [hm]; rfl
  | inr hs => rw [hs, bool_and_false_right]

theorem spqrAdmit_sound (s : SpqrState) (h : spqrAdmit s = true) :
    s.pqxdhBound = true ∧
    s.prevKeyVal = 0 ∧
    s.compromised = false ∧
    1 ≤ s.epoch ∧
    1 ≤ s.pqChunkTarget ∧
    s.pqChunkTarget ≤ s.pqChunkCount := by
  unfold spqrAdmit at h
  have h1 := bool_and_elim h
  have h2 := bool_and_elim h1.1
  have h3 := bool_and_elim h2.1
  have h4 := bool_and_elim h3.1
  have h5 := bool_and_elim h4.1
  exact ⟨h5.1, Nat.eq_of_beq_eq_true h5.2, bool_not_elim h4.2,
    Nat.le_of_ble_eq_true h3.2, Nat.le_of_ble_eq_true h2.2, Nat.le_of_ble_eq_true h1.2⟩

/-! ### 4. Learning Pillar — Jolt Atlas zkML Lookup-Sumcheck (`arXiv:2602.17452`) -/

/-- Prime-field evaluation of a degree-2 sumcheck round polynomial `c0 + c1*x + c2*x^2 (mod p)`. -/
def evalQuadMod (p c0 c1 c2 x : Nat) : Nat :=
  (c0 + c1 * x + c2 * (x * x)) % p

/-- Prime-field sumcheck round verifier checking `p > 1` and `(g(0) + g(1)) ≡ claimed (mod p)`. -/
def sumcheckRoundOk (p claimed c0 c1 c2 : Nat) : Bool :=
  Nat.blt 1 p &&
  Nat.beq ((evalQuadMod p c0 c1 c2 0 + evalQuadMod p c0 c1 c2 1) % p) (claimed % p)

/-- Quantized ReLU lookup semantics clamped to `[0, qMax]`. -/
def qRelu (qMax : Nat) (x : Int) : Nat :=
  match x with
  | Int.negSucc _ => 0
  | Int.ofNat n =>
    match Nat.ble n qMax with
    | true => n
    | false => qMax

/-- Streaming sumcheck prover working-set size (`tableChunk + numVars`). -/
def streamingSpace (tableChunk numVars : Nat) : Nat :=
  tableChunk + numVars

/-- Jolt Atlas zkML lookup-sumcheck proof witness. -/
structure JoltAtlasProof where
  primeP : Nat
  claimedSum : Nat
  c0 : Nat
  c1 : Nat
  c2 : Nat
  qMax : Nat
  qInput : Int
  lookupOut : Nat
  tableChunk : Nat
  numVars : Nat
  chunks : Nat
  memBudget : Nat
  deriving DecidableEq, Repr

/-- Fail-closed Jolt Atlas zkML lookup-sumcheck verifier. -/
def joltAtlasAdmit (j : JoltAtlasProof) : Bool :=
  sumcheckRoundOk j.primeP j.claimedSum j.c0 j.c1 j.c2 &&
  Nat.beq j.lookupOut (qRelu j.qMax j.qInput) &&
  Nat.ble 1 j.tableChunk &&
  Nat.ble 2 j.chunks &&
  Nat.ble j.numVars j.tableChunk &&
  Nat.ble (streamingSpace j.tableChunk j.numVars) j.memBudget

theorem sumcheckRoundOk_sound (p claimed c0 c1 c2 : Nat)
    (h : sumcheckRoundOk p claimed c0 c1 c2 = true) :
    1 < p ∧ (2 * c0 + c1 + c2) % p = claimed % p := by
  unfold sumcheckRoundOk evalQuadMod at h
  have h1 := bool_and_elim h
  have hp : 1 < p := nat_lt_of_blt 1 p h1.1
  have heq :
      ((c0 + c1 * 0 + c2 * (0 * 0)) % p + (c0 + c1 * 1 + c2 * (1 * 1)) % p) % p =
        claimed % p := Nat.eq_of_beq_eq_true h1.2
  rw [← Nat.add_mod] at heq
  have halg : (c0 + c1 * 0 + c2 * (0 * 0)) + (c0 + c1 * 1 + c2 * (1 * 1)) = 2 * c0 + c1 + c2 := by
    simp only [Nat.mul_zero, Nat.add_zero, Nat.mul_one]
    rw [Nat.two_mul c0]
    simp only [Nat.add_assoc]
  rw [halg] at heq
  exact ⟨hp, heq⟩

theorem qRelu_le_max (qMax : Nat) (x : Int) :
    qRelu qMax x ≤ qMax := by
  cases x with
  | negSucc _ => exact Nat.zero_le qMax
  | ofNat n =>
    unfold qRelu
    dsimp only
    cases hle : Nat.ble n qMax with
    | true => exact Nat.le_of_ble_eq_true hle
    | false => exact Nat.le_refl qMax

theorem qRelu_mono (qMax : Nat) (x y : Int) (hxy : x ≤ y) :
    qRelu qMax x ≤ qRelu qMax y := by
  cases x with
  | negSucc _ => exact Nat.zero_le _
  | ofNat a =>
    cases y with
    | negSucc b =>
      cases a with
      | zero => cases hxy
      | succ _ => cases hxy
    | ofNat b =>
      have hab : a ≤ b := Int.ofNat_le.mp hxy
      unfold qRelu
      dsimp only
      cases ha : Nat.ble a qMax with
      | true =>
        cases hb : Nat.ble b qMax with
        | true => exact hab
        | false => exact Nat.le_of_ble_eq_true ha
      | false =>
        cases hb : Nat.ble b qMax with
        | true =>
          exfalso
          have hbLe : b ≤ qMax := Nat.le_of_ble_eq_true hb
          have haLe : a ≤ qMax := Nat.le_trans hab hbLe
          have haTrue : Nat.ble a qMax = true := Nat.ble_eq_true_of_le haLe
          rw [haTrue] at ha
          cases ha
        | false => exact Nat.le_refl qMax

theorem streamingSpace_le_full (tableChunk numVars chunks : Nat)
    (hc : 2 ≤ chunks) (hv : numVars ≤ tableChunk) :
    streamingSpace tableChunk numVars ≤ chunks * tableChunk := by
  unfold streamingSpace
  have h1 : tableChunk + numVars ≤ tableChunk + tableChunk := Nat.add_le_add_left hv tableChunk
  have h2 : tableChunk + tableChunk = 2 * tableChunk := (Nat.two_mul tableChunk).symm
  have h3 : 2 * tableChunk ≤ chunks * tableChunk := Nat.mul_le_mul_right tableChunk hc
  rw [h2] at h1
  exact Nat.le_trans h1 h3

theorem joltAtlasAdmit_sound (j : JoltAtlasProof) (h : joltAtlasAdmit j = true) :
    1 < j.primeP ∧
    (2 * j.c0 + j.c1 + j.c2) % j.primeP = j.claimedSum % j.primeP ∧
    j.lookupOut = qRelu j.qMax j.qInput ∧
    j.lookupOut ≤ j.qMax ∧
    streamingSpace j.tableChunk j.numVars ≤ j.memBudget ∧
    streamingSpace j.tableChunk j.numVars ≤ j.chunks * j.tableChunk := by
  unfold joltAtlasAdmit at h
  have h1 := bool_and_elim h
  have h2 := bool_and_elim h1.1
  have h3 := bool_and_elim h2.1
  have h4 := bool_and_elim h3.1
  have h5 := bool_and_elim h4.1
  have hSum := sumcheckRoundOk_sound j.primeP j.claimedSum j.c0 j.c1 j.c2 h5.1
  have hOutEq : j.lookupOut = qRelu j.qMax j.qInput := Nat.eq_of_beq_eq_true h5.2
  have hOutLe : j.lookupOut ≤ j.qMax := by
    rw [hOutEq]
    exact qRelu_le_max j.qMax j.qInput
  have hFull := streamingSpace_le_full j.tableChunk j.numVars j.chunks
    (Nat.le_of_ble_eq_true h3.2) (Nat.le_of_ble_eq_true h2.2)
  exact ⟨hSum.1, hSum.2, hOutEq, hOutLe, Nat.le_of_ble_eq_true h1.2, hFull⟩

/-! ### 5. Decentralized Pillar — LaTSEC-Certified Semidirect-CRDT (`arXiv:2004.04303`) -/

/-- Semidirect-Product `AddMultReg` CRDT state `(addAcc, multAcc)` with arbitrated value `addAcc * multAcc`. -/
structure AddMultReg where
  addAcc : Int
  multAcc : Int
  deriving DecidableEq, Repr

/-- Arbitrated register value (`add ⋊ mult` semidirect product semantics). -/
def evalAddMultReg (r : AddMultReg) : Int :=
  r.addAcc * r.multAcc

/-- Commutative, associative semidirect-product CRDT merge on `AddMultReg`. -/
def mergeAddMultReg (a b : AddMultReg) : AddMultReg :=
  { addAcc := a.addAcc + b.addAcc
    multAcc := a.multAcc * b.multAcc }

/-- Constructive boolean equality on `Int` (zero `Classical.choice`, zero `Quot.sound`). -/
def intBeq : Int → Int → Bool
  | Int.ofNat a, Int.ofNat b => Nat.beq a b
  | Int.negSucc a, Int.negSucc b => Nat.beq a b
  | Int.ofNat _, Int.negSucc _ => false
  | Int.negSucc _, Int.ofNat _ => false

private theorem intBeq_sound : ∀ (a b : Int), intBeq a b = true → a = b
  | Int.ofNat a, Int.ofNat b, h => congrArg Int.ofNat (Nat.eq_of_beq_eq_true h)
  | Int.negSucc a, Int.negSucc b, h => congrArg Int.negSucc (Nat.eq_of_beq_eq_true h)
  | Int.ofNat _, Int.negSucc _, h => by cases h
  | Int.negSucc _, Int.ofNat _, h => by cases h

/-- Constructive boolean equality on `AddMultReg` (zero `Classical.choice`, zero `Quot.sound`). -/
def addMultRegEq (a b : AddMultReg) : Bool :=
  intBeq a.addAcc b.addAcc && intBeq a.multAcc b.multAcc

private theorem addMultRegEq_sound (a b : AddMultReg) (h : addMultRegEq a b = true) : a = b := by
  unfold addMultRegEq at h
  have h1 := bool_and_elim h
  have ha : a.addAcc = b.addAcc := intBeq_sound _ _ h1.1
  have hm : a.multAcc = b.multAcc := intBeq_sound _ _ h1.2
  cases a
  cases b
  simp only at ha hm
  rw [ha, hm]

private theorem addMultReg_merge_assoc (a b c : AddMultReg) :
    mergeAddMultReg (mergeAddMultReg a b) c = mergeAddMultReg a (mergeAddMultReg b c) := by
  unfold mergeAddMultReg
  rw [Int.add_assoc, Int.mul_assoc]

/-- LaTSEC-certified Semidirect-CRDT update witness binding PQ threshold admission to CRDT state merge. -/
structure CertifiedCrdtUpdate where
  localState : AddMultReg
  remoteDelta : AddMultReg
  mergedState : AddMultReg
  prevEpoch : Nat
  causalEpoch : Nat
  latsec : LaTsecSession
  deriving DecidableEq, Repr

/-- Fail-closed LaTSEC-certified Semidirect-CRDT update admission gate. -/
def semidirectCrdtAdmit (u : CertifiedCrdtUpdate) : Bool :=
  latsecAdmit u.latsec &&
  Nat.blt u.prevEpoch u.causalEpoch &&
  addMultRegEq u.mergedState (mergeAddMultReg u.localState u.remoteDelta)

theorem addMultReg_merge_comm (a b : AddMultReg) :
    mergeAddMultReg a b = mergeAddMultReg b a := by
  unfold mergeAddMultReg
  rw [Int.add_comm, Int.mul_comm]

theorem addMultReg_semidirect_reorder_invariant (s a b : AddMultReg) :
    mergeAddMultReg (mergeAddMultReg s a) b = mergeAddMultReg (mergeAddMultReg s b) a := by
  rw [addMultReg_merge_assoc, addMultReg_merge_comm a b, ← addMultReg_merge_assoc]

theorem semidirectCrdtAdmit_sound (u : CertifiedCrdtUpdate) (h : semidirectCrdtAdmit u = true) :
    u.prevEpoch < u.causalEpoch ∧
    u.mergedState = mergeAddMultReg u.localState u.remoteDelta ∧
    u.latsec.threshold ≤ u.latsec.shares.length ∧
    (∀ s, s ∈ u.latsec.shares → latsecBlame s = false) ∧
    vecL1Norm (aggVecInt (u.latsec.shares.map (·.zVec))) ≤ u.latsec.aggL1Bound := by
  unfold semidirectCrdtAdmit at h
  have h1 := bool_and_elim h
  have h2 := bool_and_elim h1.1
  have hLat := latsecAdmit_sound u.latsec h2.1
  exact ⟨nat_lt_of_blt _ _ h2.2, addMultRegEq_sound _ _ h1.2,
    hLat.2.1, fun s hs => (hLat.2.2.2.1 s hs).1, hLat.2.2.2.2.1⟩

/-! ### 6. Teaching Pillar — SBD Gamma-Conjugate + Pythagoras-ALF
    (`arXiv:2610.10548`, `arXiv:2606.12594`) -/

/-- SBD Gamma-conjugate posterior update on PASS: `(alpha, beta) ↦ (alpha, beta + dt)`. -/
def sbdPassBeta (beta dt : Nat) : Nat :=
  beta + dt

/-- SBD Gamma-conjugate posterior update on LAPSE: `(alpha, beta) ↦ (alpha + lapseWeight, beta)`. -/
def sbdLapseAlpha (alpha lapseWeight : Nat) : Nat :=
  alpha + lapseWeight

/-- SBD Gamma-conjugate + Pythagoras-ALF anti-peek mastery session witness. -/
structure SbdAlfSession where
  gammaAlpha : Nat
  gammaBeta : Nat
  elapsedDt : Nat
  lapseWeight : Nat
  commitRound : Nat
  revealRound : Nat
  peekCount : Nat
  independentSolve : Bool
  rawGain : Nat
  maxGain : Nat
  deriving DecidableEq, Repr

/-- Pythagoras-ALF anti-peek mastery credit: strictly `0` on any peek, reveal-before-commit,
    or unverified solve; otherwise clamped `<= maxGain`. -/
def alfMasteryCredit (s : SbdAlfSession) : Nat :=
  match Nat.blt s.commitRound s.revealRound && Nat.beq s.peekCount 0 && s.independentSolve with
  | false => 0
  | true =>
    match Nat.ble s.rawGain s.maxGain with
    | true => s.rawGain
    | false => s.maxGain

/-- Fail-closed SBD Gamma-conjugate + Pythagoras-ALF teaching admission gate. -/
def teachingSbdAlfAdmit (s : SbdAlfSession) : Bool :=
  Nat.blt 0 s.gammaAlpha &&
  Nat.blt 0 s.gammaBeta &&
  Nat.blt 0 s.elapsedDt &&
  Nat.blt 0 s.lapseWeight &&
  Nat.blt s.commitRound s.revealRound &&
  Nat.beq s.peekCount 0 &&
  s.independentSolve &&
  Nat.blt 0 s.rawGain &&
  Nat.blt 0 s.maxGain

/-- Pass monotonicity of Gamma-conjugate forgetting rate: `alpha / (beta + dt) < alpha / beta`. -/
theorem sbd_pass_decreases_forgetting_rate (alpha beta dt : Nat)
    (ha : 0 < alpha) (hdt : 0 < dt) :
    alpha * beta < alpha * sbdPassBeta beta dt := by
  unfold sbdPassBeta
  rw [Nat.mul_add]
  have hpos : 0 < alpha * dt := Nat.mul_pos ha hdt
  exact Nat.lt_add_of_pos_right hpos

/-- Lapse monotonicity of Gamma-conjugate forgetting rate: `alpha / beta < (alpha + w) / beta`. -/
theorem sbd_lapse_increases_forgetting_rate (alpha beta w : Nat)
    (hb : 0 < beta) (hw : 0 < w) :
    alpha * beta < sbdLapseAlpha alpha w * beta := by
  unfold sbdLapseAlpha
  rw [Nat.add_mul]
  have hpos : 0 < w * beta := Nat.mul_pos hw hb
  exact Nat.lt_add_of_pos_right hpos

theorem alfMasteryCredit_zero_on_peek (s : SbdAlfSession) (h : 0 < s.peekCount) :
    alfMasteryCredit s = 0 := by
  unfold alfMasteryCredit
  rw [nat_beq_false_of_pos s.peekCount h, bool_and_false_right]
  rfl

theorem alfMasteryCredit_le_max (s : SbdAlfSession) :
    alfMasteryCredit s ≤ s.maxGain := by
  unfold alfMasteryCredit
  cases (Nat.blt s.commitRound s.revealRound && Nat.beq s.peekCount 0 && s.independentSolve) with
  | false => exact Nat.zero_le s.maxGain
  | true =>
    cases hle : Nat.ble s.rawGain s.maxGain with
    | true => exact Nat.le_of_ble_eq_true hle
    | false => exact Nat.le_refl s.maxGain

theorem teachingSbdAlfAdmit_sound (s : SbdAlfSession) (h : teachingSbdAlfAdmit s = true) :
    s.gammaAlpha * s.gammaBeta < s.gammaAlpha * sbdPassBeta s.gammaBeta s.elapsedDt ∧
    s.gammaAlpha * s.gammaBeta < sbdLapseAlpha s.gammaAlpha s.lapseWeight * s.gammaBeta ∧
    s.commitRound < s.revealRound ∧
    s.peekCount = 0 ∧
    s.independentSolve = true ∧
    0 < alfMasteryCredit s ∧
    alfMasteryCredit s ≤ s.maxGain := by
  unfold teachingSbdAlfAdmit at h
  have h1 := bool_and_elim h
  have h2 := bool_and_elim h1.1
  have h3 := bool_and_elim h2.1
  have h4 := bool_and_elim h3.1
  have h5 := bool_and_elim h4.1
  have h6 := bool_and_elim h5.1
  have h7 := bool_and_elim h6.1
  have h8 := bool_and_elim h7.1
  have hPass := sbd_pass_decreases_forgetting_rate s.gammaAlpha s.gammaBeta s.elapsedDt
    (nat_lt_of_blt _ _ h8.1) (nat_lt_of_blt _ _ h7.2)
  have hLapse := sbd_lapse_increases_forgetting_rate s.gammaAlpha s.gammaBeta s.lapseWeight
    (nat_lt_of_blt _ _ h8.2) (nat_lt_of_blt _ _ h6.2)
  have hRaw : 0 < s.rawGain := nat_lt_of_blt _ _ h2.2
  have hMax : 0 < s.maxGain := nat_lt_of_blt _ _ h1.2
  have hPos : 0 < alfMasteryCredit s := by
    unfold alfMasteryCredit
    rw [h5.2, h4.2, h3.2]
    cases Nat.ble s.rawGain s.maxGain with
    | true => exact hRaw
    | false => exact hMax
  exact ⟨hPass, hLapse, nat_lt_of_blt _ _ h5.2, Nat.eq_of_beq_eq_true h4.2,
    h3.2, hPos, alfMasteryCredit_le_max s⟩

/-! ### 7. Open Source Pillar — QED_LEAF Proved Release Gate (`arXiv:2612.17783`) -/

/-- QED_LEAF proved release gate witness (`TCB <= 500 bps`, 0 forbidden axioms, 0 smuggled defs,
    0 spec drift, 0 uncaught mutants, composed with Palomar Kernel #6 `TrustedClosure`). -/
structure QedLeafRelease where
  forbiddenAxioms : Nat
  smuggledDefs : Nat
  specDriftCount : Nat
  uncaughtMutants : Nat
  tcbBps : Nat
  kernel6 : TrustedClosure.QedLeafInputs
  deriving DecidableEq, Repr

/-- Total decidable QED_LEAF release gate (`tcbBps <= 500` and zero violations across all checks). -/
def qedLeafReleaseAdmit (r : QedLeafRelease) : Bool :=
  Nat.beq r.forbiddenAxioms 0 &&
  Nat.beq r.smuggledDefs 0 &&
  Nat.beq r.specDriftCount 0 &&
  Nat.beq r.uncaughtMutants 0 &&
  Nat.ble r.tcbBps 500 &&
  TrustedClosure.evalQedLeafGate r.kernel6

theorem qedLeafReleaseAdmit_sound (r : QedLeafRelease) (h : qedLeafReleaseAdmit r = true) :
    r.forbiddenAxioms = 0 ∧
    r.smuggledDefs = 0 ∧
    r.specDriftCount = 0 ∧
    r.uncaughtMutants = 0 ∧
    r.tcbBps ≤ 500 ∧
    r.kernel6.smuggledCount = 0 ∧
    r.kernel6.forbiddenAxioms = 0 ∧
    r.kernel6.axiomStubs = 0 := by
  unfold qedLeafReleaseAdmit at h
  have h1 := bool_and_elim h
  have h2 := bool_and_elim h1.1
  have h3 := bool_and_elim h2.1
  have h4 := bool_and_elim h3.1
  have h5 := bool_and_elim h4.1
  have hK6 := TrustedClosure.evalQedLeafGate_sound r.kernel6 h1.2
  exact ⟨Nat.eq_of_beq_eq_true h5.1, Nat.eq_of_beq_eq_true h5.2,
    Nat.eq_of_beq_eq_true h4.2, Nat.eq_of_beq_eq_true h3.2,
    Nat.le_of_ble_eq_true h2.2,
    hK6.2.2.2.2.2.2.1, hK6.2.2.2.2.2.1, hK6.2.2.2.1⟩

theorem qedLeafReleaseAdmit_rejects_forbidden_axiom (r : QedLeafRelease)
    (h : 0 < r.forbiddenAxioms) :
    qedLeafReleaseAdmit r = false := by
  unfold qedLeafReleaseAdmit
  rw [nat_beq_false_of_pos r.forbiddenAxioms h]
  rfl

theorem qedLeafReleaseAdmit_rejects_smuggled_def (r : QedLeafRelease)
    (h : 0 < r.smuggledDefs) :
    qedLeafReleaseAdmit r = false := by
  unfold qedLeafReleaseAdmit
  rw [nat_beq_false_of_pos r.smuggledDefs h, bool_and_false_right]
  rfl

theorem qedLeafReleaseAdmit_rejects_spec_drift (r : QedLeafRelease)
    (h : 0 < r.specDriftCount) :
    qedLeafReleaseAdmit r = false := by
  unfold qedLeafReleaseAdmit
  rw [nat_beq_false_of_pos r.specDriftCount h, bool_and_false_right]
  rfl

theorem qedLeafReleaseAdmit_rejects_uncaught_mutant (r : QedLeafRelease)
    (h : 0 < r.uncaughtMutants) :
    qedLeafReleaseAdmit r = false := by
  unfold qedLeafReleaseAdmit
  rw [nat_beq_false_of_pos r.uncaughtMutants h, bool_and_false_right]
  rfl

theorem qedLeafReleaseAdmit_rejects_tcb_over_500_bps (r : QedLeafRelease)
    (h : 500 < r.tcbBps) :
    qedLeafReleaseAdmit r = false := by
  unfold qedLeafReleaseAdmit
  rw [nat_ble_false_of_gt r.tcbBps 500 h, bool_and_false_right]
  rfl

/-! ### 8. End-to-End Capstone `VeriStack` Composition -/

/-- Complete VeriStack-2026 six-pillar verification bundle uniting VeriFence OS hardening,
    LaTSEC NI-IA PQ threshold, Signal PQXDH/Triple-Ratchet/SPQR, Jolt Atlas zkML,
    LaTSEC-certified Semidirect-CRDT, SBD Gamma-Conjugate + Pythagoras-ALF, and QED_LEAF. -/
structure VeriStackBundle where
  verifence : VeriFenceState
  latsec : LaTsecSession
  spqr : SpqrState
  jolt : JoltAtlasProof
  crdt : CertifiedCrdtUpdate
  teaching : SbdAlfSession
  release : QedLeafRelease
  deriving DecidableEq, Repr

/-- Fail-closed end-to-end VeriStack-2026 admission gate across all 7 formal mechanisms. -/
def veristackAdmit (b : VeriStackBundle) : Bool :=
  verifenceAdmit b.verifence &&
  latsecAdmit b.latsec &&
  spqrAdmit b.spqr &&
  joltAtlasAdmit b.jolt &&
  semidirectCrdtAdmit b.crdt &&
  teachingSbdAlfAdmit b.teaching &&
  qedLeafReleaseAdmit b.release

/-- **Capstone VeriStack-2026 Theorem**: any admitted `VeriStackBundle` simultaneously guarantees
    Spectre-PHT/STL bounds & fencing, LaTSEC zero-false-blame L1-bounded threshold aggregation,
    Signal SPQR erased-key uncompromised PQ session state, Jolt Atlas prime-field sumcheck +
    clamped ReLU lookup + streaming space budget, LaTSEC-certified Semidirect-CRDT merge,
    SBD Gamma-conjugate monotonicity + Pythagoras-ALF anti-peek mastery clamp, and QED_LEAF
    `<= 500 bps` zero-smuggle release certification. -/
theorem veristackAdmit_sound (b : VeriStackBundle) (h : veristackAdmit b = true) :
    b.verifence.maskedIdx < b.verifence.arrayBound ∧
    b.verifence.phtFenceInserted = true ∧
    (b.verifence.stlStoreBypassed = false ∨ b.verifence.stlFenceInserted = true) ∧
    b.latsec.threshold ≤ b.latsec.shares.length ∧
    (∀ s, s ∈ b.latsec.shares → latsecBlame s = false) ∧
    vecL1Norm (aggVecInt (b.latsec.shares.map (·.zVec))) ≤ b.latsec.aggL1Bound ∧
    b.spqr.prevKeyVal = 0 ∧
    b.spqr.compromised = false ∧
    (2 * b.jolt.c0 + b.jolt.c1 + b.jolt.c2) % b.jolt.primeP = b.jolt.claimedSum % b.jolt.primeP ∧
    b.jolt.lookupOut = qRelu b.jolt.qMax b.jolt.qInput ∧
    streamingSpace b.jolt.tableChunk b.jolt.numVars ≤ b.jolt.memBudget ∧
    b.crdt.mergedState = mergeAddMultReg b.crdt.localState b.crdt.remoteDelta ∧
    b.teaching.gammaAlpha * b.teaching.gammaBeta <
      b.teaching.gammaAlpha * sbdPassBeta b.teaching.gammaBeta b.teaching.elapsedDt ∧
    0 < alfMasteryCredit b.teaching ∧
    alfMasteryCredit b.teaching ≤ b.teaching.maxGain ∧
    b.release.forbiddenAxioms = 0 ∧
    b.release.smuggledDefs = 0 ∧
    b.release.specDriftCount = 0 ∧
    b.release.uncaughtMutants = 0 ∧
    b.release.tcbBps ≤ 500 ∧
    b.release.kernel6.smuggledCount = 0 := by
  unfold veristackAdmit at h
  have h1 := bool_and_elim h
  have h2 := bool_and_elim h1.1
  have h3 := bool_and_elim h2.1
  have h4 := bool_and_elim h3.1
  have h5 := bool_and_elim h4.1
  have h6 := bool_and_elim h5.1
  have vfS := verifenceAdmit_sound b.verifence h6.1
  have laS := latsecAdmit_sound b.latsec h6.2
  have spS := spqrAdmit_sound b.spqr h5.2
  have joS := joltAtlasAdmit_sound b.jolt h4.2
  have crS := semidirectCrdtAdmit_sound b.crdt h3.2
  have teS := teachingSbdAlfAdmit_sound b.teaching h2.2
  have qdS := qedLeafReleaseAdmit_sound b.release h1.2
  exact ⟨vfS.2.2.1, vfS.2.2.2.1, vfS.2.2.2.2.1,
    laS.2.1, fun s hs => (laS.2.2.2.1 s hs).1, laS.2.2.2.2.1,
    spS.2.1, spS.2.2.1,
    joS.2.1, joS.2.2.1, joS.2.2.2.2.1,
    crS.2.1,
    teS.1, teS.2.2.2.2.2.1, teS.2.2.2.2.2.2,
    qdS.1, qdS.2.1, qdS.2.2.1, qdS.2.2.2.1, qdS.2.2.2.2.1, qdS.2.2.2.2.2.1⟩

/-- Concrete zero-axiom witness certifying a full VeriStack-2026 bundle across all 7 mechanisms
    and deterministic rejection of adversarial cross-pillar violations. -/
theorem veristack_concrete_witness :
    let vfOk : VeriFenceState :=
      { untrustedIdx := 1029
        indexMask := 255
        arrayBound := 256
        maskedIdx := 5
        phtFenceInserted := true
        stlStoreBypassed := true
        stlFenceInserted := true
        secretTaintLeaked := false }
    let sh1 : LaTsecShare :=
      { signerId := 1, lhsMod := 37, rhsMod := 20, modulus := 17, zVec := [3, -2, 1], shareL1Bound := 8 }
    let sh2 : LaTsecShare :=
      { signerId := 2, lhsMod := 41, rhsMod := 7, modulus := 17, zVec := [-1, 4, -2], shareL1Bound := 8 }
    let laOk : LaTsecSession :=
      { threshold := 2, modulus := 17, shareL1Bound := 8, aggL1Bound := 12, shares := [sh1, sh2] }
    let spComp : SpqrState :=
      { pqxdhBound := true, epoch := 4, chainKeyId := 10, prevKeyVal := 99,
        compromised := true, lastHealEpoch := 0, pqChunkCount := 2, pqChunkTarget := 4 }
    let spHealed := spqrStep spComp ⟨true, true, true, 11⟩
    let joltOk : JoltAtlasProof :=
      { primeP := 17, claimedSum := 14, c0 := 4, c1 := 3, c2 := 3,
        qMax := 15, qInput := 9, lookupOut := 9,
        tableChunk := 64, numVars := 16, chunks := 4, memBudget := 80 }
    let regA : AddMultReg := ⟨5, 3⟩
    let regB : AddMultReg := ⟨2, 4⟩
    let crdtOk : CertifiedCrdtUpdate :=
      { localState := regA, remoteDelta := regB, mergedState := ⟨7, 12⟩,
        prevEpoch := 3, causalEpoch := 4, latsec := laOk }
    let teachOk : SbdAlfSession :=
      { gammaAlpha := 2, gammaBeta := 5, elapsedDt := 3, lapseWeight := 1,
        commitRound := 1, revealRound := 2, peekCount := 0,
        independentSolve := true, rawGain := 18, maxGain := 25 }
    let relOk : QedLeafRelease :=
      { forbiddenAxioms := 0, smuggledDefs := 0, specDriftCount := 0,
        uncaughtMutants := 0, tcbBps := 420,
        kernel6 := ⟨34, 34, 0, 0, 0, 0, 0, 12, 100, 1, 1⟩ }
    let bundle : VeriStackBundle :=
      { verifence := vfOk, latsec := laOk, spqr := spHealed,
        jolt := joltOk, crdt := crdtOk, teaching := teachOk, release := relOk }
    veristackAdmit bundle = true ∧
    latsecBlame sh1 = false ∧
    spqrStep spHealed ⟨false, true, false, 999⟩ = spHealed ∧
    addMultRegEq (mergeAddMultReg regA regB) (mergeAddMultReg regB regA) = true ∧
    qRelu 15 (-7) = 0 ∧
    veristackAdmit { bundle with verifence := { vfOk with stlFenceInserted := false } } = false ∧
    veristackAdmit { bundle with latsec := { laOk with shares := [{ sh1 with zVec := [10, 0, 0] }, sh2] } } = false ∧
    veristackAdmit { bundle with spqr := spComp } = false ∧
    veristackAdmit { bundle with jolt := { joltOk with claimedSum := 13 } } = false ∧
    veristackAdmit { bundle with crdt := { crdtOk with mergedState := ⟨8, 12⟩ } } = false ∧
    veristackAdmit { bundle with teaching := { teachOk with peekCount := 1 } } = false ∧
    veristackAdmit { bundle with release := { relOk with tcbBps := 501 } } = false := by
  decide

end ConstellationCore.VeriStack
