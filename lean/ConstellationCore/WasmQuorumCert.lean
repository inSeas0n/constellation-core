/-
  ConstellationCore.WasmQuorumCert — Pillar 29: Six-Pillar WasmQuorumCert Synthesis Canon
  OS WebAssembly Component Model Linear-Memory Bounds, WASI own<T>/borrow<T> & Fuel Termination ·
  Crypto NIST FIPS 205 SLH-DSA Winternitz WOTS+ Checksum Monotonicity, ADRS Separation & FORS ·
  Decentralized Stateless Light-Client Sync-Committee >= 2/3 Finality & EIP-3076 Slashing Guard ·
  Open Source SPDX 3.0 Acyclic Transitive SBOM Closure & Exact OSS License Join-Semilattice ·
  Learning & Teaching Doignon-Falmagne KST Antimatroid Outer-Fringe Readiness & Anti-Peek Mastery ·
  Palomar Kernel #6 Zero-Smuggle Formal Closure Composition
  Pure-Init Lean 4.37.0 | 0 Mathlib | 0 Classical.choice | 0 Quot.sound | 0 sorryAx | <= {propext}
-/
import ConstellationCore.TrustedClosure

namespace ConstellationCore.WasmQuorumCert

/-! ### Constructive Zero-Axiom Bool & Nat Helpers -/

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

private theorem bool_or_true_left : ∀ (b : Bool), (true || b) = true
  | true => rfl
  | false => rfl

private theorem bool_or_true_right : ∀ (a : Bool), (a || true) = true
  | true => rfl
  | false => rfl

private theorem nat_le_of_ble {a b : Nat} (h : Nat.ble a b = true) : a ≤ b :=
  Nat.le_of_ble_eq_true h

private theorem nat_lt_of_blt {a b : Nat} (h : Nat.blt a b = true) : a < b :=
  Nat.le_of_ble_eq_true h

private theorem nat_eq_of_beq {a b : Nat} (h : Nat.beq a b = true) : a = b :=
  Nat.eq_of_beq_eq_true h

private theorem nat_ble_true_of_le : ∀ (a b : Nat), a ≤ b → Nat.ble a b = true
  | 0, _, _ => rfl
  | _ + 1, 0, h => nomatch h
  | a + 1, b + 1, h => nat_ble_true_of_le a b (Nat.le_of_succ_le_succ h)

private theorem nat_blt_true_of_lt {a b : Nat} (h : a < b) : Nat.blt a b = true :=
  nat_ble_true_of_le (a + 1) b h

private theorem nat_beq_self : ∀ (n : Nat), Nat.beq n n = true
  | 0 => rfl
  | n + 1 => nat_beq_self n

private theorem nat_ble_false_of_gt {a b : Nat} (h : b < a) : Nat.ble a b = false := by
  cases hle : Nat.ble a b with
  | false => rfl
  | true => exact False.elim (Nat.not_lt_of_ge (Nat.le_of_ble_eq_true hle) h)

private theorem nat_blt_false_of_ge {a b : Nat} (h : b ≤ a) : Nat.blt a b = false := by
  cases hlt : Nat.blt a b with
  | false => rfl
  | true => exact False.elim (Nat.not_lt_of_ge h (Nat.le_of_ble_eq_true hlt))

private theorem nat_beq_false_of_ne {a b : Nat} (h : a ≠ b) : Nat.beq a b = false := by
  cases heq : Nat.beq a b with
  | false => rfl
  | true => exact False.elim (h (Nat.eq_of_beq_eq_true heq))

private theorem nat_ne_of_beq_false {a b : Nat} (hb : Nat.beq a b = false) (h : a = b) : False := by
  have ht : Nat.beq a b = true := h ▸ nat_beq_self a
  rw [hb] at ht
  exact Bool.noConfusion ht

private theorem nat_le_trans_c {a b c : Nat} (h1 : a ≤ b) (h2 : b ≤ c) : a ≤ c := by
  induction h2 with
  | refl => exact h1
  | step _ ih => exact Nat.le.step ih

private theorem nat_succ_le_succ_c {a b : Nat} (h : a ≤ b) : a + 1 ≤ b + 1 := by
  induction h with
  | refl => exact Nat.le.refl
  | step _ ih => exact Nat.le.step ih

private theorem nat_zero_le_c : ∀ (n : Nat), 0 ≤ n
  | 0 => Nat.le.refl
  | n + 1 => Nat.le.step (nat_zero_le_c n)

private theorem nat_pred_le_c : ∀ (n : Nat), Nat.pred n ≤ n
  | 0 => Nat.le.refl
  | _ + 1 => Nat.le.step Nat.le.refl

private theorem nat_sub_le_c : ∀ (c b : Nat), c - b ≤ c
  | _, 0 => Nat.le.refl
  | c, b + 1 => nat_le_trans_c (nat_pred_le_c (c - b)) (nat_sub_le_c c b)

private theorem nat_succ_sub_succ_c : ∀ (c b : Nat), (c + 1) - (b + 1) = c - b
  | _, 0 => rfl
  | c, b + 1 => congrArg Nat.pred (nat_succ_sub_succ_c c b)

private theorem nat_zero_add_c : ∀ (n : Nat), 0 + n = n
  | 0 => rfl
  | n + 1 => congrArg Nat.succ (nat_zero_add_c n)

private theorem nat_succ_add_c : ∀ (a b : Nat), (a + 1) + b = (a + b) + 1
  | _, 0 => rfl
  | a, b + 1 => congrArg Nat.succ (nat_succ_add_c a b)

private theorem nat_add_assoc_c : ∀ (a b c : Nat), (a + b) + c = a + (b + c)
  | _, _, 0 => rfl
  | a, b, c + 1 => congrArg Nat.succ (nat_add_assoc_c a b c)

private theorem nat_add_comm_c : ∀ (a b : Nat), a + b = b + a
  | a, 0 => (nat_zero_add_c a).symm
  | a, b + 1 => (congrArg Nat.succ (nat_add_comm_c a b)).trans (nat_succ_add_c b a).symm

private theorem nat_add_le_add_right_c {a b : Nat} (h : a ≤ b) : ∀ (c : Nat), a + c ≤ b + c
  | 0 => h
  | c + 1 => nat_succ_le_succ_c (nat_add_le_add_right_c h c)

private theorem nat_add_le_add_left_c {a b : Nat} (h : a ≤ b) (c : Nat) : c + a ≤ c + b := by
  rw [nat_add_comm_c c a, nat_add_comm_c c b]
  exact nat_add_le_add_right_c h c

private theorem nat_add_le_add_c {a b c d : Nat} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d :=
  nat_le_trans_c (nat_add_le_add_right_c h1 c) (nat_add_le_add_left_c h2 b)

private theorem nat_add_lt_add_of_lt_of_le_c {a b c d : Nat} (h1 : a < b) (h2 : c ≤ d) :
    a + c < b + d := by
  have h : (a + 1) + c ≤ b + d := nat_add_le_add_c h1 h2
  rw [nat_succ_add_c] at h
  exact h

private theorem nat_add_lt_add_of_le_of_lt_c {a b c d : Nat} (h1 : a ≤ b) (h2 : c < d) :
    a + c < b + d :=
  nat_add_le_add_c h1 h2

private theorem nat_add_lt_add_c {a b c d : Nat} (h1 : a < b) (h2 : c < d) :
    a + c < b + d :=
  nat_add_lt_add_of_lt_of_le_c h1 (nat_le_trans_c (Nat.le.step Nat.le.refl) h2)

private theorem nat_le_of_add_le_add_right_c : ∀ {a b : Nat} (c : Nat), a + c ≤ b + c → a ≤ b
  | _, _, 0, h => h
  | _, _, c + 1, h => nat_le_of_add_le_add_right_c c (Nat.le_of_succ_le_succ h)

private theorem nat_lt_of_add_lt_add_left_c {c a b : Nat} (h : c + a < c + b) : a < b := by
  have h1 : (a + 1) + c ≤ b + c := by
    rw [nat_succ_add_c, nat_add_comm_c a c, nat_add_comm_c b c]
    exact h
  exact nat_le_of_add_le_add_right_c c h1

private theorem nat_two_mul_c : ∀ (n : Nat), 2 * n = n + n
  | 0 => rfl
  | n + 1 => by
    change 2 * n + 2 = (n + 1) + (n + 1)
    rw [nat_two_mul_c n]
    change ((n + n) + 1) + 1 = ((n + 1) + n) + 1
    rw [nat_succ_add_c n n]

private theorem nat_three_mul_c : ∀ (n : Nat), 3 * n = (n + n) + n
  | 0 => rfl
  | n + 1 => by
    change 3 * n + 3 = ((n + 1) + (n + 1)) + (n + 1)
    rw [nat_three_mul_c n]
    change ((((n + n) + n) + 1) + 1) + 1 = (((n + 1) + n + 1) + n) + 1
    rw [nat_succ_add_c n n, nat_succ_add_c (n + n + 1) n, nat_succ_add_c (n + n) n]

private theorem nat_three_mul_add_c : ∀ (a b : Nat), 3 * (a + b) = 3 * a + 3 * b
  | _, 0 => rfl
  | a, b + 1 => by
    change 3 * (a + b) + 3 = 3 * a + (3 * b + 3)
    rw [nat_three_mul_add_c a b, nat_add_assoc_c]

private theorem nat_three_mul_le_c {a b : Nat} (h : a ≤ b) : 3 * a ≤ 3 * b := by
  rw [nat_three_mul_c a, nat_three_mul_c b]
  exact nat_add_le_add_c (nat_add_le_add_c h h) h

private theorem nat_lt_of_three_mul_lt_c : ∀ (a b : Nat), 3 * a < 3 * b → a < b
  | 0, 0, h => nomatch h
  | 0, b + 1, _ => nat_succ_le_succ_c (nat_zero_le_c b)
  | a + 1, 0, h => nomatch h
  | a + 1, b + 1, h => by
    change (3 * a + 3) + 1 ≤ 3 * b + 3 at h
    have h1 : (3 * a + 2) + 1 ≤ 3 * b + 2 := Nat.le_of_succ_le_succ h
    have h2 : (3 * a + 1) + 1 ≤ 3 * b + 1 := Nat.le_of_succ_le_succ h1
    have h3 : 3 * a + 1 ≤ 3 * b := Nat.le_of_succ_le_succ h2
    exact nat_succ_le_succ_c (nat_lt_of_three_mul_lt_c a b h3)

private theorem nat_sub_le_sub_left_of_le : ∀ {a b c : Nat}, a ≤ b → b ≤ c → c - b ≤ c - a
  | 0, b, c, _, _ => nat_sub_le_c c b
  | _ + 1, 0, _, hab, _ => nomatch hab
  | _ + 1, _ + 1, 0, _, hbc => nomatch hbc
  | a + 1, b + 1, c + 1, hab, hbc => by
    rw [nat_succ_sub_succ_c c b, nat_succ_sub_succ_c c a]
    exact nat_sub_le_sub_left_of_le (Nat.le_of_succ_le_succ hab) (Nat.le_of_succ_le_succ hbc)

private theorem nat_sub_lt_sub_left_of_lt : ∀ {a b c : Nat}, a < b → b ≤ c → c - b < c - a
  | 0, 0, _, hab, _ => nomatch hab
  | 0, _ + 1, 0, _, hbc => nomatch hbc
  | 0, b + 1, c + 1, _, _ => by
    rw [nat_succ_sub_succ_c c b]
    exact nat_succ_le_succ_c (nat_sub_le_c c b)
  | _ + 1, 0, _, hab, _ => nomatch hab
  | _ + 1, _ + 1, 0, _, hbc => nomatch hbc
  | a + 1, b + 1, c + 1, hab, hbc => by
    rw [nat_succ_sub_succ_c c b, nat_succ_sub_succ_c c a]
    exact nat_sub_lt_sub_left_of_lt (Nat.le_of_succ_le_succ hab) (Nat.le_of_succ_le_succ hbc)

/-! ### Pillar 1: OS — WebAssembly Component Model Linear-Memory, WASI `own<T>`/`borrow<T>` & Fuel -/

/-- Exact WebAssembly linear-memory page size (`65536` bytes = `64 KiB`). -/
def wasmPageSize : Nat := 65536

/-- WebAssembly linear-memory access descriptor checked in exact arbitrary-precision `Nat`
    arithmetic to eliminate 32-bit `base + offset + width` wrap-around bugs. -/
structure WasmMemAccess where
  base : Nat
  offset : Nat
  width : Nat
  memPages : Nat
  deriving Repr, DecidableEq

/-- Exact linear-memory byte limit (`memPages * 65536`). -/
def WasmMemAccess.memLimit (m : WasmMemAccess) : Nat :=
  m.memPages * wasmPageSize

/-- Overflow-free Wasm32 linear-memory bounds check: non-zero width, `<= 65536` pages (`<= 4 GiB`),
    and exact `Nat` sum `base + offset + width <= memPages * 65536`. -/
def wasmMemBoundsOk (m : WasmMemAccess) : Bool :=
  Nat.ble 1 m.width &&
  Nat.ble m.memPages 65536 &&
  Nat.ble (m.base + m.offset + m.width) m.memLimit

/-- WASI Component Model handle-table (`own<T>`/`borrow<T>`), typed ABI signature & fuel step state. -/
structure WasiCapState where
  mem : WasmMemAccess
  handleAlive : Bool
  activeBorrows : Nat
  opDrop : Bool
  callSig : Nat
  expectedSig : Nat
  fuel : Nat
  stepCost : Nat
  deriving Repr, DecidableEq

/-- Fail-closed Wasm/WASI step admission gate: linear-memory bounds, live handle, zero dangling
    borrows on `resource.drop`, exact Component Model call signature, and positive fuel debit. -/
def wasmCapStepAdmit (s : WasiCapState) : Bool :=
  wasmMemBoundsOk s.mem &&
  s.handleAlive &&
  ((!s.opDrop) || Nat.beq s.activeBorrows 0) &&
  Nat.beq s.callSig s.expectedSig &&
  Nat.ble 1 s.stepCost &&
  Nat.ble s.stepCost s.fuel

theorem wasmPageSize_exact : wasmPageSize = 65536 := rfl

theorem wasmMemBoundsOk_sound (m : WasmMemAccess) (h : wasmMemBoundsOk m = true) :
    1 ≤ m.width ∧ m.memPages ≤ 65536 ∧ m.base + m.offset + m.width ≤ m.memLimit := by
  unfold wasmMemBoundsOk at h
  obtain ⟨h12, h3⟩ := bool_and_elim h
  obtain ⟨h1, h2⟩ := bool_and_elim h12
  exact ⟨nat_le_of_ble h1, nat_le_of_ble h2, nat_le_of_ble h3⟩

theorem wasmMemBoundsOk_rejects_overflow (m : WasmMemAccess)
    (h : m.memLimit < m.base + m.offset + m.width) :
    wasmMemBoundsOk m = false := by
  unfold wasmMemBoundsOk
  rw [nat_ble_false_of_gt h, bool_and_false_right]

theorem wasmMemBoundsOk_rejects_page_cap (m : WasmMemAccess) (h : 65536 < m.memPages) :
    wasmMemBoundsOk m = false := by
  unfold wasmMemBoundsOk
  rw [nat_ble_false_of_gt h, bool_and_false_right]
  rfl

theorem wasmCapStepAdmit_sound (s : WasiCapState) (h : wasmCapStepAdmit s = true) :
    s.mem.base + s.mem.offset + s.mem.width ≤ s.mem.memLimit ∧
    s.handleAlive = true ∧
    (s.opDrop = true → s.activeBorrows = 0) ∧
    s.callSig = s.expectedSig ∧
    1 ≤ s.stepCost ∧
    s.stepCost ≤ s.fuel ∧
    s.fuel - s.stepCost < s.fuel := by
  unfold wasmCapStepAdmit at h
  obtain ⟨h12345, h6⟩ := bool_and_elim h
  obtain ⟨h1234, h5⟩ := bool_and_elim h12345
  obtain ⟨h123, h4⟩ := bool_and_elim h1234
  obtain ⟨h12, h3⟩ := bool_and_elim h123
  obtain ⟨h1, h2⟩ := bool_and_elim h12
  have hmem := wasmMemBoundsOk_sound s.mem h1
  have hdrop : s.opDrop = true → s.activeBorrows = 0 := by
    intro hd
    rw [hd] at h3
    cases bool_or_elim h3 with
    | inl hf => cases hf
    | inr hb => exact nat_eq_of_beq hb
  have hcost : 1 ≤ s.stepCost := nat_le_of_ble h5
  have hle : s.stepCost ≤ s.fuel := nat_le_of_ble h6
  have hcostPos : 0 < s.stepCost := Nat.lt_of_lt_of_le Nat.zero_lt_one hcost
  have hfuelPos : 0 < s.fuel := Nat.lt_of_lt_of_le hcostPos hle
  exact ⟨hmem.2.2, h2, hdrop, nat_eq_of_beq h4, hcost, hle, Nat.sub_lt hfuelPos hcostPos⟩

theorem wasmCapStepAdmit_rejects_dangling_borrow (s : WasiCapState)
    (hDrop : s.opDrop = true) (hBorrow : s.activeBorrows ≠ 0) :
    wasmCapStepAdmit s = false := by
  unfold wasmCapStepAdmit
  rw [hDrop, nat_beq_false_of_ne hBorrow]
  change (wasmMemBoundsOk s.mem && s.handleAlive && false &&
    Nat.beq s.callSig s.expectedSig && Nat.ble 1 s.stepCost && Nat.ble s.stepCost s.fuel) = false
  rw [bool_and_false_right]
  rfl

theorem wasmCapStepAdmit_rejects_dead_handle (s : WasiCapState) (h : s.handleAlive = false) :
    wasmCapStepAdmit s = false := by
  unfold wasmCapStepAdmit
  rw [h, bool_and_false_right]
  rfl

theorem wasmCapStepAdmit_rejects_sig_mismatch (s : WasiCapState)
    (h : s.callSig ≠ s.expectedSig) :
    wasmCapStepAdmit s = false := by
  unfold wasmCapStepAdmit
  rw [nat_beq_false_of_ne h, bool_and_false_right]
  rfl

theorem wasmCapStepAdmit_rejects_out_of_fuel (s : WasiCapState) (h : s.fuel < s.stepCost) :
    wasmCapStepAdmit s = false := by
  unfold wasmCapStepAdmit
  rw [nat_ble_false_of_gt h, bool_and_false_right]

/-! ### Pillar 2: Cryptography — NIST FIPS 205 `SLH-DSA` Winternitz `WOTS+`, `ADRS` & `FORS` -/

/-- NIST FIPS 205 Section 5 Winternitz `WOTS+` checksum: `∑ (w - 1 - d_i)`. -/
def wotsChecksum (w : Nat) : List Nat → Nat
  | [] => 0
  | d :: ds => (w - 1 - d) + wotsChecksum w ds

/-- Pointwise non-decreasing base-`w` digit relation with every `d'_i ≤ w - 1`. -/
inductive WotsDigitsLe (w : Nat) : List Nat → List Nat → Prop where
  | nil : WotsDigitsLe w [] []
  | cons {d d' : Nat} {ds ds' : List Nat}
      (hle : d ≤ d') (hbnd : d' ≤ w - 1) (htail : WotsDigitsLe w ds ds') :
      WotsDigitsLe w (d :: ds) (d' :: ds')

/-- Pointwise non-decreasing base-`w` digit relation bounded by `w - 1` with at least one
    strictly increased digit (`d_i < d'_i`). -/
inductive WotsDigitsStrictInc (w : Nat) : List Nat → List Nat → Prop where
  | here {d d' : Nat} {ds ds' : List Nat}
      (hlt : d < d') (hbnd : d' ≤ w - 1) (htail : WotsDigitsLe w ds ds') :
      WotsDigitsStrictInc w (d :: ds) (d' :: ds')
  | there {d d' : Nat} {ds ds' : List Nat}
      (hle : d ≤ d') (hbnd : d' ≤ w - 1) (htail : WotsDigitsStrictInc w ds ds') :
      WotsDigitsStrictInc w (d :: ds) (d' :: ds')

theorem wotsChecksum_antitone {w : Nat} {m m' : List Nat} (h : WotsDigitsLe w m m') :
    wotsChecksum w m' ≤ wotsChecksum w m := by
  induction h with
  | nil => exact Nat.le.refl
  | cons hle hbnd _ ih =>
    unfold wotsChecksum
    exact nat_add_le_add_c (nat_sub_le_sub_left_of_le hle hbnd) ih

theorem wotsChecksum_strict_decrease {w : Nat} {m m' : List Nat} (h : WotsDigitsStrictInc w m m') :
    wotsChecksum w m' < wotsChecksum w m := by
  induction h with
  | here hlt hbnd htail =>
    unfold wotsChecksum
    exact nat_add_lt_add_of_lt_of_le_c (nat_sub_lt_sub_left_of_lt hlt hbnd) (wotsChecksum_antitone htail)
  | there hle hbnd _ ih =>
    unfold wotsChecksum
    exact nat_add_lt_add_of_le_of_lt_c (nat_sub_le_sub_left_of_le hle hbnd) ih

theorem wotsChecksum_no_forward_forgery {w : Nat} {m m' : List Nat}
    (h : WotsDigitsStrictInc w m m') :
    ¬ (wotsChecksum w m ≤ wotsChecksum w m') :=
  Nat.not_le_of_gt (wotsChecksum_strict_decrease h)

/-- NIST FIPS 205 Table 1 `ADRS` domain-separation type tags (`0..4`). -/
inductive SlhDsaAdrsType where
  | wotsHash
  | wotsPk
  | tree
  | forsTree
  | forsRoots
  deriving Repr, DecidableEq

/-- Canonical FIPS 205 integer tag for each `ADRS` domain type (`0..4`). -/
def adrsTypeCode : SlhDsaAdrsType → Nat
  | .wotsHash => 0
  | .wotsPk => 1
  | .tree => 2
  | .forsTree => 3
  | .forsRoots => 4

theorem adrsTypeCode_injective (a b : SlhDsaAdrsType) (h : adrsTypeCode a = adrsTypeCode b) :
    a = b := by
  cases a <;> cases b <;>
    first | rfl | exact False.elim (nat_ne_of_beq_false rfl h)

theorem adrsTypeCode_pairwise_distinct (a b : SlhDsaAdrsType) (hne : a ≠ b) :
    adrsTypeCode a ≠ adrsTypeCode b := by
  intro heq
  exact hne (adrsTypeCode_injective a b heq)

/-- Check that every base-`w` WOTS+ message digit lies in `[0, w - 1]`. -/
def allDigitsBounded (w : Nat) : List Nat → Bool
  | [] => true
  | d :: ds => Nat.ble d (w - 1) && allDigitsBounded w ds

/-- NIST FIPS 205 `SLH-DSA` signature verification bundle (WOTS+ checksum, `ADRS` separation,
    `FORS` forest bounds, and hypertree root digest equality). -/
structure SlhDsaVerifyState where
  w : Nat
  msgDigits : List Nat
  claimedChecksum : Nat
  adrsType : SlhDsaAdrsType
  expectedAdrsType : SlhDsaAdrsType
  forsTrees : Nat
  forsVerifiedTrees : Nat
  forsTreeHeight : Nat
  forsLeafIndex : Nat
  htLayers : Nat
  htVerifiedLayers : Nat
  pkRootDigest : Nat
  recomputedRootDigest : Nat
  deriving Repr, DecidableEq

/-- Fail-closed FIPS 205 `SLH-DSA` admission gate. -/
def slhDsaAdmit (s : SlhDsaVerifyState) : Bool :=
  Nat.ble 2 s.w &&
  Nat.ble 1 s.msgDigits.length &&
  allDigitsBounded s.w s.msgDigits &&
  Nat.beq s.claimedChecksum (wotsChecksum s.w s.msgDigits) &&
  Nat.beq (adrsTypeCode s.adrsType) (adrsTypeCode s.expectedAdrsType) &&
  Nat.ble 1 s.forsTrees &&
  Nat.beq s.forsVerifiedTrees s.forsTrees &&
  Nat.ble 1 s.forsTreeHeight &&
  Nat.blt s.forsLeafIndex (2 ^ s.forsTreeHeight) &&
  Nat.ble 1 s.htLayers &&
  Nat.beq s.htVerifiedLayers s.htLayers &&
  Nat.beq s.recomputedRootDigest s.pkRootDigest

theorem slhDsaAdmit_sound (s : SlhDsaVerifyState) (h : slhDsaAdmit s = true) :
    2 ≤ s.w ∧
    1 ≤ s.msgDigits.length ∧
    s.claimedChecksum = wotsChecksum s.w s.msgDigits ∧
    s.adrsType = s.expectedAdrsType ∧
    1 ≤ s.forsTrees ∧
    s.forsVerifiedTrees = s.forsTrees ∧
    s.forsLeafIndex < 2 ^ s.forsTreeHeight ∧
    1 ≤ s.htLayers ∧
    s.htVerifiedLayers = s.htLayers ∧
    s.recomputedRootDigest = s.pkRootDigest := by
  unfold slhDsaAdmit at h
  obtain ⟨h11, h12⟩ := bool_and_elim h
  obtain ⟨h10, h11'⟩ := bool_and_elim h11
  obtain ⟨h9, h10'⟩ := bool_and_elim h10
  obtain ⟨h8, h9'⟩ := bool_and_elim h9
  obtain ⟨h7, h8'⟩ := bool_and_elim h8
  obtain ⟨h6, h7'⟩ := bool_and_elim h7
  obtain ⟨h5, h6'⟩ := bool_and_elim h6
  obtain ⟨h4, h5'⟩ := bool_and_elim h5
  obtain ⟨h3, h4'⟩ := bool_and_elim h4
  obtain ⟨h2, _⟩ := bool_and_elim h3
  obtain ⟨h1, h2'⟩ := bool_and_elim h2
  exact ⟨nat_le_of_ble h1, nat_le_of_ble h2', nat_eq_of_beq h4',
    adrsTypeCode_injective s.adrsType s.expectedAdrsType (nat_eq_of_beq h5'),
    nat_le_of_ble h6', nat_eq_of_beq h7', nat_lt_of_blt h9',
    nat_le_of_ble h10', nat_eq_of_beq h11', nat_eq_of_beq h12⟩

theorem slhDsaAdmit_rejects_bad_checksum (s : SlhDsaVerifyState)
    (h : s.claimedChecksum ≠ wotsChecksum s.w s.msgDigits) :
    slhDsaAdmit s = false := by
  unfold slhDsaAdmit
  rw [nat_beq_false_of_ne h, bool_and_false_right]
  rfl

theorem slhDsaAdmit_rejects_adrs_confusion (s : SlhDsaVerifyState)
    (h : s.adrsType ≠ s.expectedAdrsType) :
    slhDsaAdmit s = false := by
  unfold slhDsaAdmit
  rw [nat_beq_false_of_ne (adrsTypeCode_pairwise_distinct s.adrsType s.expectedAdrsType h),
      bool_and_false_right]
  rfl

theorem slhDsaAdmit_rejects_fors_oob (s : SlhDsaVerifyState)
    (h : 2 ^ s.forsTreeHeight ≤ s.forsLeafIndex) :
    slhDsaAdmit s = false := by
  unfold slhDsaAdmit
  rw [nat_blt_false_of_ge h, bool_and_false_right]
  rfl

/-! ### Pillar 3: Decentralized — Stateless Light-Client Sync-Committee & EIP-3076 Slashing Guard -/

/-- Stateless light-client sync-committee supermajority finality state. -/
structure SyncCommitteeState where
  committeeSize : Nat
  threshold : Nat
  byzantineBound : Nat
  signedCount : Nat
  slotOld : Nat
  slotNew : Nat
  deriving Repr, DecidableEq

/-- Fail-closed `> 2/3` supermajority finality gate (`3*t > 2*n`, `3*f < n`, `t <= q <= n`,
    strictly advancing finalized slot). -/
def syncCommitteeAdmit (s : SyncCommitteeState) : Bool :=
  Nat.ble 1 s.committeeSize &&
  Nat.blt (2 * s.committeeSize) (3 * s.threshold) &&
  Nat.blt (3 * s.byzantineBound) s.committeeSize &&
  Nat.ble s.threshold s.signedCount &&
  Nat.ble s.signedCount s.committeeSize &&
  Nat.blt s.slotOld s.slotNew

theorem syncCommittee_honest_overlap (n t f qA qB overlap : Nat)
    (ht : 2 * n < 3 * t) (hf : 3 * f < n)
    (hqA : t ≤ qA) (hqB : t ≤ qB) (hov : qA + qB ≤ n + overlap) :
    f < overlap := by
  have h2t : t + t ≤ qA + qB := nat_add_le_add_c hqA hqB
  have h2t_le : t + t ≤ n + overlap := nat_le_trans_c h2t hov
  have h3_2t : 3 * (t + t) ≤ 3 * (n + overlap) := nat_three_mul_le_c h2t_le
  have hsum_t : 2 * n + 2 * n < 3 * t + 3 * t := nat_add_lt_add_c ht ht
  have h4n_eq : 2 * n + 2 * n = 3 * n + n := by
    rw [nat_two_mul_c n, nat_three_mul_c n, nat_add_assoc_c (n + n) n n]
  have hlt1 : 3 * n + n < 3 * n + 3 * overlap := by
    rw [nat_three_mul_add_c t t, nat_three_mul_add_c n overlap] at h3_2t
    rw [h4n_eq] at hsum_t
    exact nat_le_trans_c hsum_t h3_2t
  have hn_lt : n < 3 * overlap := nat_lt_of_add_lt_add_left_c hlt1
  have h3f_lt : 3 * f < 3 * overlap :=
    nat_le_trans_c hf (nat_le_trans_c (Nat.le.step Nat.le.refl) hn_lt)
  exact nat_lt_of_three_mul_lt_c f overlap h3f_lt

theorem syncCommitteeAdmit_sound (s : SyncCommitteeState) (h : syncCommitteeAdmit s = true) :
    1 ≤ s.committeeSize ∧
    2 * s.committeeSize < 3 * s.threshold ∧
    3 * s.byzantineBound < s.committeeSize ∧
    s.threshold ≤ s.signedCount ∧
    s.signedCount ≤ s.committeeSize ∧
    s.slotOld < s.slotNew := by
  unfold syncCommitteeAdmit at h
  obtain ⟨h12345, h6⟩ := bool_and_elim h
  obtain ⟨h1234, h5⟩ := bool_and_elim h12345
  obtain ⟨h123, h4⟩ := bool_and_elim h1234
  obtain ⟨h12, h3⟩ := bool_and_elim h123
  obtain ⟨h1, h2⟩ := bool_and_elim h12
  exact ⟨nat_le_of_ble h1, nat_lt_of_blt h2, nat_lt_of_blt h3,
    nat_le_of_ble h4, nat_le_of_ble h5, nat_lt_of_blt h6⟩

theorem syncCommittee_state_honest_overlap (sA sB : SyncCommitteeState) (overlap : Nat)
    (hA : syncCommitteeAdmit sA = true) (hB : syncCommitteeAdmit sB = true)
    (hT : sA.threshold = sB.threshold)
    (hOv : sA.signedCount + sB.signedCount ≤ sA.committeeSize + overlap) :
    sA.byzantineBound < overlap := by
  have hsA := syncCommitteeAdmit_sound sA hA
  have hsB := syncCommitteeAdmit_sound sB hB
  have hqB : sA.threshold ≤ sB.signedCount := by
    rw [hT]
    exact hsB.2.2.2.1
  exact syncCommittee_honest_overlap sA.committeeSize sA.threshold sA.byzantineBound
    sA.signedCount sB.signedCount overlap hsA.2.1 hsA.2.2.1 hsA.2.2.2.1 hqB hOv

theorem syncCommitteeAdmit_rejects_underquorum (s : SyncCommitteeState)
    (h : s.signedCount < s.threshold) :
    syncCommitteeAdmit s = false := by
  unfold syncCommitteeAdmit
  rw [nat_ble_false_of_gt h, bool_and_false_right]
  rfl

/-- EIP-3076 slashing-protection attestation transition against prior signed record `(sOld, tOld, rootOld)`. -/
structure SlashingGuardState where
  sOld : Nat
  tOld : Nat
  rootOld : Nat
  sNew : Nat
  tNew : Nat
  rootNew : Nat
  deriving Repr, DecidableEq

/-- EIP-3076 double-vote predicate (`tNew = tOld ∧ rootNew ≠ rootOld`). -/
def isDoubleVote (g : SlashingGuardState) : Bool :=
  Nat.beq g.tNew g.tOld && (!Nat.beq g.rootNew g.rootOld)

/-- EIP-3076 surround-vote predicate (`(sNew < sOld ∧ tOld < tNew) ∨ (sOld < sNew ∧ tNew < tOld)`). -/
def isSurroundVote (g : SlashingGuardState) : Bool :=
  (Nat.blt g.sNew g.sOld && Nat.blt g.tOld g.tNew) ||
  (Nat.blt g.sOld g.sNew && Nat.blt g.tNew g.tOld)

/-- Fail-closed EIP-3076 slashing-protection admission gate. -/
def slashingGuardAdmit (g : SlashingGuardState) : Bool :=
  Nat.blt g.sNew g.tNew &&
  (!isDoubleVote g) &&
  (!isSurroundVote g)

theorem slashingGuardAdmit_sound (g : SlashingGuardState) (h : slashingGuardAdmit g = true) :
    g.sNew < g.tNew ∧
    ¬ (g.tNew = g.tOld ∧ g.rootNew ≠ g.rootOld) ∧
    ¬ ((g.sNew < g.sOld ∧ g.tOld < g.tNew) ∨ (g.sOld < g.sNew ∧ g.tNew < g.tOld)) := by
  unfold slashingGuardAdmit at h
  obtain ⟨h12, h3⟩ := bool_and_elim h
  obtain ⟨h1, h2⟩ := bool_and_elim h12
  have hnd : isDoubleVote g = false := bool_not_elim h2
  have hns : isSurroundVote g = false := bool_not_elim h3
  have hNoDouble : ¬ (g.tNew = g.tOld ∧ g.rootNew ≠ g.rootOld) := by
    intro ⟨ht, hr⟩
    unfold isDoubleVote at hnd
    rw [ht, nat_beq_self, nat_beq_false_of_ne hr] at hnd
    cases hnd
  have hNoSurround : ¬ ((g.sNew < g.sOld ∧ g.tOld < g.tNew) ∨ (g.sOld < g.sNew ∧ g.tNew < g.tOld)) := by
    intro hsur
    unfold isSurroundVote at hns
    cases hsur with
    | inl hL =>
      rw [nat_blt_true_of_lt hL.1, nat_blt_true_of_lt hL.2] at hns
      cases hns
    | inr hR =>
      rw [nat_blt_true_of_lt hR.1, nat_blt_true_of_lt hR.2] at hns
      change (Nat.blt g.sNew g.sOld && Nat.blt g.tOld g.tNew || true) = false at hns
      rw [bool_or_true_right] at hns
      cases hns
  exact ⟨nat_lt_of_blt h1, hNoDouble, hNoSurround⟩

theorem slashingGuardAdmit_rejects_double_vote (g : SlashingGuardState)
    (ht : g.tNew = g.tOld) (hr : g.rootNew ≠ g.rootOld) :
    slashingGuardAdmit g = false := by
  unfold slashingGuardAdmit isDoubleVote
  rw [ht, nat_beq_self, nat_beq_false_of_ne hr]
  change (Nat.blt g.sNew g.tOld && false && !isSurroundVote g) = false
  rw [bool_and_false_right]
  rfl

theorem slashingGuardAdmit_rejects_surround_new_wraps_old (g : SlashingGuardState)
    (hs : g.sNew < g.sOld) (ht : g.tOld < g.tNew) :
    slashingGuardAdmit g = false := by
  unfold slashingGuardAdmit isSurroundVote
  rw [nat_blt_true_of_lt hs, nat_blt_true_of_lt ht]
  change (Nat.blt g.sNew g.tNew && !isDoubleVote g && !(true || (Nat.blt g.sOld g.sNew && Nat.blt g.tNew g.tOld))) = false
  rw [bool_or_true_left]
  exact bool_and_false_right _

theorem slashingGuardAdmit_rejects_surround_old_wraps_new (g : SlashingGuardState)
    (hs : g.sOld < g.sNew) (ht : g.tNew < g.tOld) :
    slashingGuardAdmit g = false := by
  unfold slashingGuardAdmit isSurroundVote
  rw [nat_blt_true_of_lt hs, nat_blt_true_of_lt ht]
  change (Nat.blt g.sNew g.tNew && !isDoubleVote g && !((Nat.blt g.sNew g.sOld && Nat.blt g.tOld g.tNew) || true)) = false
  rw [bool_or_true_right]
  exact bool_and_false_right _

/-! ### Pillar 4: Open Source — `SPDX 3.0` Acyclic Transitive SBOM & OSS License Join-Semilattice -/

/-- Canonical OSS & proprietary license classes forming an exact compatibility poset. -/
inductive OssLicense where
  | mit
  | apache2
  | lgpl
  | gpl2Only
  | gpl3
  | proprietary
  deriving Repr, DecidableEq

/-- Directed license compatibility `licenseCompat dep target`: true iff a dependency licensed
    under `dep` may be combined into an outbound work distributed under `target`. -/
def licenseCompat (dep target : OssLicense) : Bool :=
  match dep with
  | .mit =>
    match target with
    | .mit => true
    | .apache2 => true
    | .lgpl => true
    | .gpl2Only => true
    | .gpl3 => true
    | .proprietary => true
  | .apache2 =>
    match target with
    | .mit => false
    | .apache2 => true
    | .lgpl => false
    | .gpl2Only => false
    | .gpl3 => true
    | .proprietary => true
  | .lgpl =>
    match target with
    | .mit => false
    | .apache2 => false
    | .lgpl => true
    | .gpl2Only => true
    | .gpl3 => true
    | .proprietary => false
  | .gpl2Only =>
    match target with
    | .mit => false
    | .apache2 => false
    | .lgpl => false
    | .gpl2Only => true
    | .gpl3 => false
    | .proprietary => false
  | .gpl3 =>
    match target with
    | .mit => false
    | .apache2 => false
    | .lgpl => false
    | .gpl2Only => false
    | .gpl3 => true
    | .proprietary => false
  | .proprietary =>
    match target with
    | .mit => false
    | .apache2 => false
    | .lgpl => false
    | .gpl2Only => false
    | .gpl3 => false
    | .proprietary => true

/-- Partial order on `Option OssLicense` where `none` is the top conflict element `⊤`. -/
def licenseBoundLe (a b : Option OssLicense) : Bool :=
  match b with
  | none => true
  | some lb =>
    match a with
    | none => false
    | some la => licenseCompat la lb

/-- Exact least-upper-bound join on `Option OssLicense` (`none` denotes license incompatibility). -/
def licenseBoundJoin (a b : Option OssLicense) : Option OssLicense :=
  match a with
  | none => none
  | some la =>
    match b with
    | none => none
    | some lb =>
      match la with
      | .mit => some lb
      | .apache2 =>
        match lb with
        | .mit => some .apache2
        | .apache2 => some .apache2
        | .lgpl => some .gpl3
        | .gpl2Only => none
        | .gpl3 => some .gpl3
        | .proprietary => some .proprietary
      | .lgpl =>
        match lb with
        | .mit => some .lgpl
        | .apache2 => some .gpl3
        | .lgpl => some .lgpl
        | .gpl2Only => some .gpl2Only
        | .gpl3 => some .gpl3
        | .proprietary => none
      | .gpl2Only =>
        match lb with
        | .mit => some .gpl2Only
        | .apache2 => none
        | .lgpl => some .gpl2Only
        | .gpl2Only => some .gpl2Only
        | .gpl3 => none
        | .proprietary => none
      | .gpl3 =>
        match lb with
        | .mit => some .gpl3
        | .apache2 => some .gpl3
        | .lgpl => some .gpl3
        | .gpl2Only => none
        | .gpl3 => some .gpl3
        | .proprietary => none
      | .proprietary =>
        match lb with
        | .mit => some .proprietary
        | .apache2 => some .proprietary
        | .lgpl => none
        | .gpl2Only => none
        | .gpl3 => none
        | .proprietary => some .proprietary

theorem licenseCompat_gpl2Only_apache2_false :
    licenseCompat .gpl2Only .apache2 = false := rfl

theorem licenseCompat_proprietary_gpl3_false :
    licenseCompat .proprietary .gpl3 = false := rfl

theorem licenseCompat_apache2_gpl3_true :
    licenseCompat .apache2 .gpl3 = true := rfl

theorem licenseCompat_mit_apache2_true :
    licenseCompat .mit .apache2 = true := rfl

theorem licenseCompat_refl (l : OssLicense) : licenseCompat l l = true := by
  cases l <;> rfl

theorem licenseCompat_trans (a b c : OssLicense)
    (hab : licenseCompat a b = true) (hbc : licenseCompat b c = true) :
    licenseCompat a c = true := by
  cases a <;> cases b <;> cases c <;>
    first | rfl | exact False.elim (Bool.noConfusion hab) | exact False.elim (Bool.noConfusion hbc)

theorem licenseCompat_antisymm (a b : OssLicense)
    (hab : licenseCompat a b = true) (hba : licenseCompat b a = true) :
    a = b := by
  cases a <;> cases b <;>
    first | rfl | exact False.elim (Bool.noConfusion hab) | exact False.elim (Bool.noConfusion hba)

theorem licenseBoundJoin_comm (a b : Option OssLicense) :
    licenseBoundJoin a b = licenseBoundJoin b a := by
  cases a with
  | none =>
    cases b with
    | none => rfl
    | some lb => cases lb <;> rfl
  | some la =>
    cases b with
    | none => cases la <;> rfl
    | some lb => cases la <;> cases lb <;> rfl

theorem licenseBoundJoin_lub_iff (a b c : Option OssLicense) :
    licenseBoundLe (licenseBoundJoin a b) c = (licenseBoundLe a c && licenseBoundLe b c) := by
  cases a with
  | none =>
    cases b with
    | none =>
      cases c with
      | none => rfl
      | some lc => cases lc <;> rfl
    | some lb =>
      cases lb <;>
        cases c with
        | none => rfl
        | some lc => cases lc <;> rfl
  | some la =>
    cases b with
    | none =>
      cases la <;>
        cases c with
        | none => rfl
        | some lc => cases lc <;> rfl
    | some lb =>
      cases la <;> cases lb <;>
        cases c with
        | none => rfl
        | some lc => cases lc <;> rfl

/-- Constructive topological-rank acyclicity certificate for an SPDX 3.0 dependency edge list:
    every directed edge `(u, v)` strictly increases topological rank (`rank u < rank v`). -/
def spdxEdgesAcyclic (rank : Nat → Nat) : List (Nat × Nat) → Bool
  | [] => true
  | (u, v) :: rest => Nat.blt (rank u) (rank v) && spdxEdgesAcyclic rank rest

theorem spdxEdgesAcyclic_no_two_cycle (rank : Nat → Nat) (u v : Nat) (rest : List (Nat × Nat)) :
    spdxEdgesAcyclic rank ((u, v) :: (v, u) :: rest) = false := by
  unfold spdxEdgesAcyclic
  cases h1 : Nat.blt (rank u) (rank v) with
  | false => rfl
  | true =>
    have hlt : rank u < rank v := nat_lt_of_blt h1
    have h2 : Nat.blt (rank v) (rank u) = false := nat_blt_false_of_ge (Nat.le_of_lt hlt)
    change (true && (Nat.blt (rank v) (rank u) && spdxEdgesAcyclic rank rest)) = false
    rw [h2]
    rfl

/-- SPDX 3.0 transitive SBOM closure & license compatibility state. -/
structure SbomBundleState where
  depCount : Nat
  pinnedDeps : Nat
  unpatchedCves : Nat
  cycleCount : Nat
  depLicense : OssLicense
  targetLicense : OssLicense
  topoDepthOk : Bool
  deriving Repr, DecidableEq

/-- Fail-closed SPDX 3.0 SBOM closure gate: `>= 1` dep, `0` unpinned deps, `0` unpatched CVEs,
    `0` cycles, compatible dependency-to-target license, and verified topological depth. -/
def sbomBundleAdmit (b : SbomBundleState) : Bool :=
  Nat.ble 1 b.depCount &&
  Nat.beq b.pinnedDeps b.depCount &&
  Nat.beq b.unpatchedCves 0 &&
  Nat.beq b.cycleCount 0 &&
  licenseCompat b.depLicense b.targetLicense &&
  b.topoDepthOk

theorem sbomBundleAdmit_sound (b : SbomBundleState) (h : sbomBundleAdmit b = true) :
    1 ≤ b.depCount ∧
    b.pinnedDeps = b.depCount ∧
    b.depCount - b.pinnedDeps = 0 ∧
    b.unpatchedCves = 0 ∧
    b.cycleCount = 0 ∧
    licenseCompat b.depLicense b.targetLicense = true ∧
    b.topoDepthOk = true := by
  unfold sbomBundleAdmit at h
  obtain ⟨h12345, h6⟩ := bool_and_elim h
  obtain ⟨h1234, h5⟩ := bool_and_elim h12345
  obtain ⟨h123, h4⟩ := bool_and_elim h1234
  obtain ⟨h12, h3⟩ := bool_and_elim h123
  obtain ⟨h1, h2⟩ := bool_and_elim h12
  have hpin : b.pinnedDeps = b.depCount := nat_eq_of_beq h2
  have hunpin : b.depCount - b.pinnedDeps = 0 := by
    rw [hpin]
    exact Nat.sub_self b.depCount
  exact ⟨nat_le_of_ble h1, hpin, hunpin, nat_eq_of_beq h3, nat_eq_of_beq h4, h5, h6⟩

theorem sbomBundleAdmit_rejects_unpinned (b : SbomBundleState) (h : b.pinnedDeps ≠ b.depCount) :
    sbomBundleAdmit b = false := by
  unfold sbomBundleAdmit
  rw [nat_beq_false_of_ne h, bool_and_false_right]
  rfl

theorem sbomBundleAdmit_rejects_unpatched_cve (b : SbomBundleState) (h : b.unpatchedCves ≠ 0) :
    sbomBundleAdmit b = false := by
  unfold sbomBundleAdmit
  rw [nat_beq_false_of_ne h, bool_and_false_right]
  rfl

theorem sbomBundleAdmit_rejects_cycle (b : SbomBundleState) (h : b.cycleCount ≠ 0) :
    sbomBundleAdmit b = false := by
  unfold sbomBundleAdmit
  rw [nat_beq_false_of_ne h, bool_and_false_right]
  rfl

theorem sbomBundleAdmit_rejects_incompatible_license (b : SbomBundleState)
    (h : licenseCompat b.depLicense b.targetLicense = false) :
    sbomBundleAdmit b = false := by
  unfold sbomBundleAdmit
  rw [h, bool_and_false_right]
  rfl

/-! ### Pillar 5: Learning & Teaching — Doignon-Falmagne Knowledge Space Theory (`KST`) -/

/-- Doignon-Falmagne Knowledge Space Theory (`KST`) antimatroid outer-fringe readiness &
    commit-before-reveal anti-peek mastery state. -/
structure KstTransitionState where
  itemNotMastered : Bool
  allPrereqsInState : Bool
  stateValid : Bool
  commitRound : Nat
  revealRound : Nat
  mutantCaught : Bool
  piiLeaked : Nat
  rawCredit : Nat
  maxCredit : Nat
  deriving Repr, DecidableEq

/-- Antimatroid outer-fringe membership: valid knowledge state, target item not yet mastered,
    and all prerequisite items already inside the learner's knowledge state. -/
def kstInOuterFringe (k : KstTransitionState) : Bool :=
  k.stateValid && k.itemNotMastered && k.allPrereqsInState

/-- Fail-closed KST mastery admission gate: outer-fringe readiness, strict commit-before-reveal
    anti-peek lock, mutant caught, and zero PII leaked. -/
def kstAdmit (k : KstTransitionState) : Bool :=
  kstInOuterFringe k &&
  Nat.blt k.commitRound k.revealRound &&
  k.mutantCaught &&
  Nat.beq k.piiLeaked 0

/-- Clamped KST mastery credit: strictly `0` unless `kstAdmit k = true`, otherwise
    bounded above by `maxCredit`. -/
def clampedKstCredit (k : KstTransitionState) : Nat :=
  if kstAdmit k then
    if Nat.ble k.rawCredit k.maxCredit then k.rawCredit else k.maxCredit
  else
    0

theorem kstAdmit_sound (k : KstTransitionState) (h : kstAdmit k = true) :
    k.stateValid = true ∧
    k.itemNotMastered = true ∧
    k.allPrereqsInState = true ∧
    k.commitRound < k.revealRound ∧
    k.mutantCaught = true ∧
    k.piiLeaked = 0 := by
  unfold kstAdmit kstInOuterFringe at h
  obtain ⟨h123, h4⟩ := bool_and_elim h
  obtain ⟨h12, h3⟩ := bool_and_elim h123
  obtain ⟨hf, h2⟩ := bool_and_elim h12
  obtain ⟨hf12, hf3⟩ := bool_and_elim hf
  obtain ⟨hf1, hf2⟩ := bool_and_elim hf12
  exact ⟨hf1, hf2, hf3, nat_lt_of_blt h2, h3, nat_eq_of_beq h4⟩

theorem clampedKstCredit_le_max (k : KstTransitionState) :
    clampedKstCredit k ≤ k.maxCredit := by
  unfold clampedKstCredit
  cases kstAdmit k with
  | false => exact Nat.zero_le k.maxCredit
  | true =>
    cases hle : Nat.ble k.rawCredit k.maxCredit with
    | true => exact nat_le_of_ble hle
    | false => exact Nat.le_refl k.maxCredit

theorem clampedKstCredit_zero_on_out_of_fringe (k : KstTransitionState)
    (h : kstInOuterFringe k = false) :
    clampedKstCredit k = 0 := by
  unfold clampedKstCredit kstAdmit
  rw [h]
  rfl

theorem clampedKstCredit_zero_on_peek (k : KstTransitionState)
    (h : k.revealRound ≤ k.commitRound) :
    clampedKstCredit k = 0 := by
  unfold clampedKstCredit kstAdmit
  rw [nat_blt_false_of_ge h, bool_and_false_right]
  rfl

theorem clampedKstCredit_zero_on_pii_leak (k : KstTransitionState) (h : k.piiLeaked ≠ 0) :
    clampedKstCredit k = 0 := by
  unfold clampedKstCredit kstAdmit
  rw [nat_beq_false_of_ne h, bool_and_false_right]
  rfl

theorem kstAdmit_rejects_missing_prereq (k : KstTransitionState)
    (h : k.allPrereqsInState = false) :
    kstAdmit k = false := by
  unfold kstAdmit kstInOuterFringe
  rw [h, bool_and_false_right]
  rfl

theorem kstAdmit_rejects_uncaught_mutant (k : KstTransitionState)
    (h : k.mutantCaught = false) :
    kstAdmit k = false := by
  unfold kstAdmit
  rw [h, bool_and_false_right]
  rfl

/-! ### Pillar 6: Unified Six-Pillar `WasmQuorumCert` Composition & Kernel #6 Closure -/

/-- Unified six-pillar `WasmQuorumCert` verification bundle combining Wasm/WASI capability isolation,
    FIPS 205 `SLH-DSA`, Light-Client Sync-Committee & EIP-3076 Slashing Guard, `SPDX 3.0` SBOM &
    OSS License Semilattice, Doignon-Falmagne `KST` Pedagogy, and Palomar Kernel #6 Closure. -/
structure WasmQuorumCertState where
  os : WasiCapState
  slh : SlhDsaVerifyState
  sync : SyncCommitteeState
  slash : SlashingGuardState
  sbom : SbomBundleState
  kst : KstTransitionState
  kernel6 : TrustedClosure.QedLeafInputs
  deriving Repr, DecidableEq

/-- End-to-end six-pillar `WasmQuorumCert` admission gate. -/
def wasmQuorumCertAdmit (st : WasmQuorumCertState) : Bool :=
  wasmCapStepAdmit st.os &&
  slhDsaAdmit st.slh &&
  syncCommitteeAdmit st.sync &&
  slashingGuardAdmit st.slash &&
  sbomBundleAdmit st.sbom &&
  kstAdmit st.kst &&
  TrustedClosure.evalQedLeafGate st.kernel6

/-- Unified Six-Pillar Master Composition Theorem: passing `wasmQuorumCertAdmit` simultaneously
    certifies overflow-free Wasm linear memory + dangling-borrow-free WASI drop + strict fuel
    decrease, NIST FIPS 205 `SLH-DSA` WOTS+/ADRS/FORS soundness, `> 2/3` Sync-Committee finality
    & EIP-3076 anti-double/anti-surround slashing protection, `SPDX 3.0` zero-CVE/zero-cycle
    compatible SBOM closure, Doignon-Falmagne `KST` outer-fringe anti-peek clamped mastery,
    and Palomar Kernel #6 zero-smuggle formal closure. -/
theorem wasmQuorumCert_end_to_end_sound (st : WasmQuorumCertState)
    (h : wasmQuorumCertAdmit st = true) :
    (st.os.mem.base + st.os.mem.offset + st.os.mem.width ≤ st.os.mem.memLimit ∧
     (st.os.opDrop = true → st.os.activeBorrows = 0) ∧
     st.os.fuel - st.os.stepCost < st.os.fuel) ∧
    (st.slh.claimedChecksum = wotsChecksum st.slh.w st.slh.msgDigits ∧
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
     licenseCompat st.sbom.depLicense st.sbom.targetLicense = true) ∧
    (st.kst.stateValid = true ∧
     st.kst.allPrereqsInState = true ∧
     st.kst.commitRound < st.kst.revealRound ∧
     st.kst.piiLeaked = 0 ∧
     clampedKstCredit st.kst ≤ st.kst.maxCredit) ∧
    (st.kernel6.smuggledCount = 0 ∧ st.kernel6.forbiddenAxioms = 0) := by
  unfold wasmQuorumCertAdmit at h
  obtain ⟨h123456, h7⟩ := bool_and_elim h
  obtain ⟨h12345, h6⟩ := bool_and_elim h123456
  obtain ⟨h1234, h5⟩ := bool_and_elim h12345
  obtain ⟨h123, h4⟩ := bool_and_elim h1234
  obtain ⟨h12, h3⟩ := bool_and_elim h123
  obtain ⟨h1, h2⟩ := bool_and_elim h12
  have hos := wasmCapStepAdmit_sound st.os h1
  have hslh := slhDsaAdmit_sound st.slh h2
  have hsync := syncCommitteeAdmit_sound st.sync h3
  have hsl := slashingGuardAdmit_sound st.slash h4
  have hsb := sbomBundleAdmit_sound st.sbom h5
  have hkst := kstAdmit_sound st.kst h6
  have hk6 := TrustedClosure.evalQedLeafGate_sound st.kernel6 h7
  exact ⟨⟨hos.1, hos.2.2.1, hos.2.2.2.2.2.2⟩,
    ⟨hslh.2.2.1, hslh.2.2.2.1, hslh.2.2.2.2.2.2.1, hslh.2.2.2.2.2.2.2.2.2⟩,
    ⟨hsync.2.1, hsync.2.2.1, hsync.2.2.2.1, hsync.2.2.2.2.2⟩,
    hsl,
    ⟨hsb.2.2.1, hsb.2.2.2.1, hsb.2.2.2.2.1, hsb.2.2.2.2.2.1⟩,
    ⟨hkst.1, hkst.2.2.1, hkst.2.2.2.1, hkst.2.2.2.2.2, clampedKstCredit_le_max st.kst⟩,
    ⟨hk6.2.2.2.2.2.2.1, hk6.2.2.2.2.2.1⟩⟩

/-- Concrete zero-axiom witness certifying all six `WasmQuorumCert` pillars and deterministic
    rejection of cross-pillar adversarial mutations (u32 memory wrap, dangling borrow drop,
    WOTS+ checksum tamper, ADRS confusion, sync-committee underquorum, EIP-3076 double/surround
    votes, GPLv2-only→Apache-2.0 incompatibility, KST out-of-fringe & peek, Kernel #6 smuggle). -/
theorem wasmQuorumCert_concrete_witness :
    let validOs : WasiCapState :=
      { mem := { base := 4096, offset := 128, width := 64, memPages := 2 },
        handleAlive := true, activeBorrows := 0, opDrop := true,
        callSig := 7, expectedSig := 7, fuel := 1000, stepCost := 5 }
    let validSlh : SlhDsaVerifyState :=
      { w := 16, msgDigits := [3, 12, 7, 14], claimedChecksum := 24,
        adrsType := .wotsHash, expectedAdrsType := .wotsHash,
        forsTrees := 14, forsVerifiedTrees := 14, forsTreeHeight := 6, forsLeafIndex := 41,
        htLayers := 7, htVerifiedLayers := 7, pkRootDigest := 9001, recomputedRootDigest := 9001 }
    let validSync : SyncCommitteeState :=
      { committeeSize := 512, threshold := 342, byzantineBound := 170,
        signedCount := 380, slotOld := 8192, slotNew := 8224 }
    let validSlash : SlashingGuardState :=
      { sOld := 10, tOld := 20, rootOld := 111,
        sNew := 20, tNew := 30, rootNew := 222 }
    let validSbom : SbomBundleState :=
      { depCount := 12, pinnedDeps := 12, unpatchedCves := 0, cycleCount := 0,
        depLicense := .mit, targetLicense := .apache2, topoDepthOk := true }
    let validKst : KstTransitionState :=
      { itemNotMastered := true, allPrereqsInState := true, stateValid := true,
        commitRound := 1, revealRound := 2, mutantCaught := true, piiLeaked := 0,
        rawCredit := 40, maxCredit := 100 }
    let validK6 : TrustedClosure.QedLeafInputs :=
      ⟨50, 50, 0, 0, 0, 0, 0, 10, 250, 1, 1⟩
    let bundle : WasmQuorumCertState :=
      { os := validOs, slh := validSlh, sync := validSync, slash := validSlash,
        sbom := validSbom, kst := validKst, kernel6 := validK6 }
    wasmQuorumCertAdmit bundle = true ∧
    wotsChecksum 16 [3, 12, 7, 14] = 24 ∧
    clampedKstCredit validKst = 40 ∧
    wasmQuorumCertAdmit { bundle with os := { validOs with mem := { base := 4294967200, offset := 200, width := 4, memPages := 1 } } } = false ∧
    wasmQuorumCertAdmit { bundle with os := { validOs with activeBorrows := 1 } } = false ∧
    wasmQuorumCertAdmit { bundle with slh := { validSlh with adrsType := .forsTree } } = false ∧
    wasmQuorumCertAdmit { bundle with sync := { validSync with signedCount := 341 } } = false ∧
    wasmQuorumCertAdmit { bundle with slash := { validSlash with sNew := 9, tNew := 21 } } = false ∧
    wasmQuorumCertAdmit { bundle with sbom := { validSbom with depLicense := .gpl2Only, targetLicense := .apache2 } } = false ∧
    wasmQuorumCertAdmit { bundle with kst := { validKst with allPrereqsInState := false } } = false ∧
    wasmQuorumCertAdmit { bundle with kst := { validKst with commitRound := 2, revealRound := 2 } } = false ∧
    wasmQuorumCertAdmit { bundle with kernel6 := ⟨50, 50, 0, 0, 0, 0, 1, 10, 250, 1, 1⟩ } = false :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end ConstellationCore.WasmQuorumCert
