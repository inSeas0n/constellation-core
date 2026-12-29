/-
  ConstellationCore.ProofCarryingExecKernel — Pillar 53: Proof-Carrying Execution Kernel (PCEK)
  Six-Mission Coupled Specification, Soundness, Desirable-Difficulty FSRS, BFT TLog Quorum &
  6/6 Non-Separability Ablation Disproofs.

  Pure-Init Lean 4.37.0 | 0 Mathlib | 0 Classical.choice | 0 Quot.sound | 0 sorryAx | <= {propext}.
  Zero `partial`/`unsafe`/`extern`/`implemented_by`; zero `deriving Repr`/`BEq` on nested
  inductives (100% Palomar Kernel #6 `#trusted_closure` & Kernel #7 `QED_LEAF` clean).

  Dogfoods `CryptoPrim`, `UniversalSixPillarBridge`, `TrustedClosure`, and `RealCodeCvePedagogy`
  so ProofDojo Rust/WASM/C11 runtimes match bit-for-bit across all 6 mission pillars:
    1. OS Sandbox (`OsSandboxState`, `osSandboxAdmit`): `memfd` seal mask `0xF`, 8-bit cap attenuation
    2. Cryptography (`CryptoReceiptState`, `cryptoReceiptAdmit`, `pcekDomainHash`): domain-separated SHA-256
    3. Decentralized C2SP TLog (`TLogQuorumState`, `tlogQuorumAdmit`): `3f+1`/`2f+1` honest quorum overlap
    4. Learning (`LearningMasteryState`, `fsrsNextStabilityBps`, `fsrsLapseStabilityBps`): integer FSRS & DAG
    5. Teaching (`TeachingGateState`, `teachingGateAdmit`, `pcekTeachingCredit`): counterexample-before-proof
    6. Open Source (`OssPalomar7State`, `ossPalomar7Admit`): Palomar 7/7 + Dual-TCB + mutant + 0-dep gate
    7. Coupled Bundle (`PcekBundle`, `pcekBundleAdmit`, `pcekTrustedReleaseAdmit`) + 6/6 ablation disproofs
-/
import ConstellationCore.CryptoPrim
import ConstellationCore.UniversalSixPillarBridge
import ConstellationCore.TrustedClosure
import ConstellationCore.RealCodeCvePedagogy

namespace ConstellationCore.ProofCarryingExecKernel

open ConstellationCore.CryptoPrim
open ConstellationCore.UniversalSixPillarBridge
open ConstellationCore.TrustedClosure
open ConstellationCore.RealCodeCvePedagogy

/-! ### 0. Internal Constructive Boolean, Arithmetic & Bitmask Helpers (Zero `Classical.choice`) -/

private theorem pcek_bool_and_elim {a b : Bool} (h : (a && b) = true) : a = true ∧ b = true := by
  cases a with
  | false => cases h
  | true =>
    cases b with
    | false => cases h
    | true => exact ⟨rfl, rfl⟩

private theorem pcek_bool_and_false_left (b : Bool) : (false && b) = false := rfl

private theorem pcek_bool_and_false_right : ∀ (a : Bool), (a && false) = false
  | true => rfl
  | false => rfl

private theorem pcek_nat_beq_false_of_pos : ∀ (n : Nat), 0 < n → Nat.beq n 0 = false
  | 0, h => nomatch h
  | _ + 1, _ => rfl

private theorem pcek_nat_beq_false_of_ne {a b : Nat} (h : a ≠ b) : Nat.beq a b = false := by
  cases hb : Nat.beq a b with
  | false => rfl
  | true => exact False.elim (h (Nat.eq_of_beq_eq_true hb))

private theorem pcek_nat_ble_false_of_gt {a b : Nat} (h : b < a) : Nat.ble a b = false := by
  cases hb : Nat.ble a b with
  | false => rfl
  | true => exact False.elim (Nat.not_le_of_gt h (Nat.le_of_ble_eq_true hb))

private theorem pcek_nat_blt_false_of_ge {a b : Nat} (h : b ≤ a) : Nat.blt a b = false :=
  pcek_nat_ble_false_of_gt (Nat.lt_succ_of_le h)

private theorem bit_lt_two (n : Nat) : n % 2 = 0 ∨ n % 2 = 1 := by
  have hlt : n % 2 < 2 := Nat.mod_lt n (Nat.succ_pos 1)
  cases hm : n % 2 with
  | zero => exact Or.inl rfl
  | succ k =>
    cases k with
    | zero => exact Or.inr rfl
    | succ m =>
      rw [hm] at hlt
      exact False.elim (Nat.not_lt_zero m (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ hlt)))

private theorem mul2_mod2 (r : Nat) : (2 * r) % 2 = 0 := by
  rw [Nat.mul_comm 2 r]
  exact Nat.mul_mod_left r 2

private theorem mul2_div2 (r : Nat) : (2 * r) / 2 = r := by
  rw [Nat.mul_comm 2 r]
  exact Nat.mul_div_left r (Nat.succ_pos 1)

private theorem one_add_mul2_mod2 (r : Nat) : (1 + 2 * r) % 2 = 1 := by
  rw [Nat.add_mul_mod_self_left]

private theorem one_add_mul2_div2 (r : Nat) : (1 + 2 * r) / 2 = r := by
  rw [Nat.add_mul_div_left 1 r (Nat.succ_pos 1)]
  exact Nat.zero_add r

private theorem andNotBits_andBits_left : ∀ (d a b : Nat), andNotBits d (andBits d a b) a = 0
  | 0, _, _ => rfl
  | d + 1, a, b => by
    unfold andBits andNotBits
    have ih := andNotBits_andBits_left d (a / 2) (b / 2)
    cases bit_lt_two a with
    | inl ha0 =>
      rw [ha0]
      have h0 : 0 * (b % 2) + 2 * andBits d (a / 2) (b / 2) = 2 * andBits d (a / 2) (b / 2) := by
        rw [Nat.zero_mul, Nat.zero_add]
      rw [h0, mul2_mod2, mul2_div2, ih]
    | inr ha1 =>
      rw [ha1]
      cases bit_lt_two b with
      | inl hb0 =>
        rw [hb0]
        have h0 : 1 * 0 + 2 * andBits d (a / 2) (b / 2) = 2 * andBits d (a / 2) (b / 2) := by
          rw [Nat.mul_zero, Nat.zero_add]
        rw [h0, mul2_mod2, mul2_div2, ih]
      | inr hb1 =>
        rw [hb1]
        have h1 : 1 * 1 + 2 * andBits d (a / 2) (b / 2) = 1 + 2 * andBits d (a / 2) (b / 2) := rfl
        rw [h1, one_add_mul2_mod2, one_add_mul2_div2, ih]

private theorem andNotBits_andBits_right : ∀ (d a b : Nat), andNotBits d (andBits d a b) b = 0
  | 0, _, _ => rfl
  | d + 1, a, b => by
    unfold andBits andNotBits
    have ih := andNotBits_andBits_right d (a / 2) (b / 2)
    cases bit_lt_two b with
    | inl hb0 =>
      rw [hb0]
      have h0 : (a % 2) * 0 + 2 * andBits d (a / 2) (b / 2) = 2 * andBits d (a / 2) (b / 2) := by
        rw [Nat.mul_zero, Nat.zero_add]
      rw [h0, mul2_mod2, mul2_div2, ih]
    | inr hb1 =>
      rw [hb1]
      cases bit_lt_two a with
      | inl ha0 =>
        rw [ha0]
        have h0 : 0 * 1 + 2 * andBits d (a / 2) (b / 2) = 2 * andBits d (a / 2) (b / 2) := by
          rw [Nat.zero_mul, Nat.zero_add]
        rw [h0, mul2_mod2, mul2_div2, ih]
      | inr ha1 =>
        rw [ha1]
        have h1 : 1 * 1 + 2 * andBits d (a / 2) (b / 2) = 1 + 2 * andBits d (a / 2) (b / 2) := rfl
        rw [h1, one_add_mul2_mod2, one_add_mul2_div2, ih]

private theorem pcek_list_append_prefix_eq :
    ∀ {t1 t2 m1 m2 : List Nat}, t1.length = t2.length → t1 ++ m1 = t2 ++ m2 → t1 = t2
  | [], [], _, _, _, _ => rfl
  | [], _ :: _, _, _, hlen, _ => by cases hlen
  | _ :: _, [], _, _, hlen, _ => by cases hlen
  | a :: as, b :: bs, m1, m2, hlen, heq => by
    injection heq with hab htail
    injection hlen with hlen'
    have hrest := pcek_list_append_prefix_eq hlen' htail
    rw [hab, hrest]

private theorem pcek_bft_sum_eq (f : Nat) :
    (3 * f + 1) + (f + 1) = (2 * f + 1) + (2 * f + 1) := by
  have h1 : 3 * f + f = 2 * f + 2 * f := by
    have h3 : 3 * f = 2 * f + f := by
      have : (3 : Nat) = 2 + 1 := rfl
      rw [this, Nat.add_mul, Nat.one_mul]
    have h2 : 2 * f = f + f := by
      have : (2 : Nat) = 1 + 1 := rfl
      rw [this, Nat.add_mul, Nat.one_mul]
    rw [h3, Nat.add_assoc, ← h2]
  calc
    (3 * f + 1) + (f + 1) = (3 * f + f) + (1 + 1) := by
      rw [Nat.add_assoc (3 * f) 1 (f + 1), ← Nat.add_assoc 1 f 1, Nat.add_comm 1 f,
          Nat.add_assoc f 1 1, ← Nat.add_assoc (3 * f) f (1 + 1)]
    _ = (2 * f + 2 * f) + (1 + 1) := by rw [h1]
    _ = (2 * f + 1) + (2 * f + 1) := by
      symm
      rw [Nat.add_assoc (2 * f) 1 (2 * f + 1), ← Nat.add_assoc 1 (2 * f) 1,
          Nat.add_comm 1 (2 * f), Nat.add_assoc (2 * f) 1 1,
          ← Nat.add_assoc (2 * f) (2 * f) (1 + 1)]

/-! ### 1. Operating Systems Sandbox (`OsSandboxState`, `osSandboxAdmit`) -/

/-- Required Linux `memfd_create` seal bitmask (`0xF`: `SEAL|SHRINK|GROW|WRITE`). -/
def REQUIRED_SEALS : Nat := 15

/-- OS sandbox execution-kernel attestation state (`memfd` seals, 8-bit cap mask, NNP, seccomp). -/
structure OsSandboxState where
  seals : Nat
  parentCapMask : Nat
  childCapMask : Nat
  requestedCapMask : Nat
  noNewPrivs : Bool
  seccompEnabled : Bool
  deniedSyscallsBlocked : Bool
  sealedWriteDenied : Bool
  deriving DecidableEq

/-- Effective 8-bit attenuated capability mask (`parent &&& child`). -/
def effectiveCapMask (parent child : Nat) : Nat :=
  andBits 8 parent child

/-- Fail-closed OS sandbox admission gate. -/
def osSandboxAdmit (s : OsSandboxState) : Bool :=
  Nat.beq (andBits 4 s.seals 15) 15 &&
  Nat.beq (andNotBits 8 s.requestedCapMask (effectiveCapMask s.parentCapMask s.childCapMask)) 0 &&
  s.noNewPrivs &&
  s.seccompEnabled &&
  s.deniedSyscallsBlocked &&
  s.sealedWriteDenied

/-- Capability attenuation is unconditionally non-amplifying w.r.t. both parent and child masks. -/
theorem osCapAttenuation_non_amplifying (parent child : Nat) :
    andNotBits 8 (effectiveCapMask parent child) parent = 0 ∧
    andNotBits 8 (effectiveCapMask parent child) child = 0 :=
  ⟨andNotBits_andBits_left 8 parent child, andNotBits_andBits_right 8 parent child⟩

/-- Passing `osSandboxAdmit` guarantees complete `0xF` sealing, non-amplifying capabilities,
    no-new-privs, seccomp enforcement, denied syscall blocking, and sealed write rejection. -/
theorem osSandboxAdmit_sound (s : OsSandboxState) (h : osSandboxAdmit s = true) :
    andBits 4 s.seals REQUIRED_SEALS = REQUIRED_SEALS ∧
    andNotBits 8 s.requestedCapMask (effectiveCapMask s.parentCapMask s.childCapMask) = 0 ∧
    andNotBits 8 (effectiveCapMask s.parentCapMask s.childCapMask) s.parentCapMask = 0 ∧
    andNotBits 8 (effectiveCapMask s.parentCapMask s.childCapMask) s.childCapMask = 0 ∧
    s.noNewPrivs = true ∧
    s.seccompEnabled = true ∧
    s.deniedSyscallsBlocked = true ∧
    s.sealedWriteDenied = true := by
  unfold osSandboxAdmit at h
  obtain ⟨h12345, h6⟩ := pcek_bool_and_elim h
  obtain ⟨h1234, h5⟩ := pcek_bool_and_elim h12345
  obtain ⟨h123, h4⟩ := pcek_bool_and_elim h1234
  obtain ⟨h12, h3⟩ := pcek_bool_and_elim h123
  obtain ⟨h1, h2⟩ := pcek_bool_and_elim h12
  have hNA := osCapAttenuation_non_amplifying s.parentCapMask s.childCapMask
  exact ⟨Nat.eq_of_beq_eq_true h1, Nat.eq_of_beq_eq_true h2, hNA.1, hNA.2, h3, h4, h5, h6⟩

/-- Any missing `memfd` seal bit (`andBits 4 s.seals 15 ≠ 15`) unconditionally fails closed. -/
theorem osSandbox_rejects_unsealed (s : OsSandboxState)
    (h : andBits 4 s.seals REQUIRED_SEALS ≠ REQUIRED_SEALS) :
    osSandboxAdmit s = false := by
  unfold REQUIRED_SEALS at h
  unfold osSandboxAdmit
  rw [pcek_nat_beq_false_of_ne h]
  rfl

/-- Any capability escalation bit outside `effectiveCapMask` unconditionally fails closed. -/
theorem osSandbox_rejects_cap_escalation (s : OsSandboxState)
    (h : 0 < andNotBits 8 s.requestedCapMask (effectiveCapMask s.parentCapMask s.childCapMask)) :
    osSandboxAdmit s = false := by
  unfold osSandboxAdmit
  rw [pcek_nat_beq_false_of_pos _ h, pcek_bool_and_false_right]
  rfl

/-- Disabling seccomp unconditionally fails closed. -/
theorem osSandbox_rejects_no_seccomp (s : OsSandboxState) (h : s.seccompEnabled = false) :
    osSandboxAdmit s = false := by
  unfold osSandboxAdmit
  rw [h, pcek_bool_and_false_right]
  rfl

/-! ### 2. Cryptography (`CryptoReceiptState`, `cryptoReceiptAdmit`, Domain-Separated SHA-256) -/

/-- Exact 8-byte ASCII + NUL domain separation tag `"PCEK_V1\0"`. -/
def pcekDomainTag : List Nat := [80, 67, 69, 75, 95, 86, 49, 0]

/-- Domain-separated byte preimage `tag ++ payload`. -/
def domainSeparatedPayload (tag payload : List Nat) : List Nat :=
  tag ++ payload

/-- Executable FIPS 180-4 SHA-256 digest of `pcekDomainTag ++ payload`. -/
def pcekDomainDigest (payload : List Nat) : CryptoPrim.Digest256 :=
  CryptoPrim.sha256Bytes (domainSeparatedPayload pcekDomainTag payload)

/-- Executable 8-word (32-bit BE words) FIPS 180-4 SHA-256 hash of `pcekDomainTag ++ payload`. -/
def pcekDomainHash (payload : List Nat) : List Nat :=
  let d := pcekDomainDigest payload
  [d.h0, d.h1, d.h2, d.h3, d.h4, d.h5, d.h6, d.h7]

/-- Cryptographic receipt attestation state (strict Ed25519 canonicality + domain-bound SHA-256). -/
structure CryptoReceiptState where
  sigLen : Nat
  pubKeyLen : Nat
  domainTagOk : Bool
  sCanonical : Bool
  pointOnCurve : Bool
  cofactorClear : Bool
  ed25519Verified : Bool
  digestMatches : Bool
  deriving DecidableEq

/-- Fail-closed cryptographic receipt admission gate. -/
def cryptoReceiptAdmit (c : CryptoReceiptState) : Bool :=
  Nat.beq c.sigLen 64 &&
  Nat.beq c.pubKeyLen 32 &&
  c.domainTagOk &&
  c.sCanonical &&
  c.pointOnCurve &&
  c.cofactorClear &&
  c.ed25519Verified &&
  c.digestMatches

/-- Distinct equal-length domain tags unconditionally produce disjoint hash preimages. -/
theorem domain_separated_preimage_disjoint {t1 t2 m1 m2 : List Nat}
    (hlen : t1.length = t2.length) (hne : t1 ≠ t2) :
    domainSeparatedPayload t1 m1 ≠ domainSeparatedPayload t2 m2 := by
  intro heq
  exact hne (pcek_list_append_prefix_eq hlen heq)

/-- `pcekDomainHash` always yields an 8-word (256-bit) digest word list. -/
theorem pcekDomainHash_length (payload : List Nat) :
    (pcekDomainHash payload).length = 8 := rfl

/-- Passing `cryptoReceiptAdmit` certifies exact 64-byte signature, 32-byte key, domain tag,
    canonical Ed25519 scalar `s`, on-curve point, cleared cofactor, verified sig & digest match. -/
theorem cryptoReceiptAdmit_sound (c : CryptoReceiptState) (h : cryptoReceiptAdmit c = true) :
    c.sigLen = 64 ∧
    c.pubKeyLen = 32 ∧
    c.domainTagOk = true ∧
    c.sCanonical = true ∧
    c.pointOnCurve = true ∧
    c.cofactorClear = true ∧
    c.ed25519Verified = true ∧
    c.digestMatches = true := by
  unfold cryptoReceiptAdmit at h
  obtain ⟨h1234567, h8⟩ := pcek_bool_and_elim h
  obtain ⟨h123456, h7⟩ := pcek_bool_and_elim h1234567
  obtain ⟨h12345, h6⟩ := pcek_bool_and_elim h123456
  obtain ⟨h1234, h5⟩ := pcek_bool_and_elim h12345
  obtain ⟨h123, h4⟩ := pcek_bool_and_elim h1234
  obtain ⟨h12, h3⟩ := pcek_bool_and_elim h123
  obtain ⟨h1, h2⟩ := pcek_bool_and_elim h12
  exact ⟨Nat.eq_of_beq_eq_true h1, Nat.eq_of_beq_eq_true h2, h3, h4, h5, h6, h7, h8⟩

/-- Non-canonical (malleable) Ed25519 scalar `s` unconditionally fails closed. -/
theorem cryptoReceipt_rejects_malleable_s (c : CryptoReceiptState) (h : c.sCanonical = false) :
    cryptoReceiptAdmit c = false := by
  unfold cryptoReceiptAdmit
  rw [h, pcek_bool_and_false_right]
  rfl

/-- Domain-tag mismatch unconditionally fails closed. -/
theorem cryptoReceipt_rejects_wrong_domain (c : CryptoReceiptState) (h : c.domainTagOk = false) :
    cryptoReceiptAdmit c = false := by
  unfold cryptoReceiptAdmit
  rw [h, pcek_bool_and_false_right]
  rfl

/-- Non-64-byte signature length unconditionally fails closed. -/
theorem cryptoReceipt_rejects_bad_sig_len (c : CryptoReceiptState) (h : c.sigLen ≠ 64) :
    cryptoReceiptAdmit c = false := by
  unfold cryptoReceiptAdmit
  rw [pcek_nat_beq_false_of_ne h]
  rfl

/-! ### 3. Decentralized C2SP TLog & Witness Quorum (`TLogQuorumState`, `tlogQuorumAdmit`) -/

/-- Decentralized C2SP transparency log & Byzantine witness quorum state. -/
structure TLogQuorumState where
  oldTreeSize : Nat
  newTreeSize : Nat
  leafIndex : Nat
  totalWitnesses : Nat
  maxByzantine : Nat
  signedDistinctWitnesses : Nat
  duplicateWitnessCount : Nat
  consistencyProofValid : Bool
  inclusionProofValid : Bool
  merkleLeafTag : Nat
  merkleInnerTag : Nat
  allSigsValid : Bool
  deriving DecidableEq

/-- Fail-closed C2SP TLog & witness quorum admission gate. -/
def tlogQuorumAdmit (t : TLogQuorumState) : Bool :=
  Nat.ble t.oldTreeSize t.newTreeSize &&
  Nat.blt 0 t.newTreeSize &&
  Nat.blt t.leafIndex t.newTreeSize &&
  Nat.ble (3 * t.maxByzantine + 1) t.totalWitnesses &&
  Nat.ble (2 * t.maxByzantine + 1) t.signedDistinctWitnesses &&
  Nat.ble t.signedDistinctWitnesses t.totalWitnesses &&
  Nat.beq t.duplicateWitnessCount 0 &&
  t.consistencyProofValid &&
  t.inclusionProofValid &&
  Nat.beq t.merkleLeafTag merkleLeafPrefix &&
  Nat.beq t.merkleInnerTag merkleInnerPrefix &&
  t.allSigsValid

/-- Constructive BFT pigeonhole overlap: for a tight `n = 3*f + 1` witness committee, any two
    quorums `q1, q2 ≥ 2*f + 1` satisfying inclusion-exclusion `q1 + q2 ≤ n + overlap` intersect
    in at least `f + 1` witnesses (strictly `≥ 1` honest witness). -/
theorem tlog_witness_quorum_honest_overlap (n f q1 q2 overlap : Nat)
    (hn : n = 3 * f + 1)
    (hq1 : 2 * f + 1 ≤ q1)
    (hq2 : 2 * f + 1 ≤ q2)
    (hinc : q1 + q2 ≤ n + overlap) :
    f + 1 ≤ overlap := by
  have hSum : (2 * f + 1) + (2 * f + 1) ≤ q1 + q2 := Nat.add_le_add hq1 hq2
  have hLeft : n + (f + 1) ≤ q1 + q2 := by
    rw [hn, pcek_bft_sum_eq f]
    exact hSum
  have hBoth : n + (f + 1) ≤ n + overlap := Nat.le_trans hLeft hinc
  exact Nat.le_of_add_le_add_left hBoth

/-- General BFT pigeonhole overlap for any `3*f + 1 ≤ n`: any two quorums of size `q1, q2 ≥ n - f`
    satisfying inclusion-exclusion `q1 + q2 ≤ n + overlap` share at least `f + 1` witnesses. -/
theorem tlog_witness_quorum_honest_overlap_general (n f q1 q2 overlap : Nat)
    (hn : 3 * f + 1 ≤ n)
    (hq1 : n - f ≤ q1)
    (hq2 : n - f ≤ q2)
    (hinc : q1 + q2 ≤ n + overlap) :
    f + 1 ≤ overlap := by
  have hfLeN : f ≤ n := by
    have h1 : f ≤ 3 * f := by
      have h3 : 3 * f = f + 2 * f := by
        have : (3 : Nat) = 1 + 2 := rfl
        rw [this, Nat.add_mul, Nat.one_mul]
      rw [h3]
      exact Nat.le_add_right f (2 * f)
    exact Nat.le_trans h1 (Nat.le_trans (Nat.le_succ (3 * f)) hn)
  have hq1' : n ≤ q1 + f := by
    have h := Nat.add_le_add_right hq1 f
    rw [Nat.sub_add_cancel hfLeN] at h
    exact h
  have hq2' : n ≤ q2 + f := by
    have h := Nat.add_le_add_right hq2 f
    rw [Nat.sub_add_cancel hfLeN] at h
    exact h
  have h2n : n + n ≤ (q1 + q2) + (f + f) := by
    have h := Nat.add_le_add hq1' hq2'
    calc
      n + n ≤ (q1 + f) + (q2 + f) := h
      _ = (q1 + q2) + (f + f) := by
        rw [Nat.add_assoc q1 f (q2 + f), ← Nat.add_assoc f q2 f, Nat.add_comm f q2,
            Nat.add_assoc q2 f f, ← Nat.add_assoc q1 q2 (f + f)]
  have hInc2 : (q1 + q2) + (f + f) ≤ (n + overlap) + (f + f) :=
    Nat.add_le_add_right hinc (f + f)
  have hN2 : n + n ≤ n + (overlap + (f + f)) := by
    rw [← Nat.add_assoc n overlap (f + f)]
    exact Nat.le_trans h2n hInc2
  have hNLe : n ≤ overlap + (f + f) := Nat.le_of_add_le_add_left hN2
  have h3f : (f + 1) + (f + f) = 3 * f + 1 := by
    have h3 : 3 * f = f + (f + f) := by
      have : (3 : Nat) = 1 + (1 + 1) := rfl
      rw [this, Nat.add_mul, Nat.add_mul, Nat.one_mul]
    rw [h3, Nat.add_assoc f 1 (f + f), Nat.add_comm 1 (f + f), ← Nat.add_assoc f (f + f) 1]
  have hFin : (f + 1) + (f + f) ≤ overlap + (f + f) := by
    rw [h3f]
    exact Nat.le_trans hn hNLe
  exact Nat.le_of_add_le_add_right hFin

/-- Passing `tlogQuorumAdmit` certifies monotonic tree growth, valid leaf index, BFT witness bounds,
    zero duplicates, valid consistency/inclusion proofs, RFC 6962 `0x00`/`0x01` Merkle separation,
    and valid witness signatures. -/
theorem tlogQuorumAdmit_sound (t : TLogQuorumState) (payload leftHash rightHash : List Nat)
    (h : tlogQuorumAdmit t = true) :
    t.oldTreeSize ≤ t.newTreeSize ∧
    0 < t.newTreeSize ∧
    t.leafIndex < t.newTreeSize ∧
    3 * t.maxByzantine + 1 ≤ t.totalWitnesses ∧
    2 * t.maxByzantine + 1 ≤ t.signedDistinctWitnesses ∧
    t.signedDistinctWitnesses ≤ t.totalWitnesses ∧
    t.duplicateWitnessCount = 0 ∧
    t.consistencyProofValid = true ∧
    t.inclusionProofValid = true ∧
    t.merkleLeafTag = merkleLeafPrefix ∧
    t.merkleInnerTag = merkleInnerPrefix ∧
    merkleLeafPreimage payload ≠ merkleInnerPreimage leftHash rightHash ∧
    t.allSigsValid = true := by
  unfold tlogQuorumAdmit at h
  obtain ⟨h11, h12⟩ := pcek_bool_and_elim h
  obtain ⟨h10, h11'⟩ := pcek_bool_and_elim h11
  obtain ⟨h9, h10'⟩ := pcek_bool_and_elim h10
  obtain ⟨h8, h9'⟩ := pcek_bool_and_elim h9
  obtain ⟨h7, h8'⟩ := pcek_bool_and_elim h8
  obtain ⟨h6, h7'⟩ := pcek_bool_and_elim h7
  obtain ⟨h5, h6'⟩ := pcek_bool_and_elim h6
  obtain ⟨h4, h5'⟩ := pcek_bool_and_elim h5
  obtain ⟨h3, h4'⟩ := pcek_bool_and_elim h4
  obtain ⟨h2, h3'⟩ := pcek_bool_and_elim h3
  obtain ⟨h1, h2'⟩ := pcek_bool_and_elim h2
  exact ⟨Nat.le_of_ble_eq_true h1,
         Nat.le_of_ble_eq_true h2',
         Nat.le_of_ble_eq_true h3',
         Nat.le_of_ble_eq_true h4',
         Nat.le_of_ble_eq_true h5',
         Nat.le_of_ble_eq_true h6',
         Nat.eq_of_beq_eq_true h7',
         h8',
         h9',
         Nat.eq_of_beq_eq_true h10',
         Nat.eq_of_beq_eq_true h11',
         merkle_leaf_inner_preimage_disjoint payload leftHash rightHash,
         h12⟩

/-- Any duplicate witness signature (`0 < duplicateWitnessCount`) unconditionally fails closed. -/
theorem tlog_rejects_duplicate_witness (t : TLogQuorumState) (h : 0 < t.duplicateWitnessCount) :
    tlogQuorumAdmit t = false := by
  unfold tlogQuorumAdmit
  rw [pcek_nat_beq_false_of_pos t.duplicateWitnessCount h, pcek_bool_and_false_right]
  rfl

/-- Any stale tree rollback (`newTreeSize < oldTreeSize`) unconditionally fails closed. -/
theorem tlog_rejects_stale_rollback (t : TLogQuorumState) (h : t.newTreeSize < t.oldTreeSize) :
    tlogQuorumAdmit t = false := by
  unfold tlogQuorumAdmit
  rw [pcek_nat_ble_false_of_gt h]
  rfl

/-- Any witness under-quorum (`signedDistinctWitnesses < 2 * maxByzantine + 1`) fails closed. -/
theorem tlog_rejects_underquorum (t : TLogQuorumState)
    (h : t.signedDistinctWitnesses < 2 * t.maxByzantine + 1) :
    tlogQuorumAdmit t = false := by
  unfold tlogQuorumAdmit
  rw [pcek_nat_ble_false_of_gt h, pcek_bool_and_false_right]
  rfl

/-! ### 4. Learning (`LearningMasteryState`, Exact Integer FSRS Stability & Prerequisite DAG) -/

/-- Maximum FSRS memory stability in basis points (365,000 bps = 365 days). -/
def fsrsMaxStabilityBps : Nat := 365000

/-- Minimum FSRS memory stability in basis points (100 bps = 0.10 days). -/
def fsrsMinStabilityBps : Nat := 100

/-- Exact integer FSRS post-recall stability update clamped to `fsrsMaxStabilityBps`. -/
def fsrsNextStabilityBps (stabBps retBps gainBps : Nat) : Nat :=
  let raw := stabBps + (stabBps * (10000 - retBps) * gainBps) / 100000000 + 1
  if Nat.ble raw fsrsMaxStabilityBps then raw else fsrsMaxStabilityBps

/-- Exact integer FSRS post-lapse stability update floored at `fsrsMinStabilityBps`. -/
def fsrsLapseStabilityBps (stabBps retainBps : Nat) : Nat :=
  let raw := (stabBps * retainBps) / 10000
  if Nat.ble fsrsMinStabilityBps raw then raw else fsrsMinStabilityBps

/-- Learning mastery transition state (16-bit prerequisite DAG + exact integer FSRS stability). -/
structure LearningMasteryState where
  prereqMask : Nat
  masteredMask : Nat
  targetBit : Nat
  stabBeforeBps : Nat
  stabAfterBps : Nat
  retBps : Nat
  gainBps : Nat
  recalled : Bool
  deriving DecidableEq

/-- Fail-closed learning mastery admission gate. -/
def learningMasteryAdmit (l : LearningMasteryState) : Bool :=
  Nat.beq (andNotBits 16 l.prereqMask l.masteredMask) 0 &&
  Nat.blt 0 l.targetBit &&
  Nat.beq (andBits 16 l.targetBit l.masteredMask) 0 &&
  Nat.ble fsrsMinStabilityBps l.stabBeforeBps &&
  Nat.ble l.stabBeforeBps fsrsMaxStabilityBps &&
  Nat.ble l.retBps 10000 &&
  l.recalled &&
  Nat.beq l.stabAfterBps (fsrsNextStabilityBps l.stabBeforeBps l.retBps l.gainBps)

/-- Successful recall never decreases FSRS stability when `stabBps ≤ fsrsMaxStabilityBps`. -/
theorem fsrsNextStabilityBps_ge (stabBps retBps gainBps : Nat)
    (hle : stabBps ≤ fsrsMaxStabilityBps) :
    stabBps ≤ fsrsNextStabilityBps stabBps retBps gainBps := by
  unfold fsrsNextStabilityBps
  dsimp only
  split
  · exact Nat.le_trans (Nat.le_add_right stabBps _) (Nat.le_succ _)
  · exact hle

/-- `fsrsNextStabilityBps` is unconditionally capped by `fsrsMaxStabilityBps`. -/
theorem fsrsNextStabilityBps_le_max (stabBps retBps gainBps : Nat) :
    fsrsNextStabilityBps stabBps retBps gainBps ≤ fsrsMaxStabilityBps := by
  unfold fsrsNextStabilityBps
  dsimp only
  split
  · rename_i h
    exact Nat.le_of_ble_eq_true h
  · exact Nat.le_refl fsrsMaxStabilityBps

/-- FSRS Desirable-Difficulty Monotonicity: recalling at lower retrievability (`r1 ≤ r2 ≤ 10000`)
    yields at least as much next-step stability as recalling at higher retrievability. -/
theorem fsrsNextStabilityBps_desirable_difficulty (s r1 r2 g : Nat)
    (h12 : r1 ≤ r2) (_h2 : r2 ≤ 10000) :
    fsrsNextStabilityBps s r2 g ≤ fsrsNextStabilityBps s r1 g := by
  have hSub : 10000 - r2 ≤ 10000 - r1 := Nat.sub_le_sub_left h12 10000
  have hMul1 : s * (10000 - r2) ≤ s * (10000 - r1) := Nat.mul_le_mul_left s hSub
  have hMul2 : s * (10000 - r2) * g ≤ s * (10000 - r1) * g := Nat.mul_le_mul_right g hMul1
  have hDiv : (s * (10000 - r2) * g) / 100000000 ≤ (s * (10000 - r1) * g) / 100000000 :=
    Nat.div_le_div_right hMul2
  have hRaw :
      s + (s * (10000 - r2) * g) / 100000000 + 1 ≤
      s + (s * (10000 - r1) * g) / 100000000 + 1 :=
    Nat.add_le_add_right (Nat.add_le_add_left hDiv s) 1
  unfold fsrsNextStabilityBps
  dsimp only
  split
  · rename_i h2le
    split
    · exact hRaw
    · exact Nat.le_of_ble_eq_true h2le
  · rename_i h2gt
    split
    · rename_i h1le
      have h2le : Nat.ble (s + (s * (10000 - r2) * g) / 100000000 + 1) fsrsMaxStabilityBps = true :=
        Nat.ble_eq_true_of_le (Nat.le_trans hRaw (Nat.le_of_ble_eq_true h1le))
      exact False.elim (h2gt h2le)
    · exact Nat.le_refl fsrsMaxStabilityBps

/-- FSRS post-lapse stability stays inside `[fsrsMinStabilityBps, stabBps]`. -/
theorem fsrsLapseStabilityBps_bounds (stabBps retainBps : Nat)
    (hmin : fsrsMinStabilityBps ≤ stabBps)
    (hret : retainBps ≤ 10000) :
    fsrsMinStabilityBps ≤ fsrsLapseStabilityBps stabBps retainBps ∧
    fsrsLapseStabilityBps stabBps retainBps ≤ stabBps := by
  have hRawLe : (stabBps * retainBps) / 10000 ≤ stabBps := by
    have hMul : stabBps * retainBps ≤ stabBps * 10000 := Nat.mul_le_mul_left stabBps hret
    have hDiv := Nat.div_le_div_right (c := 10000) hMul
    rw [Nat.mul_div_left stabBps (by decide : 0 < 10000)] at hDiv
    exact hDiv
  unfold fsrsLapseStabilityBps
  dsimp only
  split
  · rename_i hge
    exact ⟨Nat.le_of_ble_eq_true hge, hRawLe⟩
  · exact ⟨Nat.le_refl fsrsMinStabilityBps, hmin⟩

/-- Passing `learningMasteryAdmit` guarantees all prerequisites satisfied, unmastered target bit,
    bounded FSRS stability, recalled status, exact FSRS update, and non-decreasing stability. -/
theorem learningMasteryAdmit_sound (l : LearningMasteryState) (h : learningMasteryAdmit l = true) :
    andNotBits 16 l.prereqMask l.masteredMask = 0 ∧
    0 < l.targetBit ∧
    andBits 16 l.targetBit l.masteredMask = 0 ∧
    fsrsMinStabilityBps ≤ l.stabBeforeBps ∧
    l.stabBeforeBps ≤ fsrsMaxStabilityBps ∧
    l.retBps ≤ 10000 ∧
    l.recalled = true ∧
    l.stabAfterBps = fsrsNextStabilityBps l.stabBeforeBps l.retBps l.gainBps ∧
    l.stabBeforeBps ≤ l.stabAfterBps ∧
    l.stabAfterBps ≤ fsrsMaxStabilityBps := by
  unfold learningMasteryAdmit at h
  obtain ⟨h1234567, h8⟩ := pcek_bool_and_elim h
  obtain ⟨h123456, h7⟩ := pcek_bool_and_elim h1234567
  obtain ⟨h12345, h6⟩ := pcek_bool_and_elim h123456
  obtain ⟨h1234, h5⟩ := pcek_bool_and_elim h12345
  obtain ⟨h123, h4⟩ := pcek_bool_and_elim h1234
  obtain ⟨h12, h3⟩ := pcek_bool_and_elim h123
  obtain ⟨h1, h2⟩ := pcek_bool_and_elim h12
  have hLeMax := Nat.le_of_ble_eq_true h5
  have hEq := Nat.eq_of_beq_eq_true h8
  have hGe : l.stabBeforeBps ≤ l.stabAfterBps := by
    rw [hEq]
    exact fsrsNextStabilityBps_ge l.stabBeforeBps l.retBps l.gainBps hLeMax
  have hCap : l.stabAfterBps ≤ fsrsMaxStabilityBps := by
    rw [hEq]
    exact fsrsNextStabilityBps_le_max l.stabBeforeBps l.retBps l.gainBps
  exact ⟨Nat.eq_of_beq_eq_true h1,
         Nat.le_of_ble_eq_true h2,
         Nat.eq_of_beq_eq_true h3,
         Nat.le_of_ble_eq_true h4,
         hLeMax,
         Nat.le_of_ble_eq_true h6,
         h7,
         hEq,
         hGe,
         hCap⟩

/-- Any unsatisfied prerequisite bit unconditionally fails `learningMasteryAdmit`. -/
theorem learningMastery_rejects_missing_prereq (l : LearningMasteryState)
    (h : 0 < andNotBits 16 l.prereqMask l.masteredMask) :
    learningMasteryAdmit l = false := by
  unfold learningMasteryAdmit
  rw [pcek_nat_beq_false_of_pos _ h]
  rfl

/-- Failed recall (`recalled = false`) unconditionally fails `learningMasteryAdmit`. -/
theorem learningMastery_rejects_unrecalled (l : LearningMasteryState) (h : l.recalled = false) :
    learningMasteryAdmit l = false := by
  unfold learningMasteryAdmit
  rw [h, pcek_bool_and_false_right]
  rfl

/-! ### 5. Teaching (`TeachingGateState`, Counterexample-Before-Proof & Zero-Leakage ZPD) -/

/-- Counterexample-Before-Proof & zero-leakage ZPD teaching gate state. -/
structure TeachingGateState where
  counterexampleTriggered : Bool
  counterexampleWitnessHash : Nat
  counterexampleRound : Nat
  proofCreditRound : Nat
  solutionLeaked : Bool
  hintTier : Nat
  maxHintTier : Nat
  learnerRateBps : Nat
  zpdMinBps : Nat
  zpdMaxBps : Nat
  rawCredit : Nat
  maxCredit : Nat
  deriving DecidableEq

/-- Fail-closed Counterexample-Before-Proof + zero-leakage + ZPD teaching gate. -/
def teachingGateAdmit (t : TeachingGateState) : Bool :=
  t.counterexampleTriggered &&
  Nat.blt 0 t.counterexampleWitnessHash &&
  Nat.blt t.counterexampleRound t.proofCreditRound &&
  (!t.solutionLeaked) &&
  Nat.ble t.hintTier t.maxHintTier &&
  Nat.ble t.zpdMinBps t.learnerRateBps &&
  Nat.ble t.learnerRateBps t.zpdMaxBps &&
  Nat.ble t.zpdMaxBps 10000

/-- Bounded teaching credit: strictly `0` if `teachingGateAdmit` fails, else clamped by `maxCredit`. -/
def pcekTeachingCredit (t : TeachingGateState) : Nat :=
  match teachingGateAdmit t with
  | false => 0
  | true => if Nat.ble t.rawCredit t.maxCredit then t.rawCredit else t.maxCredit

/-- Passing `teachingGateAdmit` certifies triggered counterexample witness, strict temporal order
    `counterexampleRound < proofCreditRound`, zero solution leak, hint budget & ZPD band containment. -/
theorem teachingGateAdmit_sound (t : TeachingGateState) (h : teachingGateAdmit t = true) :
    t.counterexampleTriggered = true ∧
    0 < t.counterexampleWitnessHash ∧
    t.counterexampleRound < t.proofCreditRound ∧
    t.solutionLeaked = false ∧
    t.hintTier ≤ t.maxHintTier ∧
    t.zpdMinBps ≤ t.learnerRateBps ∧
    t.learnerRateBps ≤ t.zpdMaxBps ∧
    t.zpdMaxBps ≤ 10000 := by
  unfold teachingGateAdmit at h
  obtain ⟨h1234567, h8⟩ := pcek_bool_and_elim h
  obtain ⟨h123456, h7⟩ := pcek_bool_and_elim h1234567
  obtain ⟨h12345, h6⟩ := pcek_bool_and_elim h123456
  obtain ⟨h1234, h5⟩ := pcek_bool_and_elim h12345
  obtain ⟨h123, h4⟩ := pcek_bool_and_elim h1234
  obtain ⟨h12, h3⟩ := pcek_bool_and_elim h123
  obtain ⟨h1, h2⟩ := pcek_bool_and_elim h12
  have hNoLeak : t.solutionLeaked = false := by
    cases hl : t.solutionLeaked with
    | false => rfl
    | true => rw [hl] at h4; cases h4
  exact ⟨h1,
         Nat.le_of_ble_eq_true h2,
         Nat.le_of_ble_eq_true h3,
         hNoLeak,
         Nat.le_of_ble_eq_true h5,
         Nat.le_of_ble_eq_true h6,
         Nat.le_of_ble_eq_true h7,
         Nat.le_of_ble_eq_true h8⟩

/-- Skipping the counterexample unconditionally fails `teachingGateAdmit` and zeroes credit. -/
theorem teachingGate_rejects_untriggered_counterexample (t : TeachingGateState)
    (h : t.counterexampleTriggered = false) :
    teachingGateAdmit t = false ∧ pcekTeachingCredit t = 0 := by
  have hgate : teachingGateAdmit t = false := by
    unfold teachingGateAdmit
    rw [h]
    rfl
  refine ⟨hgate, ?_⟩
  unfold pcekTeachingCredit
  rw [hgate]

/-- Claiming proof credit on or before the counterexample round fails gate and zeroes credit. -/
theorem teachingGate_rejects_proof_before_counterexample (t : TeachingGateState)
    (h : t.proofCreditRound ≤ t.counterexampleRound) :
    teachingGateAdmit t = false ∧ pcekTeachingCredit t = 0 := by
  have hgate : teachingGateAdmit t = false := by
    unfold teachingGateAdmit
    rw [pcek_nat_blt_false_of_ge h, pcek_bool_and_false_right]
    rfl
  refine ⟨hgate, ?_⟩
  unfold pcekTeachingCredit
  rw [hgate]

/-- Any solution leak unconditionally fails `teachingGateAdmit` and zeroes credit. -/
theorem teachingGate_rejects_solution_leak (t : TeachingGateState) (h : t.solutionLeaked = true) :
    teachingGateAdmit t = false ∧ pcekTeachingCredit t = 0 := by
  have hgate : teachingGateAdmit t = false := by
    unfold teachingGateAdmit
    rw [h]
    simp only [Bool.not_true, Bool.and_false, Bool.false_and]
  refine ⟨hgate, ?_⟩
  unfold pcekTeachingCredit
  rw [hgate]

/-- Awarded teaching credit is unconditionally bounded above by `t.maxCredit`. -/
theorem pcekTeachingCredit_le_max (t : TeachingGateState) :
    pcekTeachingCredit t ≤ t.maxCredit := by
  unfold pcekTeachingCredit
  cases teachingGateAdmit t with
  | false => exact Nat.zero_le t.maxCredit
  | true =>
    dsimp only
    cases hb : Nat.ble t.rawCredit t.maxCredit with
    | true =>
      simp only [↓reduceIte]
      exact Nat.le_of_ble_eq_true hb
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact Nat.le_refl t.maxCredit

/-! ### 6. Open Source (`OssPalomar7State`, `ossPalomar7Admit`) -/

/-- Open-source Palomar 7/7 + Dual-TCB (`<= 5%`) + 100% mutant-kill + zero-dep release state. -/
structure OssPalomar7State where
  k1To5Passed : Nat
  k6SmuggledCount : Nat
  k7InitHits : Nat
  k7TrustCriticalViolations : Nat
  dualTcbBps : Nat
  mutantsCaught : Nat
  mutantsTotal : Nat
  externalDeps : Nat
  deriving DecidableEq

/-- Fail-closed Open Source Palomar 7/7 admission gate. -/
def ossPalomar7Admit (o : OssPalomar7State) : Bool :=
  Nat.beq o.k1To5Passed 5 &&
  Nat.beq o.k6SmuggledCount 0 &&
  Nat.beq o.k7InitHits 0 &&
  Nat.beq o.k7TrustCriticalViolations 0 &&
  Nat.ble o.dualTcbBps 500 &&
  Nat.blt 0 o.mutantsTotal &&
  Nat.beq o.mutantsCaught o.mutantsTotal &&
  Nat.beq o.externalDeps 0

/-- Passing `ossPalomar7Admit` certifies all 5 core kernels, zero Kernel #6 smuggles, zero
    Kernel #7 pre-import/trust-critical hits, `dualTcbBps ≤ 500`, 100% mutant catch & 0 deps. -/
theorem ossPalomar7Admit_sound (o : OssPalomar7State) (h : ossPalomar7Admit o = true) :
    o.k1To5Passed = 5 ∧
    o.k6SmuggledCount = 0 ∧
    o.k7InitHits = 0 ∧
    o.k7TrustCriticalViolations = 0 ∧
    o.dualTcbBps ≤ 500 ∧
    0 < o.mutantsTotal ∧
    o.mutantsCaught = o.mutantsTotal ∧
    o.externalDeps = 0 := by
  unfold ossPalomar7Admit at h
  obtain ⟨h1234567, h8⟩ := pcek_bool_and_elim h
  obtain ⟨h123456, h7⟩ := pcek_bool_and_elim h1234567
  obtain ⟨h12345, h6⟩ := pcek_bool_and_elim h123456
  obtain ⟨h1234, h5⟩ := pcek_bool_and_elim h12345
  obtain ⟨h123, h4⟩ := pcek_bool_and_elim h1234
  obtain ⟨h12, h3⟩ := pcek_bool_and_elim h123
  obtain ⟨h1, h2⟩ := pcek_bool_and_elim h12
  exact ⟨Nat.eq_of_beq_eq_true h1,
         Nat.eq_of_beq_eq_true h2,
         Nat.eq_of_beq_eq_true h3,
         Nat.eq_of_beq_eq_true h4,
         Nat.le_of_ble_eq_true h5,
         Nat.le_of_ble_eq_true h6,
         Nat.eq_of_beq_eq_true h7,
         Nat.eq_of_beq_eq_true h8⟩

/-- Any Kernel #6 statement-closure smuggle (`0 < k6SmuggledCount`) fails closed. -/
theorem ossPalomar7_rejects_smuggle (o : OssPalomar7State) (h : 0 < o.k6SmuggledCount) :
    ossPalomar7Admit o = false := by
  unfold ossPalomar7Admit
  rw [pcek_nat_beq_false_of_pos o.k6SmuggledCount h, pcek_bool_and_false_right]
  rfl

/-- Any Kernel #7 pre-import initializer hit (`0 < k7InitHits`) fails closed. -/
theorem ossPalomar7_rejects_k7_init (o : OssPalomar7State) (h : 0 < o.k7InitHits) :
    ossPalomar7Admit o = false := by
  unfold ossPalomar7Admit
  rw [pcek_nat_beq_false_of_pos o.k7InitHits h, pcek_bool_and_false_right]
  rfl

/-- Dual-TCB bloat above 5% (`500 < dualTcbBps`) fails closed. -/
theorem ossPalomar7_rejects_tcb_bloat (o : OssPalomar7State) (h : 500 < o.dualTcbBps) :
    ossPalomar7Admit o = false := by
  unfold ossPalomar7Admit
  rw [pcek_nat_ble_false_of_gt h, pcek_bool_and_false_right]
  rfl

/-- Any uncaught mutant (`mutantsCaught ≠ mutantsTotal`) fails closed. -/
theorem ossPalomar7_rejects_uncaught_mutant (o : OssPalomar7State)
    (h : o.mutantsCaught ≠ o.mutantsTotal) :
    ossPalomar7Admit o = false := by
  unfold ossPalomar7Admit
  rw [pcek_nat_beq_false_of_ne h, pcek_bool_and_false_right]
  rfl

/-! ### 7. Coupled Six-Pillar Bundle (`PcekBundle`) & 6/6 Non-Separability Ablation Disproofs -/

/-- Coupled Proof-Carrying Execution Kernel bundle spanning all 6 core mission pillars. -/
structure PcekBundle where
  os : OsSandboxState
  crypto : CryptoReceiptState
  tlog : TLogQuorumState
  learning : LearningMasteryState
  teaching : TeachingGateState
  oss : OssPalomar7State
  deriving DecidableEq

/-- Coupled six-pillar fail-closed admission gate. -/
def pcekBundleAdmit (b : PcekBundle) : Bool :=
  osSandboxAdmit b.os &&
  cryptoReceiptAdmit b.crypto &&
  tlogQuorumAdmit b.tlog &&
  learningMasteryAdmit b.learning &&
  teachingGateAdmit b.teaching &&
  ossPalomar7Admit b.oss

/-- Coupled PCEK bundle + Pillar 24 Kernel #6 (`TrustedClosure.evalQedLeafGate`) release gate. -/
def pcekTrustedReleaseAdmit (b : PcekBundle) (inp : QedLeafInputs) : Bool :=
  pcekBundleAdmit b && evalQedLeafGate inp

/-- Canonical clean PCEK witness bundle inhabiting all 6 mission pillars simultaneously. -/
def canonicalPcekBundle : PcekBundle :=
  { os := ⟨15, 7, 5, 5, true, true, true, true⟩
    crypto := ⟨64, 32, true, true, true, true, true, true⟩
    tlog := ⟨10, 16, 12, 4, 1, 3, 0, true, true, 0, 1, true⟩
    learning := ⟨7, 7, 8, 1200, fsrsNextStabilityBps 1200 7000 18000, 7000, 18000, true⟩
    teaching := ⟨true, 104729, 1, 2, false, 1, 3, 7200, 5000, 8500, 15, 20⟩
    oss := ⟨5, 0, 0, 0, 340, 20, 20, 0⟩ }

/-- Flagship Six-Pillar Soundness: passing `pcekBundleAdmit` jointly certifies OS sealing &
    capability non-amplification, canonical domain-bound Ed25519 receipts, monotonic BFT C2SP
    TLog with RFC 6962 separation, prerequisite-gated non-decreasing FSRS mastery, zero-leakage
    Counterexample-Before-Proof ZPD teaching, and Palomar 7/7 + Dual-TCB + 100% mutant catch. -/
theorem pcekBundleAdmit_sound (b : PcekBundle) (payload leftHash rightHash : List Nat)
    (h : pcekBundleAdmit b = true) :
    (andBits 4 b.os.seals REQUIRED_SEALS = REQUIRED_SEALS ∧
     andNotBits 8 b.os.requestedCapMask (effectiveCapMask b.os.parentCapMask b.os.childCapMask) = 0 ∧
     b.os.noNewPrivs = true ∧ b.os.seccompEnabled = true) ∧
    (b.crypto.sigLen = 64 ∧ b.crypto.pubKeyLen = 32 ∧
     b.crypto.domainTagOk = true ∧ b.crypto.sCanonical = true ∧
     b.crypto.ed25519Verified = true ∧ b.crypto.digestMatches = true) ∧
    (b.tlog.oldTreeSize ≤ b.tlog.newTreeSize ∧
     3 * b.tlog.maxByzantine + 1 ≤ b.tlog.totalWitnesses ∧
     2 * b.tlog.maxByzantine + 1 ≤ b.tlog.signedDistinctWitnesses ∧
     b.tlog.duplicateWitnessCount = 0 ∧
     merkleLeafPreimage payload ≠ merkleInnerPreimage leftHash rightHash) ∧
    (andNotBits 16 b.learning.prereqMask b.learning.masteredMask = 0 ∧
     b.learning.recalled = true ∧
     b.learning.stabBeforeBps ≤ b.learning.stabAfterBps ∧
     b.learning.stabAfterBps ≤ fsrsMaxStabilityBps) ∧
    (b.teaching.counterexampleTriggered = true ∧
     b.teaching.counterexampleRound < b.teaching.proofCreditRound ∧
     b.teaching.solutionLeaked = false ∧
     pcekTeachingCredit b.teaching ≤ b.teaching.maxCredit) ∧
    (b.oss.k1To5Passed = 5 ∧ b.oss.k6SmuggledCount = 0 ∧
     b.oss.k7InitHits = 0 ∧ b.oss.k7TrustCriticalViolations = 0 ∧
     b.oss.dualTcbBps ≤ 500 ∧ b.oss.mutantsCaught = b.oss.mutantsTotal ∧
     b.oss.externalDeps = 0) := by
  unfold pcekBundleAdmit at h
  obtain ⟨h12345, hOss⟩ := pcek_bool_and_elim h
  obtain ⟨h1234, hTeach⟩ := pcek_bool_and_elim h12345
  obtain ⟨h123, hLearn⟩ := pcek_bool_and_elim h1234
  obtain ⟨h12, hTlog⟩ := pcek_bool_and_elim h123
  obtain ⟨hOs, hCry⟩ := pcek_bool_and_elim h12
  have sOs := osSandboxAdmit_sound b.os hOs
  have sCry := cryptoReceiptAdmit_sound b.crypto hCry
  have sTlog := tlogQuorumAdmit_sound b.tlog payload leftHash rightHash hTlog
  have sLearn := learningMasteryAdmit_sound b.learning hLearn
  have sTeach := teachingGateAdmit_sound b.teaching hTeach
  have sOss := ossPalomar7Admit_sound b.oss hOss
  exact ⟨⟨sOs.1, sOs.2.1, sOs.2.2.2.2.1, sOs.2.2.2.2.2.1⟩,
         ⟨sCry.1, sCry.2.1, sCry.2.2.1, sCry.2.2.2.1, sCry.2.2.2.2.2.2.1, sCry.2.2.2.2.2.2.2⟩,
         ⟨sTlog.1, sTlog.2.2.2.1, sTlog.2.2.2.2.1, sTlog.2.2.2.2.2.2.1, sTlog.2.2.2.2.2.2.2.2.2.2.2.1⟩,
         ⟨sLearn.1, sLearn.2.2.2.2.2.2.1, sLearn.2.2.2.2.2.2.2.2.1, sLearn.2.2.2.2.2.2.2.2.2⟩,
         ⟨sTeach.1, sTeach.2.2.1, sTeach.2.2.2.1, pcekTeachingCredit_le_max b.teaching⟩,
         ⟨sOss.1, sOss.2.1, sOss.2.2.1, sOss.2.2.2.1, sOss.2.2.2.2.1, sOss.2.2.2.2.2.2.1, sOss.2.2.2.2.2.2.2⟩⟩

/-- Coupled PCEK + Kernel #6 (`TrustedClosure`) Certified Release Soundness. -/
theorem pcekTrustedReleaseAdmit_sound (b : PcekBundle) (inp : QedLeafInputs)
    (h : pcekTrustedReleaseAdmit b inp = true) :
    pcekBundleAdmit b = true ∧
    1 ≤ inp.targetThms ∧
    inp.checkedThms = inp.targetThms ∧
    inp.missingThms = 0 ∧
    inp.axiomStubs = 0 ∧
    inp.incompleteCount = 0 ∧
    inp.forbiddenAxioms = 0 ∧
    inp.smuggledCount = 0 := by
  unfold pcekTrustedReleaseAdmit at h
  obtain ⟨hB, hQ⟩ := pcek_bool_and_elim h
  have sQ := evalQedLeafGate_sound inp hQ
  exact ⟨hB, sQ.1, sQ.2.1, sQ.2.2.1, sQ.2.2.2.1, sQ.2.2.2.2.1, sQ.2.2.2.2.2.1, sQ.2.2.2.2.2.2.1⟩

/-- Concrete Non-Vacuity Witness: all 6 PCEK pillars simultaneously accept, `pcekBundleAdmit = true`,
    `pcekTeachingCredit = 15`, FSRS stability advances `1200 -> 1849`, and `pcekDomainHash [97,98,99]`
    yields a non-empty 8-word (256-bit) digest. -/
theorem nonvac_pcek_bundle :
    osSandboxAdmit canonicalPcekBundle.os = true ∧
    cryptoReceiptAdmit canonicalPcekBundle.crypto = true ∧
    tlogQuorumAdmit canonicalPcekBundle.tlog = true ∧
    learningMasteryAdmit canonicalPcekBundle.learning = true ∧
    teachingGateAdmit canonicalPcekBundle.teaching = true ∧
    ossPalomar7Admit canonicalPcekBundle.oss = true ∧
    pcekBundleAdmit canonicalPcekBundle = true ∧
    pcekTeachingCredit canonicalPcekBundle.teaching = 15 ∧
    canonicalPcekBundle.learning.stabAfterBps = 1849 ∧
    (pcekDomainHash [97, 98, 99]).length = 8 ∧
    0 < (pcekDomainHash [97, 98, 99]).length :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, Nat.succ_pos 7⟩

/-- Non-Separability Ablation Disproof 1 (OS): dropping `F_SEAL_WRITE` (`seals := 7`) flips
    `pcekBundleAdmit = false` while all 5 remaining pillars stay `true`. -/
theorem ablation_disproof_1_os_unsealed :
    let b := { canonicalPcekBundle with os := { canonicalPcekBundle.os with seals := 7 } }
    pcekBundleAdmit b = false ∧
    osSandboxAdmit b.os = false ∧
    cryptoReceiptAdmit b.crypto = true ∧
    tlogQuorumAdmit b.tlog = true ∧
    learningMasteryAdmit b.learning = true ∧
    teachingGateAdmit b.teaching = true ∧
    ossPalomar7Admit b.oss = true :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Non-Separability Ablation Disproof 2 (Crypto): malleable Ed25519 scalar (`sCanonical := false`)
    flips `pcekBundleAdmit = false` while all 5 remaining pillars stay `true`. -/
theorem ablation_disproof_2_crypto_malleable :
    let b := { canonicalPcekBundle with crypto := { canonicalPcekBundle.crypto with sCanonical := false } }
    pcekBundleAdmit b = false ∧
    osSandboxAdmit b.os = true ∧
    cryptoReceiptAdmit b.crypto = false ∧
    tlogQuorumAdmit b.tlog = true ∧
    learningMasteryAdmit b.learning = true ∧
    teachingGateAdmit b.teaching = true ∧
    ossPalomar7Admit b.oss = true :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Non-Separability Ablation Disproof 3 (Decentralized): duplicate witness signature
    (`duplicateWitnessCount := 1`) flips `pcekBundleAdmit = false` while all 5 remaining pillars stay `true`. -/
theorem ablation_disproof_3_decent_dup_witness :
    let b := { canonicalPcekBundle with tlog := { canonicalPcekBundle.tlog with duplicateWitnessCount := 1 } }
    pcekBundleAdmit b = false ∧
    osSandboxAdmit b.os = true ∧
    cryptoReceiptAdmit b.crypto = true ∧
    tlogQuorumAdmit b.tlog = false ∧
    learningMasteryAdmit b.learning = true ∧
    teachingGateAdmit b.teaching = true ∧
    ossPalomar7Admit b.oss = true :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Non-Separability Ablation Disproof 4 (Learning): missing prerequisite bit (`masteredMask := 3`)
    flips `pcekBundleAdmit = false` while all 5 remaining pillars stay `true`. -/
theorem ablation_disproof_4_learning_missing_prereq :
    let b := { canonicalPcekBundle with learning := { canonicalPcekBundle.learning with masteredMask := 3 } }
    pcekBundleAdmit b = false ∧
    osSandboxAdmit b.os = true ∧
    cryptoReceiptAdmit b.crypto = true ∧
    tlogQuorumAdmit b.tlog = true ∧
    learningMasteryAdmit b.learning = false ∧
    teachingGateAdmit b.teaching = true ∧
    ossPalomar7Admit b.oss = true :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Non-Separability Ablation Disproof 5 (Teaching): skipping counterexample
    (`counterexampleTriggered := false`) flips `pcekBundleAdmit = false` and zeroes credit
    while all 5 remaining pillars stay `true`. -/
theorem ablation_disproof_5_teaching_skip_counterexample :
    let b := { canonicalPcekBundle with teaching := { canonicalPcekBundle.teaching with counterexampleTriggered := false } }
    pcekBundleAdmit b = false ∧
    osSandboxAdmit b.os = true ∧
    cryptoReceiptAdmit b.crypto = true ∧
    tlogQuorumAdmit b.tlog = true ∧
    learningMasteryAdmit b.learning = true ∧
    teachingGateAdmit b.teaching = false ∧
    pcekTeachingCredit b.teaching = 0 ∧
    ossPalomar7Admit b.oss = true :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Non-Separability Ablation Disproof 6 (Open Source): Kernel #6 statement-closure smuggle
    (`k6SmuggledCount := 1`) flips `pcekBundleAdmit = false` while all 5 remaining pillars stay `true`. -/
theorem ablation_disproof_6_oss_k6_smuggle :
    let b := { canonicalPcekBundle with oss := { canonicalPcekBundle.oss with k6SmuggledCount := 1 } }
    pcekBundleAdmit b = false ∧
    osSandboxAdmit b.os = true ∧
    cryptoReceiptAdmit b.crypto = true ∧
    tlogQuorumAdmit b.tlog = true ∧
    learningMasteryAdmit b.learning = true ∧
    teachingGateAdmit b.teaching = true ∧
    ossPalomar7Admit b.oss = false :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end ConstellationCore.ProofCarryingExecKernel
