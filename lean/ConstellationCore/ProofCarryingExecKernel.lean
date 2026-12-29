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

/-! ### 8. Executable F_{2^255-19} Field, Official RFC 8032 Base Point B & 4-Tag Domain Disjointness -/

/-- Ed25519 prime field modulus `p = 2^255 - 19` (RFC 8032 Section 5.1). -/
def P25519 : Nat := 2^255 - 19

/-- Ed25519 prime-order subgroup order `L = 2^252 + 27742317777372353535851937790883648493`. -/
def ED25519_L : Nat := 2^252 + 27742317777372353535851937790883648493

/-- Ed25519 twisted Edwards constant `d = -121665 / 121666 mod p` (RFC 8032 Section 5.1). -/
def ED25519_D : Nat := 37095705934669439343138083508754565189542113879843219016388785533085940283555

/-- Official RFC 8032 Section 5.1 base point `B` x-coordinate. -/
def ED25519_BX : Nat := 15112221349535400772501151409588531511454012693041857206046113283949847762202

/-- Official RFC 8032 Section 5.1 base point `B` y-coordinate (`4/5 mod p`). -/
def ED25519_BY : Nat := 46316835694926478169428394003475163141307993866256225615783033603165251855960

private theorem pcek_p25519_pos : 0 < P25519 := by decide

/-- Executable addition modulo `P25519`. -/
def feAdd (a b : Nat) : Nat := (a + b) % P25519

/-- Executable subtraction modulo `P25519` (underflow-free for all `a b : Nat`). -/
def feSub (a b : Nat) : Nat := (a % P25519 + P25519 - b % P25519) % P25519

/-- Executable multiplication modulo `P25519`. -/
def feMul (a b : Nat) : Nat := (a * b) % P25519

/-- Executable squaring modulo `P25519`. -/
def feSq (a : Nat) : Nat := feMul a a

/-- Executable RFC 8032 twisted Edwards curve equation `-x^2 + y^2 ≡ 1 + d * x^2 * y^2 (mod p)`. -/
def onEd25519Curve (x y : Nat) : Bool :=
  Nat.beq (feSub (feSq y) (feSq x)) (feAdd 1 (feMul ED25519_D (feMul (feSq x) (feSq y))))

/-- Strict canonical RFC 8032 encoding check (`y < P25519` and scalar `s < ED25519_L`). -/
def ed25519StrictAdmit (y s : Nat) : Bool :=
  Nat.blt y P25519 && Nat.blt s ED25519_L

/-- Modular addition in `F_{2^255-19}` is commutative. -/
theorem feAdd_comm (a b : Nat) : feAdd a b = feAdd b a := by
  unfold feAdd
  rw [Nat.add_comm]

/-- Modular multiplication in `F_{2^255-19}` is commutative. -/
theorem feMul_comm (a b : Nat) : feMul a b = feMul b a := by
  unfold feMul
  rw [Nat.mul_comm]

/-- `feAdd` always produces a canonical representative strictly below `P25519`. -/
theorem feAdd_lt_p (a b : Nat) : feAdd a b < P25519 :=
  Nat.mod_lt (a + b) pcek_p25519_pos

/-- `feMul` always produces a canonical representative strictly below `P25519`. -/
theorem feMul_lt_p (a b : Nat) : feMul a b < P25519 :=
  Nat.mod_lt (a * b) pcek_p25519_pos

/-- Kernel-checked defining congruence `121666 * d + 121665 ≡ 0 (mod 2^255 - 19)`. -/
theorem ed25519_d_defining_eq : (121666 * ED25519_D + 121665) % P25519 = 0 := rfl

/-- Official RFC 8032 base point `B = (ED25519_BX, ED25519_BY)` satisfies the twisted Edwards curve equation. -/
theorem ed25519_basepoint_on_curve : onEd25519Curve ED25519_BX ED25519_BY = true := rfl

/-- Twisted Edwards identity point `(0, 1)` satisfies the Ed25519 curve equation. -/
theorem ed25519_identity_on_curve : onEd25519Curve 0 1 = true := rfl

/-- Any malleable Ed25519 scalar `s ≥ ED25519_L` unconditionally fails `ed25519StrictAdmit`. -/
theorem ed25519StrictAdmit_rejects_malleable_s (y s : Nat) (h : ED25519_L ≤ s) :
    ed25519StrictAdmit y s = false := by
  unfold ed25519StrictAdmit
  rw [pcek_nat_blt_false_of_ge h, pcek_bool_and_false_right]

/-- Any non-canonical Ed25519 y-coordinate `y ≥ P25519` unconditionally fails `ed25519StrictAdmit`. -/
theorem ed25519StrictAdmit_rejects_noncanon_y (y s : Nat) (h : P25519 ≤ y) :
    ed25519StrictAdmit y s = false := by
  unfold ed25519StrictAdmit
  rw [pcek_nat_blt_false_of_ge h]
  rfl

/-- Four distinct PCEK single-byte domain tags:
    `0x00` = RFC 6962 leaf, `0x01` = RFC 6962 node, `0x02` = Ed25519 receipt, `0x03` = mastery cert. -/
def pcekDomainTagOf : Fin 4 → Nat
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => 1
  | ⟨2, _⟩ => 2
  | ⟨3, _⟩ => 3

/-- All 4 PCEK domain tags (`0x00`, `0x01`, `0x02`, `0x03`) are pairwise distinct. -/
theorem pcek_four_domain_tags_disjoint (i j : Fin 4) (h : i ≠ j) :
    pcekDomainTagOf i ≠ pcekDomainTagOf j := by
  intro heq
  rcases i with ⟨iv, hi⟩
  rcases j with ⟨jv, hj⟩
  have hiv : iv = jv := by
    match iv, hi, jv, hj with
    | 0, _, 0, _ => rfl
    | 1, _, 1, _ => rfl
    | 2, _, 2, _ => rfl
    | 3, _, 3, _ => rfl
    | 0, _, 1, _ | 0, _, 2, _ | 0, _, 3, _
    | 1, _, 0, _ | 1, _, 2, _ | 1, _, 3, _
    | 2, _, 0, _ | 2, _, 1, _ | 2, _, 3, _
    | 3, _, 0, _ | 3, _, 1, _ | 3, _, 2, _ => cases heq
  exact h (Fin.ext hiv)

/-! ### 9. Real Executable `CryptoPrim.sha256` RFC 6962 `0x00`/`0x01` Merkle Inclusion Proofs -/

/-- Convert one 32-bit word into 4 big-endian bytes. -/
def pcekWord32ToBEBytes (w : Nat) : List Nat :=
  [ (w / 16777216) % 256,
    (w / 65536) % 256,
    (w / 256) % 256,
    w % 256 ]

/-- Convert an 8-word `CryptoPrim.Digest256` into 32 big-endian bytes (`h0..h7`). -/
def digestToBytes (d : CryptoPrim.Digest256) : List Nat :=
  pcekWord32ToBEBytes d.h0 ++ pcekWord32ToBEBytes d.h1 ++
  pcekWord32ToBEBytes d.h2 ++ pcekWord32ToBEBytes d.h3 ++
  pcekWord32ToBEBytes d.h4 ++ pcekWord32ToBEBytes d.h5 ++
  pcekWord32ToBEBytes d.h6 ++ pcekWord32ToBEBytes d.h7

/-- Executable RFC 6962 `0x00` domain-separated SHA-256 Merkle leaf hash (32 bytes). -/
def merkleLeafHash (payload : List Nat) : List Nat :=
  digestToBytes (CryptoPrim.sha256Bytes (0 :: payload))

/-- Executable RFC 6962 `0x01` domain-separated SHA-256 Merkle interior node hash (32 bytes). -/
def merkleNodeHash (left right : List Nat) : List Nat :=
  digestToBytes (CryptoPrim.sha256Bytes (1 :: (left ++ right)))

/-- Constructive structural equality on `List Nat` (`[]` zero-axiom). -/
def pcekNatListEq : List Nat → List Nat → Bool
  | [], ys =>
    match ys with
    | [] => true
    | _ :: _ => false
  | a :: as, ys =>
    match ys with
    | [] => false
    | b :: bs => Nat.beq a b && pcekNatListEq as bs

private theorem pcek_nat_beq_refl : ∀ (n : Nat), Nat.beq n n = true
  | 0 => rfl
  | n + 1 => pcek_nat_beq_refl n

private theorem pcekNatListEq_refl : ∀ (xs : List Nat), pcekNatListEq xs xs = true
  | [] => rfl
  | x :: xs => by
    unfold pcekNatListEq
    dsimp only
    rw [pcek_nat_beq_refl x, pcekNatListEq_refl xs]
    rfl

/-- Walk an RFC 6962 Merkle inclusion path (`step.1 = true` => sibling on left; `false` => sibling on right). -/
def merkleWalk (cur : List Nat) : List (Bool × List Nat) → List Nat
  | [] => cur
  | (isLeft, sibling) :: rest =>
    let next := if isLeft then merkleNodeHash sibling cur else merkleNodeHash cur sibling
    merkleWalk next rest

/-- Executable RFC 6962 Merkle inclusion proof verifier over real `CryptoPrim.sha256Bytes`. -/
def verifyMerkleInclusion (leafPayload : List Nat) (proof : List (Bool × List Nat))
    (root : List Nat) : Bool :=
  pcekNatListEq (merkleWalk (merkleLeafHash leafPayload) proof) root

/-- `merkleLeafHash` always outputs an exact 32-byte (256-bit) digest. -/
theorem merkleLeafHash_length (payload : List Nat) : (merkleLeafHash payload).length = 32 := rfl

/-- `merkleNodeHash` always outputs an exact 32-byte (256-bit) digest. -/
theorem merkleNodeHash_length (left right : List Nat) : (merkleNodeHash left right).length = 32 := rfl

private theorem pcek_sha256_one_block (msg : List Nat) (block0 : List Word32)
    (hlen : (sha256Pad msg).length / 64 = 1)
    (hcons : ∃ b bs, sha256Pad msg = b :: bs)
    (hblk : (takeWordsAux 16 (sha256Pad msg)).1 = block0) :
    sha256Bytes msg = compressBlock sha256IV block0 := by
  dsimp only [sha256Bytes]
  rw [hlen]
  match hcons with
  | ⟨b, bs, heq⟩ =>
    rw [heq] at hblk ⊢
    dsimp only [compressBytesFuel]
    rw [hblk]

private theorem pcek_sha256_two_blocks (msg : List Nat) (block0 block1 : List Word32)
    (rest : List Nat)
    (hlen : (sha256Pad msg).length / 64 = 2)
    (hcons0 : ∃ b bs, sha256Pad msg = b :: bs)
    (ht0 : takeWordsAux 16 (sha256Pad msg) = (block0, rest))
    (hcons1 : ∃ b bs, rest = b :: bs)
    (ht1 : (takeWordsAux 16 rest).1 = block1) :
    sha256Bytes msg = compressBlock (compressBlock sha256IV block0) block1 := by
  dsimp only [sha256Bytes]
  rw [hlen]
  match hcons0 with
  | ⟨b0, bs0, heq0⟩ =>
    rw [heq0] at ht0 ⊢
    dsimp only [compressBytesFuel]
    rw [ht0]
    match hcons1 with
    | ⟨b1, bs1, heq1⟩ =>
      rw [heq1] at ht1 ⊢
      dsimp only [compressBytesFuel]
      rw [ht1]

private def pcekLeaf0Block0 : List Word32 := [
  0x00616263, 0x80000000, 0x00000000, 0x00000000, 0x00000000, 0x00000000, 0x00000000, 0x00000000,
  0x00000000, 0x00000000, 0x00000000, 0x00000000, 0x00000000, 0x00000000, 0x00000000, 0x00000020 ]
private def pcekLeaf0WExt0 : List Word32 := [
  0x11618263, 0x80140000, 0xf179b2fc, 0x80205508, 0xef1db8ff, 0x20055801, 0x6b5bcd23, 0x186a37b7,
  0x1f430e35, 0x4ea528b1, 0x66fc5192, 0x207ae0cb, 0xc2e818b6, 0x97d0b7ad, 0x67ef3aea, 0x10dfd2a4,
  0xeb3ab7dd, 0x85860876, 0x336a8421, 0x941fd958, 0xe9c7bfd6, 0x588c074d, 0x8537cc7e, 0x3159b3f4,
  0xe5c0b367, 0xae0f60eb, 0x75800b24, 0xda7b255c, 0x849ec6e3, 0x29c48db9, 0x1368c611, 0xd948a05e,
  0x94bef72f, 0x241cc295, 0x093aa290, 0x70ee94ec, 0xa9186765, 0x239f9287, 0x20a91de1, 0x00deabf5,
  0xd1c92d61, 0x7c60376b, 0x0543e525, 0x06fd5ae8, 0x8a7b1f37, 0x6265f625, 0x8f334fd4, 0xe15597e6 ]
private def pcekLeaf0States0 : List Digest256 := [
  ⟨0xfc69eab0, 0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0x99294505, 0x510e527f, 0x9b05688c, 0x1f83d9ab⟩,
  ⟨0x0dddd270, 0xfc69eab0, 0x6a09e667, 0xbb67ae85, 0x82ab7d2b, 0x99294505, 0x510e527f, 0x9b05688c⟩,
  ⟨0xd4c0d5bf, 0x0dddd270, 0xfc69eab0, 0x6a09e667, 0x3c1fc78f, 0x82ab7d2b, 0x99294505, 0x510e527f⟩,
  ⟨0xb745ed91, 0xd4c0d5bf, 0x0dddd270, 0xfc69eab0, 0xe8ed950e, 0x3c1fc78f, 0x82ab7d2b, 0x99294505⟩,
  ⟨0x95f47e68, 0xb745ed91, 0xd4c0d5bf, 0x0dddd270, 0xe5ae0bd1, 0xe8ed950e, 0x3c1fc78f, 0x82ab7d2b⟩,
  ⟨0x5d8f496d, 0x95f47e68, 0xb745ed91, 0xd4c0d5bf, 0xcde80bb6, 0xe5ae0bd1, 0xe8ed950e, 0x3c1fc78f⟩,
  ⟨0xc4eaa8d4, 0x5d8f496d, 0x95f47e68, 0xb745ed91, 0xe2b985d3, 0xcde80bb6, 0xe5ae0bd1, 0xe8ed950e⟩,
  ⟨0xb61a9f2a, 0xc4eaa8d4, 0x5d8f496d, 0x95f47e68, 0xba3245dc, 0xe2b985d3, 0xcde80bb6, 0xe5ae0bd1⟩,
  ⟨0x89456e8f, 0xb61a9f2a, 0xc4eaa8d4, 0x5d8f496d, 0x0bffa5c5, 0xba3245dc, 0xe2b985d3, 0xcde80bb6⟩,
  ⟨0x25dbaeae, 0x89456e8f, 0xb61a9f2a, 0xc4eaa8d4, 0x7b8919e0, 0x0bffa5c5, 0xba3245dc, 0xe2b985d3⟩,
  ⟨0x442d2375, 0x25dbaeae, 0x89456e8f, 0xb61a9f2a, 0xd0fe9fba, 0x7b8919e0, 0x0bffa5c5, 0xba3245dc⟩,
  ⟨0xd198219c, 0x442d2375, 0x25dbaeae, 0x89456e8f, 0x8438d573, 0xd0fe9fba, 0x7b8919e0, 0x0bffa5c5⟩,
  ⟨0x94229a14, 0xd198219c, 0x442d2375, 0x25dbaeae, 0x7fc7ed07, 0x8438d573, 0xd0fe9fba, 0x7b8919e0⟩,
  ⟨0x33738164, 0x94229a14, 0xd198219c, 0x442d2375, 0x0562b73d, 0x7fc7ed07, 0x8438d573, 0xd0fe9fba⟩,
  ⟨0xf04fafcc, 0x33738164, 0x94229a14, 0xd198219c, 0xd9516725, 0x0562b73d, 0x7fc7ed07, 0x8438d573⟩,
  ⟨0x7638591d, 0xf04fafcc, 0x33738164, 0x94229a14, 0x1aa19526, 0xd9516725, 0x0562b73d, 0x7fc7ed07⟩,
  ⟨0xe5e89d7c, 0x7638591d, 0xf04fafcc, 0x33738164, 0x938ddbe7, 0x1aa19526, 0xd9516725, 0x0562b73d⟩,
  ⟨0x59aa01ee, 0xe5e89d7c, 0x7638591d, 0xf04fafcc, 0x27cbea6a, 0x938ddbe7, 0x1aa19526, 0xd9516725⟩,
  ⟨0x9d2d88dd, 0x59aa01ee, 0xe5e89d7c, 0x7638591d, 0xe6b52ae0, 0x27cbea6a, 0x938ddbe7, 0x1aa19526⟩,
  ⟨0xf0998109, 0x9d2d88dd, 0x59aa01ee, 0xe5e89d7c, 0xf1a452fb, 0xe6b52ae0, 0x27cbea6a, 0x938ddbe7⟩,
  ⟨0xe62d8987, 0xf0998109, 0x9d2d88dd, 0x59aa01ee, 0xdffee1ea, 0xf1a452fb, 0xe6b52ae0, 0x27cbea6a⟩,
  ⟨0xe4ffd955, 0xe62d8987, 0xf0998109, 0x9d2d88dd, 0x46ea0521, 0xdffee1ea, 0xf1a452fb, 0xe6b52ae0⟩,
  ⟨0x2c94eb0d, 0xe4ffd955, 0xe62d8987, 0xf0998109, 0x980f64ad, 0x46ea0521, 0xdffee1ea, 0xf1a452fb⟩,
  ⟨0x1302377c, 0x2c94eb0d, 0xe4ffd955, 0xe62d8987, 0xddfd84aa, 0x980f64ad, 0x46ea0521, 0xdffee1ea⟩,
  ⟨0xcf1244c5, 0x1302377c, 0x2c94eb0d, 0xe4ffd955, 0xd8aaed6d, 0xddfd84aa, 0x980f64ad, 0x46ea0521⟩,
  ⟨0x9229e6d7, 0xcf1244c5, 0x1302377c, 0x2c94eb0d, 0x4b1d5a40, 0xd8aaed6d, 0xddfd84aa, 0x980f64ad⟩,
  ⟨0x5c2fff5f, 0x9229e6d7, 0xcf1244c5, 0x1302377c, 0x8014cce5, 0x4b1d5a40, 0xd8aaed6d, 0xddfd84aa⟩,
  ⟨0x879ebc9d, 0x5c2fff5f, 0x9229e6d7, 0xcf1244c5, 0x2a68a96a, 0x8014cce5, 0x4b1d5a40, 0xd8aaed6d⟩,
  ⟨0xeb6b2bc6, 0x879ebc9d, 0x5c2fff5f, 0x9229e6d7, 0x24538be0, 0x2a68a96a, 0x8014cce5, 0x4b1d5a40⟩,
  ⟨0x459ceec9, 0xeb6b2bc6, 0x879ebc9d, 0x5c2fff5f, 0xc0548bbc, 0x24538be0, 0x2a68a96a, 0x8014cce5⟩,
  ⟨0xe4587ef1, 0x459ceec9, 0xeb6b2bc6, 0x879ebc9d, 0x24539d40, 0xc0548bbc, 0x24538be0, 0x2a68a96a⟩,
  ⟨0xa5d8fed8, 0xe4587ef1, 0x459ceec9, 0xeb6b2bc6, 0x58bc51c6, 0x24539d40, 0xc0548bbc, 0x24538be0⟩,
  ⟨0xd938625a, 0xa5d8fed8, 0xe4587ef1, 0x459ceec9, 0x22821b61, 0x58bc51c6, 0x24539d40, 0xc0548bbc⟩,
  ⟨0x4cd56c72, 0xd938625a, 0xa5d8fed8, 0xe4587ef1, 0x68082232, 0x22821b61, 0x58bc51c6, 0x24539d40⟩,
  ⟨0xd48a7ed7, 0x4cd56c72, 0xd938625a, 0xa5d8fed8, 0x45f39aea, 0x68082232, 0x22821b61, 0x58bc51c6⟩,
  ⟨0xb6a61394, 0xd48a7ed7, 0x4cd56c72, 0xd938625a, 0x557f3f66, 0x45f39aea, 0x68082232, 0x22821b61⟩,
  ⟨0xa6912b12, 0xb6a61394, 0xd48a7ed7, 0x4cd56c72, 0x8200ab87, 0x557f3f66, 0x45f39aea, 0x68082232⟩,
  ⟨0x57be618f, 0xa6912b12, 0xb6a61394, 0xd48a7ed7, 0x38745d94, 0x8200ab87, 0x557f3f66, 0x45f39aea⟩,
  ⟨0x410aaec1, 0x57be618f, 0xa6912b12, 0xb6a61394, 0x3ecbf134, 0x38745d94, 0x8200ab87, 0x557f3f66⟩,
  ⟨0xb99dba7f, 0x410aaec1, 0x57be618f, 0xa6912b12, 0x1bb5fbaf, 0x3ecbf134, 0x38745d94, 0x8200ab87⟩,
  ⟨0xf5c5bb02, 0xb99dba7f, 0x410aaec1, 0x57be618f, 0xff44deb1, 0x1bb5fbaf, 0x3ecbf134, 0x38745d94⟩,
  ⟨0xc2f4490a, 0xf5c5bb02, 0xb99dba7f, 0x410aaec1, 0xb59a251c, 0xff44deb1, 0x1bb5fbaf, 0x3ecbf134⟩,
  ⟨0x6db4a5fa, 0xc2f4490a, 0xf5c5bb02, 0xb99dba7f, 0x931a6ac6, 0xb59a251c, 0xff44deb1, 0x1bb5fbaf⟩,
  ⟨0xd6c5e709, 0x6db4a5fa, 0xc2f4490a, 0xf5c5bb02, 0x44454b11, 0x931a6ac6, 0xb59a251c, 0xff44deb1⟩,
  ⟨0x2e05dea0, 0xd6c5e709, 0x6db4a5fa, 0xc2f4490a, 0x0272cbe2, 0x44454b11, 0x931a6ac6, 0xb59a251c⟩,
  ⟨0x6ced075a, 0x2e05dea0, 0xd6c5e709, 0x6db4a5fa, 0xd760e17e, 0x0272cbe2, 0x44454b11, 0x931a6ac6⟩,
  ⟨0x86aa18c6, 0x6ced075a, 0x2e05dea0, 0xd6c5e709, 0x6fa3a8ab, 0xd760e17e, 0x0272cbe2, 0x44454b11⟩,
  ⟨0xdd1b66e6, 0x86aa18c6, 0x6ced075a, 0x2e05dea0, 0xb53685b2, 0x6fa3a8ab, 0xd760e17e, 0x0272cbe2⟩,
  ⟨0xba90bb8d, 0xdd1b66e6, 0x86aa18c6, 0x6ced075a, 0x2dffe951, 0xb53685b2, 0x6fa3a8ab, 0xd760e17e⟩,
  ⟨0xa11481f5, 0xba90bb8d, 0xdd1b66e6, 0x86aa18c6, 0x7f3f81fd, 0x2dffe951, 0xb53685b2, 0x6fa3a8ab⟩,
  ⟨0x91fad164, 0xa11481f5, 0xba90bb8d, 0xdd1b66e6, 0x29a447e8, 0x7f3f81fd, 0x2dffe951, 0xb53685b2⟩,
  ⟨0x0d860e7c, 0x91fad164, 0xa11481f5, 0xba90bb8d, 0xf4f139b5, 0x29a447e8, 0x7f3f81fd, 0x2dffe951⟩,
  ⟨0xc0230099, 0x0d860e7c, 0x91fad164, 0xa11481f5, 0x90651b19, 0xf4f139b5, 0x29a447e8, 0x7f3f81fd⟩,
  ⟨0x5dfdd780, 0xc0230099, 0x0d860e7c, 0x91fad164, 0x84abb2bb, 0x90651b19, 0xf4f139b5, 0x29a447e8⟩,
  ⟨0x2ce153c4, 0x5dfdd780, 0xc0230099, 0x0d860e7c, 0x15118317, 0x84abb2bb, 0x90651b19, 0xf4f139b5⟩,
  ⟨0xf612d636, 0x2ce153c4, 0x5dfdd780, 0xc0230099, 0xa6616dea, 0x15118317, 0x84abb2bb, 0x90651b19⟩,
  ⟨0xc722d18b, 0xf612d636, 0x2ce153c4, 0x5dfdd780, 0xc2e81bdd, 0xa6616dea, 0x15118317, 0x84abb2bb⟩,
  ⟨0x66d460da, 0xc722d18b, 0xf612d636, 0x2ce153c4, 0xe7dec26c, 0xc2e81bdd, 0xa6616dea, 0x15118317⟩,
  ⟨0x2861de68, 0x66d460da, 0xc722d18b, 0xf612d636, 0xa04b1a84, 0xe7dec26c, 0xc2e81bdd, 0xa6616dea⟩,
  ⟨0x69299a8f, 0x2861de68, 0x66d460da, 0xc722d18b, 0x7abb0bc6, 0xa04b1a84, 0xe7dec26c, 0xc2e81bdd⟩,
  ⟨0xd0cf4b42, 0x69299a8f, 0x2861de68, 0x66d460da, 0x87352fb8, 0x7abb0bc6, 0xa04b1a84, 0xe7dec26c⟩,
  ⟨0xdc1e698b, 0xd0cf4b42, 0x69299a8f, 0x2861de68, 0x07809032, 0x87352fb8, 0x7abb0bc6, 0xa04b1a84⟩,
  ⟨0x16d8a700, 0xdc1e698b, 0xd0cf4b42, 0x69299a8f, 0xa42be3fc, 0x07809032, 0x87352fb8, 0x7abb0bc6⟩,
  ⟨0xf69587cf, 0x16d8a700, 0xdc1e698b, 0xd0cf4b42, 0x2bb617fe, 0xa42be3fc, 0x07809032, 0x87352fb8⟩ ]
private def pcekLeaf0Out0 : Digest256 := ⟨0x609f6e36, 0xd2405585, 0x188d5cfd, 0x761f407c, 0x7cc46a7d, 0x3f314c88, 0x270469dd, 0xe315fcd1⟩

private def pcekLeaf1Block0 : List Word32 := [
  0x00646566, 0x80000000, 0x00000000, 0x00000000, 0x00000000, 0x00000000, 0x00000000, 0x00000000,
  0x00000000, 0x00000000, 0x00000000, 0x00000000, 0x00000000, 0x00000000, 0x00000000, 0x00000020 ]
private def pcekLeaf1WExt0 : List Word32 := [
  0x11648566, 0x80140000, 0xd21b93bf, 0x80205508, 0xbb9c95aa, 0x20055801, 0xd84eedb8, 0x186d3aba,
  0x2b716495, 0x0c27e834, 0x1ef34197, 0xc4bc2417, 0xe9042878, 0x6f072378, 0xe97e6366, 0x90923e5f,
  0x2c74eba7, 0x78d01241, 0x93ca9067, 0xdc092a6f, 0x95006c0b, 0x8ba849b5, 0xde171f8b, 0xe8ce499b,
  0xa3d639c3, 0x8b3d7c94, 0x1508ca0a, 0x52a362e6, 0x26ce6e2c, 0x727e19d5, 0xefcb58b9, 0x7574c0d6,
  0x089e9d5d, 0xff8ca94d, 0x1217b663, 0xe31123d1, 0x9d872fd3, 0xfcb9e65b, 0x7e6f6cac, 0xde941a68,
  0x669405d5, 0x4fad922c, 0x98ac66a5, 0x328a30aa, 0x06070c77, 0x07430a6d, 0xc88641e7, 0xdcd966ec ]
private def pcekLeaf1States0 : List Digest256 := [
  ⟨0xfc6cedb3, 0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0x992c4808, 0x510e527f, 0x9b05688c, 0x1f83d9ab⟩,
  ⟨0xf4bc164e, 0xfc6cedb3, 0x6a09e667, 0xbb67ae85, 0x158b031f, 0x992c4808, 0x510e527f, 0x9b05688c⟩,
  ⟨0x773649b1, 0xf4bc164e, 0xfc6cedb3, 0x6a09e667, 0x376f762e, 0x158b031f, 0x992c4808, 0x510e527f⟩,
  ⟨0x600cbb14, 0x773649b1, 0xf4bc164e, 0xfc6cedb3, 0x0c7965c6, 0x376f762e, 0x158b031f, 0x992c4808⟩,
  ⟨0xeb399473, 0x600cbb14, 0x773649b1, 0xf4bc164e, 0x811de7f2, 0x0c7965c6, 0x376f762e, 0x158b031f⟩,
  ⟨0x82dcc4ee, 0xeb399473, 0x600cbb14, 0x773649b1, 0x555b4e8f, 0x811de7f2, 0x0c7965c6, 0x376f762e⟩,
  ⟨0xeaee14d9, 0x82dcc4ee, 0xeb399473, 0x600cbb14, 0x8b372c3e, 0x555b4e8f, 0x811de7f2, 0x0c7965c6⟩,
  ⟨0xee418461, 0xeaee14d9, 0x82dcc4ee, 0xeb399473, 0xff29f48d, 0x8b372c3e, 0x555b4e8f, 0x811de7f2⟩,
  ⟨0x60acde41, 0xee418461, 0xeaee14d9, 0x82dcc4ee, 0x028b591e, 0xff29f48d, 0x8b372c3e, 0x555b4e8f⟩,
  ⟨0x15c8dc7f, 0x60acde41, 0xee418461, 0xeaee14d9, 0x945fd5b8, 0x028b591e, 0xff29f48d, 0x8b372c3e⟩,
  ⟨0x00018d6e, 0x15c8dc7f, 0x60acde41, 0xee418461, 0x802b60d8, 0x945fd5b8, 0x028b591e, 0xff29f48d⟩,
  ⟨0x31314863, 0x00018d6e, 0x15c8dc7f, 0x60acde41, 0x31a414fe, 0x802b60d8, 0x945fd5b8, 0x028b591e⟩,
  ⟨0x0a4677f8, 0x31314863, 0x00018d6e, 0x15c8dc7f, 0x0f7d3274, 0x31a414fe, 0x802b60d8, 0x945fd5b8⟩,
  ⟨0x5b197768, 0x0a4677f8, 0x31314863, 0x00018d6e, 0xcc52d699, 0x0f7d3274, 0x31a414fe, 0x802b60d8⟩,
  ⟨0xdac9a3c0, 0x5b197768, 0x0a4677f8, 0x31314863, 0xf7609549, 0xcc52d699, 0x0f7d3274, 0x31a414fe⟩,
  ⟨0x66ccbd49, 0xdac9a3c0, 0x5b197768, 0x0a4677f8, 0x2f78cfee, 0xf7609549, 0xcc52d699, 0x0f7d3274⟩,
  ⟨0xc1d6a619, 0x66ccbd49, 0xdac9a3c0, 0x5b197768, 0xf0462a1d, 0x2f78cfee, 0xf7609549, 0xcc52d699⟩,
  ⟨0x57e0437d, 0xc1d6a619, 0x66ccbd49, 0xdac9a3c0, 0xd6095368, 0xf0462a1d, 0x2f78cfee, 0xf7609549⟩,
  ⟨0xb47da743, 0x57e0437d, 0xc1d6a619, 0x66ccbd49, 0x78634928, 0xd6095368, 0xf0462a1d, 0x2f78cfee⟩,
  ⟨0x5089abb5, 0xb47da743, 0x57e0437d, 0xc1d6a619, 0xbfc1fcb9, 0x78634928, 0xd6095368, 0xf0462a1d⟩,
  ⟨0x675bba07, 0x5089abb5, 0xb47da743, 0x57e0437d, 0xa52280c9, 0xbfc1fcb9, 0x78634928, 0xd6095368⟩,
  ⟨0xc804b905, 0x675bba07, 0x5089abb5, 0xb47da743, 0x448587ba, 0xa52280c9, 0xbfc1fcb9, 0x78634928⟩,
  ⟨0xb212691a, 0xc804b905, 0x675bba07, 0x5089abb5, 0x7dbadc14, 0x448587ba, 0xa52280c9, 0xbfc1fcb9⟩,
  ⟨0xb1c8b45f, 0xb212691a, 0xc804b905, 0x675bba07, 0x724a46f0, 0x7dbadc14, 0x448587ba, 0xa52280c9⟩,
  ⟨0x34a5aae8, 0xb1c8b45f, 0xb212691a, 0xc804b905, 0x7fa1ce3b, 0x724a46f0, 0x7dbadc14, 0x448587ba⟩,
  ⟨0xe2b412ec, 0x34a5aae8, 0xb1c8b45f, 0xb212691a, 0x2d74b452, 0x7fa1ce3b, 0x724a46f0, 0x7dbadc14⟩,
  ⟨0x74acb6f3, 0xe2b412ec, 0x34a5aae8, 0xb1c8b45f, 0xf698ca90, 0x2d74b452, 0x7fa1ce3b, 0x724a46f0⟩,
  ⟨0xce435f44, 0x74acb6f3, 0xe2b412ec, 0x34a5aae8, 0x32fc1bb0, 0xf698ca90, 0x2d74b452, 0x7fa1ce3b⟩,
  ⟨0xe34ef742, 0xce435f44, 0x74acb6f3, 0xe2b412ec, 0x6c84d454, 0x32fc1bb0, 0xf698ca90, 0x2d74b452⟩,
  ⟨0xdd7dd10a, 0xe34ef742, 0xce435f44, 0x74acb6f3, 0xa0c9408a, 0x6c84d454, 0x32fc1bb0, 0xf698ca90⟩,
  ⟨0x10aaf20c, 0xdd7dd10a, 0xe34ef742, 0xce435f44, 0xedba1ce4, 0xa0c9408a, 0x6c84d454, 0x32fc1bb0⟩,
  ⟨0x5b5a6dec, 0x10aaf20c, 0xdd7dd10a, 0xe34ef742, 0x18acd090, 0xedba1ce4, 0xa0c9408a, 0x6c84d454⟩,
  ⟨0xd722abaf, 0x5b5a6dec, 0x10aaf20c, 0xdd7dd10a, 0x50f2c120, 0x18acd090, 0xedba1ce4, 0xa0c9408a⟩,
  ⟨0x56ca2e89, 0xd722abaf, 0x5b5a6dec, 0x10aaf20c, 0xbf046745, 0x50f2c120, 0x18acd090, 0xedba1ce4⟩,
  ⟨0xbc5e88fa, 0x56ca2e89, 0xd722abaf, 0x5b5a6dec, 0x6c7d32b1, 0xbf046745, 0x50f2c120, 0x18acd090⟩,
  ⟨0x9aa663d3, 0xbc5e88fa, 0x56ca2e89, 0xd722abaf, 0x8cd47cd9, 0x6c7d32b1, 0xbf046745, 0x50f2c120⟩,
  ⟨0x2216aa56, 0x9aa663d3, 0xbc5e88fa, 0x56ca2e89, 0xf8b1277d, 0x8cd47cd9, 0x6c7d32b1, 0xbf046745⟩,
  ⟨0xc975ea4d, 0x2216aa56, 0x9aa663d3, 0xbc5e88fa, 0xe58b8b5c, 0xf8b1277d, 0x8cd47cd9, 0x6c7d32b1⟩,
  ⟨0x14ccb4e5, 0xc975ea4d, 0x2216aa56, 0x9aa663d3, 0x4f5a4d6f, 0xe58b8b5c, 0xf8b1277d, 0x8cd47cd9⟩,
  ⟨0x8ccf1d84, 0x14ccb4e5, 0xc975ea4d, 0x2216aa56, 0x5658b803, 0x4f5a4d6f, 0xe58b8b5c, 0xf8b1277d⟩,
  ⟨0xc8c16d8b, 0x8ccf1d84, 0x14ccb4e5, 0xc975ea4d, 0x6aa8a7f2, 0x5658b803, 0x4f5a4d6f, 0xe58b8b5c⟩,
  ⟨0xec97d4d7, 0xc8c16d8b, 0x8ccf1d84, 0x14ccb4e5, 0x8d684f55, 0x6aa8a7f2, 0x5658b803, 0x4f5a4d6f⟩,
  ⟨0x591c2ced, 0xec97d4d7, 0xc8c16d8b, 0x8ccf1d84, 0x9e57b612, 0x8d684f55, 0x6aa8a7f2, 0x5658b803⟩,
  ⟨0x0b75f56a, 0x591c2ced, 0xec97d4d7, 0xc8c16d8b, 0x8e112f61, 0x9e57b612, 0x8d684f55, 0x6aa8a7f2⟩,
  ⟨0x9c901e71, 0x0b75f56a, 0x591c2ced, 0xec97d4d7, 0x1de30835, 0x8e112f61, 0x9e57b612, 0x8d684f55⟩,
  ⟨0x75caba17, 0x9c901e71, 0x0b75f56a, 0x591c2ced, 0x747d2d17, 0x1de30835, 0x8e112f61, 0x9e57b612⟩,
  ⟨0x272e5aea, 0x75caba17, 0x9c901e71, 0x0b75f56a, 0x3b586c5d, 0x747d2d17, 0x1de30835, 0x8e112f61⟩,
  ⟨0xb9e302c4, 0x272e5aea, 0x75caba17, 0x9c901e71, 0xa7ddd667, 0x3b586c5d, 0x747d2d17, 0x1de30835⟩,
  ⟨0x5a5fcb41, 0xb9e302c4, 0x272e5aea, 0x75caba17, 0x0cafb19e, 0xa7ddd667, 0x3b586c5d, 0x747d2d17⟩,
  ⟨0x956a72f0, 0x5a5fcb41, 0xb9e302c4, 0x272e5aea, 0x5c15bd00, 0x0cafb19e, 0xa7ddd667, 0x3b586c5d⟩,
  ⟨0x84ad1a5a, 0x956a72f0, 0x5a5fcb41, 0xb9e302c4, 0xf75a3cca, 0x5c15bd00, 0x0cafb19e, 0xa7ddd667⟩,
  ⟨0x97f8bf0c, 0x84ad1a5a, 0x956a72f0, 0x5a5fcb41, 0xf5d65d94, 0xf75a3cca, 0x5c15bd00, 0x0cafb19e⟩,
  ⟨0xc05cb11c, 0x97f8bf0c, 0x84ad1a5a, 0x956a72f0, 0x456d9fac, 0xf5d65d94, 0xf75a3cca, 0x5c15bd00⟩,
  ⟨0xe0837219, 0xc05cb11c, 0x97f8bf0c, 0x84ad1a5a, 0x26bbcc4a, 0x456d9fac, 0xf5d65d94, 0xf75a3cca⟩,
  ⟨0x490ca0f7, 0xe0837219, 0xc05cb11c, 0x97f8bf0c, 0x27b94916, 0x26bbcc4a, 0x456d9fac, 0xf5d65d94⟩,
  ⟨0xf21ccd50, 0x490ca0f7, 0xe0837219, 0xc05cb11c, 0xe28e1ec3, 0x27b94916, 0x26bbcc4a, 0x456d9fac⟩,
  ⟨0xdd86b98d, 0xf21ccd50, 0x490ca0f7, 0xe0837219, 0x98a0a9de, 0xe28e1ec3, 0x27b94916, 0x26bbcc4a⟩,
  ⟨0x2383a39a, 0xdd86b98d, 0xf21ccd50, 0x490ca0f7, 0x8910f6be, 0x98a0a9de, 0xe28e1ec3, 0x27b94916⟩,
  ⟨0x6391553b, 0x2383a39a, 0xdd86b98d, 0xf21ccd50, 0x1e57b025, 0x8910f6be, 0x98a0a9de, 0xe28e1ec3⟩,
  ⟨0x7d81e811, 0x6391553b, 0x2383a39a, 0xdd86b98d, 0xd7af5f7c, 0x1e57b025, 0x8910f6be, 0x98a0a9de⟩,
  ⟨0x94b8130a, 0x7d81e811, 0x6391553b, 0x2383a39a, 0xf671177f, 0xd7af5f7c, 0x1e57b025, 0x8910f6be⟩,
  ⟨0x8e40b781, 0x94b8130a, 0x7d81e811, 0x6391553b, 0x5efc7eb0, 0xf671177f, 0xd7af5f7c, 0x1e57b025⟩,
  ⟨0x605d30b6, 0x8e40b781, 0x94b8130a, 0x7d81e811, 0x4a2b7914, 0x5efc7eb0, 0xf671177f, 0xd7af5f7c⟩,
  ⟨0xcd4eeb4a, 0x605d30b6, 0x8e40b781, 0x94b8130a, 0x5d120894, 0x4a2b7914, 0x5efc7eb0, 0xf671177f⟩ ]
private def pcekLeaf1Out0 : Digest256 := ⟨0x3758d1b1, 0x1bc4df3b, 0xcaafaaf3, 0x3a080844, 0xae205b13, 0xe530e1a0, 0x7e80585b, 0x5251e498⟩

private def pcekLeafTBlock0 : List Word32 := [
  0x00616264, 0x80000000, 0x00000000, 0x00000000, 0x00000000, 0x00000000, 0x00000000, 0x00000000,
  0x00000000, 0x00000000, 0x00000000, 0x00000000, 0x00000000, 0x00000000, 0x00000000, 0x00000020 ]
private def pcekLeafTWExt0 : List Word32 := [
  0x11618264, 0x80140000, 0xf17ad2fc, 0x80205508, 0x331db826, 0x20055801, 0x6b1b18a3, 0x186a37b8,
  0x6f731e28, 0x4ea7e8b1, 0x6ceb3b98, 0x3c7adfa3, 0x1aa95927, 0x9f45ffa8, 0xe023fc13, 0x5a11a28d,
  0xf2bf7804, 0x2573515e, 0x957a6578, 0x816339a5, 0xa0daa80a, 0x898d0c4a, 0xc52c828e, 0xcd72c495,
  0xf7744207, 0x12affc0d, 0x8decaed6, 0xfa02c7e6, 0xa40565ac, 0x64646598, 0x4536ca13, 0xd99fb99a,
  0x2e7d0175, 0x5a03ed81, 0x45649c2e, 0x5c26ee72, 0xa9f2dacd, 0x9f30baa8, 0x57f327e0, 0x4797f373,
  0x3005f228, 0xf6eeb6fc, 0x94bea0b9, 0x46359039, 0xecc75515, 0xd309f9cb, 0x8dc8b5db, 0x7d5c0f10 ]
private def pcekLeafTStates0 : List Digest256 := [
  ⟨0xfc69eab1, 0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0x99294506, 0x510e527f, 0x9b05688c, 0x1f83d9ab⟩,
  ⟨0xd985d6f1, 0xfc69eab1, 0x6a09e667, 0xbb67ae85, 0x8e4b7dac, 0x99294506, 0x510e527f, 0x9b05688c⟩,
  ⟨0x1aa84475, 0xd985d6f1, 0xfc69eab1, 0x6a09e667, 0x07518d15, 0x8e4b7dac, 0x99294506, 0x510e527f⟩,
  ⟨0xd46578d6, 0x1aa84475, 0xd985d6f1, 0xfc69eab1, 0xa1b28817, 0x07518d15, 0x8e4b7dac, 0x99294506⟩,
  ⟨0x2602f803, 0xd46578d6, 0x1aa84475, 0xd985d6f1, 0x637ae770, 0xa1b28817, 0x07518d15, 0x8e4b7dac⟩,
  ⟨0xb8fc4f88, 0x2602f803, 0xd46578d6, 0x1aa84475, 0x79e82b93, 0x637ae770, 0xa1b28817, 0x07518d15⟩,
  ⟨0x9e527649, 0xb8fc4f88, 0x2602f803, 0xd46578d6, 0x61514b59, 0x79e82b93, 0x637ae770, 0xa1b28817⟩,
  ⟨0xb09a2152, 0x9e527649, 0xb8fc4f88, 0x2602f803, 0x2aabd2a7, 0x61514b59, 0x79e82b93, 0x637ae770⟩,
  ⟨0xd17b544d, 0xb09a2152, 0x9e527649, 0xb8fc4f88, 0x706d9ec1, 0x2aabd2a7, 0x61514b59, 0x79e82b93⟩,
  ⟨0x64821372, 0xd17b544d, 0xb09a2152, 0x9e527649, 0x51c28525, 0x706d9ec1, 0x2aabd2a7, 0x61514b59⟩,
  ⟨0xcc34c336, 0x64821372, 0xd17b544d, 0xb09a2152, 0x6eeebecf, 0x51c28525, 0x706d9ec1, 0x2aabd2a7⟩,
  ⟨0xa16eb2db, 0xcc34c336, 0x64821372, 0xd17b544d, 0x141ef65c, 0x6eeebecf, 0x51c28525, 0x706d9ec1⟩,
  ⟨0x8618e667, 0xa16eb2db, 0xcc34c336, 0x64821372, 0xaf1fddfc, 0x141ef65c, 0x6eeebecf, 0x51c28525⟩,
  ⟨0x0fc80a1a, 0x8618e667, 0xa16eb2db, 0xcc34c336, 0x3ee9a3cf, 0xaf1fddfc, 0x141ef65c, 0x6eeebecf⟩,
  ⟨0xe50aeeca, 0x0fc80a1a, 0x8618e667, 0xa16eb2db, 0x36ecfaac, 0x3ee9a3cf, 0xaf1fddfc, 0x141ef65c⟩,
  ⟨0x948e6ef5, 0xe50aeeca, 0x0fc80a1a, 0x8618e667, 0xca457b15, 0x36ecfaac, 0x3ee9a3cf, 0xaf1fddfc⟩,
  ⟨0xa3f6f50b, 0x948e6ef5, 0xe50aeeca, 0x0fc80a1a, 0x795082fc, 0xca457b15, 0x36ecfaac, 0x3ee9a3cf⟩,
  ⟨0x44d6f6d5, 0xa3f6f50b, 0x948e6ef5, 0xe50aeeca, 0x139b85aa, 0x795082fc, 0xca457b15, 0x36ecfaac⟩,
  ⟨0x2368f380, 0x44d6f6d5, 0xa3f6f50b, 0x948e6ef5, 0xc7581d64, 0x139b85aa, 0x795082fc, 0xca457b15⟩,
  ⟨0x98225161, 0x2368f380, 0x44d6f6d5, 0xa3f6f50b, 0xd1a4a1ab, 0xc7581d64, 0x139b85aa, 0x795082fc⟩,
  ⟨0x4a83a796, 0x98225161, 0x2368f380, 0x44d6f6d5, 0x89d5d5b6, 0xd1a4a1ab, 0xc7581d64, 0x139b85aa⟩,
  ⟨0x766e7b31, 0x4a83a796, 0x98225161, 0x2368f380, 0x109599b4, 0x89d5d5b6, 0xd1a4a1ab, 0xc7581d64⟩,
  ⟨0x95058c16, 0x766e7b31, 0x4a83a796, 0x98225161, 0x204f23ff, 0x109599b4, 0x89d5d5b6, 0xd1a4a1ab⟩,
  ⟨0xb960437f, 0x95058c16, 0x766e7b31, 0x4a83a796, 0x27b5544d, 0x204f23ff, 0x109599b4, 0x89d5d5b6⟩,
  ⟨0x53294504, 0xb960437f, 0x95058c16, 0x766e7b31, 0x73a07c2b, 0x27b5544d, 0x204f23ff, 0x109599b4⟩,
  ⟨0x4f1b9f52, 0x53294504, 0xb960437f, 0x95058c16, 0x9a6bfc26, 0x73a07c2b, 0x27b5544d, 0x204f23ff⟩,
  ⟨0x028a1316, 0x4f1b9f52, 0x53294504, 0xb960437f, 0x353c81a2, 0x9a6bfc26, 0x73a07c2b, 0x27b5544d⟩,
  ⟨0x0c6f1423, 0x028a1316, 0x4f1b9f52, 0x53294504, 0x526577ed, 0x353c81a2, 0x9a6bfc26, 0x73a07c2b⟩,
  ⟨0x540edc12, 0x0c6f1423, 0x028a1316, 0x4f1b9f52, 0xbad9dfc3, 0x526577ed, 0x353c81a2, 0x9a6bfc26⟩,
  ⟨0x142234c3, 0x540edc12, 0x0c6f1423, 0x028a1316, 0x104e61e1, 0xbad9dfc3, 0x526577ed, 0x353c81a2⟩,
  ⟨0x0dd92e0a, 0x142234c3, 0x540edc12, 0x0c6f1423, 0x10720cac, 0x104e61e1, 0xbad9dfc3, 0x526577ed⟩,
  ⟨0x43d9f1bd, 0x0dd92e0a, 0x142234c3, 0x540edc12, 0xa4a0bc62, 0x10720cac, 0x104e61e1, 0xbad9dfc3⟩,
  ⟨0xfd0aa3db, 0x43d9f1bd, 0x0dd92e0a, 0x142234c3, 0x9065b3b3, 0xa4a0bc62, 0x10720cac, 0x104e61e1⟩,
  ⟨0x87e5a747, 0xfd0aa3db, 0x43d9f1bd, 0x0dd92e0a, 0x831c0918, 0x9065b3b3, 0xa4a0bc62, 0x10720cac⟩,
  ⟨0x7bf82238, 0x87e5a747, 0xfd0aa3db, 0x43d9f1bd, 0x74af6380, 0x831c0918, 0x9065b3b3, 0xa4a0bc62⟩,
  ⟨0x0f9456a0, 0x7bf82238, 0x87e5a747, 0xfd0aa3db, 0x63d06e62, 0x74af6380, 0x831c0918, 0x9065b3b3⟩,
  ⟨0x1c7f4c02, 0x0f9456a0, 0x7bf82238, 0x87e5a747, 0x21d5e089, 0x63d06e62, 0x74af6380, 0x831c0918⟩,
  ⟨0x129c2b76, 0x1c7f4c02, 0x0f9456a0, 0x7bf82238, 0x60465412, 0x21d5e089, 0x63d06e62, 0x74af6380⟩,
  ⟨0x96b0c6de, 0x129c2b76, 0x1c7f4c02, 0x0f9456a0, 0x4452547e, 0x60465412, 0x21d5e089, 0x63d06e62⟩,
  ⟨0xec719d09, 0x96b0c6de, 0x129c2b76, 0x1c7f4c02, 0x9505a6e8, 0x4452547e, 0x60465412, 0x21d5e089⟩,
  ⟨0x09b9d4ed, 0xec719d09, 0x96b0c6de, 0x129c2b76, 0x3a616e12, 0x9505a6e8, 0x4452547e, 0x60465412⟩,
  ⟨0xb8450efe, 0x09b9d4ed, 0xec719d09, 0x96b0c6de, 0x3bd9d8d4, 0x3a616e12, 0x9505a6e8, 0x4452547e⟩,
  ⟨0x6fa58ba4, 0xb8450efe, 0x09b9d4ed, 0xec719d09, 0x90053a1f, 0x3bd9d8d4, 0x3a616e12, 0x9505a6e8⟩,
  ⟨0xca8f5573, 0x6fa58ba4, 0xb8450efe, 0x09b9d4ed, 0xbc76d515, 0x90053a1f, 0x3bd9d8d4, 0x3a616e12⟩,
  ⟨0x61a111fe, 0xca8f5573, 0x6fa58ba4, 0xb8450efe, 0x1c6d88e9, 0xbc76d515, 0x90053a1f, 0x3bd9d8d4⟩,
  ⟨0xa25408aa, 0x61a111fe, 0xca8f5573, 0x6fa58ba4, 0x5b1754c1, 0x1c6d88e9, 0xbc76d515, 0x90053a1f⟩,
  ⟨0x3d04e69d, 0xa25408aa, 0x61a111fe, 0xca8f5573, 0x0c42a644, 0x5b1754c1, 0x1c6d88e9, 0xbc76d515⟩,
  ⟨0x41ca8305, 0x3d04e69d, 0xa25408aa, 0x61a111fe, 0x83233246, 0x0c42a644, 0x5b1754c1, 0x1c6d88e9⟩,
  ⟨0x0384bc46, 0x41ca8305, 0x3d04e69d, 0xa25408aa, 0xe18c9025, 0x83233246, 0x0c42a644, 0x5b1754c1⟩,
  ⟨0x27abc6ef, 0x0384bc46, 0x41ca8305, 0x3d04e69d, 0x585afe5a, 0xe18c9025, 0x83233246, 0x0c42a644⟩,
  ⟨0x20818e0e, 0x27abc6ef, 0x0384bc46, 0x41ca8305, 0x08737de9, 0x585afe5a, 0xe18c9025, 0x83233246⟩,
  ⟨0x4082fe30, 0x20818e0e, 0x27abc6ef, 0x0384bc46, 0x606293da, 0x08737de9, 0x585afe5a, 0xe18c9025⟩,
  ⟨0x0b78a961, 0x4082fe30, 0x20818e0e, 0x27abc6ef, 0x041f1ce0, 0x606293da, 0x08737de9, 0x585afe5a⟩,
  ⟨0x4e5a0877, 0x0b78a961, 0x4082fe30, 0x20818e0e, 0x8a112b96, 0x041f1ce0, 0x606293da, 0x08737de9⟩,
  ⟨0x7f4bad13, 0x4e5a0877, 0x0b78a961, 0x4082fe30, 0x5d6564bc, 0x8a112b96, 0x041f1ce0, 0x606293da⟩,
  ⟨0xd5e89d7b, 0x7f4bad13, 0x4e5a0877, 0x0b78a961, 0x2d139554, 0x5d6564bc, 0x8a112b96, 0x041f1ce0⟩,
  ⟨0xc7ccfb7d, 0xd5e89d7b, 0x7f4bad13, 0x4e5a0877, 0xb729b01e, 0x2d139554, 0x5d6564bc, 0x8a112b96⟩,
  ⟨0xc6771c84, 0xc7ccfb7d, 0xd5e89d7b, 0x7f4bad13, 0xa3176fd9, 0xb729b01e, 0x2d139554, 0x5d6564bc⟩,
  ⟨0x0db48625, 0xc6771c84, 0xc7ccfb7d, 0xd5e89d7b, 0xbb49ae3b, 0xa3176fd9, 0xb729b01e, 0x2d139554⟩,
  ⟨0x9cd12e42, 0x0db48625, 0xc6771c84, 0xc7ccfb7d, 0x0a67557d, 0xbb49ae3b, 0xa3176fd9, 0xb729b01e⟩,
  ⟨0x66b2588e, 0x9cd12e42, 0x0db48625, 0xc6771c84, 0x0ff09e9d, 0x0a67557d, 0xbb49ae3b, 0xa3176fd9⟩,
  ⟨0xd61a25ed, 0x66b2588e, 0x9cd12e42, 0x0db48625, 0xfb239a40, 0x0ff09e9d, 0x0a67557d, 0xbb49ae3b⟩,
  ⟨0xf6c16d71, 0xd61a25ed, 0x66b2588e, 0x9cd12e42, 0xfb6437d6, 0xfb239a40, 0x0ff09e9d, 0x0a67557d⟩,
  ⟨0x6b2b2765, 0xf6c16d71, 0xd61a25ed, 0x66b2588e, 0xfddfbd2e, 0xfb6437d6, 0xfb239a40, 0x0ff09e9d⟩ ]
private def pcekLeafTOut0 : Digest256 := ⟨0xd5350dcc, 0xb2291bf6, 0x1289195f, 0x0c024dc8, 0x4eee0fad, 0x9669a062, 0x1aa773eb, 0x6bd16bb6⟩

private def pcekRootBlock0 : List Word32 := [
  0x01609f6e, 0x36d24055, 0x85188d5c, 0xfd761f40, 0x7c7cc46a, 0x7d3f314c, 0x88270469, 0xdde315fc,
  0xd13758d1, 0xb11bc4df, 0x3bcaafaa, 0xf33a0808, 0x44ae205b, 0x13e530e1, 0xa07e8058, 0x5b5251e4 ]
private def pcekRootWExt0 : List Word32 := [
  0x7f2e611b, 0x6073644d, 0x8e87c1d9, 0x0b493ea3, 0x0464d3b2, 0xd953b4b2, 0xfea045c3, 0x79bbcc6b,
  0xb4878907, 0xd82e9229, 0x0a25055d, 0xc91101d0, 0xcc6caaa8, 0xb8beb5a2, 0x3212a99f, 0x3d824efa,
  0xa92bc182, 0x2c0137a5, 0xf94b8664, 0xe54befe0, 0x0498a26c, 0x1ef552e3, 0xac7c0a2f, 0x21c9f2f0,
  0x5141f6c9, 0x92b02756, 0xaddef8af, 0x47ce5a5e, 0x8dd95865, 0xddf1953d, 0x3b6f5fb2, 0x66e9f4df,
  0x822ed980, 0xd610efba, 0x1f868f17, 0xcd462265, 0x0a544c7d, 0x780e5366, 0x5be0564a, 0x6cf3a666,
  0xfff44524, 0x4ee7070e, 0x480ffe35, 0x4251f913, 0x0c0061b5, 0xb2850435, 0xb4796278, 0x30b0ae5e ]
private def pcekRootStates0 : List Digest256 := [
  ⟨0xfd6927bb, 0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0x9a288210, 0x510e527f, 0x9b05688c, 0x1f83d9ab⟩,
  ⟨0x4e5aac7b, 0xfd6927bb, 0x6a09e667, 0xbb67ae85, 0x2944abf4, 0x9a288210, 0x510e527f, 0x9b05688c⟩,
  ⟨0x83a65f6d, 0x4e5aac7b, 0xfd6927bb, 0x6a09e667, 0xf5c73285, 0x2944abf4, 0x9a288210, 0x510e527f⟩,
  ⟨0xdafa4330, 0x83a65f6d, 0x4e5aac7b, 0xfd6927bb, 0x72a1bd35, 0xf5c73285, 0x2944abf4, 0x9a288210⟩,
  ⟨0x7eaa5802, 0xdafa4330, 0x83a65f6d, 0x4e5aac7b, 0xeae4abcf, 0x72a1bd35, 0xf5c73285, 0x2944abf4⟩,
  ⟨0x7d9f97cd, 0x7eaa5802, 0xdafa4330, 0x83a65f6d, 0xfa767e80, 0xeae4abcf, 0x72a1bd35, 0xf5c73285⟩,
  ⟨0x01eacc88, 0x7d9f97cd, 0x7eaa5802, 0xdafa4330, 0x67839bfc, 0xfa767e80, 0xeae4abcf, 0x72a1bd35⟩,
  ⟨0x8299e5b3, 0x01eacc88, 0x7d9f97cd, 0x7eaa5802, 0x10e0afe8, 0x67839bfc, 0xfa767e80, 0xeae4abcf⟩,
  ⟨0x58195ef4, 0x8299e5b3, 0x01eacc88, 0x7d9f97cd, 0x2a7b4dc4, 0x10e0afe8, 0x67839bfc, 0xfa767e80⟩,
  ⟨0x1ef9916a, 0x58195ef4, 0x8299e5b3, 0x01eacc88, 0x17201670, 0x2a7b4dc4, 0x10e0afe8, 0x67839bfc⟩,
  ⟨0x6dfaed5b, 0x1ef9916a, 0x58195ef4, 0x8299e5b3, 0x6aa0a804, 0x17201670, 0x2a7b4dc4, 0x10e0afe8⟩,
  ⟨0x5420e6a3, 0x6dfaed5b, 0x1ef9916a, 0x58195ef4, 0x1fb035a6, 0x6aa0a804, 0x17201670, 0x2a7b4dc4⟩,
  ⟨0xa1b0cf30, 0x5420e6a3, 0x6dfaed5b, 0x1ef9916a, 0x394932ba, 0x1fb035a6, 0x6aa0a804, 0x17201670⟩,
  ⟨0x1b46eee4, 0xa1b0cf30, 0x5420e6a3, 0x6dfaed5b, 0x41b9944f, 0x394932ba, 0x1fb035a6, 0x6aa0a804⟩,
  ⟨0xa99537f3, 0x1b46eee4, 0xa1b0cf30, 0x5420e6a3, 0x9c2444cb, 0x41b9944f, 0x394932ba, 0x1fb035a6⟩,
  ⟨0xade5dfb1, 0xa99537f3, 0x1b46eee4, 0xa1b0cf30, 0x574a0671, 0x9c2444cb, 0x41b9944f, 0x394932ba⟩,
  ⟨0x0b8a6a3d, 0xade5dfb1, 0xa99537f3, 0x1b46eee4, 0x01ea5b07, 0x574a0671, 0x9c2444cb, 0x41b9944f⟩,
  ⟨0x9d2b1135, 0x0b8a6a3d, 0xade5dfb1, 0xa99537f3, 0xd44a4d76, 0x01ea5b07, 0x574a0671, 0x9c2444cb⟩,
  ⟨0x5eb3611d, 0x9d2b1135, 0x0b8a6a3d, 0xade5dfb1, 0x37fa427a, 0xd44a4d76, 0x01ea5b07, 0x574a0671⟩,
  ⟨0xa8102594, 0x5eb3611d, 0x9d2b1135, 0x0b8a6a3d, 0xa3884b62, 0x37fa427a, 0xd44a4d76, 0x01ea5b07⟩,
  ⟨0xb16cbf6c, 0xa8102594, 0x5eb3611d, 0x9d2b1135, 0xda8ced50, 0xa3884b62, 0x37fa427a, 0xd44a4d76⟩,
  ⟨0x6d07d818, 0xb16cbf6c, 0xa8102594, 0x5eb3611d, 0xec3fadb6, 0xda8ced50, 0xa3884b62, 0x37fa427a⟩,
  ⟨0x3f7b8046, 0x6d07d818, 0xb16cbf6c, 0xa8102594, 0x304724bb, 0xec3fadb6, 0xda8ced50, 0xa3884b62⟩,
  ⟨0x78607403, 0x3f7b8046, 0x6d07d818, 0xb16cbf6c, 0x7f12fe1b, 0x304724bb, 0xec3fadb6, 0xda8ced50⟩,
  ⟨0x7ca63564, 0x78607403, 0x3f7b8046, 0x6d07d818, 0xb0db50ec, 0x7f12fe1b, 0x304724bb, 0xec3fadb6⟩,
  ⟨0x08f5a8b8, 0x7ca63564, 0x78607403, 0x3f7b8046, 0xccbb52f0, 0xb0db50ec, 0x7f12fe1b, 0x304724bb⟩,
  ⟨0x68d152d2, 0x08f5a8b8, 0x7ca63564, 0x78607403, 0x9e08d158, 0xccbb52f0, 0xb0db50ec, 0x7f12fe1b⟩,
  ⟨0xb43dab43, 0x68d152d2, 0x08f5a8b8, 0x7ca63564, 0x79bc92b9, 0x9e08d158, 0xccbb52f0, 0xb0db50ec⟩,
  ⟨0xb769e202, 0xb43dab43, 0x68d152d2, 0x08f5a8b8, 0xc95aa6a7, 0x79bc92b9, 0x9e08d158, 0xccbb52f0⟩,
  ⟨0x6f8b2b50, 0xb769e202, 0xb43dab43, 0x68d152d2, 0xa9bf28b4, 0xc95aa6a7, 0x79bc92b9, 0x9e08d158⟩,
  ⟨0xf09ec47d, 0x6f8b2b50, 0xb769e202, 0xb43dab43, 0x347974da, 0xa9bf28b4, 0xc95aa6a7, 0x79bc92b9⟩,
  ⟨0xa0365a31, 0xf09ec47d, 0x6f8b2b50, 0xb769e202, 0x380e60f9, 0x347974da, 0xa9bf28b4, 0xc95aa6a7⟩,
  ⟨0x8a74bc8c, 0xa0365a31, 0xf09ec47d, 0x6f8b2b50, 0x0058025f, 0x380e60f9, 0x347974da, 0xa9bf28b4⟩,
  ⟨0x082765df, 0x8a74bc8c, 0xa0365a31, 0xf09ec47d, 0xc3706643, 0x0058025f, 0x380e60f9, 0x347974da⟩,
  ⟨0x2c335bb2, 0x082765df, 0x8a74bc8c, 0xa0365a31, 0x2334bf26, 0xc3706643, 0x0058025f, 0x380e60f9⟩,
  ⟨0xfe4ca925, 0x2c335bb2, 0x082765df, 0x8a74bc8c, 0xfa5805f2, 0x2334bf26, 0xc3706643, 0x0058025f⟩,
  ⟨0x17200b38, 0xfe4ca925, 0x2c335bb2, 0x082765df, 0x71550e38, 0xfa5805f2, 0x2334bf26, 0xc3706643⟩,
  ⟨0x71d1427a, 0x17200b38, 0xfe4ca925, 0x2c335bb2, 0x5fb44197, 0x71550e38, 0xfa5805f2, 0x2334bf26⟩,
  ⟨0x3a73c61f, 0x71d1427a, 0x17200b38, 0xfe4ca925, 0x24b8dec6, 0x5fb44197, 0x71550e38, 0xfa5805f2⟩,
  ⟨0x05b11ec1, 0x3a73c61f, 0x71d1427a, 0x17200b38, 0x9f0f26bc, 0x24b8dec6, 0x5fb44197, 0x71550e38⟩,
  ⟨0xf19c6ce3, 0x05b11ec1, 0x3a73c61f, 0x71d1427a, 0x63abc392, 0x9f0f26bc, 0x24b8dec6, 0x5fb44197⟩,
  ⟨0xac396833, 0xf19c6ce3, 0x05b11ec1, 0x3a73c61f, 0x018e43cd, 0x63abc392, 0x9f0f26bc, 0x24b8dec6⟩,
  ⟨0xb3e41b36, 0xac396833, 0xf19c6ce3, 0x05b11ec1, 0xf96a7efb, 0x018e43cd, 0x63abc392, 0x9f0f26bc⟩,
  ⟨0xce583b23, 0xb3e41b36, 0xac396833, 0xf19c6ce3, 0x3d2cae8f, 0xf96a7efb, 0x018e43cd, 0x63abc392⟩,
  ⟨0x70e3f2ef, 0xce583b23, 0xb3e41b36, 0xac396833, 0x69a3316f, 0x3d2cae8f, 0xf96a7efb, 0x018e43cd⟩,
  ⟨0x68bd5e72, 0x70e3f2ef, 0xce583b23, 0xb3e41b36, 0x5d8dc517, 0x69a3316f, 0x3d2cae8f, 0xf96a7efb⟩,
  ⟨0xd1c7a2fa, 0x68bd5e72, 0x70e3f2ef, 0xce583b23, 0x7fec67f9, 0x5d8dc517, 0x69a3316f, 0x3d2cae8f⟩,
  ⟨0x2d08ca5f, 0xd1c7a2fa, 0x68bd5e72, 0x70e3f2ef, 0xcd4c84c4, 0x7fec67f9, 0x5d8dc517, 0x69a3316f⟩,
  ⟨0xb552fc9c, 0x2d08ca5f, 0xd1c7a2fa, 0x68bd5e72, 0x0216feac, 0xcd4c84c4, 0x7fec67f9, 0x5d8dc517⟩,
  ⟨0x76404815, 0xb552fc9c, 0x2d08ca5f, 0xd1c7a2fa, 0xa7775444, 0x0216feac, 0xcd4c84c4, 0x7fec67f9⟩,
  ⟨0x83da12c3, 0x76404815, 0xb552fc9c, 0x2d08ca5f, 0x0444f7c2, 0xa7775444, 0x0216feac, 0xcd4c84c4⟩,
  ⟨0x7db82791, 0x83da12c3, 0x76404815, 0xb552fc9c, 0xd4cd04ec, 0x0444f7c2, 0xa7775444, 0x0216feac⟩,
  ⟨0xb09d2cd9, 0x7db82791, 0x83da12c3, 0x76404815, 0x6a9c8511, 0xd4cd04ec, 0x0444f7c2, 0xa7775444⟩,
  ⟨0x8ce241d5, 0xb09d2cd9, 0x7db82791, 0x83da12c3, 0xd330b9fc, 0x6a9c8511, 0xd4cd04ec, 0x0444f7c2⟩,
  ⟨0xf875bf29, 0x8ce241d5, 0xb09d2cd9, 0x7db82791, 0xdb040ac7, 0xd330b9fc, 0x6a9c8511, 0xd4cd04ec⟩,
  ⟨0x6dbcf5bf, 0xf875bf29, 0x8ce241d5, 0xb09d2cd9, 0xe0d1e3f1, 0xdb040ac7, 0xd330b9fc, 0x6a9c8511⟩,
  ⟨0xf5c6b02e, 0x6dbcf5bf, 0xf875bf29, 0x8ce241d5, 0x342c3a0c, 0xe0d1e3f1, 0xdb040ac7, 0xd330b9fc⟩,
  ⟨0x11c3e9c9, 0xf5c6b02e, 0x6dbcf5bf, 0xf875bf29, 0x79eabc86, 0x342c3a0c, 0xe0d1e3f1, 0xdb040ac7⟩,
  ⟨0x4ff312f7, 0x11c3e9c9, 0xf5c6b02e, 0x6dbcf5bf, 0xcd029047, 0x79eabc86, 0x342c3a0c, 0xe0d1e3f1⟩,
  ⟨0x9d703a18, 0x4ff312f7, 0x11c3e9c9, 0xf5c6b02e, 0x2d5c18ce, 0xcd029047, 0x79eabc86, 0x342c3a0c⟩,
  ⟨0x136ecf42, 0x9d703a18, 0x4ff312f7, 0x11c3e9c9, 0xb3d1bd25, 0x2d5c18ce, 0xcd029047, 0x79eabc86⟩,
  ⟨0x7e222f43, 0x136ecf42, 0x9d703a18, 0x4ff312f7, 0x2a7dddcf, 0xb3d1bd25, 0x2d5c18ce, 0xcd029047⟩,
  ⟨0x6ffa398f, 0x7e222f43, 0x136ecf42, 0x9d703a18, 0x735ca60b, 0x2a7dddcf, 0xb3d1bd25, 0x2d5c18ce⟩,
  ⟨0x8919f552, 0x6ffa398f, 0x7e222f43, 0x136ecf42, 0xa7bc341a, 0x735ca60b, 0x2a7dddcf, 0xb3d1bd25⟩ ]
private def pcekRootOut0 : Digest256 := ⟨0xf323dbb9, 0x2b61e814, 0xba9122b5, 0xb8bec47c, 0xf8ca8699, 0x0e620e97, 0x4a01b77a, 0x0fb28a3e⟩
private def pcekRootBlock1 : List Word32 := [
  0x98800000, 0x00000000, 0x00000000, 0x00000000, 0x00000000, 0x00000000, 0x00000000, 0x00000000,
  0x00000000, 0x00000000, 0x00000000, 0x00000000, 0x00000000, 0x00000000, 0x00000000, 0x00000208 ]
private def pcekRootWExt1 : List Word32 := [
  0x98800000, 0x01450000, 0x00267f50, 0x200051ca, 0xf0420988, 0x22d45414, 0x45c978b3, 0x39002025,
  0x94a3b803, 0x143efaf8, 0xcb24e1f5, 0x926810ae, 0x0fcae9e2, 0x502f7a30, 0x7350d510, 0xf90f09f7,
  0x5d200940, 0x7235a576, 0x1c607fce, 0x235faf13, 0xa9a583fa, 0xe8a6b7e8, 0xf5dc3534, 0x1f113fa7,
  0xeeec9876, 0xb34fca1f, 0x18d51943, 0xd80cdc01, 0xdc2b21b9, 0x578b2b70, 0xb9ecf57d, 0x620dbcdd,
  0x80ae27be, 0x753fa4ff, 0x955f9a05, 0xa7213dae, 0xa0d78107, 0xd5fc005b, 0x8aaac5f1, 0xf5f1482b,
  0x7a19262a, 0x99592b67, 0xa7773f32, 0xca310c53, 0x4b006388, 0x5ad82abc, 0xc7391f01, 0xd1412bd7 ]
private def pcekRootStates1 : List Digest256 := [
  ⟨0xb02ae470, 0xf323dbb9, 0x2b61e814, 0xba9122b5, 0x7f5e35fb, 0xf8ca8699, 0x0e620e97, 0x4a01b77a⟩,
  ⟨0x886e5c11, 0xb02ae470, 0xf323dbb9, 0x2b61e814, 0xebbc9c0b, 0x7f5e35fb, 0xf8ca8699, 0x0e620e97⟩,
  ⟨0x9c310f9f, 0x886e5c11, 0xb02ae470, 0xf323dbb9, 0xdb80892b, 0xebbc9c0b, 0x7f5e35fb, 0xf8ca8699⟩,
  ⟨0x14aa2f21, 0x9c310f9f, 0x886e5c11, 0xb02ae470, 0x0fd4e2aa, 0xdb80892b, 0xebbc9c0b, 0x7f5e35fb⟩,
  ⟨0xec364a6e, 0x14aa2f21, 0x9c310f9f, 0x886e5c11, 0x6b987502, 0x0fd4e2aa, 0xdb80892b, 0xebbc9c0b⟩,
  ⟨0x149d81de, 0xec364a6e, 0x14aa2f21, 0x9c310f9f, 0xcf868627, 0x6b987502, 0x0fd4e2aa, 0xdb80892b⟩,
  ⟨0x64a431bf, 0x149d81de, 0xec364a6e, 0x14aa2f21, 0xee467927, 0xcf868627, 0x6b987502, 0x0fd4e2aa⟩,
  ⟨0x4bd05f5c, 0x64a431bf, 0x149d81de, 0xec364a6e, 0x37b1b7a3, 0xee467927, 0xcf868627, 0x6b987502⟩,
  ⟨0xc0097c8c, 0x4bd05f5c, 0x64a431bf, 0x149d81de, 0xbe407ca2, 0x37b1b7a3, 0xee467927, 0xcf868627⟩,
  ⟨0xc8b79975, 0xc0097c8c, 0x4bd05f5c, 0x64a431bf, 0xab3e314f, 0xbe407ca2, 0x37b1b7a3, 0xee467927⟩,
  ⟨0x89b2c07c, 0xc8b79975, 0xc0097c8c, 0x4bd05f5c, 0xbddf201c, 0xab3e314f, 0xbe407ca2, 0x37b1b7a3⟩,
  ⟨0x8a0a6379, 0x89b2c07c, 0xc8b79975, 0xc0097c8c, 0x229ddaaa, 0xbddf201c, 0xab3e314f, 0xbe407ca2⟩,
  ⟨0x67575d45, 0x8a0a6379, 0x89b2c07c, 0xc8b79975, 0x4deae9af, 0x229ddaaa, 0xbddf201c, 0xab3e314f⟩,
  ⟨0xd403a757, 0x67575d45, 0x8a0a6379, 0x89b2c07c, 0x231d06d9, 0x4deae9af, 0x229ddaaa, 0xbddf201c⟩,
  ⟨0x1395f885, 0xd403a757, 0x67575d45, 0x8a0a6379, 0x16223b14, 0x231d06d9, 0x4deae9af, 0x229ddaaa⟩,
  ⟨0x82124b86, 0x1395f885, 0xd403a757, 0x67575d45, 0xddd4bafa, 0x16223b14, 0x231d06d9, 0x4deae9af⟩,
  ⟨0xa733aa95, 0x82124b86, 0x1395f885, 0xd403a757, 0xc6d883d8, 0xddd4bafa, 0x16223b14, 0x231d06d9⟩,
  ⟨0xd434cee0, 0xa733aa95, 0x82124b86, 0x1395f885, 0x3159060e, 0xc6d883d8, 0xddd4bafa, 0x16223b14⟩,
  ⟨0x5fca3714, 0xd434cee0, 0xa733aa95, 0x82124b86, 0x5bfd53c7, 0x3159060e, 0xc6d883d8, 0xddd4bafa⟩,
  ⟨0xb1276b75, 0x5fca3714, 0xd434cee0, 0xa733aa95, 0xd47ae57c, 0x5bfd53c7, 0x3159060e, 0xc6d883d8⟩,
  ⟨0x37a6cc4e, 0xb1276b75, 0x5fca3714, 0xd434cee0, 0x5f6a824d, 0xd47ae57c, 0x5bfd53c7, 0x3159060e⟩,
  ⟨0x6988b8df, 0x37a6cc4e, 0xb1276b75, 0x5fca3714, 0x916de170, 0x5f6a824d, 0xd47ae57c, 0x5bfd53c7⟩,
  ⟨0x1eba2546, 0x6988b8df, 0x37a6cc4e, 0xb1276b75, 0x0e635427, 0x916de170, 0x5f6a824d, 0xd47ae57c⟩,
  ⟨0x8406b4e8, 0x1eba2546, 0x6988b8df, 0x37a6cc4e, 0xb0780f15, 0x0e635427, 0x916de170, 0x5f6a824d⟩,
  ⟨0xbf43b9d9, 0x8406b4e8, 0x1eba2546, 0x6988b8df, 0x4dc9a23a, 0xb0780f15, 0x0e635427, 0x916de170⟩,
  ⟨0xe8f5a3e2, 0xbf43b9d9, 0x8406b4e8, 0x1eba2546, 0x04813463, 0x4dc9a23a, 0xb0780f15, 0x0e635427⟩,
  ⟨0x9f5a856d, 0xe8f5a3e2, 0xbf43b9d9, 0x8406b4e8, 0x9e2753d5, 0x04813463, 0x4dc9a23a, 0xb0780f15⟩,
  ⟨0x6d69933a, 0x9f5a856d, 0xe8f5a3e2, 0xbf43b9d9, 0x0b6cb847, 0x9e2753d5, 0x04813463, 0x4dc9a23a⟩,
  ⟨0x67ea1308, 0x6d69933a, 0x9f5a856d, 0xe8f5a3e2, 0x94ee6340, 0x0b6cb847, 0x9e2753d5, 0x04813463⟩,
  ⟨0xeb9621ef, 0x67ea1308, 0x6d69933a, 0x9f5a856d, 0x3b2b989c, 0x94ee6340, 0x0b6cb847, 0x9e2753d5⟩,
  ⟨0x3c5fb013, 0xeb9621ef, 0x67ea1308, 0x6d69933a, 0xbeb2b6f2, 0x3b2b989c, 0x94ee6340, 0x0b6cb847⟩,
  ⟨0x4236961a, 0x3c5fb013, 0xeb9621ef, 0x67ea1308, 0x0e73b641, 0xbeb2b6f2, 0x3b2b989c, 0x94ee6340⟩,
  ⟨0xb2e1e35e, 0x4236961a, 0x3c5fb013, 0xeb9621ef, 0xb6ad6911, 0x0e73b641, 0xbeb2b6f2, 0x3b2b989c⟩,
  ⟨0x8041462c, 0xb2e1e35e, 0x4236961a, 0x3c5fb013, 0x079f20ee, 0xb6ad6911, 0x0e73b641, 0xbeb2b6f2⟩,
  ⟨0x384afabf, 0x8041462c, 0xb2e1e35e, 0x4236961a, 0xdddc0334, 0x079f20ee, 0xb6ad6911, 0x0e73b641⟩,
  ⟨0xe8f98ec5, 0x384afabf, 0x8041462c, 0xb2e1e35e, 0x4aecc288, 0xdddc0334, 0x079f20ee, 0xb6ad6911⟩,
  ⟨0xabf43007, 0xe8f98ec5, 0x384afabf, 0x8041462c, 0xcc6210da, 0x4aecc288, 0xdddc0334, 0x079f20ee⟩,
  ⟨0x6505583a, 0xabf43007, 0xe8f98ec5, 0x384afabf, 0x824d96d0, 0xcc6210da, 0x4aecc288, 0xdddc0334⟩,
  ⟨0x151519cd, 0x6505583a, 0xabf43007, 0xe8f98ec5, 0x157864d5, 0x824d96d0, 0xcc6210da, 0x4aecc288⟩,
  ⟨0x3bdf5a41, 0x151519cd, 0x6505583a, 0xabf43007, 0x2078f668, 0x157864d5, 0x824d96d0, 0xcc6210da⟩,
  ⟨0x49373466, 0x3bdf5a41, 0x151519cd, 0x6505583a, 0xde7eff9f, 0x2078f668, 0x157864d5, 0x824d96d0⟩,
  ⟨0x99f3ef19, 0x49373466, 0x3bdf5a41, 0x151519cd, 0xf834118a, 0xde7eff9f, 0x2078f668, 0x157864d5⟩,
  ⟨0xb4d0e5a9, 0x99f3ef19, 0x49373466, 0x3bdf5a41, 0xdee22ef7, 0xf834118a, 0xde7eff9f, 0x2078f668⟩,
  ⟨0xa6a9430e, 0xb4d0e5a9, 0x99f3ef19, 0x49373466, 0x44a57ee8, 0xdee22ef7, 0xf834118a, 0xde7eff9f⟩,
  ⟨0x8157f4e5, 0xa6a9430e, 0xb4d0e5a9, 0x99f3ef19, 0x00c9e32f, 0x44a57ee8, 0xdee22ef7, 0xf834118a⟩,
  ⟨0xff8aa276, 0x8157f4e5, 0xa6a9430e, 0xb4d0e5a9, 0x5c024a5f, 0x00c9e32f, 0x44a57ee8, 0xdee22ef7⟩,
  ⟨0xf3a9e912, 0xff8aa276, 0x8157f4e5, 0xa6a9430e, 0x7a125d1f, 0x5c024a5f, 0x00c9e32f, 0x44a57ee8⟩,
  ⟨0x2e78d831, 0xf3a9e912, 0xff8aa276, 0x8157f4e5, 0x8dbc8e04, 0x7a125d1f, 0x5c024a5f, 0x00c9e32f⟩,
  ⟨0x692fc9f6, 0x2e78d831, 0xf3a9e912, 0xff8aa276, 0x81675536, 0x8dbc8e04, 0x7a125d1f, 0x5c024a5f⟩,
  ⟨0x9035be4a, 0x692fc9f6, 0x2e78d831, 0xf3a9e912, 0xb9b734e7, 0x81675536, 0x8dbc8e04, 0x7a125d1f⟩,
  ⟨0x3e544370, 0x9035be4a, 0x692fc9f6, 0x2e78d831, 0x891f8f91, 0xb9b734e7, 0x81675536, 0x8dbc8e04⟩,
  ⟨0xac276012, 0x3e544370, 0x9035be4a, 0x692fc9f6, 0x5d514a4a, 0x891f8f91, 0xb9b734e7, 0x81675536⟩,
  ⟨0xc00041a4, 0xac276012, 0x3e544370, 0x9035be4a, 0x36ddb5b9, 0x5d514a4a, 0x891f8f91, 0xb9b734e7⟩,
  ⟨0xa12b202a, 0xc00041a4, 0xac276012, 0x3e544370, 0x493c19d9, 0x36ddb5b9, 0x5d514a4a, 0x891f8f91⟩,
  ⟨0xe9887aa5, 0xa12b202a, 0xc00041a4, 0xac276012, 0x8219f21c, 0x493c19d9, 0x36ddb5b9, 0x5d514a4a⟩,
  ⟨0x9d5e68c8, 0xe9887aa5, 0xa12b202a, 0xc00041a4, 0xd9d5a2ea, 0x8219f21c, 0x493c19d9, 0x36ddb5b9⟩,
  ⟨0x8467ee99, 0x9d5e68c8, 0xe9887aa5, 0xa12b202a, 0x82ad74e1, 0xd9d5a2ea, 0x8219f21c, 0x493c19d9⟩,
  ⟨0x400f0578, 0x8467ee99, 0x9d5e68c8, 0xe9887aa5, 0xc97bfc91, 0x82ad74e1, 0xd9d5a2ea, 0x8219f21c⟩,
  ⟨0x340d35b4, 0x400f0578, 0x8467ee99, 0x9d5e68c8, 0x9172235b, 0xc97bfc91, 0x82ad74e1, 0xd9d5a2ea⟩,
  ⟨0x0976d483, 0x340d35b4, 0x400f0578, 0x8467ee99, 0x0e51d9bf, 0x9172235b, 0xc97bfc91, 0x82ad74e1⟩,
  ⟨0xc04258bb, 0x0976d483, 0x340d35b4, 0x400f0578, 0x87833ef1, 0x0e51d9bf, 0x9172235b, 0xc97bfc91⟩,
  ⟨0xf5ba0242, 0xc04258bb, 0x0976d483, 0x340d35b4, 0xf8d637ca, 0x87833ef1, 0x0e51d9bf, 0x9172235b⟩,
  ⟨0x60b303c6, 0xf5ba0242, 0xc04258bb, 0x0976d483, 0x8bddc261, 0xf8d637ca, 0x87833ef1, 0x0e51d9bf⟩,
  ⟨0x829cd979, 0x60b303c6, 0xf5ba0242, 0xc04258bb, 0x6150ce4f, 0x8bddc261, 0xf8d637ca, 0x87833ef1⟩ ]
private def pcekRootOut1 : Digest256 := ⟨0x75c0b532, 0x8c14ebda, 0xb04b24f7, 0x79011d37, 0x5a1b54e8, 0x9a3fd0f8, 0x42d7ef44, 0x9735c92f⟩

private def pcekTRootBlock0 : List Word32 := [
  0x01d5350d, 0xccb2291b, 0xf6128919, 0x5f0c024d, 0xc84eee0f, 0xad9669a0, 0x621aa773, 0xeb6bd16b,
  0xb63758d1, 0xb11bc4df, 0x3bcaafaa, 0xf33a0808, 0x44ae205b, 0x13e530e1, 0xa07e8058, 0x5b5251e4 ]
private def pcekTRootWExt0 : List Word32 := [
  0xe74a27d9, 0xfabd54d1, 0xd2477e74, 0x61a14212, 0xfb764c26, 0x1ac3b7d2, 0xebf7cff2, 0xe36ae03e,
  0x27a9266c, 0xa868090b, 0xe2e17903, 0x2a4958c9, 0x7f6e3623, 0x8cad2822, 0xb95964b8, 0xdb035e3f,
  0x182dfd5e, 0xcefef9ad, 0xb6078e57, 0x4671f514, 0x0989978d, 0xa3ac00b1, 0x99d4a6de, 0x11206baa,
  0xbe5a463b, 0xdcecaf7a, 0x56789fc8, 0xbad3c489, 0x9da75327, 0x00f4ddca, 0xc1a3c0d0, 0x4f1c8427,
  0x89860e66, 0x52353618, 0x94c11424, 0xa0b65a08, 0x2a510f10, 0xd37bc73f, 0xdc3e7910, 0x272c5b10,
  0xca27f1e3, 0xd623975b, 0xf33bc127, 0x26de3074, 0xad1cd5af, 0x04f38705, 0x3f8dfa43, 0x2c6203c1 ]
private def pcekTRootStates0 : List Digest256 := [
  ⟨0xfdddbd5a, 0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0x9a9d17af, 0x510e527f, 0x9b05688c, 0x1f83d9ab⟩,
  ⟨0x92304a4a, 0xfdddbd5a, 0x6a09e667, 0xbb67ae85, 0xaffba529, 0x9a9d17af, 0x510e527f, 0x9b05688c⟩,
  ⟨0x51da61cc, 0x92304a4a, 0xfdddbd5a, 0x6a09e667, 0xdb3678af, 0xaffba529, 0x9a9d17af, 0x510e527f⟩,
  ⟨0x9ca2d18b, 0x51da61cc, 0x92304a4a, 0xfdddbd5a, 0xc14126c1, 0xdb3678af, 0xaffba529, 0x9a9d17af⟩,
  ⟨0x7c9076f1, 0x9ca2d18b, 0x51da61cc, 0x92304a4a, 0x0989737b, 0xc14126c1, 0xdb3678af, 0xaffba529⟩,
  ⟨0xd8bfa37c, 0x7c9076f1, 0x9ca2d18b, 0x51da61cc, 0x64e93f30, 0x0989737b, 0xc14126c1, 0xdb3678af⟩,
  ⟨0x54124ad9, 0xd8bfa37c, 0x7c9076f1, 0x9ca2d18b, 0xf5f4da6c, 0x64e93f30, 0x0989737b, 0xc14126c1⟩,
  ⟨0x704ea829, 0x54124ad9, 0xd8bfa37c, 0x7c9076f1, 0x6579bf47, 0xf5f4da6c, 0x64e93f30, 0x0989737b⟩,
  ⟨0xbf773407, 0x704ea829, 0x54124ad9, 0xd8bfa37c, 0xc3f072c1, 0x6579bf47, 0xf5f4da6c, 0x64e93f30⟩,
  ⟨0x4c9248ef, 0xbf773407, 0x704ea829, 0x54124ad9, 0x1dcb9c1d, 0xc3f072c1, 0x6579bf47, 0xf5f4da6c⟩,
  ⟨0x23cf506e, 0x4c9248ef, 0xbf773407, 0x704ea829, 0x1e0e277d, 0x1dcb9c1d, 0xc3f072c1, 0x6579bf47⟩,
  ⟨0x0f1da4e2, 0x23cf506e, 0x4c9248ef, 0xbf773407, 0x18d189ae, 0x1e0e277d, 0x1dcb9c1d, 0xc3f072c1⟩,
  ⟨0x5faf6bbf, 0x0f1da4e2, 0x23cf506e, 0x4c9248ef, 0x3d42c4ef, 0x18d189ae, 0x1e0e277d, 0x1dcb9c1d⟩,
  ⟨0x949c3367, 0x5faf6bbf, 0x0f1da4e2, 0x23cf506e, 0x99df407e, 0x3d42c4ef, 0x18d189ae, 0x1e0e277d⟩,
  ⟨0xbc334c60, 0x949c3367, 0x5faf6bbf, 0x0f1da4e2, 0xb18f427d, 0x99df407e, 0x3d42c4ef, 0x18d189ae⟩,
  ⟨0x7058e016, 0xbc334c60, 0x949c3367, 0x5faf6bbf, 0x617e691f, 0xb18f427d, 0x99df407e, 0x3d42c4ef⟩,
  ⟨0x57533448, 0x7058e016, 0xbc334c60, 0x949c3367, 0x03c45c9e, 0x617e691f, 0xb18f427d, 0x99df407e⟩,
  ⟨0xaf260962, 0x57533448, 0x7058e016, 0xbc334c60, 0xd42781b3, 0x03c45c9e, 0x617e691f, 0xb18f427d⟩,
  ⟨0x902b1c87, 0xaf260962, 0x57533448, 0x7058e016, 0x5c12d6d1, 0xd42781b3, 0x03c45c9e, 0x617e691f⟩,
  ⟨0x188aebc6, 0x902b1c87, 0xaf260962, 0x57533448, 0x457c5761, 0x5c12d6d1, 0xd42781b3, 0x03c45c9e⟩,
  ⟨0x64360b05, 0x188aebc6, 0x902b1c87, 0xaf260962, 0x2fa1cec3, 0x457c5761, 0x5c12d6d1, 0xd42781b3⟩,
  ⟨0x7c02e97d, 0x64360b05, 0x188aebc6, 0x902b1c87, 0x41f43077, 0x2fa1cec3, 0x457c5761, 0x5c12d6d1⟩,
  ⟨0x6fad08c6, 0x7c02e97d, 0x64360b05, 0x188aebc6, 0x64868a50, 0x41f43077, 0x2fa1cec3, 0x457c5761⟩,
  ⟨0x0a82d842, 0x6fad08c6, 0x7c02e97d, 0x64360b05, 0x4cec93dc, 0x64868a50, 0x41f43077, 0x2fa1cec3⟩,
  ⟨0x6c665d61, 0x0a82d842, 0x6fad08c6, 0x7c02e97d, 0x1647b5f4, 0x4cec93dc, 0x64868a50, 0x41f43077⟩,
  ⟨0xdc61920a, 0x6c665d61, 0x0a82d842, 0x6fad08c6, 0xc056b16a, 0x1647b5f4, 0x4cec93dc, 0x64868a50⟩,
  ⟨0x9ec549c3, 0xdc61920a, 0x6c665d61, 0x0a82d842, 0x2108cd48, 0xc056b16a, 0x1647b5f4, 0x4cec93dc⟩,
  ⟨0xf3adc808, 0x9ec549c3, 0xdc61920a, 0x6c665d61, 0x65409ce6, 0x2108cd48, 0xc056b16a, 0x1647b5f4⟩,
  ⟨0x4d371350, 0xf3adc808, 0x9ec549c3, 0xdc61920a, 0x0f2adc05, 0x65409ce6, 0x2108cd48, 0xc056b16a⟩,
  ⟨0x7ec78a63, 0x4d371350, 0xf3adc808, 0x9ec549c3, 0x2600e6d5, 0x0f2adc05, 0x65409ce6, 0x2108cd48⟩,
  ⟨0xc8e83e2b, 0x7ec78a63, 0x4d371350, 0xf3adc808, 0x5582644f, 0x2600e6d5, 0x0f2adc05, 0x65409ce6⟩,
  ⟨0xc8a8c193, 0xc8e83e2b, 0x7ec78a63, 0x4d371350, 0xcbd28750, 0x5582644f, 0x2600e6d5, 0x0f2adc05⟩,
  ⟨0x1ba2a4f8, 0xc8a8c193, 0xc8e83e2b, 0x7ec78a63, 0x423ef425, 0xcbd28750, 0x5582644f, 0x2600e6d5⟩,
  ⟨0xfdec6db3, 0x1ba2a4f8, 0xc8a8c193, 0xc8e83e2b, 0x084fbf16, 0x423ef425, 0xcbd28750, 0x5582644f⟩,
  ⟨0xb68ff2a0, 0xfdec6db3, 0x1ba2a4f8, 0xc8a8c193, 0x827d0f20, 0x084fbf16, 0x423ef425, 0xcbd28750⟩,
  ⟨0x45866315, 0xb68ff2a0, 0xfdec6db3, 0x1ba2a4f8, 0xc71375eb, 0x827d0f20, 0x084fbf16, 0x423ef425⟩,
  ⟨0x1ce52e25, 0x45866315, 0xb68ff2a0, 0xfdec6db3, 0xf2b18d8c, 0xc71375eb, 0x827d0f20, 0x084fbf16⟩,
  ⟨0x7685c3a0, 0x1ce52e25, 0x45866315, 0xb68ff2a0, 0xbd41965b, 0xf2b18d8c, 0xc71375eb, 0x827d0f20⟩,
  ⟨0x01a390ca, 0x7685c3a0, 0x1ce52e25, 0x45866315, 0x4c01db29, 0xbd41965b, 0xf2b18d8c, 0xc71375eb⟩,
  ⟨0x876cfc60, 0x01a390ca, 0x7685c3a0, 0x1ce52e25, 0x2fd21bad, 0x4c01db29, 0xbd41965b, 0xf2b18d8c⟩,
  ⟨0x90b917df, 0x876cfc60, 0x01a390ca, 0x7685c3a0, 0x34c9eec2, 0x2fd21bad, 0x4c01db29, 0xbd41965b⟩,
  ⟨0xa3a2faac, 0x90b917df, 0x876cfc60, 0x01a390ca, 0xd9f16b05, 0x34c9eec2, 0x2fd21bad, 0x4c01db29⟩,
  ⟨0x25030a94, 0xa3a2faac, 0x90b917df, 0x876cfc60, 0x2c968b40, 0xd9f16b05, 0x34c9eec2, 0x2fd21bad⟩,
  ⟨0xe24cdf0a, 0x25030a94, 0xa3a2faac, 0x90b917df, 0x764b06a5, 0x2c968b40, 0xd9f16b05, 0x34c9eec2⟩,
  ⟨0xcd66357c, 0xe24cdf0a, 0x25030a94, 0xa3a2faac, 0x476464a2, 0x764b06a5, 0x2c968b40, 0xd9f16b05⟩,
  ⟨0xb5693f87, 0xcd66357c, 0xe24cdf0a, 0x25030a94, 0x735c05bc, 0x476464a2, 0x764b06a5, 0x2c968b40⟩,
  ⟨0xacd78770, 0xb5693f87, 0xcd66357c, 0xe24cdf0a, 0x36d45879, 0x735c05bc, 0x476464a2, 0x764b06a5⟩,
  ⟨0xc72c84ae, 0xacd78770, 0xb5693f87, 0xcd66357c, 0xad64e671, 0x36d45879, 0x735c05bc, 0x476464a2⟩,
  ⟨0xe7fba8e7, 0xc72c84ae, 0xacd78770, 0xb5693f87, 0xe944b36a, 0xad64e671, 0x36d45879, 0x735c05bc⟩,
  ⟨0x40a0f0dd, 0xe7fba8e7, 0xc72c84ae, 0xacd78770, 0xbda86103, 0xe944b36a, 0xad64e671, 0x36d45879⟩,
  ⟨0xb37e0dd2, 0x40a0f0dd, 0xe7fba8e7, 0xc72c84ae, 0x43aba821, 0xbda86103, 0xe944b36a, 0xad64e671⟩,
  ⟨0xa022f70d, 0xb37e0dd2, 0x40a0f0dd, 0xe7fba8e7, 0x48d7809b, 0x43aba821, 0xbda86103, 0xe944b36a⟩,
  ⟨0x53c439b5, 0xa022f70d, 0xb37e0dd2, 0x40a0f0dd, 0x3fe3626b, 0x48d7809b, 0x43aba821, 0xbda86103⟩,
  ⟨0x761521a9, 0x53c439b5, 0xa022f70d, 0xb37e0dd2, 0x79928fee, 0x3fe3626b, 0x48d7809b, 0x43aba821⟩,
  ⟨0xb9090c15, 0x761521a9, 0x53c439b5, 0xa022f70d, 0xf63a8b1f, 0x79928fee, 0x3fe3626b, 0x48d7809b⟩,
  ⟨0xf14ee0f0, 0xb9090c15, 0x761521a9, 0x53c439b5, 0xf38cd09f, 0xf63a8b1f, 0x79928fee, 0x3fe3626b⟩,
  ⟨0x1472861b, 0xf14ee0f0, 0xb9090c15, 0x761521a9, 0x76d1ad91, 0xf38cd09f, 0xf63a8b1f, 0x79928fee⟩,
  ⟨0x4b5053e3, 0x1472861b, 0xf14ee0f0, 0xb9090c15, 0xd03e8338, 0x76d1ad91, 0xf38cd09f, 0xf63a8b1f⟩,
  ⟨0xdabf7def, 0x4b5053e3, 0x1472861b, 0xf14ee0f0, 0x35f403ba, 0xd03e8338, 0x76d1ad91, 0xf38cd09f⟩,
  ⟨0x9d9173bd, 0xdabf7def, 0x4b5053e3, 0x1472861b, 0x504746d8, 0x35f403ba, 0xd03e8338, 0x76d1ad91⟩,
  ⟨0x79ea3ace, 0x9d9173bd, 0xdabf7def, 0x4b5053e3, 0xf38506e8, 0x504746d8, 0x35f403ba, 0xd03e8338⟩,
  ⟨0x44e883b8, 0x79ea3ace, 0x9d9173bd, 0xdabf7def, 0xd59ae3a7, 0xf38506e8, 0x504746d8, 0x35f403ba⟩,
  ⟨0x39fcce99, 0x44e883b8, 0x79ea3ace, 0x9d9173bd, 0x07dd3213, 0xd59ae3a7, 0xf38506e8, 0x504746d8⟩,
  ⟨0x5d0e94a2, 0x39fcce99, 0x44e883b8, 0x79ea3ace, 0xb72ae520, 0x07dd3213, 0xd59ae3a7, 0xf38506e8⟩ ]
private def pcekTRootOut0 : Digest256 := ⟨0xc7187b09, 0xf5647d1e, 0x8157772a, 0x1f3a3008, 0x0839379f, 0xa2e29a9f, 0xf51ebd52, 0x4f65d401⟩
private def pcekTRootBlock1 : List Word32 := [
  0x98800000, 0x00000000, 0x00000000, 0x00000000, 0x00000000, 0x00000000, 0x00000000, 0x00000000,
  0x00000000, 0x00000000, 0x00000000, 0x00000000, 0x00000000, 0x00000000, 0x00000000, 0x00000208 ]
private def pcekTRootWExt1 : List Word32 := [
  0x98800000, 0x01450000, 0x00267f50, 0x200051ca, 0xf0420988, 0x22d45414, 0x45c978b3, 0x39002025,
  0x94a3b803, 0x143efaf8, 0xcb24e1f5, 0x926810ae, 0x0fcae9e2, 0x502f7a30, 0x7350d510, 0xf90f09f7,
  0x5d200940, 0x7235a576, 0x1c607fce, 0x235faf13, 0xa9a583fa, 0xe8a6b7e8, 0xf5dc3534, 0x1f113fa7,
  0xeeec9876, 0xb34fca1f, 0x18d51943, 0xd80cdc01, 0xdc2b21b9, 0x578b2b70, 0xb9ecf57d, 0x620dbcdd,
  0x80ae27be, 0x753fa4ff, 0x955f9a05, 0xa7213dae, 0xa0d78107, 0xd5fc005b, 0x8aaac5f1, 0xf5f1482b,
  0x7a19262a, 0x99592b67, 0xa7773f32, 0xca310c53, 0x4b006388, 0x5ad82abc, 0xc7391f01, 0xd1412bd7 ]
private def pcekTRootStates1 : List Digest256 := [
  ⟨0x40a94b1b, 0xc7187b09, 0xf5647d1e, 0x8157772a, 0xd22afafc, 0x0839379f, 0xa2e29a9f, 0xf51ebd52⟩,
  ⟨0x33f27b08, 0x40a94b1b, 0xc7187b09, 0xf5647d1e, 0xc2453c89, 0xd22afafc, 0x0839379f, 0xa2e29a9f⟩,
  ⟨0x18948767, 0x33f27b08, 0x40a94b1b, 0xc7187b09, 0xacef67de, 0xc2453c89, 0xd22afafc, 0x0839379f⟩,
  ⟨0x7abb633b, 0x18948767, 0x33f27b08, 0x40a94b1b, 0x82231a1a, 0xacef67de, 0xc2453c89, 0xd22afafc⟩,
  ⟨0x6a6aed66, 0x7abb633b, 0x18948767, 0x33f27b08, 0x4567f457, 0x82231a1a, 0xacef67de, 0xc2453c89⟩,
  ⟨0xfdbfd3af, 0x6a6aed66, 0x7abb633b, 0x18948767, 0x5cdaf5a9, 0x4567f457, 0x82231a1a, 0xacef67de⟩,
  ⟨0x9acf96cd, 0xfdbfd3af, 0x6a6aed66, 0x7abb633b, 0x9b499422, 0x5cdaf5a9, 0x4567f457, 0x82231a1a⟩,
  ⟨0x1e16a926, 0x9acf96cd, 0xfdbfd3af, 0x6a6aed66, 0xaf5e2ece, 0x9b499422, 0x5cdaf5a9, 0x4567f457⟩,
  ⟨0x7869be6e, 0x1e16a926, 0x9acf96cd, 0xfdbfd3af, 0xb02355a1, 0xaf5e2ece, 0x9b499422, 0x5cdaf5a9⟩,
  ⟨0x23e502b5, 0x7869be6e, 0x1e16a926, 0x9acf96cd, 0x3bc502bf, 0xb02355a1, 0xaf5e2ece, 0x9b499422⟩,
  ⟨0xc0dfaf28, 0x23e502b5, 0x7869be6e, 0x1e16a926, 0x57ef10c5, 0x3bc502bf, 0xb02355a1, 0xaf5e2ece⟩,
  ⟨0x4b6811a0, 0xc0dfaf28, 0x23e502b5, 0x7869be6e, 0xd0c3be66, 0x57ef10c5, 0x3bc502bf, 0xb02355a1⟩,
  ⟨0x587acb7d, 0x4b6811a0, 0xc0dfaf28, 0x23e502b5, 0x4d58a846, 0xd0c3be66, 0x57ef10c5, 0x3bc502bf⟩,
  ⟨0xfc8867a6, 0x587acb7d, 0x4b6811a0, 0xc0dfaf28, 0xf1195acb, 0x4d58a846, 0xd0c3be66, 0x57ef10c5⟩,
  ⟨0x2bb09186, 0xfc8867a6, 0x587acb7d, 0x4b6811a0, 0xf09c96b2, 0xf1195acb, 0x4d58a846, 0xd0c3be66⟩,
  ⟨0x20e34a49, 0x2bb09186, 0xfc8867a6, 0x587acb7d, 0x2ef736f8, 0xf09c96b2, 0xf1195acb, 0x4d58a846⟩,
  ⟨0xc02f2375, 0x20e34a49, 0x2bb09186, 0xfc8867a6, 0x58b0ba61, 0x2ef736f8, 0xf09c96b2, 0xf1195acb⟩,
  ⟨0x13b8df7e, 0xc02f2375, 0x20e34a49, 0x2bb09186, 0x1876253b, 0x58b0ba61, 0x2ef736f8, 0xf09c96b2⟩,
  ⟨0x4c54d059, 0x13b8df7e, 0xc02f2375, 0x20e34a49, 0xdaf6c40b, 0x1876253b, 0x58b0ba61, 0x2ef736f8⟩,
  ⟨0x23c7f01c, 0x4c54d059, 0x13b8df7e, 0xc02f2375, 0x81d03367, 0xdaf6c40b, 0x1876253b, 0x58b0ba61⟩,
  ⟨0xc6662091, 0x23c7f01c, 0x4c54d059, 0x13b8df7e, 0xeaefe0f3, 0x81d03367, 0xdaf6c40b, 0x1876253b⟩,
  ⟨0xf092aa13, 0xc6662091, 0x23c7f01c, 0x4c54d059, 0xd06e9d6c, 0xeaefe0f3, 0x81d03367, 0xdaf6c40b⟩,
  ⟨0x31de8caf, 0xf092aa13, 0xc6662091, 0x23c7f01c, 0xb5595b24, 0xd06e9d6c, 0xeaefe0f3, 0x81d03367⟩,
  ⟨0x2bba2c25, 0x31de8caf, 0xf092aa13, 0xc6662091, 0x8b6ee296, 0xb5595b24, 0xd06e9d6c, 0xeaefe0f3⟩,
  ⟨0x9db9d564, 0x2bba2c25, 0x31de8caf, 0xf092aa13, 0x6f0e0758, 0x8b6ee296, 0xb5595b24, 0xd06e9d6c⟩,
  ⟨0xdacac5f5, 0x9db9d564, 0x2bba2c25, 0x31de8caf, 0x2683d902, 0x6f0e0758, 0x8b6ee296, 0xb5595b24⟩,
  ⟨0x56e85c26, 0xdacac5f5, 0x9db9d564, 0x2bba2c25, 0x7b007330, 0x2683d902, 0x6f0e0758, 0x8b6ee296⟩,
  ⟨0xdffad0c6, 0x56e85c26, 0xdacac5f5, 0x9db9d564, 0x56d3ee77, 0x7b007330, 0x2683d902, 0x6f0e0758⟩,
  ⟨0xeb76444a, 0xdffad0c6, 0x56e85c26, 0xdacac5f5, 0xcfb9f430, 0x56d3ee77, 0x7b007330, 0x2683d902⟩,
  ⟨0x7e600985, 0xeb76444a, 0xdffad0c6, 0x56e85c26, 0x37949a27, 0xcfb9f430, 0x56d3ee77, 0x7b007330⟩,
  ⟨0xe26d78bf, 0x7e600985, 0xeb76444a, 0xdffad0c6, 0xa64daf87, 0x37949a27, 0xcfb9f430, 0x56d3ee77⟩,
  ⟨0x0f663440, 0xe26d78bf, 0x7e600985, 0xeb76444a, 0x7c7609aa, 0xa64daf87, 0x37949a27, 0xcfb9f430⟩,
  ⟨0xcb7d55f6, 0x0f663440, 0xe26d78bf, 0x7e600985, 0x0f866b9f, 0x7c7609aa, 0xa64daf87, 0x37949a27⟩,
  ⟨0x04cb5ff3, 0xcb7d55f6, 0x0f663440, 0xe26d78bf, 0xcf7f1ec8, 0x0f866b9f, 0x7c7609aa, 0xa64daf87⟩,
  ⟨0xb7d0b4a1, 0x04cb5ff3, 0xcb7d55f6, 0x0f663440, 0x76f999b9, 0xcf7f1ec8, 0x0f866b9f, 0x7c7609aa⟩,
  ⟨0x02cb91b1, 0xb7d0b4a1, 0x04cb5ff3, 0xcb7d55f6, 0x002d5a8c, 0x76f999b9, 0xcf7f1ec8, 0x0f866b9f⟩,
  ⟨0x4f274262, 0x02cb91b1, 0xb7d0b4a1, 0x04cb5ff3, 0x305ccc6c, 0x002d5a8c, 0x76f999b9, 0xcf7f1ec8⟩,
  ⟨0xadf43af7, 0x4f274262, 0x02cb91b1, 0xb7d0b4a1, 0x8d29e9ab, 0x305ccc6c, 0x002d5a8c, 0x76f999b9⟩,
  ⟨0xfa6a1c42, 0xadf43af7, 0x4f274262, 0x02cb91b1, 0xb627fe45, 0x8d29e9ab, 0x305ccc6c, 0x002d5a8c⟩,
  ⟨0xe81ea2c9, 0xfa6a1c42, 0xadf43af7, 0x4f274262, 0x0687ba6f, 0xb627fe45, 0x8d29e9ab, 0x305ccc6c⟩,
  ⟨0x02a34d8f, 0xe81ea2c9, 0xfa6a1c42, 0xadf43af7, 0x52888547, 0x0687ba6f, 0xb627fe45, 0x8d29e9ab⟩,
  ⟨0x8d2fec46, 0x02a34d8f, 0xe81ea2c9, 0xfa6a1c42, 0x2f131fff, 0x52888547, 0x0687ba6f, 0xb627fe45⟩,
  ⟨0x25a20ef3, 0x8d2fec46, 0x02a34d8f, 0xe81ea2c9, 0x190db60c, 0x2f131fff, 0x52888547, 0x0687ba6f⟩,
  ⟨0xa52bbfc5, 0x25a20ef3, 0x8d2fec46, 0x02a34d8f, 0x50dcb38d, 0x190db60c, 0x2f131fff, 0x52888547⟩,
  ⟨0x48cb7c86, 0xa52bbfc5, 0x25a20ef3, 0x8d2fec46, 0x6caa4b16, 0x50dcb38d, 0x190db60c, 0x2f131fff⟩,
  ⟨0x9ebd7f12, 0x48cb7c86, 0xa52bbfc5, 0x25a20ef3, 0xaa4fac38, 0x6caa4b16, 0x50dcb38d, 0x190db60c⟩,
  ⟨0xb980c78e, 0x9ebd7f12, 0x48cb7c86, 0xa52bbfc5, 0xa7af76a6, 0xaa4fac38, 0x6caa4b16, 0x50dcb38d⟩,
  ⟨0x70ea9ffa, 0xb980c78e, 0x9ebd7f12, 0x48cb7c86, 0xec811936, 0xa7af76a6, 0xaa4fac38, 0x6caa4b16⟩,
  ⟨0xedefa04c, 0x70ea9ffa, 0xb980c78e, 0x9ebd7f12, 0xb47b73cf, 0xec811936, 0xa7af76a6, 0xaa4fac38⟩,
  ⟨0xe1729487, 0xedefa04c, 0x70ea9ffa, 0xb980c78e, 0xfea7d6f2, 0xb47b73cf, 0xec811936, 0xa7af76a6⟩,
  ⟨0xd6e55c99, 0xe1729487, 0xedefa04c, 0x70ea9ffa, 0x1849de29, 0xfea7d6f2, 0xb47b73cf, 0xec811936⟩,
  ⟨0xb4216232, 0xd6e55c99, 0xe1729487, 0xedefa04c, 0x3b1ee648, 0x1849de29, 0xfea7d6f2, 0xb47b73cf⟩,
  ⟨0xff279c85, 0xb4216232, 0xd6e55c99, 0xe1729487, 0xbfa0b4e7, 0x3b1ee648, 0x1849de29, 0xfea7d6f2⟩,
  ⟨0x2cd2db6b, 0xff279c85, 0xb4216232, 0xd6e55c99, 0x128c0980, 0xbfa0b4e7, 0x3b1ee648, 0x1849de29⟩,
  ⟨0xc7954e01, 0x2cd2db6b, 0xff279c85, 0xb4216232, 0x87565378, 0x128c0980, 0xbfa0b4e7, 0x3b1ee648⟩,
  ⟨0x3e7299e6, 0xc7954e01, 0x2cd2db6b, 0xff279c85, 0xae28b5e3, 0x87565378, 0x128c0980, 0xbfa0b4e7⟩,
  ⟨0x2502b5ec, 0x3e7299e6, 0xc7954e01, 0x2cd2db6b, 0x6a8ca9fa, 0xae28b5e3, 0x87565378, 0x128c0980⟩,
  ⟨0x38a1fe1d, 0x2502b5ec, 0x3e7299e6, 0xc7954e01, 0x916c05aa, 0x6a8ca9fa, 0xae28b5e3, 0x87565378⟩,
  ⟨0x001491dd, 0x38a1fe1d, 0x2502b5ec, 0x3e7299e6, 0x524d5388, 0x916c05aa, 0x6a8ca9fa, 0xae28b5e3⟩,
  ⟨0x71832db5, 0x001491dd, 0x38a1fe1d, 0x2502b5ec, 0xf34ac0eb, 0x524d5388, 0x916c05aa, 0x6a8ca9fa⟩,
  ⟨0x1e8adaf5, 0x71832db5, 0x001491dd, 0x38a1fe1d, 0xd58e4092, 0xf34ac0eb, 0x524d5388, 0x916c05aa⟩,
  ⟨0xcdf0e301, 0x1e8adaf5, 0x71832db5, 0x001491dd, 0x3aaeb098, 0xd58e4092, 0xf34ac0eb, 0x524d5388⟩,
  ⟨0xd58536a1, 0xcdf0e301, 0x1e8adaf5, 0x71832db5, 0xcf188c59, 0x3aaeb098, 0xd58e4092, 0xf34ac0eb⟩,
  ⟨0xb8062d8d, 0xd58536a1, 0xcdf0e301, 0x1e8adaf5, 0x775301ca, 0xcf188c59, 0x3aaeb098, 0xd58e4092⟩ ]
private def pcekTRootOut1 : Digest256 := ⟨0x7f1ea896, 0xcae9b3bf, 0x4f485a2b, 0x3dc50afd, 0x7f8c3969, 0x71fb26f8, 0x2fcd6dea, 0x24f41493⟩

private theorem pcek_leaf0_hash_eq :
    merkleLeafHash [97, 98, 99] = digestToBytes pcekLeaf0Out0 := by
  unfold merkleLeafHash
  have hblk : sha256Bytes [0, 97, 98, 99] = compressBlock sha256IV pcekLeaf0Block0 :=
    pcek_sha256_one_block [0, 97, 98, 99] pcekLeaf0Block0 rfl
      ⟨0, (sha256Pad [0, 97, 98, 99]).tail, rfl⟩ rfl
  rw [hblk, compressBlock_of_trace sha256IV pcekLeaf0Block0 pcekLeaf0WExt0 pcekLeaf0States0 rfl rfl]
  rfl

private theorem pcek_leaf1_hash_eq :
    merkleLeafHash [100, 101, 102] = digestToBytes pcekLeaf1Out0 := by
  unfold merkleLeafHash
  have hblk : sha256Bytes [0, 100, 101, 102] = compressBlock sha256IV pcekLeaf1Block0 :=
    pcek_sha256_one_block [0, 100, 101, 102] pcekLeaf1Block0 rfl
      ⟨0, (sha256Pad [0, 100, 101, 102]).tail, rfl⟩ rfl
  rw [hblk, compressBlock_of_trace sha256IV pcekLeaf1Block0 pcekLeaf1WExt0 pcekLeaf1States0 rfl rfl]
  rfl

private theorem pcek_leaft_hash_eq :
    merkleLeafHash [97, 98, 100] = digestToBytes pcekLeafTOut0 := by
  unfold merkleLeafHash
  have hblk : sha256Bytes [0, 97, 98, 100] = compressBlock sha256IV pcekLeafTBlock0 :=
    pcek_sha256_one_block [0, 97, 98, 100] pcekLeafTBlock0 rfl
      ⟨0, (sha256Pad [0, 97, 98, 100]).tail, rfl⟩ rfl
  rw [hblk, compressBlock_of_trace sha256IV pcekLeafTBlock0 pcekLeafTWExt0 pcekLeafTStates0 rfl rfl]
  rfl

private def pcekRootPreimage : List Nat := [1, 96, 159, 110, 54, 210, 64, 85, 133, 24, 141, 92, 253, 118, 31, 64, 124, 124, 196, 106, 125, 63, 49, 76, 136, 39, 4, 105, 221, 227, 21, 252, 209, 55, 88, 209, 177, 27, 196, 223, 59, 202, 175, 170, 243, 58, 8, 8, 68, 174, 32, 91, 19, 229, 48, 225, 160, 126, 128, 88, 91, 82, 81, 228, 152]
private def pcekRootP0 : List Nat := [1, 96, 159, 110, 54, 210, 64, 85, 133, 24, 141, 92, 253, 118, 31, 64, 124, 124, 196, 106, 125, 63, 49, 76, 136, 39, 4, 105, 221, 227, 21, 252, 209, 55, 88, 209, 177, 27, 196, 223, 59, 202, 175, 170, 243, 58, 8, 8, 68, 174, 32, 91, 19, 229, 48, 225, 160, 126, 128, 88, 91, 82, 81, 228]
private def pcekRootP1 : List Nat := [152, 128, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 8]

private def pcekTRootPreimage : List Nat := [1, 213, 53, 13, 204, 178, 41, 27, 246, 18, 137, 25, 95, 12, 2, 77, 200, 78, 238, 15, 173, 150, 105, 160, 98, 26, 167, 115, 235, 107, 209, 107, 182, 55, 88, 209, 177, 27, 196, 223, 59, 202, 175, 170, 243, 58, 8, 8, 68, 174, 32, 91, 19, 229, 48, 225, 160, 126, 128, 88, 91, 82, 81, 228, 152]
private def pcekTRootP0 : List Nat := [1, 213, 53, 13, 204, 178, 41, 27, 246, 18, 137, 25, 95, 12, 2, 77, 200, 78, 238, 15, 173, 150, 105, 160, 98, 26, 167, 115, 235, 107, 209, 107, 182, 55, 88, 209, 177, 27, 196, 223, 59, 202, 175, 170, 243, 58, 8, 8, 68, 174, 32, 91, 19, 229, 48, 225, 160, 126, 128, 88, 91, 82, 81, 228]
private def pcekTRootP1 : List Nat := [152, 128, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 8]

private theorem pcek_takeWordsAux_append (n : Nat) (xs ys : List Nat)
    (hlen : xs.length = 4 * n) :
    takeWordsAux n (xs ++ ys) = ((takeWordsAux n xs).1, ys) := by
  induction n generalizing xs with
  | zero =>
    cases xs with
    | nil => rfl
    | cons _ _ => exact False.elim (Nat.noConfusion hlen)
  | succ n ih =>
    cases xs with
    | nil => exact False.elim (Nat.noConfusion hlen)
    | cons b0 xs1 =>
      have hge4 : 4 ≤ 4 * (n + 1) := by
        rw [Nat.mul_succ 4 n]
        exact Nat.le_add_left 4 (4 * n)
      cases xs1 with
      | nil =>
        have h1 : 1 = 4 * (n + 1) := hlen
        rw [← h1] at hge4
        exact False.elim (Nat.not_lt_of_ge hge4 (by decide : 1 < 4))
      | cons b1 xs2 =>
        cases xs2 with
        | nil =>
          have h2 : 2 = 4 * (n + 1) := hlen
          rw [← h2] at hge4
          exact False.elim (Nat.not_lt_of_ge hge4 (by decide : 2 < 4))
        | cons b2 xs3 =>
          cases xs3 with
          | nil =>
            have h3 : 3 = 4 * (n + 1) := hlen
            rw [← h3] at hge4
            exact False.elim (Nat.not_lt_of_ge hge4 (by decide : 3 < 4))
          | cons b3 rest =>
            have hrest : rest.length = 4 * n := by
              have h4 : 4 * (n + 1) = 4 * n + 4 := Nat.mul_succ 4 n
              rw [h4] at hlen
              have hlen' : rest.length + 1 + 1 + 1 + 1 = 4 * n + 1 + 1 + 1 + 1 := hlen
              exact Nat.succ.inj (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj hlen')))
            show (let w := ((b0 % 256) * 16777216) + ((b1 % 256) * 65536) +
                           ((b2 % 256) * 256) + (b3 % 256)
                  let (ws, tail) := takeWordsAux n (rest ++ ys)
                  (w :: ws, tail)) =
                 (let w := ((b0 % 256) * 16777216) + ((b1 % 256) * 65536) +
                           ((b2 % 256) * 256) + (b3 % 256)
                  let (ws, _) := takeWordsAux n rest
                  (w :: ws, ys))
            rw [ih rest hrest]

private theorem pcek_sha256_two_blocks_split (msg p0 p1 : List Nat) (b0 b1 : List Word32)
    (hpad : sha256Pad msg = p0 ++ p1)
    (hl0 : p0.length = 64)
    (hl1 : p1.length = 64)
    (hcons0 : ∃ x xs, p0 = x :: xs)
    (hb0 : (takeWordsAux 16 p0).1 = b0)
    (hcons1 : ∃ x xs, p1 = x :: xs)
    (hb1 : (takeWordsAux 16 p1).1 = b1) :
    sha256Bytes msg = compressBlock (compressBlock sha256IV b0) b1 := by
  have hlen : (sha256Pad msg).length / 64 = 2 := by
    rw [hpad, List.length_append, hl0, hl1]
  have ht0 : takeWordsAux 16 (sha256Pad msg) = (b0, p1) := by
    rw [hpad, pcek_takeWordsAux_append 16 p0 p1 hl0, hb0]
  have hc0 : ∃ x xs, sha256Pad msg = x :: xs := by
    rcases hcons0 with ⟨x, xs, hx⟩
    exact ⟨x, xs ++ p1, by rw [hpad, hx]; rfl⟩
  exact pcek_sha256_two_blocks msg b0 b1 p1 hlen hc0 ht0 hcons1 hb1

private theorem pcek_root_hash_eq :
    merkleNodeHash (merkleLeafHash [97, 98, 99]) (merkleLeafHash [100, 101, 102]) =
      digestToBytes pcekRootOut1 := by
  rw [pcek_leaf0_hash_eq, pcek_leaf1_hash_eq]
  unfold merkleNodeHash
  have hpre : 1 :: (digestToBytes pcekLeaf0Out0 ++ digestToBytes pcekLeaf1Out0) = pcekRootPreimage := rfl
  rw [hpre]
  have hblk : sha256Bytes pcekRootPreimage =
      compressBlock (compressBlock sha256IV pcekRootBlock0) pcekRootBlock1 :=
    pcek_sha256_two_blocks_split pcekRootPreimage pcekRootP0 pcekRootP1
      pcekRootBlock0 pcekRootBlock1 rfl rfl rfl
      ⟨1, pcekRootP0.tail, rfl⟩ rfl
      ⟨152, pcekRootP1.tail, rfl⟩ rfl
  have hmid : compressBlock sha256IV pcekRootBlock0 = pcekRootOut0 := by
    rw [compressBlock_of_trace sha256IV pcekRootBlock0 pcekRootWExt0 pcekRootStates0 rfl rfl]
    rfl
  rw [hblk, hmid,
      compressBlock_of_trace pcekRootOut0 pcekRootBlock1 pcekRootWExt1 pcekRootStates1 rfl rfl]
  rfl

private theorem pcek_troot_hash_eq :
    merkleNodeHash (merkleLeafHash [97, 98, 100]) (merkleLeafHash [100, 101, 102]) =
      digestToBytes pcekTRootOut1 := by
  rw [pcek_leaft_hash_eq, pcek_leaf1_hash_eq]
  unfold merkleNodeHash
  have hpre : 1 :: (digestToBytes pcekLeafTOut0 ++ digestToBytes pcekLeaf1Out0) = pcekTRootPreimage := rfl
  rw [hpre]
  have hblk : sha256Bytes pcekTRootPreimage =
      compressBlock (compressBlock sha256IV pcekTRootBlock0) pcekTRootBlock1 :=
    pcek_sha256_two_blocks_split pcekTRootPreimage pcekTRootP0 pcekTRootP1
      pcekTRootBlock0 pcekTRootBlock1 rfl rfl rfl
      ⟨1, pcekTRootP0.tail, rfl⟩ rfl
      ⟨152, pcekTRootP1.tail, rfl⟩ rfl
  have hmid : compressBlock sha256IV pcekTRootBlock0 = pcekTRootOut0 := by
    rw [compressBlock_of_trace sha256IV pcekTRootBlock0 pcekTRootWExt0 pcekTRootStates0 rfl rfl]
    rfl
  rw [hblk, hmid,
      compressBlock_of_trace pcekTRootOut0 pcekTRootBlock1 pcekTRootWExt1 pcekTRootStates1 rfl rfl]
  rfl

/-- Concrete 2-leaf RFC 6962 Merkle inclusion verification over real `CryptoPrim.sha256Bytes`:
    both `leaf0 = "abc"` and `leaf1 = "def"` verify against `root = H(0x01 || H(0x00 || leaf0) || H(0x00 || leaf1))`. -/
theorem pcek_rfc6962_merkle_inclusion_verified :
    let leaf0 : List Nat := [97, 98, 99]
    let leaf1 : List Nat := [100, 101, 102]
    let root := merkleNodeHash (merkleLeafHash leaf0) (merkleLeafHash leaf1)
    verifyMerkleInclusion leaf0 [(false, merkleLeafHash leaf1)] root = true ∧
    verifyMerkleInclusion leaf1 [(true, merkleLeafHash leaf0)] root = true := by
  dsimp only [verifyMerkleInclusion, merkleWalk]
  exact ⟨pcekNatListEq_refl _, pcekNatListEq_refl _⟩

/-- Concrete 2-leaf RFC 6962 Merkle tamper rejection over real `CryptoPrim.sha256Bytes`:
    flipping 1 byte (`[97, 98, 99] -> [97, 98, 100]`) fails inclusion verification (`= false`). -/
theorem pcek_rfc6962_merkle_tamper_rejected :
    let leaf0 : List Nat := [97, 98, 99]
    let leaf1 : List Nat := [100, 101, 102]
    let root := merkleNodeHash (merkleLeafHash leaf0) (merkleLeafHash leaf1)
    verifyMerkleInclusion [97, 98, 100] [(false, merkleLeafHash leaf1)] root = false := by
  dsimp only [verifyMerkleInclusion, merkleWalk]
  rw [pcek_troot_hash_eq, pcek_root_hash_eq]
  rfl

/-! ### 10. Deterministic 8-Opcode Fuel-Bounded Proof-Carrying Bytecode VM + Landlock Triple-Jail -/

/-- Maximum operand stack depth for the deterministic PCEK bytecode VM. -/
def PCEK_VM_MAX_STACK : Nat := 64

/-- Unsigned 64-bit wrap modulus `2^64`. -/
def PCEK_U64_MOD : Nat := 2^64

private theorem pcek_u64_mod_pos : 0 < PCEK_U64_MOD := by decide

/-- Constructive 4-bit nibble bitwise XOR (`[]` zero-axiom, strictly `< 16`). -/
def pcekXorNibble (a b : Nat) : Nat :=
  let b0 := (a % 2 + b % 2) % 2
  let a1 := a / 2; let b1' := b / 2
  let b1 := (a1 % 2 + b1' % 2) % 2
  let a2 := a1 / 2; let b2' := b1' / 2
  let b2 := (a2 % 2 + b2' % 2) % 2
  let a3 := a2 / 2; let b3' := b2' / 2
  let b3 := (a3 % 2 + b3' % 2) % 2
  b0 + 2 * b1 + 4 * b2 + 8 * b3

private theorem pcek_xor_nibble_lt (a b : Nat) : pcekXorNibble a b < 16 := by
  unfold pcekXorNibble
  have h0 : (a % 2 + b % 2) % 2 ≤ 1 := Nat.le_of_lt_succ (Nat.mod_lt _ (Nat.succ_pos 1))
  have h1 : ((a / 2) % 2 + (b / 2) % 2) % 2 ≤ 1 := Nat.le_of_lt_succ (Nat.mod_lt _ (Nat.succ_pos 1))
  have h2 : ((a / 2 / 2) % 2 + (b / 2 / 2) % 2) % 2 ≤ 1 := Nat.le_of_lt_succ (Nat.mod_lt _ (Nat.succ_pos 1))
  have h3 : ((a / 2 / 2 / 2) % 2 + (b / 2 / 2 / 2) % 2) % 2 ≤ 1 := Nat.le_of_lt_succ (Nat.mod_lt _ (Nat.succ_pos 1))
  have m1 : 2 * (((a / 2) % 2 + (b / 2) % 2) % 2) ≤ 2 := Nat.mul_le_mul_left 2 h1
  have m2 : 4 * (((a / 2 / 2) % 2 + (b / 2 / 2) % 2) % 2) ≤ 4 := Nat.mul_le_mul_left 4 h2
  have m3 : 8 * (((a / 2 / 2 / 2) % 2 + (b / 2 / 2 / 2) % 2) % 2) ≤ 8 := Nat.mul_le_mul_left 8 h3
  exact Nat.lt_succ_of_le (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add h0 m1) m2) m3)

/-- Constructive `k`-nibble (`4*k`-bit) bitwise XOR (`[]` zero-axiom, zero `Classical.choice`). -/
def pcekXorNibbles : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | k + 1, a, b => pcekXorNibble a b + 16 * pcekXorNibbles k (a / 16) (b / 16)

private theorem pcek_xor_nibbles_lt : ∀ (k a b : Nat), pcekXorNibbles k a b < 16 ^ k
  | 0, _, _ => Nat.zero_lt_one
  | k + 1, a, b => by
    unfold pcekXorNibbles
    have hlo : pcekXorNibble a b < 16 := pcek_xor_nibble_lt a b
    have hhi : pcekXorNibbles k (a / 16) (b / 16) < 16 ^ k := pcek_xor_nibbles_lt k (a / 16) (b / 16)
    have hmul : 16 * (pcekXorNibbles k (a / 16) (b / 16) + 1) ≤ 16 * 16 ^ k :=
      Nat.mul_le_mul_left 16 hhi
    have hstep : pcekXorNibble a b + 16 * pcekXorNibbles k (a / 16) (b / 16) <
        16 + 16 * pcekXorNibbles k (a / 16) (b / 16) :=
      Nat.add_lt_add_right hlo _
    have hrew : 16 + 16 * pcekXorNibbles k (a / 16) (b / 16) =
        16 * (pcekXorNibbles k (a / 16) (b / 16) + 1) := by
      rw [Nat.mul_succ, Nat.add_comm]
    rw [hrew] at hstep
    have hpow : 16 * 16 ^ k = 16 ^ (k + 1) := by
      rw [Nat.pow_succ, Nat.mul_comm]
    rw [hpow] at hmul
    exact Nat.lt_of_lt_of_le hstep hmul

/-- Constructive 64-bit bitwise XOR equivalent to `Nat.xor (a % 2^64) (b % 2^64)` with zero `Classical.choice`. -/
def pcekXor64 (a b : Nat) : Nat :=
  pcekXorNibbles 16 a b

private theorem pcek_xor64_lt (a b : Nat) : pcekXor64 a b < PCEK_U64_MOD :=
  pcek_xor_nibbles_lt 16 a b

/-- Flat 8-opcode deterministic stack-VM instruction set (`deriving DecidableEq` only).
    Cross-language wire convention matched bit-for-bit by Lean, Rust, `.wasm`, and C11:
      - `0x01` + 8-byte little-endian `u64` -> `push imm` (pushes `imm % 2^64`)
      - `0x02` -> `add`  (pops `b`, then `a`; pushes `(a + b) % 2^64`)
      - `0x03` -> `sub`  (pops `b`, then `a`; pushes `(a + 2^64 - b) % 2^64`)
      - `0x04` -> `mul`  (pops `b`, then `a`; pushes `(a * b) % 2^64`)
      - `0x05` -> `xor`  (pops `b`, then `a`; pushes `Nat.xor (a % 2^64) (b % 2^64)` via `pcekXor64`)
      - `0x06` -> `dup`  (duplicates top of stack)
      - `0x07` -> `swap` (swaps top two stack entries)
      - `0x08` -> `halt` (stops and returns top of stack)
    Max stack depth: `PCEK_VM_MAX_STACK = 64`. -/
inductive PcekOp where
  | push (imm : Nat)
  | add
  | sub
  | mul
  | xor
  | dup
  | swap
  | halt
  deriving DecidableEq

/-- Deterministic execution outcome of the fuel-bounded PCEK bytecode VM. -/
inductive PcekVmResult where
  | ok (val : Nat) (steps : Nat)
  | outOfFuel
  | stackUnderflow
  | stackOverflow
  | invalidPc
  deriving DecidableEq

/-- Structural instruction fetch (`[]` zero-axiom, avoids `List.get?` `Classical.choice`). -/
def pcekGetOp : List PcekOp → Nat → Option PcekOp
  | [], _ => none
  | op :: _, 0 => some op
  | _ :: ops, n + 1 => pcekGetOp ops n

/-- Structurally fuel-recursive execution loop for the 8-opcode PCEK bytecode VM (ZERO `partial`). -/
def pcekVmLoop (prog : List PcekOp) : Nat → Nat → List Nat → Nat → PcekVmResult
  | 0, _, _, _ => .outOfFuel
  | rem + 1, pc, stack, steps =>
    match pcekGetOp prog pc with
    | none => .invalidPc
    | some op =>
      match op with
      | .push imm =>
        match Nat.blt stack.length PCEK_VM_MAX_STACK with
        | true => pcekVmLoop prog rem (pc + 1) ((imm % PCEK_U64_MOD) :: stack) (steps + 1)
        | false => .stackOverflow
      | .add =>
        match stack with
        | [] => .stackUnderflow
        | b :: tl =>
          match tl with
          | [] => .stackUnderflow
          | a :: rest =>
            pcekVmLoop prog rem (pc + 1) (((a + b) % PCEK_U64_MOD) :: rest) (steps + 1)
      | .sub =>
        match stack with
        | [] => .stackUnderflow
        | b :: tl =>
          match tl with
          | [] => .stackUnderflow
          | a :: rest =>
            let v := (a % PCEK_U64_MOD + PCEK_U64_MOD - b % PCEK_U64_MOD) % PCEK_U64_MOD
            pcekVmLoop prog rem (pc + 1) (v :: rest) (steps + 1)
      | .mul =>
        match stack with
        | [] => .stackUnderflow
        | b :: tl =>
          match tl with
          | [] => .stackUnderflow
          | a :: rest =>
            pcekVmLoop prog rem (pc + 1) (((a * b) % PCEK_U64_MOD) :: rest) (steps + 1)
      | .xor =>
        match stack with
        | [] => .stackUnderflow
        | b :: tl =>
          match tl with
          | [] => .stackUnderflow
          | a :: rest =>
            pcekVmLoop prog rem (pc + 1) (pcekXor64 a b :: rest) (steps + 1)
      | .dup =>
        match stack with
        | [] => .stackUnderflow
        | a :: rest =>
          match Nat.blt (a :: rest).length PCEK_VM_MAX_STACK with
          | true => pcekVmLoop prog rem (pc + 1) (a :: a :: rest) (steps + 1)
          | false => .stackOverflow
      | .swap =>
        match stack with
        | [] => .stackUnderflow
        | b :: tl =>
          match tl with
          | [] => .stackUnderflow
          | a :: rest =>
            pcekVmLoop prog rem (pc + 1) (a :: b :: rest) (steps + 1)
      | .halt =>
        match stack with
        | [] => .stackUnderflow
        | top :: _ => .ok top (steps + 1)

/-- Deterministic 8-opcode fuel-bounded proof-carrying bytecode VM entry point. -/
def pcekVmExec (prog : List PcekOp) (fuel : Nat) : PcekVmResult :=
  pcekVmLoop prog fuel 0 [] 0

private theorem pcek_mem_cons_lt {x y : Nat} {xs : List Nat}
    (hy : y < PCEK_U64_MOD) (hxs : ∀ z, z ∈ xs → z < PCEK_U64_MOD)
    (hm : x ∈ y :: xs) : x < PCEK_U64_MOD := by
  cases hm with
  | head => exact hy
  | tail _ htail => exact hxs x htail

private theorem pcek_mem_tail_lt {y : Nat} {xs : List Nat}
    (h : ∀ z, z ∈ y :: xs → z < PCEK_U64_MOD) :
    ∀ z, z ∈ xs → z < PCEK_U64_MOD :=
  fun z hz => h z (List.Mem.tail y hz)

private theorem pcek_steps_add_comm (steps rem : Nat) :
    steps + 1 + rem = steps + (rem + 1) := by
  rw [Nat.add_assoc, Nat.add_comm 1 rem]

private theorem pcekVmLoop_ok_bounds (prog : List PcekOp) :
    ∀ (rem pc steps val finalSteps : Nat) (stack : List Nat),
      (∀ x, x ∈ stack → x < PCEK_U64_MOD) →
      pcekVmLoop prog rem pc stack steps = .ok val finalSteps →
      finalSteps ≤ steps + rem ∧ val < PCEK_U64_MOD
  | 0, _, _, _, _, _, _, h => by cases h
  | rem + 1, pc, steps, val, finalSteps, stack, hstack, h => by
    unfold pcekVmLoop at h
    cases hop : pcekGetOp prog pc with
    | none =>
      rw [hop] at h
      cases h
    | some op =>
      rw [hop] at h
      cases op with
      | push imm =>
        dsimp only at h
        cases hlen : Nat.blt stack.length PCEK_VM_MAX_STACK with
        | false =>
          rw [hlen] at h
          cases h
        | true =>
          rw [hlen] at h
          dsimp only at h
          have hst' : ∀ x, x ∈ (imm % PCEK_U64_MOD) :: stack → x < PCEK_U64_MOD :=
            fun _ hm => pcek_mem_cons_lt (Nat.mod_lt imm pcek_u64_mod_pos) hstack hm
          have ih := pcekVmLoop_ok_bounds prog rem (pc + 1) (steps + 1) val finalSteps
            ((imm % PCEK_U64_MOD) :: stack) hst' h
          rw [pcek_steps_add_comm] at ih
          exact ih
      | add =>
        dsimp only at h
        cases stack with
        | nil => cases h
        | cons b tl =>
          cases tl with
          | nil => cases h
          | cons a rest =>
            have hrest := pcek_mem_tail_lt (pcek_mem_tail_lt hstack)
            have hst' : ∀ x, x ∈ ((a + b) % PCEK_U64_MOD) :: rest → x < PCEK_U64_MOD :=
              fun _ hm => pcek_mem_cons_lt (Nat.mod_lt (a + b) pcek_u64_mod_pos) hrest hm
            have ih := pcekVmLoop_ok_bounds prog rem (pc + 1) (steps + 1) val finalSteps
              (((a + b) % PCEK_U64_MOD) :: rest) hst' h
            rw [pcek_steps_add_comm] at ih
            exact ih
      | sub =>
        dsimp only at h
        cases stack with
        | nil => cases h
        | cons b tl =>
          cases tl with
          | nil => cases h
          | cons a rest =>
            have hrest := pcek_mem_tail_lt (pcek_mem_tail_lt hstack)
            have hv : (a % PCEK_U64_MOD + PCEK_U64_MOD - b % PCEK_U64_MOD) % PCEK_U64_MOD < PCEK_U64_MOD :=
              Nat.mod_lt _ pcek_u64_mod_pos
            have hst' : ∀ x, x ∈ ((a % PCEK_U64_MOD + PCEK_U64_MOD - b % PCEK_U64_MOD) % PCEK_U64_MOD) :: rest → x < PCEK_U64_MOD :=
              fun _ hm => pcek_mem_cons_lt hv hrest hm
            have ih := pcekVmLoop_ok_bounds prog rem (pc + 1) (steps + 1) val finalSteps
              (((a % PCEK_U64_MOD + PCEK_U64_MOD - b % PCEK_U64_MOD) % PCEK_U64_MOD) :: rest) hst' h
            rw [pcek_steps_add_comm] at ih
            exact ih
      | mul =>
        dsimp only at h
        cases stack with
        | nil => cases h
        | cons b tl =>
          cases tl with
          | nil => cases h
          | cons a rest =>
            have hrest := pcek_mem_tail_lt (pcek_mem_tail_lt hstack)
            have hst' : ∀ x, x ∈ ((a * b) % PCEK_U64_MOD) :: rest → x < PCEK_U64_MOD :=
              fun _ hm => pcek_mem_cons_lt (Nat.mod_lt (a * b) pcek_u64_mod_pos) hrest hm
            have ih := pcekVmLoop_ok_bounds prog rem (pc + 1) (steps + 1) val finalSteps
              (((a * b) % PCEK_U64_MOD) :: rest) hst' h
            rw [pcek_steps_add_comm] at ih
            exact ih
      | xor =>
        dsimp only at h
        cases stack with
        | nil => cases h
        | cons b tl =>
          cases tl with
          | nil => cases h
          | cons a rest =>
            have hrest := pcek_mem_tail_lt (pcek_mem_tail_lt hstack)
            have hst' : ∀ x, x ∈ (pcekXor64 a b) :: rest → x < PCEK_U64_MOD :=
              fun _ hm => pcek_mem_cons_lt (pcek_xor64_lt a b) hrest hm
            have ih := pcekVmLoop_ok_bounds prog rem (pc + 1) (steps + 1) val finalSteps
              ((pcekXor64 a b) :: rest) hst' h
            rw [pcek_steps_add_comm] at ih
            exact ih
      | dup =>
        dsimp only at h
        cases stack with
        | nil => cases h
        | cons a rest =>
          dsimp only at h
          cases hlen : Nat.blt (a :: rest).length PCEK_VM_MAX_STACK with
          | false =>
            rw [hlen] at h
            cases h
          | true =>
            rw [hlen] at h
            dsimp only at h
            have ha : a < PCEK_U64_MOD := hstack a (List.Mem.head rest)
            have hst' : ∀ x, x ∈ a :: a :: rest → x < PCEK_U64_MOD :=
              fun _ hm => pcek_mem_cons_lt ha hstack hm
            have ih := pcekVmLoop_ok_bounds prog rem (pc + 1) (steps + 1) val finalSteps
              (a :: a :: rest) hst' h
            rw [pcek_steps_add_comm] at ih
            exact ih
      | swap =>
        dsimp only at h
        cases stack with
        | nil => cases h
        | cons b tl =>
          cases tl with
          | nil => cases h
          | cons a rest =>
            have hb : b < PCEK_U64_MOD := hstack b (List.Mem.head (a :: rest))
            have ha : a < PCEK_U64_MOD := hstack a (List.Mem.tail b (List.Mem.head rest))
            have hrest := pcek_mem_tail_lt (pcek_mem_tail_lt hstack)
            have hst' : ∀ x, x ∈ a :: b :: rest → x < PCEK_U64_MOD :=
              fun _ hm => pcek_mem_cons_lt ha (fun _ hm2 => pcek_mem_cons_lt hb hrest hm2) hm
            have ih := pcekVmLoop_ok_bounds prog rem (pc + 1) (steps + 1) val finalSteps
              (a :: b :: rest) hst' h
            rw [pcek_steps_add_comm] at ih
            exact ih
      | halt =>
        dsimp only at h
        cases stack with
        | nil => cases h
        | cons top rest =>
          injection h with hval hsteps
          rw [← hval, ← hsteps]
          have hle : steps + 1 ≤ steps + (rem + 1) :=
            Nat.add_le_add_left (Nat.succ_le_succ (Nat.zero_le rem)) steps
          exact ⟨hle, hstack top (List.Mem.head rest)⟩

/-- Any successful VM halt terminates within the allotted fuel budget and yields a canonical `u64` (`< 2^64`). -/
theorem pcek_vm_terminates_within_fuel (prog : List PcekOp) (fuel val steps : Nat)
    (h : pcekVmExec prog fuel = .ok val steps) :
    steps ≤ fuel ∧ val < 2^64 := by
  have hnil : ∀ x, x ∈ ([] : List Nat) → x < PCEK_U64_MOD := fun _ hm => nomatch hm
  have hb := pcekVmLoop_ok_bounds prog fuel 0 0 val steps [] hnil h
  rw [Nat.zero_add] at hb
  exact hb

/-- Executing any program with `fuel = 0` unconditionally returns `.outOfFuel`. -/
theorem pcek_vm_zero_fuel_out_of_fuel (prog : List PcekOp) :
    pcekVmExec prog 0 = .outOfFuel := rfl

/-- Canonical VM program 1 (`(7 * 6 + 11) ^ (7 * 6 + 11) + 42 = 42` in 10 steps). -/
def pcekCanonicalProg1 : List PcekOp :=
  [.push 7, .push 6, .mul, .push 11, .add, .dup, .xor, .push 42, .add, .halt]

/-- Canonical VM program 2 (`((100 - 37) * 3) ^ 5 = 189 ^ 5 = 184` in 8 steps). -/
def pcekCanonicalProg2 : List PcekOp :=
  [.push 100, .push 37, .sub, .push 3, .mul, .push 5, .xor, .halt]

/-- Canonical VM program 1 evaluates deterministically to `.ok 42 10` under `fuel := 32`. -/
theorem pcek_vm_canonical_prog1 :
    pcekVmExec [.push 7, .push 6, .mul, .push 11, .add, .dup, .xor, .push 42, .add, .halt] 32 =
      .ok 42 10 := rfl

/-- Canonical VM program 2 evaluates deterministically to `.ok 184 8` (`189 XOR 5 = 184`) under `fuel := 32`. -/
theorem pcek_vm_canonical_prog2 :
    pcekVmExec [.push 100, .push 37, .sub, .push 3, .mul, .push 5, .xor, .halt] 32 =
      .ok 184 8 := rfl

/-- Triple-jail OS execution-kernel state extending `OsSandboxState` with Landlock filesystem
    confinement and read-only sealed code `mmap` (`PROT_READ | PROT_EXEC`, zero `PROT_WRITE`). -/
structure OsTripleJailState where
  base : OsSandboxState
  landlockFsRestricted : Bool
  sealedCodeMmapReadOnly : Bool
  deriving DecidableEq

/-- Fail-closed OS triple-jail admission gate (`memfd 0xF` + cap attenuation + seccomp +
    Landlock FS restriction + sealed read-only code `mmap`). -/
def osTripleJailAdmit (s : OsTripleJailState) : Bool :=
  osSandboxAdmit s.base && s.landlockFsRestricted && s.sealedCodeMmapReadOnly

/-- Passing `osTripleJailAdmit` guarantees full `OsSandboxState` invariants plus Landlock FS
    restriction and sealed read-only code `mmap`. -/
theorem pcek_os_triple_jail_sound (s : OsTripleJailState) (h : osTripleJailAdmit s = true) :
    andBits 4 s.base.seals REQUIRED_SEALS = REQUIRED_SEALS ∧
    andNotBits 8 s.base.requestedCapMask (effectiveCapMask s.base.parentCapMask s.base.childCapMask) = 0 ∧
    andNotBits 8 (effectiveCapMask s.base.parentCapMask s.base.childCapMask) s.base.parentCapMask = 0 ∧
    andNotBits 8 (effectiveCapMask s.base.parentCapMask s.base.childCapMask) s.base.childCapMask = 0 ∧
    s.base.noNewPrivs = true ∧
    s.base.seccompEnabled = true ∧
    s.base.deniedSyscallsBlocked = true ∧
    s.base.sealedWriteDenied = true ∧
    s.landlockFsRestricted = true ∧
    s.sealedCodeMmapReadOnly = true := by
  unfold osTripleJailAdmit at h
  obtain ⟨h12, h3⟩ := pcek_bool_and_elim h
  obtain ⟨h1, h2⟩ := pcek_bool_and_elim h12
  have sBase := osSandboxAdmit_sound s.base h1
  exact ⟨sBase.1, sBase.2.1, sBase.2.2.1, sBase.2.2.2.1, sBase.2.2.2.2.1,
         sBase.2.2.2.2.2.1, sBase.2.2.2.2.2.2.1, sBase.2.2.2.2.2.2.2, h2, h3⟩

/-- Disabling Landlock FS confinement unconditionally fails `osTripleJailAdmit`. -/
theorem osTripleJail_rejects_no_landlock (s : OsTripleJailState)
    (h : s.landlockFsRestricted = false) :
    osTripleJailAdmit s = false := by
  unfold osTripleJailAdmit
  rw [h, pcek_bool_and_false_right]
  rfl

/-! ### 11. Palomar `8/8` Closure (`OssPalomar8State`) & Coupled Master Soundness (`PcekMasterState`) -/

/-- Open-source Palomar 8/8 state extending `OssPalomar7State` with Kernel `#8` (Refuto
    vacuity / dead-hypothesis audit: strictly `0` vacuous theorems allowed). -/
structure OssPalomar8State where
  base : OssPalomar7State
  k8RefutoVacuityCount : Nat
  deriving DecidableEq

/-- Fail-closed Open Source Palomar 8/8 admission gate (`Palomar 7/7` + `k8RefutoVacuityCount = 0`). -/
def ossPalomar8Admit (o : OssPalomar8State) : Bool :=
  ossPalomar7Admit o.base && Nat.beq o.k8RefutoVacuityCount 0

/-- Passing `ossPalomar8Admit` certifies full Palomar 7/7 invariants plus zero K8 Refuto vacuity. -/
theorem ossPalomar8Admit_sound (o : OssPalomar8State) (h : ossPalomar8Admit o = true) :
    o.base.k1To5Passed = 5 ∧
    o.base.k6SmuggledCount = 0 ∧
    o.base.k7InitHits = 0 ∧
    o.base.k7TrustCriticalViolations = 0 ∧
    o.base.dualTcbBps ≤ 500 ∧
    0 < o.base.mutantsTotal ∧
    o.base.mutantsCaught = o.base.mutantsTotal ∧
    o.base.externalDeps = 0 ∧
    o.k8RefutoVacuityCount = 0 := by
  unfold ossPalomar8Admit at h
  obtain ⟨h7, h8⟩ := pcek_bool_and_elim h
  have s7 := ossPalomar7Admit_sound o.base h7
  exact ⟨s7.1, s7.2.1, s7.2.2.1, s7.2.2.2.1, s7.2.2.2.2.1,
         s7.2.2.2.2.2.1, s7.2.2.2.2.2.2.1, s7.2.2.2.2.2.2.2, Nat.eq_of_beq_eq_true h8⟩

/-- Any Kernel `#8` Refuto vacuity finding (`0 < k8RefutoVacuityCount`) fails closed. -/
theorem ossPalomar8_rejects_k8_vacuity (o : OssPalomar8State)
    (h : 0 < o.k8RefutoVacuityCount) :
    ossPalomar8Admit o = false := by
  unfold ossPalomar8Admit
  rw [pcek_nat_beq_false_of_pos o.k8RefutoVacuityCount h, pcek_bool_and_false_right]

/-- Check whether fuel-bounded `pcekVmExec` halts with `.ok expectedVal _`. -/
def pcekVmMatchesExpected (prog : List PcekOp) (fuel expectedVal : Nat) : Bool :=
  match pcekVmExec prog fuel with
  | .ok v _ => Nat.beq v expectedVal
  | .outOfFuel => false
  | .stackUnderflow => false
  | .stackOverflow => false
  | .invalidPc => false

/-- Unified Wave 94 Palomar 8/8 Proof-Carrying Execution Kernel master state combining OS Triple-Jail,
    Ed25519 RFC 8032 curve/canonicality + domain-bound SHA-256 receipts, BFT C2SP TLog quorum,
    FSRS learning mastery, Counterexample-Before-Proof ZPD teaching, Palomar 8/8 OSS closure,
    and deterministic 8-opcode fuel-bounded bytecode VM execution. -/
structure PcekMasterState where
  os : OsTripleJailState
  crypto : CryptoReceiptState
  edY : Nat
  edS : Nat
  curveX : Nat
  curveY : Nat
  tlog : TLogQuorumState
  learning : LearningMasteryState
  teaching : TeachingGateState
  oss : OssPalomar8State
  vmProg : List PcekOp
  vmFuel : Nat
  vmExpectedVal : Nat
  deriving DecidableEq

/-- Unified fail-closed Wave 94 Palomar 8/8 PCEK master admission gate. -/
def pcekMasterAdmit (m : PcekMasterState) : Bool :=
  osTripleJailAdmit m.os &&
  cryptoReceiptAdmit m.crypto &&
  ed25519StrictAdmit m.edY m.edS &&
  onEd25519Curve m.curveX m.curveY &&
  tlogQuorumAdmit m.tlog &&
  learningMasteryAdmit m.learning &&
  teachingGateAdmit m.teaching &&
  ossPalomar8Admit m.oss &&
  pcekVmMatchesExpected m.vmProg m.vmFuel m.vmExpectedVal

/-- Canonical Wave 94 Palomar 8/8 PCEK master witness inhabiting all 6 pillars + RFC 8032 `B` + VM. -/
def canonicalPcekMaster : PcekMasterState :=
  { os := ⟨canonicalPcekBundle.os, true, true⟩
    crypto := canonicalPcekBundle.crypto
    edY := ED25519_BY
    edS := 42
    curveX := ED25519_BX
    curveY := ED25519_BY
    tlog := canonicalPcekBundle.tlog
    learning := canonicalPcekBundle.learning
    teaching := canonicalPcekBundle.teaching
    oss := ⟨canonicalPcekBundle.oss, 0⟩
    vmProg := pcekCanonicalProg1
    vmFuel := 32
    vmExpectedVal := 42 }

/-- Master Six-Pillar Soundness (Wave 94 Palomar 8/8): passing `pcekMasterAdmit` jointly certifies
    OS triple-jail (`memfd 0xF` + cap attenuation + seccomp + Landlock + RO code `mmap`), strict
    RFC 8032 Ed25519 canonicality & on-curve point + domain-bound receipt, monotonic BFT C2SP TLog
    with RFC 6962 separation, prerequisite-gated non-decreasing FSRS mastery, zero-leakage
    Counterexample-Before-Proof ZPD teaching, Palomar 8/8 (incl. `k8RefutoVacuityCount = 0`),
    and deterministic fuel-bounded bytecode VM termination (`steps ≤ vmFuel ∧ vmExpectedVal < 2^64`). -/
theorem pcek_six_pillar_master_sound (m : PcekMasterState) (payload leftHash rightHash : List Nat)
    (h : pcekMasterAdmit m = true) :
    (andBits 4 m.os.base.seals REQUIRED_SEALS = REQUIRED_SEALS ∧
     andNotBits 8 m.os.base.requestedCapMask
       (effectiveCapMask m.os.base.parentCapMask m.os.base.childCapMask) = 0 ∧
     m.os.base.noNewPrivs = true ∧ m.os.base.seccompEnabled = true ∧
     m.os.landlockFsRestricted = true ∧ m.os.sealedCodeMmapReadOnly = true) ∧
    (m.crypto.sigLen = 64 ∧ m.crypto.pubKeyLen = 32 ∧
     m.crypto.domainTagOk = true ∧ m.crypto.sCanonical = true ∧
     m.crypto.ed25519Verified = true ∧ m.crypto.digestMatches = true ∧
     m.edY < P25519 ∧ m.edS < ED25519_L ∧ onEd25519Curve m.curveX m.curveY = true) ∧
    (m.tlog.oldTreeSize ≤ m.tlog.newTreeSize ∧
     3 * m.tlog.maxByzantine + 1 ≤ m.tlog.totalWitnesses ∧
     2 * m.tlog.maxByzantine + 1 ≤ m.tlog.signedDistinctWitnesses ∧
     m.tlog.duplicateWitnessCount = 0 ∧
     merkleLeafPreimage payload ≠ merkleInnerPreimage leftHash rightHash) ∧
    (andNotBits 16 m.learning.prereqMask m.learning.masteredMask = 0 ∧
     m.learning.recalled = true ∧
     m.learning.stabBeforeBps ≤ m.learning.stabAfterBps ∧
     m.learning.stabAfterBps ≤ fsrsMaxStabilityBps) ∧
    (m.teaching.counterexampleTriggered = true ∧
     m.teaching.counterexampleRound < m.teaching.proofCreditRound ∧
     m.teaching.solutionLeaked = false ∧
     pcekTeachingCredit m.teaching ≤ m.teaching.maxCredit) ∧
    (m.oss.base.k1To5Passed = 5 ∧ m.oss.base.k6SmuggledCount = 0 ∧
     m.oss.base.k7InitHits = 0 ∧ m.oss.base.k7TrustCriticalViolations = 0 ∧
     m.oss.base.dualTcbBps ≤ 500 ∧ m.oss.base.mutantsCaught = m.oss.base.mutantsTotal ∧
     m.oss.base.externalDeps = 0 ∧ m.oss.k8RefutoVacuityCount = 0) ∧
    (∃ steps, pcekVmExec m.vmProg m.vmFuel = .ok m.vmExpectedVal steps ∧
     steps ≤ m.vmFuel ∧ m.vmExpectedVal < 2^64) := by
  unfold pcekMasterAdmit at h
  obtain ⟨h12345678, hVm⟩ := pcek_bool_and_elim h
  obtain ⟨h1234567, hOss⟩ := pcek_bool_and_elim h12345678
  obtain ⟨h123456, hTeach⟩ := pcek_bool_and_elim h1234567
  obtain ⟨h12345, hLearn⟩ := pcek_bool_and_elim h123456
  obtain ⟨h1234, hTlog⟩ := pcek_bool_and_elim h12345
  obtain ⟨h123, hCurve⟩ := pcek_bool_and_elim h1234
  obtain ⟨h12, hStrict⟩ := pcek_bool_and_elim h123
  obtain ⟨hOs, hCry⟩ := pcek_bool_and_elim h12
  have sOs := pcek_os_triple_jail_sound m.os hOs
  have sCry := cryptoReceiptAdmit_sound m.crypto hCry
  unfold ed25519StrictAdmit at hStrict
  obtain ⟨hEdY, hEdS⟩ := pcek_bool_and_elim hStrict
  have sTlog := tlogQuorumAdmit_sound m.tlog payload leftHash rightHash hTlog
  have sLearn := learningMasteryAdmit_sound m.learning hLearn
  have sTeach := teachingGateAdmit_sound m.teaching hTeach
  have sOss := ossPalomar8Admit_sound m.oss hOss
  have hVmEx : ∃ steps, pcekVmExec m.vmProg m.vmFuel = .ok m.vmExpectedVal steps ∧
      steps ≤ m.vmFuel ∧ m.vmExpectedVal < 2^64 := by
    unfold pcekVmMatchesExpected at hVm
    cases hexec : pcekVmExec m.vmProg m.vmFuel with
    | outOfFuel => rw [hexec] at hVm; cases hVm
    | stackUnderflow => rw [hexec] at hVm; cases hVm
    | stackOverflow => rw [hexec] at hVm; cases hVm
    | invalidPc => rw [hexec] at hVm; cases hVm
    | ok v steps =>
      rw [hexec] at hVm
      have hveq : v = m.vmExpectedVal := Nat.eq_of_beq_eq_true hVm
      have hexec' : pcekVmExec m.vmProg m.vmFuel = .ok m.vmExpectedVal steps := by
        rw [hexec, hveq]
      have hb := pcek_vm_terminates_within_fuel m.vmProg m.vmFuel m.vmExpectedVal steps hexec'
      subst hveq
      exact ⟨steps, rfl, hb.1, hb.2⟩
  exact ⟨⟨sOs.1, sOs.2.1, sOs.2.2.2.2.1, sOs.2.2.2.2.2.1, sOs.2.2.2.2.2.2.2.2.1, sOs.2.2.2.2.2.2.2.2.2⟩,
         ⟨sCry.1, sCry.2.1, sCry.2.2.1, sCry.2.2.2.1, sCry.2.2.2.2.2.2.1, sCry.2.2.2.2.2.2.2,
          Nat.le_of_ble_eq_true hEdY, Nat.le_of_ble_eq_true hEdS, hCurve⟩,
         ⟨sTlog.1, sTlog.2.2.2.1, sTlog.2.2.2.2.1, sTlog.2.2.2.2.2.2.1, sTlog.2.2.2.2.2.2.2.2.2.2.2.1⟩,
         ⟨sLearn.1, sLearn.2.2.2.2.2.2.1, sLearn.2.2.2.2.2.2.2.2.1, sLearn.2.2.2.2.2.2.2.2.2⟩,
         ⟨sTeach.1, sTeach.2.2.1, sTeach.2.2.2.1, pcekTeachingCredit_le_max m.teaching⟩,
         ⟨sOss.1, sOss.2.1, sOss.2.2.1, sOss.2.2.2.1, sOss.2.2.2.2.1, sOss.2.2.2.2.2.2.1,
          sOss.2.2.2.2.2.2.2.1, sOss.2.2.2.2.2.2.2.2⟩,
         hVmEx⟩

/-- Concrete Non-Vacuity Witness (Wave 94 Palomar 8/8): `canonicalPcekMaster` simultaneously
    satisfies OS Triple-Jail, RFC 8032 Ed25519 base point `B` on-curve & canonicality, C2SP TLog,
    FSRS mastery, ZPD teaching, Palomar 8/8 (`k8 = 0`), and deterministic VM execution (`42` in 10 steps). -/
theorem pcek_nonvacuous_canonical :
    pcekMasterAdmit canonicalPcekMaster = true ∧
    osTripleJailAdmit canonicalPcekMaster.os = true ∧
    ed25519StrictAdmit canonicalPcekMaster.edY canonicalPcekMaster.edS = true ∧
    onEd25519Curve canonicalPcekMaster.curveX canonicalPcekMaster.curveY = true ∧
    ossPalomar8Admit canonicalPcekMaster.oss = true ∧
    pcekVmExec canonicalPcekMaster.vmProg canonicalPcekMaster.vmFuel = .ok 42 10 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

end ConstellationCore.ProofCarryingExecKernel
