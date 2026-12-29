/-
  ConstellationCore.CrossPillarFibration — Pillar 36: Unified v3.0.0 Compositional Meta-Canon
  Composing OSKernel · PQThreshold · DecentralizedCRDT · BiomeCalculus · PedagogyDSR ·
  TrustedClosure (Kernel #6) · BugCert · CoopProof · VeriTapFabric
  Pure-Init Lean 4.37.0 | 0 Mathlib | 0 Classical.choice | 0 Quot.sound | 0 sorryAx | <= {propext}

  Establishes four cross-pillar compositional theorems for ConstellationCore v3.0.0:
  1. Monoidal / Sequential `SixPillarFiber` Fibration (`fiberAdmit`, `composeFiber`):
     proves that composing any two admitted six-pillar fibers preserves OS sandbox confinement
     (0 host writes, Landlock `effectiveRights` homomorphism, seL4 capability attenuation),
     PQ threshold lattice aggregation norm bounds, cooperative pool faster-than-solo speedup,
     credit conservation, zero federated taint, Biome detritivore conservation, Pedagogy CLT
     working-memory headroom, Socratic anti-peek mastery bounds, Kernel #6 mediant closure,
     and AntiGoodhart Dual-TCB separation.
  2. Compositional Palomar Kernel #6 Closure & Mutant-Kill Monotonicity:
     proves `trustedClosure_compose_zero_smuggle`, additive smuggling counts, and
     `bugCert_union_monotone_kill` / `bugCert_strict_coverage_lift` for mutant test suites.
  3. Detritivore Counterexample Transport Functor (`liftCounterexampleToDrill`):
     functorially maps failed `BugCert.ClauseResult` + `BiomeCalculus.DetritusRecord` into
     `VeriTapFabric.SocraticRepairSession`, proving sound transport while fail-closed blocking
     pre-commit peeks, toxic detritus, and vacuous pass clauses.
  4. Zero-Axiom Concrete Non-Vacuity & Disproof Witnesses (`v3_mega_canon_concrete_witness`).
-/
import ConstellationCore.OSKernel
import ConstellationCore.PQThreshold
import ConstellationCore.DecentralizedCRDT
import ConstellationCore.BiomeCalculus
import ConstellationCore.PedagogyDSR
import ConstellationCore.TrustedClosure
import ConstellationCore.BugCert
import ConstellationCore.CoopProof
import ConstellationCore.VeriTapFabric

namespace ConstellationCore.CrossPillarFibration

/-! ### Constructive Zero-Axiom Arithmetic & Boolean Helpers -/

private theorem bool_and_elim {a b : Bool} (h : (a && b) = true) : a = true ∧ b = true := by
  cases a with
  | false => cases h
  | true =>
    cases b with
    | false => cases h
    | true => exact ⟨rfl, rfl⟩

private theorem bool_and_intro {a b : Bool} (ha : a = true) (hb : b = true) : (a && b) = true := by
  rw [ha, hb]
  rfl

private theorem bool_and_false_right : ∀ (a : Bool), (a && false) = false
  | true => rfl
  | false => rfl

private theorem bool_or_false_of_both {a b : Bool} (ha : a = false) (hb : b = false) :
    (a || b) = false := by
  rw [ha, hb]
  rfl

private theorem nat_ble_of_le (a b : Nat) (h : a ≤ b) : Nat.ble a b = true := by
  cases hle : Nat.ble a b with
  | true => rfl
  | false =>
    exfalso
    have hgt : b < a := Nat.lt_of_not_le (fun hab => by
      have ht : Nat.ble a b = true := Nat.ble_eq_true_of_le hab
      rw [ht] at hle
      cases hle)
    exact Nat.not_lt_of_ge h hgt

private theorem nat_blt_of_lt (a b : Nat) (h : a < b) : Nat.blt a b = true :=
  nat_ble_of_le (a + 1) b h

private theorem nat_lt_of_blt (a b : Nat) (h : Nat.blt a b = true) : a < b :=
  Nat.le_of_ble_eq_true h

private theorem nat_beq_of_eq (a b : Nat) (h : a = b) : Nat.beq a b = true := by
  rw [h]
  exact Nat.beq_refl b

private theorem nat_beq_false_of_pos : ∀ (n : Nat), 0 < n → Nat.beq n 0 = false
  | 0, h => nomatch h
  | _ + 1, _ => rfl

private theorem nat_blt_false_of_ge (a b : Nat) (h : b ≤ a) : Nat.blt a b = false := by
  cases hlt : Nat.blt a b with
  | false => rfl
  | true =>
    exfalso
    exact Nat.not_lt_of_ge h (nat_lt_of_blt a b hlt)

/-- Constructive zero-axiom `max` on `Nat`. -/
def natMax (a b : Nat) : Nat :=
  match Nat.ble a b with
  | true => b
  | false => a

private theorem le_natMax_left (a b : Nat) : a ≤ natMax a b := by
  unfold natMax
  cases h : Nat.ble a b with
  | true => exact Nat.le_of_ble_eq_true h
  | false => exact Nat.le_refl a

private theorem le_natMax_right (a b : Nat) : b ≤ natMax a b := by
  unfold natMax
  cases h : Nat.ble a b with
  | true => exact Nat.le_refl b
  | false =>
    exact Nat.le_of_lt (Nat.lt_of_not_le (fun hab => by
      have ht : Nat.ble a b = true := Nat.ble_eq_true_of_le hab
      rw [ht] at h
      cases h))

private theorem natMin_le_left (a b : Nat) : CoopProof.natMin a b ≤ a := by
  unfold CoopProof.natMin
  cases h : Nat.ble a b with
  | true => exact Nat.le_refl a
  | false =>
    exact Nat.le_of_lt (Nat.lt_of_not_le (fun hab => by
      have ht : Nat.ble a b = true := Nat.ble_eq_true_of_le hab
      rw [ht] at h
      cases h))

private theorem natMin_le_right (a b : Nat) : CoopProof.natMin a b ≤ b := by
  unfold CoopProof.natMin
  cases h : Nat.ble a b with
  | true => exact Nat.le_of_ble_eq_true h
  | false => exact Nat.le_refl b

private theorem lt_natMin {c a b : Nat} (ha : c < a) (hb : c < b) : c < CoopProof.natMin a b := by
  unfold CoopProof.natMin
  cases Nat.ble a b with
  | true => exact ha
  | false => exact hb

private theorem natMin_mono {a1 a2 b1 b2 : Nat} (h1 : a1 ≤ b1) (h2 : a2 ≤ b2) :
    CoopProof.natMin a1 a2 ≤ CoopProof.natMin b1 b2 := by
  unfold CoopProof.natMin
  cases ha : Nat.ble a1 a2 with
  | true =>
    cases hb : Nat.ble b1 b2 with
    | true => exact h1
    | false => exact Nat.le_trans (Nat.le_of_ble_eq_true ha) h2
  | false =>
    have ha21 : a2 ≤ a1 := Nat.le_of_lt (Nat.lt_of_not_le (fun hab => by
      have ht : Nat.ble a1 a2 = true := Nat.ble_eq_true_of_le hab
      rw [ht] at ha; cases ha))
    cases hb : Nat.ble b1 b2 with
    | true => exact Nat.le_trans ha21 h1
    | false => exact h2

/-! ### Section 1: Cross-Pillar Component Compositions -/

/-- Monoidal composition of two `CoopProof.SandboxEnvelope` instances (attenuating limits,
    conjuncting Landlock/Seccomp/NNP flags, summing host writes). -/
def composeSandbox (s1 s2 : CoopProof.SandboxEnvelope) : CoopProof.SandboxEnvelope :=
  { memOuterMiB := CoopProof.natMin s1.memOuterMiB s2.memOuterMiB
    memInnerMiB := CoopProof.natMin s1.memInnerMiB s2.memInnerMiB
    cpuOuterSec := CoopProof.natMin s1.cpuOuterSec s2.cpuOuterSec
    cpuInnerSec := CoopProof.natMin s1.cpuInnerSec s2.cpuInnerSec
    landlockRo := s1.landlockRo && s2.landlockRo
    nnpEnabled := s1.nnpEnabled && s2.nnpEnabled
    seccompBlockSocket := s1.seccompBlockSocket && s2.seccompBlockSocket
    seccompBlockPtraceMount := s1.seccompBlockPtraceMount && s2.seccompBlockPtraceMount
    hostWrites := s1.hostWrites + s2.hostWrites }

theorem composeSandbox_preserves_admit (s1 s2 : CoopProof.SandboxEnvelope)
    (h1 : CoopProof.sandboxAdmit s1 = true) (h2 : CoopProof.sandboxAdmit s2 = true) :
    CoopProof.sandboxAdmit (composeSandbox s1 s2) = true := by
  have ⟨hm1, hm1o, hc1, hc1o, hll1, hn1, hs1, hp1, hw1⟩ := CoopProof.sandboxAdmit_sound s1 h1
  have ⟨hm2, hm2o, hc2, hc2o, hll2, hn2, hs2, hp2, hw2⟩ := CoopProof.sandboxAdmit_sound s2 h2
  unfold CoopProof.sandboxAdmit composeSandbox
  refine bool_and_intro (bool_and_intro (bool_and_intro (bool_and_intro
    (bool_and_intro (bool_and_intro (bool_and_intro (bool_and_intro
      (nat_blt_of_lt 0 _ (lt_natMin hm1 hm2))
      (nat_ble_of_le _ _ (natMin_mono hm1o hm2o)))
      (nat_blt_of_lt 0 _ (lt_natMin hc1 hc2)))
      (nat_ble_of_le _ _ (natMin_mono hc1o hc2o)))
      (bool_and_intro hll1 hll2))
      (bool_and_intro hn1 hn2))
      (bool_and_intro hs1 hs2))
      (bool_and_intro hp1 hp2)) ?_
  rw [hw1, hw2]
  rfl

theorem composeSandbox_zero_host_write (s1 s2 : CoopProof.SandboxEnvelope)
    (h : CoopProof.sandboxAdmit (composeSandbox s1 s2) = true) :
    s1.hostWrites = 0 ∧ s2.hostWrites = 0 := by
  have hsum : s1.hostWrites + s2.hostWrites = 0 :=
    (CoopProof.sandboxAdmit_sound (composeSandbox s1 s2) h).2.2.2.2.2.2.2.2
  cases hw1 : s1.hostWrites with
  | zero =>
    rw [hw1, Nat.zero_add] at hsum
    exact ⟨rfl, hsum⟩
  | succ k =>
    rw [hw1, Nat.succ_add] at hsum
    exact False.elim (Nat.noConfusion hsum)

theorem composeSandbox_rejects_host_write_left (s1 s2 : CoopProof.SandboxEnvelope)
    (hw : 0 < s1.hostWrites) :
    CoopProof.sandboxAdmit (composeSandbox s1 s2) = false :=
  CoopProof.sandboxAdmit_rejects_host_write (composeSandbox s1 s2)
    (Nat.lt_of_lt_of_le hw (Nat.le_add_right s1.hostWrites s2.hostWrites))

theorem composeSandbox_rejects_host_write_right (s1 s2 : CoopProof.SandboxEnvelope)
    (hw : 0 < s2.hostWrites) :
    CoopProof.sandboxAdmit (composeSandbox s1 s2) = false :=
  CoopProof.sandboxAdmit_rejects_host_write (composeSandbox s1 s2)
    (Nat.lt_of_lt_of_le hw (Nat.le_add_left s2.hostWrites s1.hostWrites))

/-! ### OSKernel Landlock `effectiveRights` Homomorphism & Subset Preservation -/

private theorem rightsInter_comm : ∀ (a b : OSKernel.RightsMask),
    OSKernel.rightsInter a b = OSKernel.rightsInter b a
  | [], [] => rfl
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl
  | a :: as, b :: bs => by
    simp only [OSKernel.rightsInter, Bool.and_comm a b, rightsInter_comm as bs]

private theorem rightsInter_assoc : ∀ (a b c : OSKernel.RightsMask),
    OSKernel.rightsInter (OSKernel.rightsInter a b) c =
      OSKernel.rightsInter a (OSKernel.rightsInter b c)
  | [], _, _ => rfl
  | _ :: _, [], _ => rfl
  | _ :: _, _ :: _, [] => rfl
  | a :: as, b :: bs, c :: cs => by
    simp only [OSKernel.rightsInter, Bool.and_assoc a b c, rightsInter_assoc as bs cs]

private theorem effectiveRights_inter_left (l1 : List OSKernel.RightsMask) :
    ∀ (b1 b2 : OSKernel.RightsMask),
      OSKernel.effectiveRights (OSKernel.rightsInter b1 b2) l1 =
        OSKernel.rightsInter (OSKernel.effectiveRights b1 l1) b2 := by
  induction l1 with
  | nil => intro _ _; rfl
  | cons r rs ih =>
    intro b1 b2
    simp only [OSKernel.effectiveRights]
    have hsw : OSKernel.rightsInter (OSKernel.rightsInter b1 b2) r =
        OSKernel.rightsInter (OSKernel.rightsInter b1 r) b2 := by
      rw [rightsInter_assoc b1 b2 r, rightsInter_comm b2 r, ← rightsInter_assoc b1 r b2]
    rw [hsw]
    exact ih (OSKernel.rightsInter b1 r) b2

private theorem effectiveRights_append_list (l1 l2 : List OSKernel.RightsMask) :
    ∀ (b : OSKernel.RightsMask),
      OSKernel.effectiveRights b (l1 ++ l2) =
        OSKernel.effectiveRights (OSKernel.effectiveRights b l1) l2 := by
  induction l1 with
  | nil => intro _; rfl
  | cons r rs ih =>
    intro b
    simp only [List.cons_append, OSKernel.effectiveRights]
    exact ih (OSKernel.rightsInter b r)

/-- Exact Landlock ruleset homomorphism: stacking `l1 ++ l2` onto `b1 ∩ b2` equals
    intersecting the independently restricted effective rights masks. -/
theorem effectiveRights_compose_hom (b1 b2 : OSKernel.RightsMask)
    (l1 l2 : List OSKernel.RightsMask) :
    OSKernel.effectiveRights (OSKernel.rightsInter b1 b2) (l1 ++ l2) =
      OSKernel.rightsInter (OSKernel.effectiveRights b1 l1) (OSKernel.effectiveRights b2 l2) := by
  rw [effectiveRights_append_list, effectiveRights_inter_left,
      rightsInter_comm (OSKernel.effectiveRights b1 l1) b2,
      effectiveRights_inter_left, rightsInter_comm]

theorem rightsSubsetB_inter_preserve :
    ∀ (r1 r2 e1 e2 : OSKernel.RightsMask),
      OSKernel.rightsSubsetB r1 e1 = true →
      OSKernel.rightsSubsetB r2 e2 = true →
      OSKernel.rightsSubsetB (OSKernel.rightsInter r1 r2) (OSKernel.rightsInter e1 e2) = true
  | [], _, _, _, _, _ => rfl
  | _ :: _, [], _, _, _, _ => rfl
  | a1 :: as1, a2 :: as2, [], [], h1, h2 => by
    simp only [OSKernel.rightsSubsetB] at h1 h2
    have ⟨ha1, has1⟩ := bool_and_elim h1
    have ⟨ha2, has2⟩ := bool_and_elim h2
    simp only [OSKernel.rightsInter, OSKernel.rightsSubsetB]
    have hnot : (!(a1 && a2)) = true := by
      cases a1 with
      | false => rfl
      | true => cases ha1
    exact bool_and_intro hnot (rightsSubsetB_inter_preserve as1 as2 [] [] has1 has2)
  | a1 :: as1, a2 :: as2, [], _ :: es2, h1, h2 => by
    simp only [OSKernel.rightsSubsetB] at h1 h2
    have ⟨ha1, has1⟩ := bool_and_elim h1
    have ⟨_, has2⟩ := bool_and_elim h2
    simp only [OSKernel.rightsInter, OSKernel.rightsSubsetB]
    have hnot : (!(a1 && a2)) = true := by
      cases a1 with
      | false => rfl
      | true => cases ha1
    have hrec := rightsSubsetB_inter_preserve as1 as2 [] es2 has1 has2
    simp only [OSKernel.rightsInter] at hrec
    exact bool_and_intro hnot hrec
  | a1 :: as1, a2 :: as2, _ :: es1, [], h1, h2 => by
    simp only [OSKernel.rightsSubsetB] at h1 h2
    have ⟨_, has1⟩ := bool_and_elim h1
    have ⟨ha2, has2⟩ := bool_and_elim h2
    simp only [OSKernel.rightsInter, OSKernel.rightsSubsetB]
    have hnot : (!(a1 && a2)) = true := by
      cases a2 with
      | false => cases a1 <;> rfl
      | true => cases ha2
    have hrec := rightsSubsetB_inter_preserve as1 as2 es1 [] has1 has2
    have hnil : OSKernel.rightsInter es1 [] = [] := by cases es1 <;> rfl
    rw [hnil] at hrec
    exact bool_and_intro hnot hrec
  | a1 :: as1, a2 :: as2, b1 :: bs1, b2 :: bs2, h1, h2 => by
    simp only [OSKernel.rightsSubsetB] at h1 h2
    have ⟨hb1, has1⟩ := bool_and_elim h1
    have ⟨hb2, has2⟩ := bool_and_elim h2
    simp only [OSKernel.rightsInter, OSKernel.rightsSubsetB]
    have hbit : (!(a1 && a2) || (b1 && b2)) = true := by
      cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;>
        first | rfl | exact False.elim (Bool.noConfusion hb1) | exact False.elim (Bool.noConfusion hb2)
    exact bool_and_intro hbit (rightsSubsetB_inter_preserve as1 as2 bs1 bs2 has1 has2)

/-! ### VeriTapFabric seL4 Capability Attenuation Composition -/

/-- Algebraic composition of two `VeriTapFabric.SeL4CapState` witnesses via 16-bit bitwise
    attenuation on parent/mask/child and fail-closed flag propagation. -/
def composeSeL4 (s1 s2 : VeriTapFabric.SeL4CapState) : VeriTapFabric.SeL4CapState :=
  { capParent := VeriTapFabric.capAttenuate s1.capParent s2.capParent
    capMask := VeriTapFabric.capAttenuate s1.capMask s2.capMask
    capChild := VeriTapFabric.capAttenuate s1.capChild s2.capChild
    cnodeUserMapped := s1.cnodeUserMapped || s2.cnodeUserMapped
    ipcGrant := s1.ipcGrant || s2.ipcGrant
    badge := s1.badge + s2.badge
    expectedBadge := s1.expectedBadge + s2.expectedBadge
    cspaceRootValid := s1.cspaceRootValid && s2.cspaceRootValid }

theorem composeSeL4_preserves_admit (s1 s2 : VeriTapFabric.SeL4CapState)
    (h1 : VeriTapFabric.seL4Admit s1 = true) (h2 : VeriTapFabric.seL4Admit s2 = true) :
    VeriTapFabric.seL4Admit (composeSeL4 s1 s2) = true := by
  have ⟨hr1, hu1, hg1, hc1, _, hb1⟩ := VeriTapFabric.seL4Admit_sound s1 h1
  have ⟨hr2, hu2, hg2, hc2, _, hb2⟩ := VeriTapFabric.seL4Admit_sound s2 h2
  have hchild :
      VeriTapFabric.capAttenuate s1.capChild s2.capChild =
        VeriTapFabric.capAttenuate
          (VeriTapFabric.capAttenuate s1.capParent s2.capParent)
          (VeriTapFabric.capAttenuate s1.capMask s2.capMask) := by
    rw [hc1, hc2]
    rw [VeriTapFabric.capAttenuate_assoc s1.capParent s1.capMask
          (VeriTapFabric.capAttenuate s2.capParent s2.capMask)]
    rw [← VeriTapFabric.capAttenuate_assoc s1.capMask s2.capParent s2.capMask]
    rw [VeriTapFabric.capAttenuate_comm s1.capMask s2.capParent]
    rw [VeriTapFabric.capAttenuate_assoc s2.capParent s1.capMask s2.capMask]
    rw [← VeriTapFabric.capAttenuate_assoc s1.capParent s2.capParent
          (VeriTapFabric.capAttenuate s1.capMask s2.capMask)]
  have hsub :
      VeriTapFabric.capSubset
        (VeriTapFabric.capAttenuate s1.capChild s2.capChild)
        (VeriTapFabric.capAttenuate s1.capParent s2.capParent) = true := by
    rw [hchild]
    exact VeriTapFabric.capAttenuate_subset_parent _ _
  unfold VeriTapFabric.seL4Admit composeSeL4
  refine bool_and_intro (bool_and_intro (bool_and_intro (bool_and_intro (bool_and_intro
    (bool_and_intro hr1 hr2)
    (by rw [bool_or_false_of_both hu1 hu2]; rfl))
    (by rw [bool_or_false_of_both hg1 hg2]; rfl))
    (nat_beq_of_eq _ _ hchild))
    hsub)
    (nat_beq_of_eq _ _ (by rw [hb1, hb2]))

/-! ### PQThreshold Lattice Signature Aggregation Composition -/

private theorem vecAddList_assoc : ∀ (a b c : List Int),
    LinAlg.vecAddList (LinAlg.vecAddList a b) c = LinAlg.vecAddList a (LinAlg.vecAddList b c)
  | [], _, _ => rfl
  | _ :: _, [], _ => rfl
  | _ :: _, _ :: _, [] => rfl
  | x :: xs, y :: ys, z :: zs => by
    simp only [LinAlg.vecAddList, Int.add_assoc x y z, vecAddList_assoc xs ys zs]

private theorem aggVecList_append_nonempty :
    ∀ (vs1 vs2 : List (List Int)),
      vs1 ≠ [] → vs2 ≠ [] →
      PQThreshold.aggVecList (vs1 ++ vs2) =
        LinAlg.vecAddList (PQThreshold.aggVecList vs1) (PQThreshold.aggVecList vs2)
  | [], _, h1, _ => False.elim (h1 rfl)
  | [v], [], _, h2 => False.elim (h2 rfl)
  | [v], w :: ws, _, _ => rfl
  | v :: u :: rest, vs2, _, h2 => by
    have ih := aggVecList_append_nonempty (u :: rest) vs2 (by intro h; cases h) h2
    change LinAlg.vecAddList v (PQThreshold.aggVecList ((u :: rest) ++ vs2)) =
      LinAlg.vecAddList (LinAlg.vecAddList v (PQThreshold.aggVecList (u :: rest)))
        (PQThreshold.aggVecList vs2)
    rw [ih, vecAddList_assoc]

private theorem aggVecList_append_norm_le (vs1 vs2 : List (List Int)) :
    PQThreshold.vecInfNorm (PQThreshold.aggVecList (vs1 ++ vs2)) ≤
      PQThreshold.vecInfNorm (PQThreshold.aggVecList vs1) +
      PQThreshold.vecInfNorm (PQThreshold.aggVecList vs2) := by
  cases vs1 with
  | nil =>
    simp only [List.nil_append, PQThreshold.aggVecList, PQThreshold.vecInfNorm, Nat.zero_add]
    exact Nat.le_refl _
  | cons v1 r1 =>
    cases vs2 with
    | nil =>
      simp only [List.append_nil, PQThreshold.aggVecList, PQThreshold.vecInfNorm, Nat.add_zero]
      exact Nat.le_refl _
    | cons v2 r2 =>
      rw [aggVecList_append_nonempty (v1 :: r1) (v2 :: r2) (by intro h; cases h) (by intro h; cases h)]
      exact PQThreshold.vecInfNorm_add_le _ _

private theorem checkPartialSig_mono_bound (p : PQThreshold.PartialSig)
    (exp : CryptoPrim.Digest256) {b1 b2 : Nat} (hle : b1 ≤ b2)
    (h : PQThreshold.checkPartialSig p exp b1 = true) :
    PQThreshold.checkPartialSig p exp b2 = true := by
  have ⟨hd, hnorm⟩ := PQThreshold.checkPartialSig_sound p exp b1 h
  unfold PQThreshold.checkPartialSig
  exact bool_and_intro hd (decide_eq_true (Nat.le_trans hnorm hle))

private theorem checkAllZip_append_mono {b1 b2 B : Nat} (hb1 : b1 ≤ B) (hb2 : b2 ≤ B) :
    ∀ (s1 : List PQThreshold.PartialSig) (c1 : List CryptoPrim.Digest256)
      (s2 : List PQThreshold.PartialSig) (c2 : List CryptoPrim.Digest256),
      s1.length = c1.length →
      CertComb.checkAllZip (fun p exp => PQThreshold.checkPartialSig p exp b1) s1 c1 = true →
      CertComb.checkAllZip (fun p exp => PQThreshold.checkPartialSig p exp b2) s2 c2 = true →
      CertComb.checkAllZip (fun p exp => PQThreshold.checkPartialSig p exp B) (s1 ++ s2) (c1 ++ c2) = true
  | [], [], s2, c2, _, _, h2 => by
    induction s2 generalizing c2 with
    | nil =>
      cases c2 with
      | nil => rfl
      | cons _ _ => cases h2
    | cons p ps ih =>
      cases c2 with
      | nil => cases h2
      | cons c cs =>
        simp only [CertComb.checkAllZip] at h2 ⊢
        have ⟨hp, hrest⟩ := bool_and_elim h2
        exact bool_and_intro (checkPartialSig_mono_bound p c hb2 hp) (ih cs hrest)
  | [], _ :: _, _, _, hlen, _, _ => by cases hlen
  | _ :: _, [], _, _, hlen, _, _ => by cases hlen
  | p :: ps, c :: cs, s2, c2, hlen, h1, h2 => by
    simp only [List.cons_append, CertComb.checkAllZip] at h1 ⊢
    have ⟨hp, hrest⟩ := bool_and_elim h1
    exact bool_and_intro (checkPartialSig_mono_bound p c hb1 hp)
      (checkAllZip_append_mono hb1 hb2 ps cs s2 c2 (Nat.succ.inj hlen) hrest h2)

/-- Compositional PQ threshold lattice aggregation: concatenating two verified partial-signature
    batches sums thresholds and aggregate infinity-norm bounds while taking `max` share bound. -/
theorem composePQ_preserves_verify
    (s1 s2 : List PQThreshold.PartialSig) (c1 c2 : List CryptoPrim.Digest256)
    (t1 t2 sb1 sb2 ab1 ab2 : Nat)
    (h1 : PQThreshold.verifyThresholdAgg s1 c1 t1 sb1 ab1 = true)
    (h2 : PQThreshold.verifyThresholdAgg s2 c2 t2 sb2 ab2 = true) :
    PQThreshold.verifyThresholdAgg (s1 ++ s2) (c1 ++ c2)
      (t1 + t2) (natMax sb1 sb2) (ab1 + ab2) = true := by
  unfold PQThreshold.verifyThresholdAgg at h1 h2 ⊢
  have ⟨h1a, h1n⟩ := bool_and_elim h1
  have ⟨h1b, h1z⟩ := bool_and_elim h1a
  have ⟨h1t, h1l⟩ := bool_and_elim h1b
  have ⟨h2a, h2n⟩ := bool_and_elim h2
  have ⟨h2b, h2z⟩ := bool_and_elim h2a
  have ⟨h2t, h2l⟩ := bool_and_elim h2b
  have ht1 : t1 ≤ s1.length := of_decide_eq_true h1t
  have ht2 : t2 ≤ s2.length := of_decide_eq_true h2t
  have hl1 : s1.length = c1.length := of_decide_eq_true h1l
  have hl2 : s2.length = c2.length := of_decide_eq_true h2l
  have hn1 : PQThreshold.vecInfNorm (PQThreshold.aggVecList (s1.map (·.z))) ≤ ab1 :=
    of_decide_eq_true h1n
  have hn2 : PQThreshold.vecInfNorm (PQThreshold.aggVecList (s2.map (·.z))) ≤ ab2 :=
    of_decide_eq_true h2n
  have hThresh : t1 + t2 ≤ (s1 ++ s2).length := by
    rw [List.length_append]
    exact Nat.add_le_add ht1 ht2
  have hLen : (s1 ++ s2).length = (c1 ++ c2).length := by
    rw [List.length_append, List.length_append, hl1, hl2]
  have hZip := checkAllZip_append_mono (le_natMax_left sb1 sb2) (le_natMax_right sb1 sb2)
    s1 c1 s2 c2 hl1 h1z h2z
  have hNorm : PQThreshold.vecInfNorm (PQThreshold.aggVecList ((s1 ++ s2).map (·.z))) ≤ ab1 + ab2 := by
    rw [List.map_append]
    exact Nat.le_trans (aggVecList_append_norm_le _ _) (Nat.add_le_add hn1 hn2)
  exact bool_and_intro (bool_and_intro (bool_and_intro
    (decide_eq_true hThresh) (decide_eq_true hLen)) hZip) (decide_eq_true hNorm)

/-! ### CoopProof Decentralized Pool Monoidal Speedup & Credit Composition -/

/-- Symmetric monoidal composition of two `CoopProof.PoolSchedule` workloads: scales to
    `max(nEff1, nEff2)` workers while summing serial/parallel/overhead times, verified work,
    earned credits, cache hits, and tainted entries. -/
def composePool (p1 p2 : CoopProof.PoolSchedule) : CoopProof.PoolSchedule :=
  { nEff := natMax p1.nEff p2.nEff
    tSerial := p1.tSerial + p2.tSerial
    tPar := p1.tPar + p2.tPar
    tOverhead := p1.tOverhead + p2.tOverhead
    work1 := p1.work1 + p2.work1
    work2 := p1.work2 + p2.work2
    earned1 := p1.earned1 + p2.earned1
    earned2 := p1.earned2 + p2.earned2
    stakeFee := p1.stakeFee + p2.stakeFee
    isoWork := p1.isoWork + p2.isoWork
    cacheHits := p1.cacheHits + p2.cacheHits
    taintedEntries := p1.taintedEntries + p2.taintedEntries }

private theorem nat_mul_lt_mul_left {a b : Nat} (h : a < b) : ∀ n, 0 < n → n * a < n * b
  | 0, h0 => nomatch h0
  | 1, _ => by rw [Nat.one_mul, Nat.one_mul]; exact h
  | n + 2, _ => by
    rw [Nat.succ_mul (n + 1) a, Nat.succ_mul (n + 1) b]
    exact Nat.add_lt_add (nat_mul_lt_mul_left h (n + 1) (Nat.succ_pos n)) h

private theorem nat_lt_of_mul_lt_mul_left {k a b : Nat} (h : k * a < k * b) : a < b := by
  cases Nat.lt_or_ge a b with
  | inl hlt => exact hlt
  | inr hge =>
    exact False.elim (Nat.not_lt_of_ge (Nat.mul_le_mul_left k hge) h)

private theorem speedup_lift_workers {k n oh par : Nat}
    (hk2 : 2 ≤ k) (hkn : k ≤ n) (hlt : k * oh < (k - 1) * par) :
    n * oh < (n - 1) * par := by
  have hkPos : 0 < k := Nat.lt_of_lt_of_le (by decide : 0 < 2) hk2
  have hnPos : 0 < n := Nat.lt_of_lt_of_le hkPos hkn
  have hk1 : 1 ≤ k := hkPos
  have hn1 : 1 ≤ n := hnPos
  have hratio : n * (k - 1) ≤ k * (n - 1) := by
    have heqL : n * (k - 1) + n = n * k := by
      calc n * (k - 1) + n = n * (k - 1) + n * 1 := by rw [Nat.mul_one]
        _ = n * ((k - 1) + 1) := (Nat.mul_add n (k - 1) 1).symm
        _ = n * k := by rw [Nat.sub_add_cancel hk1]
    have heqR : k * (n - 1) + k = n * k := by
      calc k * (n - 1) + k = k * (n - 1) + k * 1 := by rw [Nat.mul_one]
        _ = k * ((n - 1) + 1) := (Nat.mul_add k (n - 1) 1).symm
        _ = k * n := by rw [Nat.sub_add_cancel hn1]
        _ = n * k := Nat.mul_comm k n
    have hsum : n * (k - 1) + k ≤ k * (n - 1) + k := by
      calc n * (k - 1) + k ≤ n * (k - 1) + n := Nat.add_le_add_left hkn _
        _ = n * k := heqL
        _ = k * (n - 1) + k := heqR.symm
    exact Nat.le_of_add_le_add_right hsum
  have hmul : k * (n * oh) < k * ((n - 1) * par) := by
    calc k * (n * oh) = n * (k * oh) := by
          rw [← Nat.mul_assoc, Nat.mul_comm k n, Nat.mul_assoc]
      _ < n * ((k - 1) * par) := nat_mul_lt_mul_left hlt n hnPos
      _ = (n * (k - 1)) * par := (Nat.mul_assoc n (k - 1) par).symm
      _ ≤ (k * (n - 1)) * par := Nat.mul_le_mul_right par hratio
      _ = k * ((n - 1) * par) := Nat.mul_assoc k (n - 1) par
  exact nat_lt_of_mul_lt_mul_left hmul

theorem composePool_preserves_fasterThanSolo (p1 p2 : CoopProof.PoolSchedule)
    (h1 : CoopProof.fasterThanSolo p1 = true) (h2 : CoopProof.fasterThanSolo p2 = true) :
    CoopProof.fasterThanSolo (composePool p1 p2) = true := by
  unfold CoopProof.fasterThanSolo at h1 h2 ⊢
  have ⟨hn1b, ho1b⟩ := bool_and_elim h1
  have ⟨hn2b, ho2b⟩ := bool_and_elim h2
  have hn1 : 2 ≤ p1.nEff := Nat.le_of_ble_eq_true hn1b
  have hn2 : 2 ≤ p2.nEff := Nat.le_of_ble_eq_true hn2b
  have ho1 : p1.nEff * p1.tOverhead < (p1.nEff - 1) * p1.tPar := nat_lt_of_blt _ _ ho1b
  have ho2 : p2.nEff * p2.tOverhead < (p2.nEff - 1) * p2.tPar := nat_lt_of_blt _ _ ho2b
  let nMax := natMax p1.nEff p2.nEff
  have h1Lift : nMax * p1.tOverhead < (nMax - 1) * p1.tPar :=
    speedup_lift_workers hn1 (le_natMax_left p1.nEff p2.nEff) ho1
  have h2Lift : nMax * p2.tOverhead < (nMax - 1) * p2.tPar :=
    speedup_lift_workers hn2 (le_natMax_right p1.nEff p2.nEff) ho2
  have hSum : nMax * (p1.tOverhead + p2.tOverhead) < (nMax - 1) * (p1.tPar + p2.tPar) := by
    rw [Nat.mul_add, Nat.mul_add]
    exact Nat.add_lt_add h1Lift h2Lift
  exact bool_and_intro
    (nat_ble_of_le 2 nMax (Nat.le_trans hn1 (le_natMax_left p1.nEff p2.nEff)))
    (nat_blt_of_lt _ _ hSum)

private theorem nat_add4_rearrange (a b c d : Nat) : (a + b) + (c + d) = (a + c) + (b + d) := by
  rw [Nat.add_assoc a b (c + d), Nat.add_left_comm b c d, ← Nat.add_assoc a c (b + d)]

theorem composePool_preserves_admit (p1 p2 : CoopProof.PoolSchedule)
    (h1 : CoopProof.decentralizedAdmit p1 = true) (h2 : CoopProof.decentralizedAdmit p2 = true) :
    CoopProof.decentralizedAdmit (composePool p1 p2) = true := by
  unfold CoopProof.decentralizedAdmit at h1 h2 ⊢
  have ⟨h1ab, h1c⟩ := bool_and_elim h1
  have ⟨h1f, h1cr⟩ := bool_and_elim h1ab
  have ⟨h2ab, h2c⟩ := bool_and_elim h2
  have ⟨h2f, h2cr⟩ := bool_and_elim h2ab
  have hFast := composePool_preserves_fasterThanSolo p1 p2 h1f h2f
  have hCr1 : p1.earned1 + p1.earned2 ≤ p1.work1 + p1.work2 := CoopProof.creditConserved_sound p1 h1cr
  have hCr2 : p2.earned1 + p2.earned2 ≤ p2.work1 + p2.work2 := CoopProof.creditConserved_sound p2 h2cr
  have hCred : CoopProof.creditConserved (composePool p1 p2) = true := by
    unfold CoopProof.creditConserved composePool
    apply nat_ble_of_le
    rw [nat_add4_rearrange p1.earned1 p2.earned1 p1.earned2 p2.earned2,
        nat_add4_rearrange p1.work1 p2.work1 p1.work2 p2.work2]
    exact Nat.add_le_add hCr1 hCr2
  unfold CoopProof.fedCacheAdmit at h1c h2c
  have ⟨h1hits, h1t⟩ := bool_and_elim h1c
  have ⟨h2hits, h2t⟩ := bool_and_elim h2c
  have hCache : CoopProof.fedCacheAdmit (composePool p1 p2) = true := by
    unfold CoopProof.fedCacheAdmit composePool
    refine bool_and_intro
      (nat_ble_of_le _ _ (Nat.add_le_add (Nat.le_of_ble_eq_true h1hits) (Nat.le_of_ble_eq_true h2hits))) ?_
    rw [Nat.eq_of_beq_eq_true h1t, Nat.eq_of_beq_eq_true h2t]
    rfl
  exact bool_and_intro (bool_and_intro hFast hCred) hCache

/-! ### BiomeCalculus, PedagogyDSR CLT & SocraticRepair Compositions -/

/-- Additive composition of two `BiomeCalculus.DetritusRecord` mass-balance entries. -/
def composeDetritus (d1 d2 : BiomeCalculus.DetritusRecord) : BiomeCalculus.DetritusRecord :=
  { deadBiomass := d1.deadBiomass + d2.deadBiomass
    recycled := d1.recycled + d2.recycled
    leached := d1.leached + d2.leached
    redacted := d1.redacted && d2.redacted
    toxicFlag := d1.toxicFlag || d2.toxicFlag }

theorem composeDetritus_preserves_admit (d1 d2 : BiomeCalculus.DetritusRecord)
    (h1 : BiomeCalculus.admitNutrient d1 = true) (h2 : BiomeCalculus.admitNutrient d2 = true) :
    BiomeCalculus.admitNutrient (composeDetritus d1 d2) = true := by
  unfold BiomeCalculus.admitNutrient BiomeCalculus.detritusMassBalanced at h1 h2 ⊢
  have ⟨h1a, h1p⟩ := bool_and_elim h1
  have ⟨h1b, h1t⟩ := bool_and_elim h1a
  have ⟨h1m, h1r⟩ := bool_and_elim h1b
  have ⟨h2a, h2p⟩ := bool_and_elim h2
  have ⟨h2b, h2t⟩ := bool_and_elim h2a
  have ⟨h2m, h2r⟩ := bool_and_elim h2b
  have hm1 : d1.recycled + d1.leached = d1.deadBiomass := of_decide_eq_true h1m
  have hm2 : d2.recycled + d2.leached = d2.deadBiomass := of_decide_eq_true h2m
  have hp1 : 0 < d1.recycled := of_decide_eq_true h1p
  have ht1 : d1.toxicFlag = false := by
    cases hx : d1.toxicFlag with
    | false => rfl
    | true => rw [hx] at h1t; cases h1t
  have ht2 : d2.toxicFlag = false := by
    cases hx : d2.toxicFlag with
    | false => rfl
    | true => rw [hx] at h2t; cases h2t
  unfold composeDetritus
  have hMass : (d1.recycled + d2.recycled) + (d1.leached + d2.leached) =
      d1.deadBiomass + d2.deadBiomass := by
    rw [nat_add4_rearrange, hm1, hm2]
  have hPos : 0 < d1.recycled + d2.recycled :=
    Nat.lt_of_lt_of_le hp1 (Nat.le_add_right d1.recycled d2.recycled)
  refine bool_and_intro (bool_and_intro (bool_and_intro
    (decide_eq_true hMass)
    (bool_and_intro h1r h2r)) ?_) (decide_eq_true hPos)
  rw [bool_or_false_of_both ht1 ht2]
  rfl

private theorem ratq_add_nonneg_of_both {a b : RatQ}
    (ha : RatQ.le RatQ.zero a) (hb : RatQ.le RatQ.zero b) :
    RatQ.le RatQ.zero (RatQ.add a b) := by
  have hsum := RatQ.add_le_add ha hb
  exact RatQ.le_of_eqv_left (RatQ.add_zero_eqv RatQ.zero) hsum

private theorem ratq_add4_rearrange_eqv (a b c d : RatQ) :
    RatQ.eqv (RatQ.add (RatQ.add a b) (RatQ.add c d))
      (RatQ.add (RatQ.add a c) (RatQ.add b d)) := by
  have h1 := RatQ.add_assoc_eqv a b (RatQ.add c d)
  have h2 := RatQ.eqv_symm (RatQ.add_assoc_eqv b c d)
  have h3 := RatQ.add_eqv_add (RatQ.add_comm_eqv b c) (RatQ.eqv_refl d)
  have h4 := RatQ.add_assoc_eqv c b d
  have hmid := RatQ.eqv_trans h2 (RatQ.eqv_trans h3 h4)
  have h5 := RatQ.add_eqv_add (RatQ.eqv_refl a) hmid
  have h6 := RatQ.eqv_symm (RatQ.add_assoc_eqv a c (RatQ.add b d))
  exact RatQ.eqv_trans h1 (RatQ.eqv_trans h5 h6)

/-- Additive composition of two Sweller Cognitive Load Theory (CLT) working-memory budgets. -/
theorem composeCltBudget_preserves_ok (i1 e1 g1 cap1 i2 e2 g2 cap2 : RatQ)
    (h1 : PedagogyDSR.cltBudgetOk i1 e1 g1 cap1 = true)
    (h2 : PedagogyDSR.cltBudgetOk i2 e2 g2 cap2 = true) :
    PedagogyDSR.cltBudgetOk (RatQ.add i1 i2) (RatQ.add e1 e2)
      (RatQ.add g1 g2) (RatQ.add cap1 cap2) = true := by
  have ⟨hi1, he1, hg1, hc1⟩ := PedagogyDSR.clt_budget_sound i1 e1 g1 cap1 h1
  have ⟨hi2, he2, hg2, hc2⟩ := PedagogyDSR.clt_budget_sound i2 e2 g2 cap2 h2
  have hSumLe : RatQ.le (RatQ.add (RatQ.add (RatQ.add i1 e1) g1) (RatQ.add (RatQ.add i2 e2) g2))
      (RatQ.add cap1 cap2) := RatQ.add_le_add hc1 hc2
  have hRearr1 := ratq_add4_rearrange_eqv (RatQ.add i1 e1) g1 (RatQ.add i2 e2) g2
  have hRearr2 := RatQ.add_eqv_add (ratq_add4_rearrange_eqv i1 e1 i2 e2) (RatQ.eqv_refl (RatQ.add g1 g2))
  have hTotEqv := RatQ.eqv_trans hRearr1 hRearr2
  have hBound : RatQ.le (RatQ.add (RatQ.add (RatQ.add i1 i2) (RatQ.add e1 e2)) (RatQ.add g1 g2))
      (RatQ.add cap1 cap2) := RatQ.le_of_eqv_left hTotEqv hSumLe
  unfold PedagogyDSR.cltBudgetOk
  exact bool_and_intro (bool_and_intro (bool_and_intro
    ((RatQ.bleRat_iff _ _).mpr (ratq_add_nonneg_of_both hi1 hi2))
    ((RatQ.bleRat_iff _ _).mpr (ratq_add_nonneg_of_both he1 he2)))
    ((RatQ.bleRat_iff _ _).mpr (ratq_add_nonneg_of_both hg1 hg2)))
    ((RatQ.bleRat_iff _ _).mpr hBound)

/-- Sequential composition of two `VeriTapFabric.SocraticRepairSession` anti-peek drills. -/
def composeSocratic (s1 s2 : VeriTapFabric.SocraticRepairSession) :
    VeriTapFabric.SocraticRepairSession :=
  { commitRound := s1.commitRound + s2.commitRound
    revealRound := s1.revealRound + s2.revealRound
    preCommitPeek := s1.preCommitPeek + s2.preCommitPeek
    mutantCaught := s1.mutantCaught && s2.mutantCaught
    rawGain := s1.rawGain + s2.rawGain
    maxGain := s1.maxGain + s2.maxGain
    failedAttempts := s1.failedAttempts + s2.failedAttempts
    recycledNegControls := s1.recycledNegControls + s2.recycledNegControls }

theorem composeSocratic_preserves_admit (s1 s2 : VeriTapFabric.SocraticRepairSession)
    (h1 : VeriTapFabric.socraticRepairAdmit s1 = true)
    (h2 : VeriTapFabric.socraticRepairAdmit s2 = true) :
    VeriTapFabric.socraticRepairAdmit (composeSocratic s1 s2) = true := by
  have ⟨hcr1, hp1, hm1, _, _, hrec1⟩ := VeriTapFabric.socraticRepairAdmit_sound s1 h1
  have ⟨hcr2, hp2, hm2, _, _, hrec2⟩ := VeriTapFabric.socraticRepairAdmit_sound s2 h2
  unfold VeriTapFabric.socraticRepairAdmit at h1 h2 ⊢
  have ⟨h1a, _⟩ := bool_and_elim h1
  have ⟨h1b, h1max⟩ := bool_and_elim h1a
  have ⟨_, h1raw⟩ := bool_and_elim h1b
  have hRaw1 : 0 < s1.rawGain := nat_lt_of_blt _ _ h1raw
  have hMax1 : 0 < s1.maxGain := nat_lt_of_blt _ _ h1max
  unfold composeSocratic
  refine bool_and_intro (bool_and_intro (bool_and_intro (bool_and_intro (bool_and_intro
    (nat_blt_of_lt _ _ (Nat.add_lt_add hcr1 hcr2))
    (by rw [hp1, hp2]; rfl))
    (bool_and_intro hm1 hm2))
    (nat_blt_of_lt 0 _ (Nat.lt_of_lt_of_le hRaw1 (Nat.le_add_right _ _))))
    (nat_blt_of_lt 0 _ (Nat.lt_of_lt_of_le hMax1 (Nat.le_add_right _ _))))
    (nat_beq_of_eq _ _ (by rw [hrec1, hrec2]))

/-! ### Kernel #6 `QedLeafInputs` Mediant & `BugCert.AntiGoodhartDualTcbSpec` Composition -/

/-- Exact Kernel #6 mediant composition of two `TrustedClosure.QedLeafInputs` receipts:
    sums theorem/smuggle/axiom counts, computes exact closure mediant `(n1+n2)/(d1+d2)`
    against the conservative upper cap `max(c1/e1, c2/e2)`. -/
def composeQedLeaf (q1 q2 : TrustedClosure.QedLeafInputs) : TrustedClosure.QedLeafInputs :=
  { targetThms := q1.targetThms + q2.targetThms
    checkedThms := q1.checkedThms + q2.checkedThms
    missingThms := q1.missingThms + q2.missingThms
    axiomStubs := q1.axiomStubs + q2.axiomStubs
    incompleteCount := q1.incompleteCount + q2.incompleteCount
    forbiddenAxioms := q1.forbiddenAxioms + q2.forbiddenAxioms
    smuggledCount := q1.smuggledCount + q2.smuggledCount
    betaKernelNum := q1.betaKernelNum + q2.betaKernelNum
    betaKernelDen := q1.betaKernelDen + q2.betaKernelDen
    betaCapNum := natMax (q1.betaCapNum * q2.betaCapDen) (q2.betaCapNum * q1.betaCapDen)
    betaCapDen := q1.betaCapDen * q2.betaCapDen }

theorem composeQedLeaf_preserves_gate (q1 q2 : TrustedClosure.QedLeafInputs)
    (h1 : TrustedClosure.evalQedLeafGate q1 = true)
    (h2 : TrustedClosure.evalQedLeafGate q2 = true) :
    TrustedClosure.evalQedLeafGate (composeQedLeaf q1 q2) = true := by
  have ⟨ht1, hc1, hm1, ha1, hi1, hf1, hs1, hkd1, hcd1, hb1⟩ :=
    TrustedClosure.evalQedLeafGate_sound q1 h1
  have ⟨_, hc2, hm2, ha2, hi2, hf2, hs2, _, hcd2, hb2⟩ :=
    TrustedClosure.evalQedLeafGate_sound q2 h2
  let C := natMax (q1.betaCapNum * q2.betaCapDen) (q2.betaCapNum * q1.betaCapDen)
  have h1Bound : q1.betaKernelNum * (q1.betaCapDen * q2.betaCapDen) ≤ C * q1.betaKernelDen := by
    calc q1.betaKernelNum * (q1.betaCapDen * q2.betaCapDen)
        = (q1.betaKernelNum * q1.betaCapDen) * q2.betaCapDen := (Nat.mul_assoc _ _ _).symm
      _ ≤ (q1.betaCapNum * q1.betaKernelDen) * q2.betaCapDen := Nat.mul_le_mul_right _ hb1
      _ = (q1.betaCapNum * q2.betaCapDen) * q1.betaKernelDen := by
          rw [Nat.mul_assoc, Nat.mul_comm q1.betaKernelDen q2.betaCapDen, ← Nat.mul_assoc]
      _ ≤ C * q1.betaKernelDen := Nat.mul_le_mul_right _ (le_natMax_left _ _)
  have h2Bound : q2.betaKernelNum * (q1.betaCapDen * q2.betaCapDen) ≤ C * q2.betaKernelDen := by
    calc q2.betaKernelNum * (q1.betaCapDen * q2.betaCapDen)
        = (q2.betaKernelNum * q2.betaCapDen) * q1.betaCapDen := by
          rw [Nat.mul_comm q1.betaCapDen q2.betaCapDen, ← Nat.mul_assoc]
      _ ≤ (q2.betaCapNum * q2.betaKernelDen) * q1.betaCapDen := Nat.mul_le_mul_right _ hb2
      _ = (q2.betaCapNum * q1.betaCapDen) * q2.betaKernelDen := by
          rw [Nat.mul_assoc, Nat.mul_comm q2.betaKernelDen q1.betaCapDen, ← Nat.mul_assoc]
      _ ≤ C * q2.betaKernelDen := Nat.mul_le_mul_right _ (le_natMax_right _ _)
  have hMed :
      (q1.betaKernelNum + q2.betaKernelNum) * (q1.betaCapDen * q2.betaCapDen) ≤
        C * (q1.betaKernelDen + q2.betaKernelDen) := by
    rw [Nat.add_mul, Nat.mul_add]
    exact Nat.add_le_add h1Bound h2Bound
  have hCapDenPos : 1 ≤ q1.betaCapDen * q2.betaCapDen := by
    have hmul := Nat.mul_le_mul hcd1 hcd2
    exact hmul
  unfold TrustedClosure.evalQedLeafGate composeQedLeaf
  refine bool_and_intro (bool_and_intro (bool_and_intro (bool_and_intro (bool_and_intro
    (bool_and_intro (bool_and_intro (bool_and_intro (bool_and_intro
      (nat_ble_of_le 1 _ (Nat.le_trans ht1 (Nat.le_add_right _ _)))
      (nat_beq_of_eq _ _ (by rw [hc1, hc2])))
      (by rw [hm1, hm2]; rfl))
      (by rw [ha1, ha2]; rfl))
      (by rw [hi1, hi2]; rfl))
      (by rw [hf1, hf2]; rfl))
      (by rw [hs1, hs2]; rfl))
      (nat_ble_of_le 1 _ (Nat.le_trans hkd1 (Nat.le_add_right _ _))))
      (nat_ble_of_le 1 _ hCapDenPos))
      (nat_ble_of_le _ _ hMed)

/-- Fail-closed composition of two `BugCert.AntiGoodhartDualTcbSpec` dual-TCB receipts. -/
def composeDualTcb (b1 b2 : BugCert.AntiGoodhartDualTcbSpec) : BugCert.AntiGoodhartDualTcbSpec :=
  { leanSafe := b1.leanSafe && b2.leanSafe
    implSafe := b1.implSafe && b2.implSafe
    buggySafe := b1.buggySafe || b2.buggySafe
    hasMutantWitness := b1.hasMutantWitness && b2.hasMutantWitness
    tcbParityOk := b1.tcbParityOk && b2.tcbParityOk }

theorem composeDualTcb_preserves_ok (b1 b2 : BugCert.AntiGoodhartDualTcbSpec)
    (h1 : BugCert.antiGoodhartDualTcbOk b1 = true)
    (h2 : BugCert.antiGoodhartDualTcbOk b2 = true) :
    BugCert.antiGoodhartDualTcbOk (composeDualTcb b1 b2) = true := by
  have ⟨hl1, hi1, hb1, hm1, hp1⟩ := BugCert.antiGoodhartDualTcbOk_sound b1 h1
  have ⟨hl2, hi2, hb2, hm2, hp2⟩ := BugCert.antiGoodhartDualTcbOk_sound b2 h2
  exact BugCert.antiGoodhartDualTcbOk_complete (composeDualTcb b1 b2)
    (bool_and_intro hl1 hl2)
    (bool_and_intro hi1 hi2)
    (bool_or_false_of_both hb1 hb2)
    (bool_and_intro hm1 hm2)
    (bool_and_intro hp1 hp2)

/-! ### Section 2: Unified `SixPillarFiber` Fibration & Compositional Safety -/

/-- Unified Six-Pillar Fibration object genuinely composing types across 9 ConstellationCore
    pillars (`OSKernel`, `PQThreshold`, `DecentralizedCRDT`, `BiomeCalculus`, `PedagogyDSR`,
    `TrustedClosure`, `BugCert`, `CoopProof`, `VeriTapFabric`). -/
structure SixPillarFiber where
  osSandbox : CoopProof.SandboxEnvelope
  landlockBase : OSKernel.RightsMask
  landlockLayers : List OSKernel.RightsMask
  landlockReq : OSKernel.RightsMask
  landlockRoot : List Nat
  landlockPath : List Nat
  sel4 : VeriTapFabric.SeL4CapState
  pqShares : List PQThreshold.PartialSig
  pqCommits : List CryptoPrim.Digest256
  pqThreshold : Nat
  pqShareBound : Nat
  pqAggBound : Nat
  kem : VeriTapFabric.HybridKemTranscript
  crdtCounter : DecentralizedCRDT.GCounter
  pool : CoopProof.PoolSchedule
  detritus : BiomeCalculus.DetritusRecord
  cltIntrinsic : RatQ
  cltExtraneous : RatQ
  cltGermane : RatQ
  cltCap : RatQ
  socratic : VeriTapFabric.SocraticRepairSession
  kernel6 : TrustedClosure.QedLeafInputs
  dualTcb : BugCert.AntiGoodhartDualTcbSpec

/-- Fail-closed admission predicate across all 6 mission pillars + Kernel #6 + Dual-TCB. -/
def fiberAdmit (f : SixPillarFiber) : Bool :=
  CoopProof.sandboxAdmit f.osSandbox &&
  OSKernel.landlockAllowAccess f.landlockBase f.landlockLayers f.landlockReq f.landlockRoot f.landlockPath &&
  VeriTapFabric.seL4Admit f.sel4 &&
  PQThreshold.verifyThresholdAgg f.pqShares f.pqCommits f.pqThreshold f.pqShareBound f.pqAggBound &&
  VeriTapFabric.verifyHybridKem f.kem &&
  CoopProof.decentralizedAdmit f.pool &&
  BiomeCalculus.admitNutrient f.detritus &&
  PedagogyDSR.cltBudgetOk f.cltIntrinsic f.cltExtraneous f.cltGermane f.cltCap &&
  VeriTapFabric.socraticRepairAdmit f.socratic &&
  TrustedClosure.evalQedLeafGate f.kernel6 &&
  BugCert.antiGoodhartDualTcbOk f.dualTcb

/-- Compositional fibration product `f1 ⊗ f2` combining two six-pillar fibers across all
    nine imported ConstellationCore pillars. -/
def composeFiber (f1 f2 : SixPillarFiber) : SixPillarFiber :=
  { osSandbox := composeSandbox f1.osSandbox f2.osSandbox
    landlockBase := OSKernel.rightsInter f1.landlockBase f2.landlockBase
    landlockLayers := f1.landlockLayers ++ f2.landlockLayers
    landlockReq := OSKernel.rightsInter f1.landlockReq f2.landlockReq
    landlockRoot := f1.landlockRoot
    landlockPath := f1.landlockPath
    sel4 := composeSeL4 f1.sel4 f2.sel4
    pqShares := f1.pqShares ++ f2.pqShares
    pqCommits := f1.pqCommits ++ f2.pqCommits
    pqThreshold := f1.pqThreshold + f2.pqThreshold
    pqShareBound := natMax f1.pqShareBound f2.pqShareBound
    pqAggBound := f1.pqAggBound + f2.pqAggBound
    kem := f1.kem
    crdtCounter := DecentralizedCRDT.gcJoin f1.crdtCounter f2.crdtCounter
    pool := composePool f1.pool f2.pool
    detritus := composeDetritus f1.detritus f2.detritus
    cltIntrinsic := RatQ.add f1.cltIntrinsic f2.cltIntrinsic
    cltExtraneous := RatQ.add f1.cltExtraneous f2.cltExtraneous
    cltGermane := RatQ.add f1.cltGermane f2.cltGermane
    cltCap := RatQ.add f1.cltCap f2.cltCap
    socratic := composeSocratic f1.socratic f2.socratic
    kernel6 := composeQedLeaf f1.kernel6 f2.kernel6
    dualTcb := composeDualTcb f1.dualTcb f2.dualTcb }

/-- **Flagship Meta-Theorem**: Composing any two admitted six-pillar fibers produces an
    admitted six-pillar fiber preserving every OS, PQ-crypto, CRDT/pool, Biome, Pedagogy,
    Socratic, Kernel #6, and Dual-TCB safety invariant. -/
theorem sixPillarFiber_compose_preserves_safety (f1 f2 : SixPillarFiber)
    (h1 : fiberAdmit f1 = true) (h2 : fiberAdmit f2 = true) :
    fiberAdmit (composeFiber f1 f2) = true := by
  unfold fiberAdmit at h1 h2 ⊢
  have ⟨h1_10, h1_tcb⟩ := bool_and_elim h1
  have ⟨h1_9, h1_k6⟩ := bool_and_elim h1_10
  have ⟨h1_8, h1_soc⟩ := bool_and_elim h1_9
  have ⟨h1_7, h1_clt⟩ := bool_and_elim h1_8
  have ⟨h1_6, h1_det⟩ := bool_and_elim h1_7
  have ⟨h1_5, h1_pool⟩ := bool_and_elim h1_6
  have ⟨h1_4, h1_kem⟩ := bool_and_elim h1_5
  have ⟨h1_3, h1_pq⟩ := bool_and_elim h1_4
  have ⟨h1_2, h1_s4⟩ := bool_and_elim h1_3
  have ⟨h1_sb, h1_ll⟩ := bool_and_elim h1_2
  have ⟨h2_10, h2_tcb⟩ := bool_and_elim h2
  have ⟨h2_9, h2_k6⟩ := bool_and_elim h2_10
  have ⟨h2_8, h2_soc⟩ := bool_and_elim h2_9
  have ⟨h2_7, h2_clt⟩ := bool_and_elim h2_8
  have ⟨h2_6, h2_det⟩ := bool_and_elim h2_7
  have ⟨h2_5, h2_pool⟩ := bool_and_elim h2_6
  have ⟨h2_4, _⟩ := bool_and_elim h2_5
  have ⟨h2_3, h2_pq⟩ := bool_and_elim h2_4
  have ⟨h2_2, h2_s4⟩ := bool_and_elim h2_3
  have ⟨h2_sb, h2_ll⟩ := bool_and_elim h2_2
  unfold OSKernel.landlockAllowAccess at h1_ll h2_ll
  have ⟨h1_llr, h1_llp⟩ := bool_and_elim h1_ll
  have ⟨h2_llr, _⟩ := bool_and_elim h2_ll
  have hLL : OSKernel.landlockAllowAccess
      (OSKernel.rightsInter f1.landlockBase f2.landlockBase)
      (f1.landlockLayers ++ f2.landlockLayers)
      (OSKernel.rightsInter f1.landlockReq f2.landlockReq)
      f1.landlockRoot f1.landlockPath = true := by
    unfold OSKernel.landlockAllowAccess
    rw [effectiveRights_compose_hom]
    exact bool_and_intro (rightsSubsetB_inter_preserve _ _ _ _ h1_llr h2_llr) h1_llp
  unfold composeFiber
  exact bool_and_intro (bool_and_intro (bool_and_intro (bool_and_intro (bool_and_intro
    (bool_and_intro (bool_and_intro (bool_and_intro (bool_and_intro (bool_and_intro
      (composeSandbox_preserves_admit f1.osSandbox f2.osSandbox h1_sb h2_sb)
      hLL)
      (composeSeL4_preserves_admit f1.sel4 f2.sel4 h1_s4 h2_s4))
      (composePQ_preserves_verify f1.pqShares f2.pqShares f1.pqCommits f2.pqCommits
        f1.pqThreshold f2.pqThreshold f1.pqShareBound f2.pqShareBound f1.pqAggBound f2.pqAggBound
        h1_pq h2_pq))
      h1_kem)
      (composePool_preserves_admit f1.pool f2.pool h1_pool h2_pool))
      (composeDetritus_preserves_admit f1.detritus f2.detritus h1_det h2_det))
      (composeCltBudget_preserves_ok f1.cltIntrinsic f1.cltExtraneous f1.cltGermane f1.cltCap
        f2.cltIntrinsic f2.cltExtraneous f2.cltGermane f2.cltCap h1_clt h2_clt))
      (composeSocratic_preserves_admit f1.socratic f2.socratic h1_soc h2_soc))
      (composeQedLeaf_preserves_gate f1.kernel6 f2.kernel6 h1_k6 h2_k6))
      (composeDualTcb_preserves_ok f1.dualTcb f2.dualTcb h1_tcb h2_tcb)

private theorem fiberAdmit_unpack (f : SixPillarFiber) (h : fiberAdmit f = true) :
    CoopProof.sandboxAdmit f.osSandbox = true ∧
    CoopProof.decentralizedAdmit f.pool = true ∧
    BiomeCalculus.admitNutrient f.detritus = true ∧
    VeriTapFabric.socraticRepairAdmit f.socratic = true ∧
    TrustedClosure.evalQedLeafGate f.kernel6 = true ∧
    BugCert.antiGoodhartDualTcbOk f.dualTcb = true := by
  unfold fiberAdmit at h
  have ⟨h10, htcb⟩ := bool_and_elim h
  have ⟨h9, hk6⟩ := bool_and_elim h10
  have ⟨h8, hsoc⟩ := bool_and_elim h9
  have ⟨h7, _⟩ := bool_and_elim h8
  have ⟨h6, hdet⟩ := bool_and_elim h7
  have ⟨h5, hpool⟩ := bool_and_elim h6
  have ⟨h4, _⟩ := bool_and_elim h5
  have ⟨h3, _⟩ := bool_and_elim h4
  have ⟨h2, _⟩ := bool_and_elim h3
  have ⟨hsb, _⟩ := bool_and_elim h2
  exact ⟨hsb, hpool, hdet, hsoc, hk6, htcb⟩

theorem sixPillarFiber_zero_host_write (f : SixPillarFiber) (h : fiberAdmit f = true) :
    f.osSandbox.hostWrites = 0 :=
  (CoopProof.sandboxAdmit_sound f.osSandbox (fiberAdmit_unpack f h).1).2.2.2.2.2.2.2.2

theorem sixPillarFiber_credit_conserved (f : SixPillarFiber) (h : fiberAdmit f = true) :
    f.pool.earned1 + f.pool.earned2 ≤ f.pool.work1 + f.pool.work2 :=
  (CoopProof.decentralizedAdmit_sound f.pool (fiberAdmit_unpack f h).2.1).2.1

theorem sixPillarFiber_zero_taint (f : SixPillarFiber) (h : fiberAdmit f = true) :
    f.pool.taintedEntries = 0 ∧
    f.detritus.toxicFlag = false ∧
    f.kernel6.smuggledCount = 0 ∧
    f.kernel6.forbiddenAxioms = 0 := by
  have ⟨_, hpool, hdet, _, hk6, _⟩ := fiberAdmit_unpack f h
  have htPool := (CoopProof.decentralizedAdmit_sound f.pool hpool).2.2.2.2
  have htDet : f.detritus.toxicFlag = false := by
    cases htf : f.detritus.toxicFlag with
    | false => rfl
    | true =>
      have hbad := BiomeCalculus.bm3_admit_rejects_toxic f.detritus htf
      rw [hbad] at hdet
      cases hdet
  have hkS := TrustedClosure.evalQedLeafGate_sound f.kernel6 hk6
  exact ⟨htPool, htDet, hkS.2.2.2.2.2.2.1, hkS.2.2.2.2.2.1⟩

theorem sixPillarFiber_antipeek_bounded (f : SixPillarFiber) (h : fiberAdmit f = true) :
    f.socratic.commitRound < f.socratic.revealRound ∧
    f.socratic.preCommitPeek = 0 ∧
    0 < VeriTapFabric.socraticMasteryGain f.socratic ∧
    VeriTapFabric.socraticMasteryGain f.socratic ≤ f.socratic.maxGain := by
  have hs := VeriTapFabric.socraticRepairAdmit_sound f.socratic (fiberAdmit_unpack f h).2.2.2.1
  exact ⟨hs.1, hs.2.1, hs.2.2.2.1, hs.2.2.2.2.1⟩

theorem sixPillarFiber_crdt_comm (f1 f2 : SixPillarFiber) :
    (composeFiber f1 f2).crdtCounter = (composeFiber f2 f1).crdtCounter :=
  DecentralizedCRDT.gcJoin_comm f1.crdtCounter f2.crdtCounter

/-! ### Section 3: Compositional Kernel #6 Closure & Mutant-Kill Monotonicity -/

private theorem memNat_insertUnique_iff (x y : Nat) (xs : List Nat) :
    TrustedClosure.memNat y (TrustedClosure.insertUnique x xs) =
      (Nat.beq x y || TrustedClosure.memNat y xs) := by
  unfold TrustedClosure.insertUnique
  cases hm : TrustedClosure.memNat x xs with
  | false =>
    simp only [TrustedClosure.memNat]
    cases Nat.beq x y <;> rfl
  | true =>
    cases hxy : Nat.beq x y with
    | false => rfl
    | true =>
      have heq : x = y := Nat.eq_of_beq_eq_true hxy
      subst heq
      exact hm

private theorem memNat_unionUnique_iff (y : Nat) (xs acc : List Nat) :
    TrustedClosure.memNat y (TrustedClosure.unionUnique xs acc) =
      (TrustedClosure.memNat y xs || TrustedClosure.memNat y acc) := by
  induction xs generalizing acc with
  | nil => rfl
  | cons x rest ih =>
    simp only [TrustedClosure.unionUnique, TrustedClosure.memNat]
    rw [ih (TrustedClosure.insertUnique x acc), memNat_insertUnique_iff]
    cases Nat.beq x y <;> cases TrustedClosure.memNat y rest <;>
      cases TrustedClosure.memNat y acc <;> rfl

theorem trustedClosure_append_countSmuggled (env : List TrustedClosure.DeclNode)
    (inBugInj : Bool) (xs ys : List Nat) :
    TrustedClosure.countSmuggled env inBugInj (xs ++ ys) =
      TrustedClosure.countSmuggled env inBugInj xs +
      TrustedClosure.countSmuggled env inBugInj ys := by
  induction xs with
  | nil => simp only [List.nil_append, TrustedClosure.countSmuggled, Nat.zero_add]
  | cons x rest ih =>
    simp only [List.cons_append, TrustedClosure.countSmuggled, ih, Nat.add_assoc]

/-- **Compositional Kernel #6 Closure Law**: taking the duplicate-free union of two
    zero-smuggle statement closures preserves zero smuggling identically. -/
theorem trustedClosure_compose_zero_smuggle (env : List TrustedClosure.DeclNode)
    (inBugInj : Bool) (xs ys : List Nat)
    (hx : TrustedClosure.countSmuggled env inBugInj xs = 0)
    (hy : TrustedClosure.countSmuggled env inBugInj ys = 0) :
    TrustedClosure.countSmuggled env inBugInj (TrustedClosure.unionUnique xs ys) = 0 := by
  apply (TrustedClosure.countSmuggled_zero_iff_all_trusted env inBugInj _).mpr
  intro id hid
  rw [memNat_unionUnique_iff] at hid
  cases h1 : TrustedClosure.memNat id xs with
  | true =>
    exact (TrustedClosure.countSmuggled_zero_iff_all_trusted env inBugInj xs).mp hx id h1
  | false =>
    rw [h1] at hid
    exact (TrustedClosure.countSmuggled_zero_iff_all_trusted env inBugInj ys).mp hy id hid

theorem trustedClosure_compose_rejects_smuggle_left (q1 q2 : TrustedClosure.QedLeafInputs)
    (hsm : 1 ≤ q1.smuggledCount) :
    TrustedClosure.evalQedLeafGate (composeQedLeaf q1 q2) = false :=
  TrustedClosure.evalQedLeafGate_rejects_smuggle (composeQedLeaf q1 q2)
    (Nat.le_trans hsm (Nat.le_add_right q1.smuggledCount q2.smuggledCount))

/-- Constructive zero-axiom indicator `Bool → Nat`. -/
def boolToNat : Bool → Nat
  | true => 1
  | false => 0

/-- Count of mutants in catalog `mutants` killed by boolean oracle `kills`. -/
def killCount (mutants : List Nat) (kills : Nat → Bool) : Nat :=
  match mutants with
  | [] => 0
  | m :: ms => boolToNat (kills m) + killCount ms kills

/-- Union oracle combining two mutant-killing verification suites. -/
def killedUnion (k1 k2 : Nat → Bool) (m : Nat) : Bool :=
  k1 m || k2 m

/-- **Mutant-Kill Suite Monotonicity**: taking the union of two mutant-killing suites
    never decreases the number of killed mutants from either suite. -/
theorem bugCert_union_monotone_kill (mutants : List Nat) (k1 k2 : Nat → Bool) :
    killCount mutants k1 ≤ killCount mutants (killedUnion k1 k2) ∧
    killCount mutants k2 ≤ killCount mutants (killedUnion k1 k2) := by
  induction mutants with
  | nil => exact ⟨Nat.le_refl 0, Nat.le_refl 0⟩
  | cons m ms ih =>
    simp only [killCount, killedUnion]
    have hbit1 : boolToNat (k1 m) ≤ boolToNat (k1 m || k2 m) := by
      cases k1 m <;> cases k2 m <;> decide
    have hbit2 : boolToNat (k2 m) ≤ boolToNat (k1 m || k2 m) := by
      cases k1 m <;> cases k2 m <;> decide
    exact ⟨Nat.add_le_add hbit1 ih.1, Nat.add_le_add hbit2 ih.2⟩

/-- **Strict Mutant-Coverage Lift**: if suite `k2` kills at least one catalog mutant `w`
    missed by `k1`, then the union suite strictly increases kill count and separates `k1 ≠ k2`. -/
theorem bugCert_strict_coverage_lift (mutants : List Nat) (k1 k2 : Nat → Bool)
    (w : Nat) (hw : w ∈ mutants) (hMiss : k1 w = false) (hHit : k2 w = true) :
    killCount mutants k1 < killCount mutants (killedUnion k1 k2) ∧ k1 ≠ k2 := by
  have hne : k1 ≠ k2 :=
    Ne.symm (BugCert.clean_ne_buggy_of_bool_witness k2 k1 w hHit hMiss)
  refine ⟨?_, hne⟩
  induction mutants with
  | nil => cases hw
  | cons m ms ih =>
    simp only [killCount, killedUnion]
    cases hw with
    | head =>
      rw [hMiss, hHit]
      exact Nat.add_lt_add_of_lt_of_le Nat.zero_lt_one (bugCert_union_monotone_kill ms k1 k2).1
    | tail _ hmem =>
      have hbit : boolToNat (k1 m) ≤ boolToNat (k1 m || k2 m) := by
        cases k1 m <;> cases k2 m <;> decide
      exact Nat.add_lt_add_of_le_of_lt hbit (ih hmem)

theorem bugCert_slots_append_iff (s1 s2 : List BugCert.SlotSummary) :
    BugCert.allSlotsPass (s1 ++ s2) = (BugCert.allSlotsPass s1 && BugCert.allSlotsPass s2) := by
  induction s1 with
  | nil =>
    show BugCert.allSlotsPass s2 = (true && BugCert.allSlotsPass s2)
    cases BugCert.allSlotsPass s2 <;> rfl
  | cons hd tl ih =>
    unfold BugCert.allSlotsPass at ih ⊢
    simp only [List.cons_append, CertComb.checkAll, ih, Bool.and_assoc]

/-! ### Section 4: Detritivore Counterexample Transport Functor -/

/-- Counterexample detritus bundle pairing a `BugCert.ClauseResult` failure witness with
    a `BiomeCalculus.DetritusRecord` mass-balance entry and Socratic commit/reveal bounds. -/
structure CounterexampleDetritus where
  clause : BugCert.ClauseResult
  detritus : BiomeCalculus.DetritusRecord
  commitRound : Nat
  revealRound : Nat
  preCommitPeek : Nat
  rawGain : Nat
  maxGain : Nat
  deriving DecidableEq, Repr

/-- **Detritivore Counterexample Transport Functor**: lifts a quarantined, mass-balanced
    counterexample failure into a `VeriTapFabric.SocraticRepairSession` mastery drill. -/
def liftCounterexampleToDrill (cd : CounterexampleDetritus) :
    VeriTapFabric.SocraticRepairSession :=
  let genuineMutant := !(BugCert.clausePassed cd.clause) && BiomeCalculus.admitNutrient cd.detritus
  { commitRound := cd.commitRound
    revealRound := cd.revealRound
    preCommitPeek := cd.preCommitPeek
    mutantCaught := genuineMutant
    rawGain := cd.rawGain
    maxGain := cd.maxGain
    failedAttempts := cd.detritus.recycled
    recycledNegControls := if BiomeCalculus.admitNutrient cd.detritus then cd.detritus.recycled else 0 }

/-- **Transport Soundness Theorem**: any Socratic drill admitted after lifting a counterexample
    guarantees a genuine failing `BugCert` clause, Biome `BM-3` mass balance (`recycled <= dead`),
    zero toxic detritus, commit-before-reveal anti-peek discipline, and positive bounded mastery gain. -/
theorem detritivore_counterexample_transport_sound (cd : CounterexampleDetritus)
    (h : VeriTapFabric.socraticRepairAdmit (liftCounterexampleToDrill cd) = true) :
    BugCert.clausePassed cd.clause = false ∧
    BiomeCalculus.admitNutrient cd.detritus = true ∧
    cd.detritus.recycled + cd.detritus.leached = cd.detritus.deadBiomass ∧
    cd.detritus.recycled ≤ cd.detritus.deadBiomass ∧
    cd.commitRound < cd.revealRound ∧
    cd.preCommitPeek = 0 ∧
    0 < VeriTapFabric.socraticMasteryGain (liftCounterexampleToDrill cd) ∧
    VeriTapFabric.socraticMasteryGain (liftCounterexampleToDrill cd) ≤ cd.maxGain := by
  have hs := VeriTapFabric.socraticRepairAdmit_sound (liftCounterexampleToDrill cd) h
  have hMut : (!(BugCert.clausePassed cd.clause) && BiomeCalculus.admitNutrient cd.detritus) = true :=
    hs.2.2.1
  have ⟨hNotPass, hAdm⟩ := bool_and_elim hMut
  have hFail : BugCert.clausePassed cd.clause = false := by
    cases hp : BugCert.clausePassed cd.clause with
    | false => rfl
    | true => rw [hp] at hNotPass; cases hNotPass
  have hBal := BiomeCalculus.bm3_admit_implies_mass_balance cd.detritus hAdm
  have hLe := BiomeCalculus.bm3_admit_implies_recycled_le_dead cd.detritus hAdm
  exact ⟨hFail, hAdm, hBal, hLe, hs.1, hs.2.1, hs.2.2.2.1, hs.2.2.2.2.1⟩

theorem transport_blocks_precommit_peek (cd : CounterexampleDetritus)
    (h : cd.revealRound ≤ cd.commitRound ∨ 0 < cd.preCommitPeek) :
    VeriTapFabric.socraticRepairAdmit (liftCounterexampleToDrill cd) = false := by
  cases h with
  | inl hRound =>
    exact VeriTapFabric.socraticRepairAdmit_rejects_precommit_peek
      (liftCounterexampleToDrill cd) hRound
  | inr hPeek =>
    unfold VeriTapFabric.socraticRepairAdmit liftCounterexampleToDrill
    dsimp only
    rw [nat_beq_false_of_pos cd.preCommitPeek hPeek, bool_and_false_right]
    rfl

theorem transport_blocks_toxic_detritus (cd : CounterexampleDetritus)
    (htox : cd.detritus.toxicFlag = true) :
    VeriTapFabric.socraticRepairAdmit (liftCounterexampleToDrill cd) = false ∧
    VeriTapFabric.socraticMasteryGain (liftCounterexampleToDrill cd) = 0 := by
  have hRej : BiomeCalculus.admitNutrient cd.detritus = false :=
    BiomeCalculus.bm3_admit_rejects_toxic cd.detritus htox
  have hMutFalse : (liftCounterexampleToDrill cd).mutantCaught = false := by
    unfold liftCounterexampleToDrill
    dsimp only
    rw [hRej, bool_and_false_right]
  constructor
  · unfold VeriTapFabric.socraticRepairAdmit
    rw [hMutFalse, bool_and_false_right]
    rfl
  · exact VeriTapFabric.socraticMasteryGain_zero_without_mutant _ hMutFalse

theorem transport_blocks_vacuous_pass_clause (cd : CounterexampleDetritus)
    (hpass : cd.clause = BugCert.ClauseResult.pass) :
    VeriTapFabric.socraticRepairAdmit (liftCounterexampleToDrill cd) = false ∧
    VeriTapFabric.socraticMasteryGain (liftCounterexampleToDrill cd) = 0 := by
  have hMutFalse : (liftCounterexampleToDrill cd).mutantCaught = false := by
    unfold liftCounterexampleToDrill
    dsimp only
    rw [hpass]
    rfl
  constructor
  · unfold VeriTapFabric.socraticRepairAdmit
    rw [hMutFalse, bool_and_false_right]
    rfl
  · exact VeriTapFabric.socraticMasteryGain_zero_without_mutant _ hMutFalse

/-! ### Section 5: Disproof Witnesses & Zero-Axiom `v3_mega_canon_concrete_witness` -/

/-- Constructive disproof: a host write in either composed sandbox forces rejection. -/
theorem disproof_fiber_breach_host_write :
    ∃ s1 s2 : CoopProof.SandboxEnvelope,
      CoopProof.sandboxAdmit s1 = true ∧
      0 < s2.hostWrites ∧
      CoopProof.sandboxAdmit (composeSandbox s1 s2) = false := by
  refine ⟨{ memOuterMiB := 4096, memInnerMiB := 2048, cpuOuterSec := 120, cpuInnerSec := 60,
            landlockRo := true, nnpEnabled := true, seccompBlockSocket := true,
            seccompBlockPtraceMount := true, hostWrites := 0 },
          { memOuterMiB := 4096, memInnerMiB := 1024, cpuOuterSec := 120, cpuInnerSec := 30,
            landlockRo := true, nnpEnabled := true, seccompBlockSocket := true,
            seccompBlockPtraceMount := true, hostWrites := 1 }, ?_⟩
  decide

/-- Constructive disproof: composing a clean Kernel #6 receipt with a smuggled one fails closed. -/
theorem disproof_closure_smuggle_compose :
    ∃ q1 q2 : TrustedClosure.QedLeafInputs,
      TrustedClosure.evalQedLeafGate q1 = true ∧
      1 ≤ q2.smuggledCount ∧
      TrustedClosure.evalQedLeafGate (composeQedLeaf q1 q2) = false := by
  refine ⟨⟨36, 36, 0, 0, 0, 0, 0, 12, 100, 1, 1⟩,
          ⟨36, 36, 0, 0, 0, 0, 1, 12, 100, 1, 1⟩, ?_⟩
  decide

/-- Concrete zero-axiom (`[]`) non-vacuity witness certifying full 36-pillar `SixPillarFiber`
    composition, Kernel #6 closure composition, Detritivore counterexample transport, and
    fail-closed rejection of cross-pillar breaches. -/
theorem v3_mega_canon_concrete_witness :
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
    let f1 : SixPillarFiber :=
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
    let f2 : SixPillarFiber :=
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
    let cdGood : CounterexampleDetritus :=
      { clause := .fail 404, detritus := detA, commitRound := 1, revealRound := 3,
        preCommitPeek := 0, rawGain := 14, maxGain := 20 }
    let cdToxic : CounterexampleDetritus :=
      { cdGood with detritus := { detA with toxicFlag := true } }
    let cdPeek : CounterexampleDetritus :=
      { cdGood with revealRound := 1 }
    fiberAdmit f1 = true ∧
    fiberAdmit f2 = true ∧
    fiberAdmit (composeFiber f1 f2) = true ∧
    (composeFiber f1 f2).crdtCounter = [3, 5, 2] ∧
    fiberAdmit (composeFiber f1 { f2 with osSandbox := { sb2 with hostWrites := 1 } }) = false ∧
    fiberAdmit (composeFiber f1 { f2 with kernel6 := { k6B with smuggledCount := 1 } }) = false ∧
    VeriTapFabric.socraticRepairAdmit (liftCounterexampleToDrill cdGood) = true ∧
    VeriTapFabric.socraticRepairAdmit (liftCounterexampleToDrill cdToxic) = false ∧
    VeriTapFabric.socraticRepairAdmit (liftCounterexampleToDrill cdPeek) = false := by
  decide

end ConstellationCore.CrossPillarFibration
