/-
  ConstellationCore.BiomeCalculus — Pillar 19: Multi-Biome Biosphere & Ecological Firebreak Calculus
  Pure Init-only Lean 4.37.0 (zero Mathlib, zero Classical.choice, zero Quot.sound, zero sorryAx).
  Axiom ceiling: strictly <= {propext}.

  Formalizes Decision Spine v12 Laws BM-1..BM-10 (Equihua-Gershenson complexity peak, Janzen-Connell
  dominant-share contraction, elite survival clamp firebreak, detritivore mass balance & zero-toxic
  quarantine, vertical canopy photon cascade dominance, canopy-gap germination soundness, Physarum
  quarantine sphincter, Panarchy immutable firebreak, and Ecotone orthogonal speciation).
-/
import ConstellationCore.RatQ
import ConstellationCore.CertComb

namespace ConstellationCore.BiomeCalculus

open ConstellationCore
open ConstellationCore.RatQ
open ConstellationCore.CertComb

/-! ### Internal Constructive Order Helpers (Zero `Classical.choice`, Zero `Quot.sound`) -/

private theorem ratq_add_lt_add_left (a : RatQ) {b c : RatQ} (h : RatQ.lt b c) :
    RatQ.lt (RatQ.add a b) (RatQ.add a c) := by
  unfold RatQ.lt RatQ.add at *
  have ha : (0 : Int) < (a.den : Int) := RatQ.den_int_pos a
  have ha2 : (0 : Int) < (a.den : Int) * (a.den : Int) := Int.mul_pos ha ha
  have hm := Int.mul_lt_mul_of_pos_left h ha2
  rw [Int.natCast_mul, Int.natCast_mul, Int.add_mul, Int.add_mul]
  have h1 :
      a.num * (b.den : Int) * ((a.den : Int) * (c.den : Int)) =
      a.num * (a.den : Int) * ((b.den : Int) * (c.den : Int)) := by
    rw [RatQ.int_mul4]
  have h2 :
      a.num * (c.den : Int) * ((a.den : Int) * (b.den : Int)) =
      a.num * (a.den : Int) * ((b.den : Int) * (c.den : Int)) := by
    rw [RatQ.int_mul4, Int.mul_comm (c.den : Int) (b.den : Int)]
  have h3 :
      b.num * (a.den : Int) * ((a.den : Int) * (c.den : Int)) =
      (a.den : Int) * (a.den : Int) * (b.num * (c.den : Int)) := by
    rw [Int.mul_comm b.num (a.den : Int), RatQ.int_mul4]
  have h4 :
      c.num * (a.den : Int) * ((a.den : Int) * (b.den : Int)) =
      (a.den : Int) * (a.den : Int) * (c.num * (b.den : Int)) := by
    rw [Int.mul_comm c.num (a.den : Int), RatQ.int_mul4]
  rw [h1, h2, h3, h4]
  exact Int.add_lt_add_left hm (a.num * (a.den : Int) * ((b.den : Int) * (c.den : Int)))

private theorem int_sub_pos_of_lt {a b : Int} (h : a < b) : (0 : Int) < b + -a := by
  have h1 := Int.add_lt_add_right h (-a)
  rw [Int.add_right_neg] at h1
  exact h1

private theorem ratq_zero_lt_one_sub {x : RatQ} (hx : RatQ.lt x RatQ.one) :
    RatQ.lt RatQ.zero (RatQ.sub RatQ.one x) := by
  have hlt : x.num * (1 : Int) < (1 : Int) * (x.den : Int) := hx
  rw [Int.mul_one, Int.one_mul] at hlt
  show (0 : Int) * (((1 * x.den : Nat) : Int)) < (1 * (x.den : Int) + -x.num * 1) * (1 : Int)
  rw [Int.zero_mul, Int.mul_one, Int.one_mul, Int.mul_one]
  exact int_sub_pos_of_lt hlt

/-! ### BM-1: Janzen–Connell Dominant-Share Contraction -/

def jcRenormNum (p1 s1 : RatQ) : RatQ :=
  RatQ.mul p1 s1

def jcRenormDen (p1 p2 s1 s2 : RatQ) : RatQ :=
  RatQ.add (RatQ.mul p1 s1) (RatQ.mul p2 s2)

theorem bm1_jc_den_pos {p1 p2 s1 s2 : RatQ}
    (hp1 : RatQ.lt RatQ.zero p1) (hp2 : RatQ.lt RatQ.zero p2)
    (hs1 : RatQ.lt RatQ.zero s1) (hs2 : RatQ.lt RatQ.zero s2) :
    RatQ.lt RatQ.zero (jcRenormDen p1 p2 s1 s2) := by
  have h1 : RatQ.lt RatQ.zero (RatQ.mul p1 s1) := RatQ.mul_pos hp1 hs1
  have h2 : RatQ.lt RatQ.zero (RatQ.mul p2 s2) := RatQ.mul_pos hp2 hs2
  have h1n : (0 : Int) < (RatQ.mul p1 s1).num := RatQ.pos_num_of_zero_lt h1
  have h2n : (0 : Int) < (RatQ.mul p2 s2).num := RatQ.pos_num_of_zero_lt h2
  have hd1 : (0 : Int) < ((RatQ.mul p1 s1).den : Int) := RatQ.den_int_pos _
  have hd2 : (0 : Int) < ((RatQ.mul p2 s2).den : Int) := RatQ.den_int_pos _
  have ha : (0 : Int) < (RatQ.mul p1 s1).num * ((RatQ.mul p2 s2).den : Int) :=
    Int.mul_pos h1n hd2
  have hb : (0 : Int) < (RatQ.mul p2 s2).num * ((RatQ.mul p1 s1).den : Int) :=
    Int.mul_pos h2n hd1
  show (0 : Int) * ((jcRenormDen p1 p2 s1 s2).den : Int) <
    ((RatQ.mul p1 s1).num * ((RatQ.mul p2 s2).den : Int) +
      (RatQ.mul p2 s2).num * ((RatQ.mul p1 s1).den : Int)) * (1 : Int)
  rw [Int.zero_mul, Int.mul_one]
  exact Int.add_pos ha hb

theorem bm1_jc_weighted_survival_gt {p1 p2 s1 s2 : RatQ}
    (hp2 : RatQ.lt RatQ.zero p2)
    (hsum : RatQ.eqv (RatQ.add p1 p2) RatQ.one)
    (hs : RatQ.lt s1 s2) :
    RatQ.lt s1 (jcRenormDen p1 p2 s1 s2) := by
  have hmul1 : RatQ.eqv (RatQ.mul (RatQ.add p1 p2) s1) s1 :=
    RatQ.eqv_trans (RatQ.mul_eqv_mul hsum (RatQ.eqv_refl s1)) (RatQ.one_mul_eqv s1)
  have hdist : RatQ.eqv (RatQ.mul (RatQ.add p1 p2) s1)
      (RatQ.add (RatQ.mul p1 s1) (RatQ.mul p2 s1)) := RatQ.add_mul_eqv p1 p2 s1
  have heqv : RatQ.eqv (RatQ.add (RatQ.mul p1 s1) (RatQ.mul p2 s1)) s1 :=
    RatQ.eqv_trans (RatQ.eqv_symm hdist) hmul1
  have hlt2 : RatQ.lt (RatQ.mul p2 s1) (RatQ.mul p2 s2) :=
    RatQ.mul_lt_mul_of_pos_left hs hp2
  have hadd_lt := ratq_add_lt_add_left (RatQ.mul p1 s1) hlt2
  exact RatQ.lt_congr heqv (RatQ.eqv_refl _) hadd_lt

theorem bm1_jc_dominant_share_contracts {p1 p2 s1 s2 : RatQ}
    (hp1 : RatQ.lt RatQ.zero p1) (hp2 : RatQ.lt RatQ.zero p2)
    (hsum : RatQ.eqv (RatQ.add p1 p2) RatQ.one)
    (hs : RatQ.lt s1 s2) :
    RatQ.lt (jcRenormNum p1 s1) (RatQ.mul p1 (jcRenormDen p1 p2 s1 s2)) := by
  exact RatQ.mul_lt_mul_of_pos_left (bm1_jc_weighted_survival_gt hp2 hsum hs) hp1

/-! ### BM-2: Elite Protection Survival Floor Clamp -/

def clampSurvivalFloor (sFloor s : RatQ) : RatQ :=
  RatQ.clip s sFloor RatQ.one

theorem bm2_clamp_le_one (sFloor s : RatQ) :
    RatQ.le (clampSurvivalFloor sFloor s) RatQ.one :=
  RatQ.clip_le_hi s sFloor RatQ.one

theorem bm2_clamp_ge_floor {sFloor : RatQ} (s : RatQ)
    (hFloor : RatQ.le sFloor RatQ.one) :
    RatQ.le sFloor (clampSurvivalFloor sFloor s) :=
  RatQ.le_clip_of_le s hFloor

/-! ### BM-3: Detritivore Mass Balance & Quarantine Admission -/

structure DetritusRecord where
  deadBiomass : Nat
  recycled : Nat
  leached : Nat
  redacted : Bool
  toxicFlag : Bool
  deriving Repr, DecidableEq

def detritusMassBalanced (d : DetritusRecord) : Bool :=
  decide (d.recycled + d.leached = d.deadBiomass)

def admitNutrient (d : DetritusRecord) : Bool :=
  detritusMassBalanced d && d.redacted && !d.toxicFlag && decide (0 < d.recycled)

theorem bm3_admit_implies_mass_balance (d : DetritusRecord)
    (h : admitNutrient d = true) :
    d.recycled + d.leached = d.deadBiomass := by
  unfold admitNutrient detritusMassBalanced at h
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at h
  exact h.1.1.1

theorem bm3_admit_implies_recycled_le_dead (d : DetritusRecord)
    (h : admitNutrient d = true) :
    d.recycled ≤ d.deadBiomass := by
  have hb := bm3_admit_implies_mass_balance d h
  rw [← hb]
  exact Nat.le_add_right d.recycled d.leached

theorem bm3_admit_rejects_toxic (d : DetritusRecord)
    (htox : d.toxicFlag = true) :
    admitNutrient d = false := by
  unfold admitNutrient
  rw [htox]
  simp

theorem bm3_admit_rejects_unredacted (d : DetritusRecord)
    (hred : d.redacted = false) :
    admitNutrient d = false := by
  unfold admitNutrient
  rw [hred]
  simp

/-! ### BM-4: Vertical Canopy Multi-Stratum Photon Cascade Dominance -/

def canopyCapture : List RatQ → RatQ
  | [] => RatQ.zero
  | a :: rest => RatQ.add a (RatQ.mul (RatQ.sub RatQ.one a) (canopyCapture rest))

theorem bm4_two_stratum_strictly_dominates {a0 a1 : RatQ}
    (ha0_lt : RatQ.lt a0 RatQ.one) (ha1_pos : RatQ.lt RatQ.zero a1) :
    RatQ.lt a0 (canopyCapture [a0, a1]) := by
  have hrem_pos : RatQ.lt RatQ.zero (RatQ.sub RatQ.one a0) := ratq_zero_lt_one_sub ha0_lt
  have ha1_eqv : RatQ.eqv a1 (canopyCapture [a1]) := by
    simp only [canopyCapture]
    have hmul0 : RatQ.eqv (RatQ.mul (RatQ.sub RatQ.one a1) RatQ.zero) RatQ.zero :=
      RatQ.mul_zero_eqv _
    have hadd := RatQ.add_eqv_add (RatQ.eqv_refl a1) hmul0
    exact RatQ.eqv_symm (RatQ.eqv_trans hadd (RatQ.add_zero_eqv a1))
  have hrest_pos : RatQ.lt RatQ.zero (canopyCapture [a1]) :=
    RatQ.lt_congr (RatQ.eqv_refl RatQ.zero) ha1_eqv ha1_pos
  have hgain_pos :
      RatQ.lt RatQ.zero (RatQ.mul (RatQ.sub RatQ.one a0) (canopyCapture [a1])) :=
    RatQ.mul_pos hrem_pos hrest_pos
  exact RatQ.lt_add_of_pos_right a0 (RatQ.mul (RatQ.sub RatQ.one a0) (canopyCapture [a1])) hgain_pos

/-! ### BM-5: Canopy-Gap Germination Soundness -/

def canGerminate (preds : List Bool) (unverifiedTriggers : Nat)
    (irradiance barrier : RatQ) : Bool :=
  checkAll id preds && decide (unverifiedTriggers = 0) &&
    RatQ.bltRat RatQ.zero barrier && RatQ.bleRat barrier irradiance

theorem bm5_germinate_sound (preds : List Bool) (unverifiedTriggers : Nat)
    (irradiance barrier : RatQ)
    (h : canGerminate preds unverifiedTriggers irradiance barrier = true) :
    (∀ p, p ∈ preds → p = true) ∧
      unverifiedTriggers = 0 ∧
      RatQ.lt RatQ.zero barrier ∧
      RatQ.le barrier irradiance := by
  unfold canGerminate at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  refine ⟨?_, h.1.1.2, (RatQ.bltRat_iff RatQ.zero barrier).mp h.1.2,
    (RatQ.bleRat_iff barrier irradiance).mp h.2⟩
  intro p hp
  exact checkAll_sound id preds h.1.1.1 p hp

/-! ### BM-6: Physarum Mycorrhizal Quarantine Sphincter -/

def physarumFlux (rawFlux : RatQ) (tainted verified : Bool) : RatQ :=
  if tainted || !verified then RatQ.zero else rawFlux

theorem bm6_quarantine_tainted_zero (rawFlux : RatQ) (verified : Bool) :
    physarumFlux rawFlux true verified = RatQ.zero := by
  simp [physarumFlux]

theorem bm6_quarantine_unverified_zero (rawFlux : RatQ) (tainted : Bool) :
    physarumFlux rawFlux tainted false = RatQ.zero := by
  cases tainted <;> simp [physarumFlux]

/-! ### BM-8: Equihua–Gershenson Complexity Peak `C(E) = 4 E (1 - E) <= 1` -/

def egComplexity (e : RatQ) : RatQ :=
  RatQ.mul (RatQ.ofInt 4) (RatQ.mul e (RatQ.sub RatQ.one e))

theorem bm8_complexity_le_one (e : RatQ) :
    RatQ.le (egComplexity e) RatQ.one := by
  show (4 * (e.num * (1 * (e.den : Int) + -e.num * 1))) * (1 : Int) ≤
    (1 : Int) * (((1 * (e.den * (1 * e.den)) : Nat) : Int))
  simp only [Int.one_mul, Int.mul_one, Nat.one_mul, Int.natCast_mul]
  have hsq : (0 : Int) ≤ (2 * e.num - (e.den : Int)) * (2 * e.num - (e.den : Int)) :=
    RatQ.int_sq_nonneg (2 * e.num - (e.den : Int))
  have hexp :
      (2 * e.num - (e.den : Int)) * (2 * e.num - (e.den : Int)) =
      (e.den : Int) * (e.den : Int) - 4 * (e.num * ((e.den : Int) + -e.num)) := by
    rw [RatQ.int_sub_sq_expand]
    have h22 : (2 * e.num) * (2 * e.num) = 4 * (e.num * e.num) := by
      rw [RatQ.int_mul4]; rfl
    have h4m : 2 * (2 * e.num) * (e.den : Int) = 4 * (e.num * (e.den : Int)) := by
      rw [← Int.mul_assoc, ← Int.mul_assoc]; rfl
    rw [h22, h4m, Int.mul_add, Int.mul_neg, Int.mul_add, Int.mul_neg]
    rw [Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.neg_add, Int.neg_neg]
    rw [Int.add_comm (4 * (e.num * e.num)) ((e.den : Int) * (e.den : Int))]
    rw [Int.add_assoc ((e.den : Int) * (e.den : Int)) (4 * (e.num * e.num)) (-(4 * (e.num * (e.den : Int))))]
    rw [Int.add_comm (4 * (e.num * e.num)) (-(4 * (e.num * (e.den : Int))))]
  rw [hexp] at hsq
  exact Int.sub_nonneg.mp hsq

theorem bm8_complexity_peak_half :
    RatQ.eqv (egComplexity (RatQ.mkQ 1 2)) RatQ.one := by
  decide

/-! ### BM-9: Panarchy `S_INF` Immutable Firebreak & BM-10: Ecotone Speciation -/

def panarchyBurnAllowed (isFreezeImmutable isProtected : Bool) : Bool :=
  !isFreezeImmutable && !isProtected

theorem bm9_freeze_immutable_blocks_burn (isProtected : Bool) :
    panarchyBurnAllowed true isProtected = false := by
  simp [panarchyBurnAllowed]

def ecotoneScore (biomeA biomeB : Nat) (orthogonality satComp : RatQ) : RatQ :=
  if biomeA == biomeB then RatQ.zero else RatQ.mul orthogonality satComp

theorem bm10_ecotone_intra_biome_zero (b : Nat) (orth satComp : RatQ) :
    ecotoneScore b b orth satComp = RatQ.zero := by
  unfold ecotoneScore
  have h : (b == b) = true := Nat.beq_refl b
  rw [h]
  rfl

theorem bm10_ecotone_nonneg (biomeA biomeB : Nat) {orth satComp : RatQ}
    (ho : RatQ.le RatQ.zero orth) (hs : RatQ.le RatQ.zero satComp) :
    RatQ.le RatQ.zero (ecotoneScore biomeA biomeB orth satComp) := by
  unfold ecotoneScore
  cases h : (biomeA == biomeB) with
  | true => exact RatQ.le_refl RatQ.zero
  | false => exact RatQ.mul_nonneg ho hs

theorem biome_concrete_witness :
    let d : DetritusRecord := ⟨310, 34, 276, true, false⟩
    admitNutrient d = true ∧
      panarchyBurnAllowed true false = false ∧
      RatQ.beqRat (egComplexity (RatQ.mkQ 1 2)) RatQ.one = true ∧
      RatQ.bleRat (egComplexity (RatQ.mkQ 6193 10000)) RatQ.one = true := by
  decide

end ConstellationCore.BiomeCalculus
