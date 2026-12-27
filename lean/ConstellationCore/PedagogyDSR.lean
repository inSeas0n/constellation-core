/-
  ConstellationCore.PedagogyDSR — Pillar 20: Machine-Verified Learning Science & Teaching Bounds
  Pure Init-only Lean 4.37.0 (zero Mathlib, zero Classical.choice, zero Quot.sound, zero sorryAx).
  Axiom ceiling: strictly <= {propext}.

  Formalizes exact rational invariants from learning-science-pedagogy-rag & eval-psychometrics-doe-rag:
  1. FSRS-5/6/7 DSR power-law retrievability monotonicity (`t1 < t2 -> R(t2) < R(t1) <= 1`),
  2. Desirable-difficulty recall stability bonus & hard post-lapse decay clamp `min(S, S_raw) <= S`,
  3. Bayesian Knowledge Tracing (BKT) strict posterior mastery lift on correct vs drop on incorrect
     under non-degenerate `pGuess + pSlip < 1`, plus prerequisite-DAG unlock soundness,
  4. Sweller Cognitive Load Theory (CLT) working-memory budget conservation & extraneous-load relief.
-/
import ConstellationCore.RatQ
import ConstellationCore.CertComb

namespace ConstellationCore.PedagogyDSR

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

private theorem ratq_sub_lt_sub_left (a : RatQ) {b c : RatQ} (h : RatQ.lt b c) :
    RatQ.lt (RatQ.sub a c) (RatQ.sub a b) := by
  have hneg : RatQ.lt (RatQ.neg c) (RatQ.neg b) := by
    unfold RatQ.lt RatQ.neg at *
    rw [Int.neg_mul, Int.neg_mul]
    exact Int.neg_lt_neg h
  exact ratq_add_lt_add_left a hneg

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

/-! ### Exact Rational Powers for FSRS Power-Law Retrievability -/

def ratPow (x : RatQ) : Nat → RatQ
  | 0 => RatQ.one
  | k + 1 => RatQ.mul x (ratPow x k)

theorem ratPow_pos {x : RatQ} (hx : RatQ.lt RatQ.zero x) :
    ∀ k : Nat, RatQ.lt RatQ.zero (ratPow x k)
  | 0 => by
    show (0 : Int) * 1 < 1 * 1
    exact Int.zero_lt_one
  | k + 1 => RatQ.mul_pos hx (ratPow_pos hx k)

theorem ratPow_le_mono {a b : RatQ} (ha : RatQ.lt RatQ.zero a) (hab : RatQ.le a b) :
    ∀ k : Nat, RatQ.le (ratPow a k) (ratPow b k)
  | 0 => RatQ.le_refl RatQ.one
  | k + 1 => by
    have hb : RatQ.lt RatQ.zero b := RatQ.lt_of_lt_of_le ha hab
    have hpk := ratPow_le_mono ha hab k
    have hap : RatQ.le RatQ.zero (ratPow a k) := RatQ.le_of_lt (ratPow_pos ha k)
    exact RatQ.mul_le_mul hab hpk hap (RatQ.le_of_lt hb)

theorem ratPow_lt_mono {a b : RatQ} (ha : RatQ.lt RatQ.zero a) (hab : RatQ.lt a b) :
    ∀ k : Nat, RatQ.lt (ratPow a (k + 1)) (ratPow b (k + 1))
  | 0 => by
    have h1 : RatQ.eqv a (ratPow a 1) := RatQ.eqv_symm (RatQ.mul_one_eqv a)
    have h2 : RatQ.eqv b (ratPow b 1) := RatQ.eqv_symm (RatQ.mul_one_eqv b)
    exact RatQ.lt_congr h1 h2 hab
  | k + 1 => by
    have hb : RatQ.lt RatQ.zero b := RatQ.lt_of_lt_of_le ha (RatQ.le_of_lt hab)
    have hprev := ratPow_lt_mono ha hab k
    have hap : RatQ.lt RatQ.zero (ratPow a (k + 1)) := ratPow_pos ha (k + 1)
    exact RatQ.mul_lt_mul_of_pos hab hprev hap hb

/-! ### FSRS-5/6/7 DSR Exact Power-Law Retrievability `R(t, s, f, k) = s^k / (s + f*t)^k` -/

def fsrsDenomBase (elapsed stability factor : RatQ) : RatQ :=
  RatQ.add stability (RatQ.mul factor elapsed)

theorem fsrsDenomBase_ge_stability {elapsed stability factor : RatQ}
    (ht : RatQ.le RatQ.zero elapsed) (hf : RatQ.lt RatQ.zero factor) :
    RatQ.le stability (fsrsDenomBase elapsed stability factor) := by
  have hprod : RatQ.le RatQ.zero (RatQ.mul factor elapsed) :=
    RatQ.mul_nonneg (RatQ.le_of_lt hf) ht
  have hadd := RatQ.add_le_add (RatQ.le_refl stability) hprod
  exact RatQ.le_of_eqv_left (RatQ.add_zero_eqv stability) hadd

theorem fsrsDenomBase_pos {elapsed stability factor : RatQ}
    (ht : RatQ.le RatQ.zero elapsed) (hs : RatQ.lt RatQ.zero stability)
    (hf : RatQ.lt RatQ.zero factor) :
    RatQ.lt RatQ.zero (fsrsDenomBase elapsed stability factor) :=
  RatQ.lt_of_lt_of_le hs (fsrsDenomBase_ge_stability ht hf)

def fsrsRetrievability (elapsed stability factor : RatQ) (k : Nat)
    (ht : RatQ.le RatQ.zero elapsed) (hs : RatQ.lt RatQ.zero stability)
    (hf : RatQ.lt RatQ.zero factor) : RatQ :=
  RatQ.divPos (ratPow stability k) (ratPow (fsrsDenomBase elapsed stability factor) k)
    (ratPow_pos (fsrsDenomBase_pos ht hs hf) k)

/-- Executable division-free rational retrievability `s^k / (s + f * t)^k` (returns `0` if invalid). -/
def fsrsRetrievabilityExec (elapsed stability factor : RatQ) (k : Nat) : RatQ :=
  let den := ratPow (fsrsDenomBase elapsed stability factor) k
  if h : RatQ.lt RatQ.zero den then
    RatQ.divPos (ratPow stability k) den h
  else
    RatQ.zero

theorem fsrs_retrievability_le_one {elapsed stability factor : RatQ} (k : Nat)
    (ht : RatQ.le RatQ.zero elapsed) (hs : RatQ.lt RatQ.zero stability)
    (hf : RatQ.lt RatQ.zero factor) :
    RatQ.le (fsrsRetrievability elapsed stability factor k ht hs hf) RatQ.one := by
  unfold fsrsRetrievability
  rw [RatQ.divPos_le_iff]
  have h1 : RatQ.le (ratPow stability k) (ratPow (fsrsDenomBase elapsed stability factor) k) :=
    ratPow_le_mono hs (fsrsDenomBase_ge_stability ht hf) k
  exact RatQ.le_of_eqv_right (RatQ.eqv_symm (RatQ.one_mul_eqv _)) h1

theorem fsrs_retrievability_pos {elapsed stability factor : RatQ} (k : Nat)
    (ht : RatQ.le RatQ.zero elapsed) (hs : RatQ.lt RatQ.zero stability)
    (hf : RatQ.lt RatQ.zero factor) :
    RatQ.lt RatQ.zero (fsrsRetrievability elapsed stability factor k ht hs hf) := by
  have hnum : (0 : Int) < (ratPow stability k).num := RatQ.pos_num_of_zero_lt (ratPow_pos hs k)
  have hden : (0 : Int) < ((ratPow (fsrsDenomBase elapsed stability factor) k).den : Int) :=
    RatQ.den_int_pos _
  show (0 : Int) * ((fsrsRetrievability elapsed stability factor k ht hs hf).den : Int) <
    ((ratPow stability k).num * ((ratPow (fsrsDenomBase elapsed stability factor) k).den : Int)) * (1 : Int)
  rw [Int.zero_mul, Int.mul_one]
  exact Int.mul_pos hnum hden

theorem fsrs_retrievability_strict_decay {t1 t2 stability factor : RatQ} (k : Nat)
    (ht1 : RatQ.le RatQ.zero t1) (ht12 : RatQ.lt t1 t2)
    (hs : RatQ.lt RatQ.zero stability) (hf : RatQ.lt RatQ.zero factor) :
    RatQ.lt
      (fsrsRetrievability t2 stability factor (k + 1) (RatQ.le_trans ht1 (RatQ.le_of_lt ht12)) hs hf)
      (fsrsRetrievability t1 stability factor (k + 1) ht1 hs hf) := by
  have ht2 : RatQ.le RatQ.zero t2 := RatQ.le_trans ht1 (RatQ.le_of_lt ht12)
  have hft : RatQ.lt (RatQ.mul factor t1) (RatQ.mul factor t2) :=
    RatQ.mul_lt_mul_of_pos_left ht12 hf
  have hbase_lt :
      RatQ.lt (fsrsDenomBase t1 stability factor) (fsrsDenomBase t2 stability factor) :=
    ratq_add_lt_add_left stability hft
  have hd1_pos : RatQ.lt RatQ.zero (fsrsDenomBase t1 stability factor) := fsrsDenomBase_pos ht1 hs hf
  have hpow_lt :
      RatQ.lt (ratPow (fsrsDenomBase t1 stability factor) (k + 1))
        (ratPow (fsrsDenomBase t2 stability factor) (k + 1)) :=
    ratPow_lt_mono hd1_pos hbase_lt k
  let d1 := ratPow (fsrsDenomBase t1 stability factor) (k + 1)
  let d2 := ratPow (fsrsDenomBase t2 stability factor) (k + 1)
  let sk := ratPow stability (k + 1)
  have hsk_pos : (0 : Int) < sk.num := RatQ.pos_num_of_zero_lt (ratPow_pos hs (k + 1))
  have hsk_den : (0 : Int) < (sk.den : Int) := RatQ.den_int_pos sk
  have hd1_n : (0 : Int) < d1.num := RatQ.pos_num_of_zero_lt (ratPow_pos hd1_pos (k + 1))
  have hd2_n : (0 : Int) < d2.num :=
    RatQ.pos_num_of_zero_lt (ratPow_pos (fsrsDenomBase_pos ht2 hs hf) (k + 1))
  change (sk.num * (d2.den : Int)) * (((sk.den * d1.num.toNat : Nat) : Int)) <
    (sk.num * (d1.den : Int)) * (((sk.den * d2.num.toNat : Nat) : Int))
  have hto1 : (d1.num.toNat : Int) = d1.num := Int.toNat_of_nonneg (Int.le_of_lt hd1_n)
  have hto2 : (d2.num.toNat : Int) = d2.num := Int.toNat_of_nonneg (Int.le_of_lt hd2_n)
  rw [Int.natCast_mul, Int.natCast_mul, hto1, hto2]
  have hc : (0 : Int) < sk.num * (sk.den : Int) := Int.mul_pos hsk_pos hsk_den
  have hm := Int.mul_lt_mul_of_pos_left hpow_lt hc
  have hLHS :
      sk.num * (d2.den : Int) * ((sk.den : Int) * d1.num) =
      sk.num * (sk.den : Int) * (d1.num * (d2.den : Int)) := by
    rw [RatQ.int_mul4, Int.mul_comm (d2.den : Int) d1.num]
  have hRHS :
      sk.num * (d1.den : Int) * ((sk.den : Int) * d2.num) =
      sk.num * (sk.den : Int) * (d2.num * (d1.den : Int)) := by
    rw [RatQ.int_mul4, Int.mul_comm (d1.den : Int) d2.num]
  rw [hLHS, hRHS]
  exact hm

/-! ### FSRS Desirable-Difficulty Recall Bonus & Hard Post-Lapse Decay Clamp -/

def fsrsRecallStability (s gainCoeff r : RatQ) : RatQ :=
  RatQ.mul s (RatQ.add RatQ.one (RatQ.mul gainCoeff (RatQ.sub RatQ.one r)))

theorem fsrs_recall_strictly_grows {s gainCoeff r : RatQ}
    (hs : RatQ.lt RatQ.zero s) (hg : RatQ.lt RatQ.zero gainCoeff) (hr : RatQ.lt r RatQ.one) :
    RatQ.lt s (fsrsRecallStability s gainCoeff r) := by
  have h1mr : RatQ.lt RatQ.zero (RatQ.sub RatQ.one r) := ratq_zero_lt_one_sub hr
  have hgain : RatQ.lt RatQ.zero (RatQ.mul gainCoeff (RatQ.sub RatQ.one r)) :=
    RatQ.mul_pos hg h1mr
  have hfactor : RatQ.lt RatQ.one (RatQ.add RatQ.one (RatQ.mul gainCoeff (RatQ.sub RatQ.one r))) :=
    RatQ.lt_add_of_pos_right RatQ.one _ hgain
  have hmul := RatQ.mul_lt_mul_of_pos_left hfactor hs
  exact RatQ.lt_congr (RatQ.mul_one_eqv s) (RatQ.eqv_refl _) hmul

theorem fsrs_recall_desirable_difficulty {s gainCoeff r1 r2 : RatQ}
    (hs : RatQ.lt RatQ.zero s) (hg : RatQ.lt RatQ.zero gainCoeff) (hr : RatQ.lt r1 r2) :
    RatQ.lt (fsrsRecallStability s gainCoeff r2) (fsrsRecallStability s gainCoeff r1) := by
  have hsub : RatQ.lt (RatQ.sub RatQ.one r2) (RatQ.sub RatQ.one r1) :=
    ratq_sub_lt_sub_left RatQ.one hr
  have hmg : RatQ.lt (RatQ.mul gainCoeff (RatQ.sub RatQ.one r2))
      (RatQ.mul gainCoeff (RatQ.sub RatQ.one r1)) :=
    RatQ.mul_lt_mul_of_pos_left hsub hg
  have hadd := ratq_add_lt_add_left RatQ.one hmg
  exact RatQ.mul_lt_mul_of_pos_left hadd hs

def fsrsPostLapseStability (s sRaw : RatQ) : RatQ :=
  RatQ.minQ s sRaw

theorem fsrs_post_lapse_le_prior (s sRaw : RatQ) :
    RatQ.le (fsrsPostLapseStability s sRaw) s :=
  RatQ.minQ_le_left s sRaw

theorem fsrs_post_lapse_le_raw (s sRaw : RatQ) :
    RatQ.le (fsrsPostLapseStability s sRaw) sRaw :=
  RatQ.minQ_le_right s sRaw

theorem fsrs_unclamped_lapse_counterexample :
    let s := RatQ.ofInt 2
    let sRaw := RatQ.mkQ 27 10
    RatQ.bltRat s sRaw = true ∧ RatQ.bleRat (fsrsPostLapseStability s sRaw) s = true := by
  decide

/-! ### Bayesian Knowledge Tracing (BKT) Posterior Mastery & Prerequisite Gating -/

def bktCorrectNum (pL pSlip : RatQ) : RatQ :=
  RatQ.mul pL (RatQ.sub RatQ.one pSlip)

def bktCorrectDen (pL pSlip pGuess : RatQ) : RatQ :=
  RatQ.add (RatQ.mul pL (RatQ.sub RatQ.one pSlip))
    (RatQ.mul (RatQ.sub RatQ.one pL) pGuess)

def bktIncorrectNum (pL pSlip : RatQ) : RatQ :=
  RatQ.mul pL pSlip

def bktIncorrectDen (pL pSlip pGuess : RatQ) : RatQ :=
  RatQ.add (RatQ.mul pL pSlip) (RatQ.mul (RatQ.sub RatQ.one pL) (RatQ.sub RatQ.one pGuess))

/-- Cleared-denominator exact BKT posterior lift: `pL * P(correct) < P(known ∧ correct)` when `pGuess + pSlip < 1`. -/
theorem bkt_correct_strictly_increases_mastery {pL pSlip pGuess : RatQ}
    (hpL0 : RatQ.lt RatQ.zero pL) (hpL1 : RatQ.lt pL RatQ.one)
    (hnondeg : RatQ.lt (RatQ.add pGuess pSlip) RatQ.one) :
    RatQ.lt (RatQ.mul pL (bktCorrectDen pL pSlip pGuess)) (bktCorrectNum pL pSlip) := by
  have h1mpL : RatQ.lt RatQ.zero (RatQ.sub RatQ.one pL) := ratq_zero_lt_one_sub hpL1
  have hgap : RatQ.lt pGuess (RatQ.sub RatQ.one pSlip) := by
    have hsum : (pGuess.num * (pSlip.den : Int) + pSlip.num * (pGuess.den : Int)) * (1 : Int) <
        (1 : Int) * (((pGuess.den * pSlip.den : Nat) : Int)) := hnondeg
    rw [Int.mul_one, Int.one_mul, Int.natCast_mul] at hsum
    have hsub := Int.add_lt_add_right hsum (-(pSlip.num * (pGuess.den : Int)))
    rw [Int.add_assoc, Int.add_right_neg, Int.add_zero] at hsub
    show pGuess.num * (((1 * pSlip.den : Nat) : Int)) <
      (1 * (pSlip.den : Int) + -pSlip.num * 1) * (pGuess.den : Int)
    rw [Nat.one_mul, Int.one_mul, Int.mul_one, Int.add_mul, Int.neg_mul]
    rw [Int.mul_comm (pSlip.den : Int) (pGuess.den : Int)]
    exact hsub
  have hprod_lt : RatQ.lt (RatQ.mul (RatQ.sub RatQ.one pL) pGuess)
      (RatQ.mul (RatQ.sub RatQ.one pL) (RatQ.sub RatQ.one pSlip)) :=
    RatQ.mul_lt_mul_of_pos_left hgap h1mpL
  have hadd_lt := ratq_add_lt_add_left (RatQ.mul pL (RatQ.sub RatQ.one pSlip)) hprod_lt
  have hsum_eqv :
      RatQ.eqv (RatQ.add (RatQ.mul pL (RatQ.sub RatQ.one pSlip))
          (RatQ.mul (RatQ.sub RatQ.one pL) (RatQ.sub RatQ.one pSlip)))
        (RatQ.sub RatQ.one pSlip) := by
    have h1 : RatQ.eqv (RatQ.add pL (RatQ.sub RatQ.one pL)) RatQ.one := by
      show (pL.num * (((1 * pL.den : Nat) : Int)) +
          (1 * (pL.den : Int) + -pL.num * 1) * (pL.den : Int)) * (1 : Int) =
        (1 : Int) * (((pL.den * (1 * pL.den) : Nat) : Int))
      rw [Nat.one_mul, Int.one_mul, Int.mul_one, Int.one_mul, Int.mul_one, Int.natCast_mul,
        Int.add_mul, Int.neg_mul]
      rw [Int.add_comm ((pL.den : Int) * (pL.den : Int)) (-(pL.num * (pL.den : Int)))]
      rw [← Int.add_assoc, Int.add_right_neg, Int.zero_add]
    have hd := RatQ.eqv_symm (RatQ.add_mul_eqv pL (RatQ.sub RatQ.one pL) (RatQ.sub RatQ.one pSlip))
    have hm := RatQ.mul_eqv_mul h1 (RatQ.eqv_refl (RatQ.sub RatQ.one pSlip))
    exact RatQ.eqv_trans hd (RatQ.eqv_trans hm (RatQ.one_mul_eqv _))
  have hden_lt : RatQ.lt (bktCorrectDen pL pSlip pGuess) (RatQ.sub RatQ.one pSlip) :=
    RatQ.lt_congr (RatQ.eqv_refl _) hsum_eqv hadd_lt
  exact RatQ.mul_lt_mul_of_pos_left hden_lt hpL0

/-- Prerequisite-DAG mastery gate: node unlocks strictly iff all prerequisites satisfy `tau <= mastery(p)`. -/
def canUnlockConcept (prereqs : List Nat) (mastery : Nat → RatQ) (tau : RatQ) : Bool :=
  checkAll (fun p => RatQ.bleRat tau (mastery p)) prereqs

theorem bkt_unlock_sound (prereqs : List Nat) (mastery : Nat → RatQ) (tau : RatQ)
    (h : canUnlockConcept prereqs mastery tau = true) :
    ∀ p, p ∈ prereqs → RatQ.le tau (mastery p) := by
  intro p hp
  have hb := checkAll_sound (fun q => RatQ.bleRat tau (mastery q)) prereqs h p hp
  exact (RatQ.bleRat_iff tau (mastery p)).mp hb

/-! ### Sweller Cognitive Load Theory (CLT) Working-Memory Budget Conservation -/

def cltBudgetOk (intrinsic extraneous germane cap : RatQ) : Bool :=
  RatQ.bleRat RatQ.zero intrinsic && RatQ.bleRat RatQ.zero extraneous &&
    RatQ.bleRat RatQ.zero germane &&
    RatQ.bleRat (RatQ.add (RatQ.add intrinsic extraneous) germane) cap

theorem clt_budget_sound (intrinsic extraneous germane cap : RatQ)
    (h : cltBudgetOk intrinsic extraneous germane cap = true) :
    RatQ.le RatQ.zero intrinsic ∧ RatQ.le RatQ.zero extraneous ∧
      RatQ.le RatQ.zero germane ∧
      RatQ.le (RatQ.add (RatQ.add intrinsic extraneous) germane) cap := by
  unfold cltBudgetOk at h
  simp only [Bool.and_eq_true] at h
  exact ⟨(RatQ.bleRat_iff _ _).mp h.1.1.1,
    (RatQ.bleRat_iff _ _).mp h.1.1.2,
    (RatQ.bleRat_iff _ _).mp h.1.2,
    (RatQ.bleRat_iff _ _).mp h.2⟩

theorem clt_reducing_extraneous_increases_headroom {cap intrinsic e1 e2 : RatQ}
    (he : RatQ.lt e1 e2) :
    RatQ.lt (RatQ.sub cap (RatQ.add intrinsic e2)) (RatQ.sub cap (RatQ.add intrinsic e1)) :=
  ratq_sub_lt_sub_left cap (ratq_add_lt_add_left intrinsic he)

theorem pedagogy_concrete_witness :
    let r1 := fsrsRetrievabilityExec (RatQ.ofInt 5) (RatQ.ofInt 20) (RatQ.mkQ 19 81) 1
    let r2 := fsrsRetrievabilityExec (RatQ.ofInt 15) (RatQ.ofInt 20) (RatQ.mkQ 19 81) 1
    RatQ.bltRat r2 r1 = true ∧
      RatQ.bleRat r1 RatQ.one = true ∧
      cltBudgetOk (RatQ.ofInt 4) (RatQ.ofInt 2) (RatQ.ofInt 3) (RatQ.ofInt 9) = true := by
  decide

end ConstellationCore.PedagogyDSR
