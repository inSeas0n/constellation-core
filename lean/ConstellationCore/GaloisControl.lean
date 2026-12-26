/-
  ConstellationCore.GaloisControl — Pillar 17: Generic `Fin n` Galois Connections, Surface Partition & Exact `RatQ` E-Processes
  Pure Init-only Lean 4.37.0 (zero Mathlib, zero Classical.choice, zero Quot.sound, zero sorryAx).
  Axiom ceiling: strictly <= {propext}.

  Distills domain-general finite Galois adjunctions (`galoisAlpha`, `galoisGamma`, `galoisClosure`),
  weighted attack/residual surface conservation via `FinSum.finSum`, exact `List RatQ` e-process
  products & Ville optional-stopping bounds, and two-sided TNR/PPV calibration lift (from
  PurpleControlCert, HardConformalCert, and LttRiskCert).
-/
import ConstellationCore.FinSum
import ConstellationCore.CertComb

namespace ConstellationCore.GaloisControl

open ConstellationCore
open ConstellationCore.RatQ
open ConstellationCore.FinSum
open ConstellationCore.CertComb

/-! ### 1. Generic `Fin n` Boolean Quantifiers & Masks -/

abbrev Mask (n : Nat) := Fin n → Bool

def allFin : (n : Nat) → (Fin n → Bool) → Bool
  | 0, _ => true
  | n + 1, p => p ⟨n, Nat.lt_succ_self n⟩ && allFin n (fun i => p ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)

def anyFin : (n : Nat) → (Fin n → Bool) → Bool
  | 0, _ => false
  | n + 1, p => p ⟨n, Nat.lt_succ_self n⟩ || anyFin n (fun i => p ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)

def maskLe {n : Nat} (a b : Mask n) : Prop :=
  ∀ i : Fin n, a i = true → b i = true

def maskLeBool {n : Nat} (a b : Mask n) : Bool :=
  allFin n (fun i => !a i || b i)

/-- Lower adjoint `alpha`: targets covered by at least one active control under `rel`. -/
def galoisAlpha {m n : Nat} (rel : Fin m → Fin n → Bool) (C : Mask m) : Mask n :=
  fun t => anyFin m (fun c => C c && rel c t)

/-- Upper adjoint `gamma`: controls whose entire target footprint lies inside `T`. -/
def galoisGamma {m n : Nat} (rel : Fin m → Fin n → Bool) (T : Mask n) : Mask m :=
  fun c => allFin n (fun t => !rel c t || T t)

/-- Induced closure operator `gamma ∘ alpha`. -/
def galoisClosure {m n : Nat} (rel : Fin m → Fin n → Bool) (C : Mask m) : Mask m :=
  galoisGamma rel (galoisAlpha rel C)

/-- Weighted covered surface via `FinSum.finSum`. -/
def coveredSurface (n : Nat) (weights : Fin n → Int) (cov : Mask n) : Int :=
  FinSum.finSum n (fun t => if cov t then weights t else 0)

/-- Weighted residual uncovered surface via `FinSum.finSum`. -/
def residualSurface (n : Nat) (weights : Fin n → Int) (cov : Mask n) : Int :=
  FinSum.finSum n (fun t => if cov t then 0 else weights t)

/-! ### 2. Exact `List RatQ` E-Process & Two-Sided TNR/PPV Calibration -/

def ratListProd : List RatQ → RatQ
  | [] => RatQ.one
  | x :: xs => RatQ.mul x (ratListProd xs)

def eProcessValue (init : RatQ) (factors : List RatQ) : RatQ :=
  RatQ.mul init (ratListProd factors)

def checkVilleThreshold (init alpha : RatQ) (factors : List RatQ) : Bool :=
  RatQ.bltRat RatQ.zero init &&
    CertComb.checkAll (fun f => RatQ.bltRat RatQ.zero f) factors &&
    RatQ.bleRat RatQ.one (RatQ.mul (eProcessValue init factors) alpha)

def ppvNum (pi tpr : RatQ) : RatQ :=
  RatQ.mul pi tpr

def ppvDen (pi tpr tnr : RatQ) : RatQ :=
  RatQ.add (RatQ.mul pi tpr) (RatQ.mul (RatQ.sub RatQ.one pi) (RatQ.sub RatQ.one tnr))

/-! ### 3. `Fin n` Quantifier & Galois Adjunction Theorems -/

private theorem bool_imp_iff (a b : Bool) : (!a || b) = true ↔ (a = true → b = true) := by
  cases a <;> cases b <;> constructor <;> intro h <;> first | rfl | exact fun _ => rfl | (intro ht; exact Bool.noConfusion ht) | (exact h rfl) | exact Bool.noConfusion h

theorem allFin_iff (n : Nat) (p : Fin n → Bool) :
    allFin n p = true ↔ ∀ i : Fin n, p i = true := by
  induction n with
  | zero =>
    constructor
    · intro _ i; exact False.elim (Nat.not_lt_zero i.val i.isLt)
    · intro _; rfl
  | succ n ih =>
    constructor
    · intro h i
      have hlast : p ⟨n, Nat.lt_succ_self n⟩ = true := bool_and_left h
      have hrest : ∀ j : Fin n, p ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ = true :=
        (ih _).1 (bool_and_right h)
      cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ i.isLt) with
      | inl hlt => exact hrest ⟨i.val, hlt⟩
      | inr heq =>
        cases i with
        | mk v hv =>
          dsimp only at heq
          subst heq
          exact hlast
    · intro h
      show (p ⟨n, Nat.lt_succ_self n⟩ && allFin n (fun j => p ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩)) = true
      rw [h ⟨n, Nat.lt_succ_self n⟩, (ih _).2 (fun j => h ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩)]
      rfl

theorem anyFin_iff (n : Nat) (p : Fin n → Bool) :
    anyFin n p = true ↔ ∃ i : Fin n, p i = true := by
  induction n with
  | zero =>
    constructor
    · intro h; exact False.elim (Bool.noConfusion h)
    · intro ⟨i, _⟩; exact False.elim (Nat.not_lt_zero i.val i.isLt)
  | succ n ih =>
    constructor
    · intro h
      cases bool_or_cases h with
      | inl hlast => exact ⟨⟨n, Nat.lt_succ_self n⟩, hlast⟩
      | inr hrest =>
        rcases (ih _).1 hrest with ⟨j, hj⟩
        exact ⟨⟨j.val, Nat.lt_succ_of_lt j.isLt⟩, hj⟩
    · intro ⟨i, hi⟩
      show (p ⟨n, Nat.lt_succ_self n⟩ || anyFin n (fun j => p ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩)) = true
      cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ i.isLt) with
      | inl hlt =>
        have hrest : anyFin n (fun j => p ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩) = true :=
          (ih _).2 ⟨⟨i.val, hlt⟩, hi⟩
        rw [hrest]
        cases p ⟨n, Nat.lt_succ_self n⟩ <;> rfl
      | inr heq =>
        cases i with
        | mk v hv =>
          dsimp only at heq
          subst heq
          rw [hi]
          rfl

theorem maskLeBool_iff {n : Nat} (a b : Mask n) :
    maskLeBool a b = true ↔ maskLe a b := by
  unfold maskLeBool maskLe
  rw [allFin_iff]
  constructor
  · intro h i ha; exact (bool_imp_iff (a i) (b i)).1 (h i) ha
  · intro h i; exact (bool_imp_iff (a i) (b i)).2 (h i)

theorem maskLe_refl {n : Nat} (a : Mask n) : maskLe a a :=
  fun _ h => h

theorem maskLe_trans {n : Nat} {a b c : Mask n}
    (hab : maskLe a b) (hbc : maskLe b c) : maskLe a c :=
  fun i ha => hbc i (hab i ha)

theorem galois_adjunction {m n : Nat} (rel : Fin m → Fin n → Bool)
    (C : Mask m) (T : Mask n) :
    maskLe (galoisAlpha rel C) T ↔ maskLe C (galoisGamma rel T) := by
  constructor
  · intro h c hc
    unfold galoisGamma
    rw [allFin_iff]
    intro t
    apply (bool_imp_iff (rel c t) (T t)).2
    intro hrel
    apply h t
    unfold galoisAlpha
    rw [anyFin_iff]
    refine ⟨c, ?_⟩
    rw [hc, hrel]
    rfl
  · intro h t ht
    unfold galoisAlpha at ht
    rw [anyFin_iff] at ht
    rcases ht with ⟨c, hcr⟩
    have hc : C c = true := bool_and_left hcr
    have hrel : rel c t = true := bool_and_right hcr
    have hgc : galoisGamma rel T c = true := h c hc
    unfold galoisGamma at hgc
    exact (bool_imp_iff (rel c t) (T t)).1 ((allFin_iff n _).1 hgc t) hrel

theorem galoisAlpha_mono {m n : Nat} (rel : Fin m → Fin n → Bool)
    {C1 C2 : Mask m} (hle : maskLe C1 C2) :
    maskLe (galoisAlpha rel C1) (galoisAlpha rel C2) := by
  intro t ht
  unfold galoisAlpha at ht ⊢
  rw [anyFin_iff] at ht ⊢
  rcases ht with ⟨c, hcr⟩
  refine ⟨c, ?_⟩
  rw [hle c (bool_and_left hcr), bool_and_right hcr]
  rfl

theorem galoisGamma_mono {m n : Nat} (rel : Fin m → Fin n → Bool)
    {T1 T2 : Mask n} (hle : maskLe T1 T2) :
    maskLe (galoisGamma rel T1) (galoisGamma rel T2) := by
  exact (galois_adjunction rel (galoisGamma rel T1) T2).1
    (maskLe_trans ((galois_adjunction rel (galoisGamma rel T1) T1).2 (maskLe_refl _)) hle)

theorem galoisClosure_extensive {m n : Nat} (rel : Fin m → Fin n → Bool) (C : Mask m) :
    maskLe C (galoisClosure rel C) :=
  (galois_adjunction rel C (galoisAlpha rel C)).1 (maskLe_refl _)

theorem galoisClosure_mono {m n : Nat} (rel : Fin m → Fin n → Bool)
    {C1 C2 : Mask m} (hle : maskLe C1 C2) :
    maskLe (galoisClosure rel C1) (galoisClosure rel C2) :=
  galoisGamma_mono rel (galoisAlpha_mono rel hle)

theorem galoisClosure_idempotent {m n : Nat} (rel : Fin m → Fin n → Bool) (C : Mask m) :
    maskLe (galoisClosure rel (galoisClosure rel C)) (galoisClosure rel C) := by
  have h1 : maskLe (galoisAlpha rel (galoisClosure rel C)) (galoisAlpha rel C) :=
    (galois_adjunction rel (galoisClosure rel C) (galoisAlpha rel C)).2 (maskLe_refl _)
  exact galoisGamma_mono rel h1

/-! ### 4. Weighted Surface Conservation & Monotonicity (`FinSum`) -/

theorem surface_partition_eq (n : Nat) (weights : Fin n → Int) (cov : Mask n) :
    coveredSurface n weights cov + residualSurface n weights cov = FinSum.finSum n weights := by
  unfold coveredSurface residualSurface
  rw [← FinSum.finSum_add]
  apply FinSum.finSum_congr
  intro i
  cases cov i with
  | true => exact Int.add_zero (weights i)
  | false => exact Int.zero_add (weights i)

theorem coveredSurface_mono_of_nonneg (n : Nat) (weights : Fin n → Int)
    (hw : ∀ i : Fin n, (0 : Int) ≤ weights i) {c1 c2 : Mask n} (hle : maskLe c1 c2) :
    coveredSurface n weights c1 ≤ coveredSurface n weights c2 := by
  unfold coveredSurface
  apply FinSum.finSum_le_of_pointwise
  intro i
  cases h1 : c1 i with
  | true =>
    have h2 : c2 i = true := hle i h1
    rw [h2]
    exact Int.le_refl (weights i)
  | false =>
    cases c2 i with
    | true => exact hw i
    | false => exact Int.le_refl 0

theorem residualSurface_antitone_of_nonneg (n : Nat) (weights : Fin n → Int)
    (hw : ∀ i : Fin n, (0 : Int) ≤ weights i) {c1 c2 : Mask n} (hle : maskLe c1 c2) :
    residualSurface n weights c2 ≤ residualSurface n weights c1 := by
  unfold residualSurface
  apply FinSum.finSum_le_of_pointwise
  intro i
  cases h1 : c1 i with
  | true =>
    have h2 : c2 i = true := hle i h1
    rw [h2]
    exact Int.le_refl 0
  | false =>
    cases c2 i with
    | true => exact hw i
    | false => exact Int.le_refl (weights i)

theorem residualSurface_zero_of_full_cover (n : Nat) (weights : Fin n → Int) (cov : Mask n)
    (hfull : ∀ i : Fin n, cov i = true) :
    residualSurface n weights cov = 0 := by
  unfold residualSurface
  have hz : FinSum.finSum n (fun t => if cov t then (0 : Int) else weights t) =
      FinSum.finSum n (fun _ => (0 : Int)) := by
    apply FinSum.finSum_congr
    intro i
    rw [hfull i]
    rfl
  rw [hz]
  clear hz hfull cov weights
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [FinSum.finSum_succ, ih, Int.add_zero]

/-! ### 5. Exact `List RatQ` E-Process, Ville Bound & TNR/PPV Lift -/

theorem ratListProd_nil : ratListProd [] = RatQ.one := rfl

theorem ratListProd_cons (x : RatQ) (xs : List RatQ) :
    ratListProd (x :: xs) = RatQ.mul x (ratListProd xs) := rfl

theorem ratListProd_pos (xs : List RatQ) (h : ∀ f, f ∈ xs → RatQ.lt RatQ.zero f) :
    RatQ.lt RatQ.zero (ratListProd xs) := by
  induction xs with
  | nil =>
    show RatQ.lt RatQ.zero RatQ.one
    unfold RatQ.lt RatQ.zero RatQ.one
    decide
  | cons hd tl ih =>
    rw [ratListProd_cons]
    exact RatQ.mul_pos (h hd (List.Mem.head tl))
      (ih (fun f hf => h f (List.Mem.tail hd hf)))

theorem ratListProd_nonneg (xs : List RatQ) (h : ∀ f, f ∈ xs → RatQ.le RatQ.zero f) :
    RatQ.le RatQ.zero (ratListProd xs) := by
  induction xs with
  | nil =>
    show RatQ.le RatQ.zero RatQ.one
    unfold RatQ.le RatQ.zero RatQ.one
    decide
  | cons hd tl ih =>
    rw [ratListProd_cons]
    exact RatQ.mul_nonneg (h hd (List.Mem.head tl))
      (ih (fun f hf => h f (List.Mem.tail hd hf)))

private theorem ratq_mul_one_le (x : RatQ) : RatQ.le (RatQ.mul x RatQ.one) x := by
  unfold RatQ.le RatQ.mul RatQ.one RatQ.ofInt
  dsimp only
  rw [Int.mul_one, Nat.mul_one]
  exact Int.le_refl _

private theorem ratq_mul_le_self_of_le_one {a b : RatQ}
    (ha : RatQ.le RatQ.zero a) (hb : RatQ.le b RatQ.one) :
    RatQ.le (RatQ.mul a b) a :=
  RatQ.le_trans (RatQ.mul_le_mul_of_nonneg_left hb ha) (ratq_mul_one_le a)

theorem ratListProd_le_one (xs : List RatQ)
    (h : ∀ f, f ∈ xs → RatQ.le RatQ.zero f ∧ RatQ.le f RatQ.one) :
    RatQ.le (ratListProd xs) RatQ.one := by
  induction xs with
  | nil => exact RatQ.le_refl RatQ.one
  | cons hd tl ih =>
    rw [ratListProd_cons]
    have hhd := h hd (List.Mem.head tl)
    have htl := ih (fun f hf => h f (List.Mem.tail hd hf))
    exact RatQ.le_trans (ratq_mul_le_self_of_le_one hhd.1 htl) hhd.2

theorem eProcess_supermartingale_le_init (init : RatQ) (factors : List RatQ)
    (hinit : RatQ.le RatQ.zero init)
    (hf : ∀ f, f ∈ factors → RatQ.le RatQ.zero f ∧ RatQ.le f RatQ.one) :
    RatQ.le (eProcessValue init factors) init :=
  ratq_mul_le_self_of_le_one hinit (ratListProd_le_one factors hf)

theorem eProcess_pos_of_pos (init : RatQ) (factors : List RatQ)
    (hinit : RatQ.lt RatQ.zero init)
    (hf : ∀ f, f ∈ factors → RatQ.lt RatQ.zero f) :
    RatQ.lt RatQ.zero (eProcessValue init factors) :=
  RatQ.mul_pos hinit (ratListProd_pos factors hf)

theorem ville_threshold_sound (init alpha : RatQ) (factors : List RatQ)
    (h : checkVilleThreshold init alpha factors = true) :
    RatQ.lt RatQ.zero (eProcessValue init factors) ∧
      RatQ.le RatQ.one (RatQ.mul (eProcessValue init factors) alpha) := by
  have h12 := bool_and_left h
  have hville := (RatQ.bleRat_iff _ _).1 (bool_and_right h)
  have hinit := (RatQ.bltRat_iff _ _).1 (bool_and_left h12)
  have hfs := CertComb.checkAll_sound (fun f => RatQ.bltRat RatQ.zero f) factors (bool_and_right h12)
  have hpos := eProcess_pos_of_pos init factors hinit (fun f hf => (RatQ.bltRat_iff _ _).1 (hfs f hf))
  exact ⟨hpos, hville⟩

private theorem ratq_sub_pos_of_lt {a b : RatQ} (h : RatQ.lt a b) :
    RatQ.lt RatQ.zero (RatQ.sub b a) := by
  unfold RatQ.lt at h
  unfold RatQ.lt RatQ.zero RatQ.ofInt RatQ.sub RatQ.add RatQ.neg
  dsimp only
  rw [Int.zero_mul, Int.natCast_one, Int.mul_one, Int.neg_mul, ← Int.sub_eq_add_neg]
  exact Int.sub_pos.mpr h

private theorem ratq_neg_lt_neg {a b : RatQ} (h : RatQ.lt a b) :
    RatQ.lt (RatQ.neg b) (RatQ.neg a) := by
  unfold RatQ.lt at h
  unfold RatQ.lt RatQ.neg
  dsimp only
  rw [Int.neg_mul, Int.neg_mul]
  exact Int.neg_lt_neg h

private theorem ratq_mul_lt_mul_of_pos_left {k a b : RatQ}
    (hk : RatQ.lt RatQ.zero k) (hab : RatQ.lt a b) :
    RatQ.lt (RatQ.mul k a) (RatQ.mul k b) := by
  unfold RatQ.lt at hab
  have hkn : (0 : Int) < k.num := RatQ.pos_num_of_zero_lt hk
  unfold RatQ.lt RatQ.mul
  dsimp only
  have hkd : (0 : Int) < (k.den : Int) := RatQ.den_int_pos k
  have hkpos : (0 : Int) < k.num * (k.den : Int) := RatQ.int_mul_pos hkn hkd
  have hdiff : (0 : Int) < (b.num * (a.den : Int) - a.num * (b.den : Int)) * (k.num * (k.den : Int)) :=
    RatQ.int_mul_pos (Int.sub_pos.mpr hab) hkpos
  rw [Int.sub_mul] at hdiff
  have hlt := Int.sub_pos.mp hdiff
  rw [Int.natCast_mul, Int.natCast_mul]
  have l1 : k.num * a.num * ((k.den : Int) * (b.den : Int)) =
      a.num * (b.den : Int) * (k.num * (k.den : Int)) := by
    rw [Int.mul_assoc, Int.mul_assoc, Int.mul_comm k.num, Int.mul_assoc]
    congr 1
    rw [Int.mul_comm ((k.den : Int) * (b.den : Int)) k.num, ← Int.mul_assoc,
        Int.mul_comm (k.num * (k.den : Int)) (b.den : Int)]
  have l2 : k.num * b.num * ((k.den : Int) * (a.den : Int)) =
      b.num * (a.den : Int) * (k.num * (k.den : Int)) := by
    rw [Int.mul_assoc, Int.mul_assoc, Int.mul_comm k.num, Int.mul_assoc]
    congr 1
    rw [Int.mul_comm ((k.den : Int) * (a.den : Int)) k.num, ← Int.mul_assoc,
        Int.mul_comm (k.num * (k.den : Int)) (a.den : Int)]
  rw [l1, l2]
  exact hlt

private theorem ratq_add_lt_add_left (c : RatQ) {a b : RatQ} (hab : RatQ.lt a b) :
    RatQ.lt (RatQ.add c a) (RatQ.add c b) := by
  unfold RatQ.lt at hab
  unfold RatQ.lt RatQ.add
  dsimp only
  have hcd : (0 : Int) < (c.den : Int) := RatQ.den_int_pos c
  have hcsq : (0 : Int) < (c.den : Int) * (c.den : Int) := RatQ.int_mul_pos hcd hcd
  have hdiff : (0 : Int) < (b.num * (a.den : Int) - a.num * (b.den : Int)) * ((c.den : Int) * (c.den : Int)) :=
    RatQ.int_mul_pos (Int.sub_pos.mpr hab) hcsq
  rw [Int.sub_mul] at hdiff
  have hlt := Int.sub_pos.mp hdiff
  rw [Int.natCast_mul, Int.natCast_mul, Int.add_mul, Int.add_mul]
  have hsame : c.num * (a.den : Int) * ((c.den : Int) * (b.den : Int)) =
      c.num * (b.den : Int) * ((c.den : Int) * (a.den : Int)) := by
    rw [Int.mul_assoc, Int.mul_assoc]
    congr 1
    rw [Int.mul_comm (a.den : Int) ((c.den : Int) * (b.den : Int)), Int.mul_assoc,
        Int.mul_comm (b.den : Int) (a.den : Int), ← Int.mul_assoc]
    exact Int.mul_comm ((c.den : Int) * (a.den : Int)) (b.den : Int)
  have r1 : a.num * (c.den : Int) * ((c.den : Int) * (b.den : Int)) =
      a.num * (b.den : Int) * ((c.den : Int) * (c.den : Int)) := by
    rw [Int.mul_assoc, Int.mul_assoc]
    congr 1
    rw [← Int.mul_assoc, Int.mul_comm ((c.den : Int) * (c.den : Int)) (b.den : Int)]
  have r2 : b.num * (c.den : Int) * ((c.den : Int) * (a.den : Int)) =
      b.num * (a.den : Int) * ((c.den : Int) * (c.den : Int)) := by
    rw [Int.mul_assoc, Int.mul_assoc]
    congr 1
    rw [← Int.mul_assoc, Int.mul_comm ((c.den : Int) * (c.den : Int)) (a.den : Int)]
  rw [hsame, r1, r2]
  exact Int.add_lt_add_left hlt (c.num * (b.den : Int) * ((c.den : Int) * (a.den : Int)))

/-- Strict PPV denominator contraction: raising `TNR` strictly shrinks `ppvDen` under `pi < 1`. -/
theorem ppvDen_strict_decrease_of_tnr_lift (pi tpr tnrBad tnrGood : RatQ)
    (hpi : RatQ.lt pi RatQ.one) (htnr : RatQ.lt tnrBad tnrGood) :
    RatQ.lt (ppvDen pi tpr tnrGood) (ppvDen pi tpr tnrBad) := by
  unfold ppvDen
  apply ratq_add_lt_add_left
  apply ratq_mul_lt_mul_of_pos_left
  · exact ratq_sub_pos_of_lt hpi
  · unfold RatQ.sub
    exact ratq_add_lt_add_left RatQ.one (ratq_neg_lt_neg htnr)

end ConstellationCore.GaloisControl
