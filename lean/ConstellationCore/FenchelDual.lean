/-
  ConstellationCore.FenchelDual — Pillar 18: Exact Integer Fenchel Dual-Certificate Bounds,
  Constructive List/Nat Cauchy-Schwarz via Lagrange Identity, Lossless UInt16 XOR/Bitplane
  Residual-Frame Bijections, Mod-k Step Lifting & Zero-Axiom Non-Vacuity Witnesses.
  Pure Init-only Lean 4.37.0 (zero Mathlib, zero Classical.choice, zero Quot.sound, zero sorryAx).
  Axiom ceiling: strictly <= {propext}.

  Note on `xorU16`: Lean 4.37.0's built-in `Nat.bitwise` / `UInt16.xor` (`^^^`) depends on
  `[Classical.choice, Quot.sound]` via well-founded recursion. Following Pillar 5 (`CryptoPrim`),
  `xorU16` implements bit-exact 16-bit XOR via structural recursion (`xorBits 16`) with ZERO
  `Classical.choice` and ZERO `Quot.sound`.
-/
import ConstellationCore.RatQ
import ConstellationCore.LinAlg
import ConstellationCore.CertComb
import ConstellationCore.AbstractEqSat

namespace ConstellationCore.FenchelDual

open ConstellationCore
open ConstellationCore.RatQ
open ConstellationCore.LinAlg
open ConstellationCore.CertComb
open ConstellationCore.AbstractEqSat

/-! ### 1. Exact Integer Fenchel Dual-Certificate Bounds -/

private theorem intAbs_neg (x : Int) : intAbs (-x) = intAbs x := by
  cases x with
  | ofNat n =>
    cases n with
    | zero => rfl
    | succ k => rfl
  | negSucc n => rfl

theorem intAbs_mul (a b : Int) : intAbs (a * b) = intAbs a * intAbs b := by
  cases a with
  | ofNat m =>
    cases b with
    | ofNat n =>
      show intAbs (((m : Int) * (n : Int))) = (m : Int) * (n : Int)
      rw [← Int.natCast_mul]
      rfl
    | negSucc n =>
      show intAbs ((m : Int) * Int.negSucc n) = (m : Int) * ((n + 1 : Nat) : Int)
      have hneg : Int.negSucc n = -((n + 1 : Nat) : Int) := by
        rw [Int.negSucc_eq, ← Int.natCast_succ]
      rw [hneg, Int.mul_neg, intAbs_neg, ← Int.natCast_mul]
      rfl
  | negSucc m =>
    cases b with
    | ofNat n =>
      show intAbs (Int.negSucc m * (n : Int)) = ((m + 1 : Nat) : Int) * (n : Int)
      have hneg : Int.negSucc m = -((m + 1 : Nat) : Int) := by
        rw [Int.negSucc_eq, ← Int.natCast_succ]
      rw [hneg, Int.neg_mul, intAbs_neg, ← Int.natCast_mul]
      rfl
    | negSucc n =>
      have hmul : Int.negSucc m * Int.negSucc n = Int.ofNat ((m + 1) * (n + 1)) := rfl
      rw [hmul]
      rfl

theorem mul_le_intAbs_mul (w x B : Int) (hx : intAbs x ≤ B) :
    w * x ≤ intAbs w * B := by
  have h1 : w * x ≤ intAbs (w * x) := le_intAbs_self (w * x)
  rw [intAbs_mul] at h1
  exact Int.le_trans h1 (int_mul_le_mul_of_nonneg_left hx (intAbs_nonneg w))

theorem neg_intAbs_mul_le_mul (w x B : Int) (hx : intAbs x ≤ B) :
    -(intAbs w * B) ≤ w * x := by
  have h1 : -(w * x) ≤ intAbs (w * x) := neg_le_intAbs (w * x)
  rw [intAbs_mul] at h1
  have h2 : -(w * x) ≤ intAbs w * B :=
    Int.le_trans h1 (int_mul_le_mul_of_nonneg_left hx (intAbs_nonneg w))
  have h3 := Int.neg_le_neg h2
  rw [Int.neg_neg] at h3
  exact h3

/-- Exact integer Fenchel-Young quadratic duality inequality:
    `M^2 c^2 >= 2 M (w c) - w^2` for all `M w c : Int`. -/
theorem fenchel_sq_ineq (M w c : Int) :
    M * M * (c * c) ≥ 2 * M * (w * c) - w * w := by
  have ham : 2 * (M * c) * w ≤ (M * c) * (M * c) + w * w := int_am_gm (M * c) w
  have hlhs : 2 * (M * c) * w = 2 * M * (w * c) := by
    rw [Int.mul_assoc 2 (M * c) w, Int.mul_assoc M c w, Int.mul_comm c w,
        ← Int.mul_assoc 2 M (w * c)]
  have hrhs : (M * c) * (M * c) = M * M * (c * c) := int_mul4 M c M c
  rw [hlhs, hrhs] at ham
  have hsub := Int.add_le_add_right ham (-(w * w))
  rw [Int.add_assoc, Int.add_right_neg, Int.add_zero, ← Int.sub_eq_add_neg] at hsub
  exact hsub

/-- Exact single-lag Fenchel dual lower bound separating main term `K`, linear residual `|lin| <= L`,
    and quadratic residual `|quad| <= q` under `M >= 0`. -/
theorem fenchel_dual_single_lag_lb (M w K lin quad L q : Int)
    (hM : (0 : Int) ≤ M) (hlin : intAbs lin ≤ L) (hquad : intAbs quad ≤ q) :
    M * M * ((K + lin + quad) * (K + lin + quad)) ≥
      2 * M * (w * K) - w * w - 2 * M * (intAbs w * L) - 2 * M * (intAbs w * q) := by
  have hsq : 2 * M * (w * (K + lin + quad)) - w * w ≤
      M * M * ((K + lin + quad) * (K + lin + quad)) :=
    fenchel_sq_ineq M w (K + lin + quad)
  have hwl : -(intAbs w * L) ≤ w * lin := neg_intAbs_mul_le_mul w lin L hlin
  have hwq : -(intAbs w * q) ≤ w * quad := neg_intAbs_mul_le_mul w quad q hquad
  have hwc : w * K - intAbs w * L - intAbs w * q ≤ w * (K + lin + quad) := by
    rw [Int.mul_add, Int.mul_add]
    have h1 := int_add_le_add (Int.le_refl (w * K)) hwl
    have h2 := int_add_le_add h1 hwq
    rw [← Int.sub_eq_add_neg, ← Int.sub_eq_add_neg] at h2
    exact h2
  have h2M : (0 : Int) ≤ 2 * M := int_mul_nonneg (by decide : (0 : Int) ≤ 2) hM
  have hscaled := int_mul_le_mul_of_nonneg_left hwc h2M
  have hexpand :
      2 * M * (w * K - intAbs w * L - intAbs w * q) =
      2 * M * (w * K) - 2 * M * (intAbs w * L) - 2 * M * (intAbs w * q) := by
    rw [Int.mul_sub, Int.mul_sub]
  rw [hexpand] at hscaled
  have hshift := Int.add_le_add_right hscaled (-(w * w))
  have hrearr :
      2 * M * (w * K) - w * w - 2 * M * (intAbs w * L) - 2 * M * (intAbs w * q) =
      (2 * M * (w * K) - 2 * M * (intAbs w * L) - 2 * M * (intAbs w * q)) + -(w * w) := by
    rw [Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.sub_eq_add_neg,
        Int.sub_eq_add_neg, Int.sub_eq_add_neg]
    rw [Int.add_assoc (2 * M * (w * K)) (-(w * w)),
        Int.add_comm (-(w * w)),
        ← Int.add_assoc (2 * M * (w * K)),
        Int.add_assoc (2 * M * (w * K) + -(2 * M * (intAbs w * L))) (-(w * w)),
        Int.add_comm (-(w * w)),
        ← Int.add_assoc]
  rw [← hrearr, ← Int.sub_eq_add_neg] at hshift
  exact Int.le_trans hshift hsq

/-- Single lag entry `(w, K, lin, quad, L, q)` for list-indexed Fenchel dual certificates. -/
structure FenchelLagEntry where
  w : Int
  K : Int
  lin : Int
  quad : Int
  L : Int
  q : Int
  deriving Repr, DecidableEq

/-- Construct a `FenchelLagEntry` from a 6-tuple `(w, K, lin, quad, L, q)`. -/
def FenchelLagEntry.ofTuple (t : Int × Int × Int × Int × Int × Int) : FenchelLagEntry :=
  ⟨t.1, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2.1, t.2.2.2.2.2⟩

/-- Combined lag correlation value `c = K + lin + quad`. -/
def FenchelLagEntry.c (e : FenchelLagEntry) : Int :=
  e.K + e.lin + e.quad

/-- Propositional residual envelope validity `|lin| <= L ∧ |quad| <= q`. -/
def FenchelLagEntry.boundsOk (e : FenchelLagEntry) : Prop :=
  intAbs e.lin ≤ e.L ∧ intAbs e.quad ≤ e.q

/-- Executable residual envelope checker. -/
def FenchelLagEntry.checkBounds (e : FenchelLagEntry) : Bool :=
  decide (intAbs e.lin ≤ e.L) && decide (intAbs e.quad ≤ e.q)

/-- Exact single-entry Fenchel dual lower bound at scale `M`. -/
def FenchelLagEntry.dualLowerBound (M : Int) (e : FenchelLagEntry) : Int :=
  2 * M * (e.w * e.K) - e.w * e.w - 2 * M * (intAbs e.w * e.L) - 2 * M * (intAbs e.w * e.q)

/-- Scaled primal quadratic energy `∑ M^2 c_i^2` across a list of lag entries. -/
def fenchelPrimalEnergy (M : Int) : List FenchelLagEntry → Int
  | [] => 0
  | e :: es => M * M * (e.c * e.c) + fenchelPrimalEnergy M es

/-- Aggregated Fenchel dual lower bound across a list of lag entries. -/
def fenchelDualSum (M : Int) : List FenchelLagEntry → Int
  | [] => 0
  | e :: es => e.dualLowerBound M + fenchelDualSum M es

/-- Main linear signal sum `∑ w_i K_i`. -/
def fenchelSumWK : List FenchelLagEntry → Int
  | [] => 0
  | e :: es => e.w * e.K + fenchelSumWK es

/-- Dual quadratic penalty sum `∑ w_i^2`. -/
def fenchelSumWSq : List FenchelLagEntry → Int
  | [] => 0
  | e :: es => e.w * e.w + fenchelSumWSq es

/-- Linear residual error envelope sum `∑ |w_i| L_i`. -/
def fenchelSumAbsWL : List FenchelLagEntry → Int
  | [] => 0
  | e :: es => intAbs e.w * e.L + fenchelSumAbsWL es

/-- Quadratic residual error envelope sum `∑ |w_i| q_i`. -/
def fenchelSumAbsWq : List FenchelLagEntry → Int
  | [] => 0
  | e :: es => intAbs e.w * e.q + fenchelSumAbsWq es

/-- One-shot executable Fenchel dual certificate verifier checking `0 ≤ M`, all residual
    envelopes, and `target ≤ fenchelDualSum M xs`. -/
def fenchelCheckListCert (M target : Int) (xs : List FenchelLagEntry) : Bool :=
  decide ((0 : Int) ≤ M) &&
    checkAll FenchelLagEntry.checkBounds xs &&
    decide (target ≤ fenchelDualSum M xs)

theorem fenchel_entry_checkBounds_sound (e : FenchelLagEntry)
    (h : e.checkBounds = true) : e.boundsOk :=
  ⟨of_decide_eq_true (CertComb.bool_and_left h), of_decide_eq_true (CertComb.bool_and_right h)⟩

private theorem int_sub4_add (a1 b1 c1 d1 a2 b2 c2 d2 : Int) :
    (a1 - b1 - c1 - d1) + (a2 - b2 - c2 - d2) =
    (a1 + a2) - (b1 + b2) - (c1 + c2) - (d1 + d2) := by
  have h2 (x1 y1 x2 y2 : Int) : (x1 - y1) + (x2 - y2) = (x1 + x2) - (y1 + y2) := by
    rw [Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.neg_add]
    rw [Int.add_assoc x1 (-y1) (x2 + -y2), Int.add_left_comm (-y1) x2 (-y2),
        ← Int.add_assoc x1 x2 (-y1 + -y2)]
  rw [h2 (a1 - b1 - c1) d1 (a2 - b2 - c2) d2]
  rw [h2 (a1 - b1) c1 (a2 - b2) c2]
  rw [h2 a1 b1 a2 b2]

theorem fenchel_dual_sum_decomp (M : Int) :
    ∀ (xs : List FenchelLagEntry),
      fenchelDualSum M xs =
        2 * M * fenchelSumWK xs - fenchelSumWSq xs -
          2 * M * fenchelSumAbsWL xs - 2 * M * fenchelSumAbsWq xs
  | [] => by
    show (0 : Int) = 2 * M * 0 - 0 - 2 * M * 0 - 2 * M * 0
    rw [Int.mul_zero]
    rfl
  | e :: es => by
    show e.dualLowerBound M + fenchelDualSum M es =
      2 * M * (e.w * e.K + fenchelSumWK es) - (e.w * e.w + fenchelSumWSq es) -
        2 * M * (intAbs e.w * e.L + fenchelSumAbsWL es) -
        2 * M * (intAbs e.w * e.q + fenchelSumAbsWq es)
    rw [fenchel_dual_sum_decomp M es]
    unfold FenchelLagEntry.dualLowerBound
    rw [int_sub4_add, Int.mul_add, Int.mul_add, Int.mul_add]

/-- Generalized list-indexed Fenchel dual lower bound across arbitrary finite lag lists. -/
theorem fenchel_dual_list_sum_lb (M : Int) (hM : (0 : Int) ≤ M) :
    ∀ (xs : List FenchelLagEntry),
      (∀ e, e ∈ xs → e.boundsOk) →
      fenchelPrimalEnergy M xs ≥ fenchelDualSum M xs
  | [], _ => Int.le_refl 0
  | e :: es, hB => by
    have he : e.boundsOk := hB e (List.Mem.head es)
    have hhd : e.dualLowerBound M ≤ M * M * (e.c * e.c) :=
      fenchel_dual_single_lag_lb M e.w e.K e.lin e.quad e.L e.q hM he.1 he.2
    have htl : fenchelDualSum M es ≤ fenchelPrimalEnergy M es :=
      fenchel_dual_list_sum_lb M hM es (fun x hx => hB x (List.Mem.tail e hx))
    exact int_add_le_add hhd htl

/-- Decomposed list-indexed Fenchel dual lower bound separating signal, dual norm, and error envelopes. -/
theorem fenchel_dual_list_decomp_lb (M : Int) (hM : (0 : Int) ≤ M)
    (xs : List FenchelLagEntry) (hB : ∀ e, e ∈ xs → e.boundsOk) :
    fenchelPrimalEnergy M xs ≥
      2 * M * fenchelSumWK xs - fenchelSumWSq xs -
        2 * M * fenchelSumAbsWL xs - 2 * M * fenchelSumAbsWq xs := by
  rw [← fenchel_dual_sum_decomp M xs]
  exact fenchel_dual_list_sum_lb M hM xs hB

/-- Soundness of the executable one-shot Fenchel dual list certificate gate. -/
theorem fenchel_dual_list_cert_sound (M target : Int) (xs : List FenchelLagEntry)
    (h : fenchelCheckListCert M target xs = true) :
    fenchelPrimalEnergy M xs ≥ target := by
  have hleft := CertComb.bool_and_left h
  have htgt : target ≤ fenchelDualSum M xs := of_decide_eq_true (CertComb.bool_and_right h)
  have hM : (0 : Int) ≤ M := of_decide_eq_true (CertComb.bool_and_left hleft)
  have hall : ∀ e, e ∈ xs → e.boundsOk := fun e he =>
    fenchel_entry_checkBounds_sound e (checkAll_sound FenchelLagEntry.checkBounds xs (CertComb.bool_and_right hleft) e he)
  exact Int.le_trans htgt (fenchel_dual_list_sum_lb M hM xs hall)

/-! ### 2. Constructive Integer & Nat Cauchy-Schwarz via Lagrange Identity (Zero `Classical.choice`) -/

/-- Pure-`Nat` list inner product. -/
def dotNatList : List Nat → List Nat → Nat
  | [], _ => 0
  | a :: as, bs =>
    match bs with
    | [] => 0
    | b :: bs' => a * b + dotNatList as bs'

/-- Pure-`Nat` list squared Euclidean norm `∑ a_i^2`. -/
def normSqNatList (xs : List Nat) : Nat :=
  dotNatList xs xs

/-- Cross Lagrange sum `∑ (a * y_i - b * x_i)^2` pairing head `(a, b)` against tails `(xs, ys)`. -/
def lagrangeCrossSum (a b : Int) : List Int → List Int → Int
  | [], _ => 0
  | x :: xs, ys =>
    match ys with
    | [] => 0
    | y :: ys' => (a * y - b * x) * (a * y - b * x) + lagrangeCrossSum a b xs ys'

/-- Strict upper-triangular Lagrange sum `∑_{i < j} (x_i y_j - y_i x_j)^2`. -/
def lagrangePairsSum : List Int → List Int → Int
  | [], _ => 0
  | a :: as, bs =>
    match bs with
    | [] => 0
    | b :: bs' => lagrangeCrossSum a b as bs' + lagrangePairsSum as bs'

theorem normSqIntList_nonneg : ∀ (xs : List Int), (0 : Int) ≤ normSqIntList xs
  | [] => Int.le_refl 0
  | a :: as => by
    show (0 : Int) ≤ a * a + normSqIntList as
    exact Int.add_nonneg (int_sq_nonneg a) (normSqIntList_nonneg as)

private theorem lagrange_cross_term_expand (a b x y : Int) :
    (a * y - b * x) * (a * y - b * x) =
      a * a * (y * y) + b * b * (x * x) - 2 * a * b * (x * y) := by
  rw [int_sub_sq_expand]
  have h1 : (a * y) * (a * y) = a * a * (y * y) := int_mul4 a y a y
  have h2 : (b * x) * (b * x) = b * b * (x * x) := int_mul4 b x b x
  have h3 : 2 * (a * y) * (b * x) = 2 * a * b * (x * y) := by
    rw [Int.mul_assoc 2 (a * y) (b * x), int_mul4 a y b x, Int.mul_comm y x,
        ← Int.mul_assoc 2 (a * b) (x * y), ← Int.mul_assoc 2 a b]
  rw [h1, h2, h3]

theorem lagrange_cross_identity (a b : Int) :
    ∀ (xs ys : List Int), xs.length = ys.length →
      lagrangeCrossSum a b xs ys =
        a * a * normSqIntList ys + b * b * normSqIntList xs - 2 * a * b * dotIntList xs ys
  | [], [], _ => by
    show (0 : Int) = a * a * 0 + b * b * 0 - 2 * a * b * 0
    rw [Int.mul_zero, Int.mul_zero, Int.mul_zero]
    rfl
  | [], _ :: _, h => Nat.noConfusion h
  | _ :: _, [], h => Nat.noConfusion h
  | x :: xs, y :: ys, h => by
    have ih := lagrange_cross_identity a b xs ys (Nat.succ.inj h)
    show (a * y - b * x) * (a * y - b * x) + lagrangeCrossSum a b xs ys =
      a * a * (y * y + normSqIntList ys) + b * b * (x * x + normSqIntList xs) -
        2 * a * b * (x * y + dotIntList xs ys)
    rw [lagrange_cross_term_expand, ih]
    rw [Int.mul_add (a * a), Int.mul_add (b * b), Int.mul_add (2 * a * b)]
    have haddsub (p1 q1 p2 q2 : Int) : (p1 - q1) + (p2 - q2) = (p1 + p2) - (q1 + q2) := by
      rw [Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.neg_add]
      rw [Int.add_assoc p1 (-q1) (p2 + -q2), Int.add_left_comm (-q1) p2 (-q2),
          ← Int.add_assoc p1 p2 (-q1 + -q2)]
    rw [haddsub]
    have h4 (u1 v1 u2 v2 : Int) : (u1 + v1) + (u2 + v2) = (u1 + u2) + (v1 + v2) := by
      rw [Int.add_assoc u1 v1 (u2 + v2), Int.add_left_comm v1 u2 v2, ← Int.add_assoc u1 u2 (v1 + v2)]
    rw [h4]

theorem lagrange_cross_nonneg (a b : Int) :
    ∀ (xs ys : List Int),
      2 * a * b * dotIntList xs ys ≤ a * a * normSqIntList ys + b * b * normSqIntList xs
  | [], ys => by
    show 2 * a * b * 0 ≤ a * a * normSqIntList ys + b * b * 0
    rw [Int.mul_zero, Int.mul_zero, Int.add_zero]
    exact int_mul_nonneg (int_sq_nonneg a) (normSqIntList_nonneg ys)
  | x :: xs, [] => by
    show 2 * a * b * 0 ≤ a * a * 0 + b * b * normSqIntList (x :: xs)
    rw [Int.mul_zero, Int.mul_zero, Int.zero_add]
    exact int_mul_nonneg (int_sq_nonneg b) (normSqIntList_nonneg (x :: xs))
  | x :: xs, y :: ys => by
    show 2 * a * b * (x * y + dotIntList xs ys) ≤
      a * a * (y * y + normSqIntList ys) + b * b * (x * x + normSqIntList xs)
    have hterm : 2 * a * b * (x * y) ≤ a * a * (y * y) + b * b * (x * x) := by
      have hsq : (0 : Int) ≤ (a * y - b * x) * (a * y - b * x) := int_sq_nonneg _
      rw [lagrange_cross_term_expand] at hsq
      exact Int.sub_nonneg.mp hsq
    have hrest := lagrange_cross_nonneg a b xs ys
    have hsum := int_add_le_add hterm hrest
    rw [Int.mul_add (2 * a * b), Int.mul_add (a * a), Int.mul_add (b * b)]
    have h4 (u1 v1 u2 v2 : Int) : (u1 + v1) + (u2 + v2) = (u1 + u2) + (v1 + v2) := by
      rw [Int.add_assoc u1 v1 (u2 + v2), Int.add_left_comm v1 u2 v2, ← Int.add_assoc u1 u2 (v1 + v2)]
    rw [h4] at hsum
    exact hsum

private theorem lagrange_step_algebra (a b U V D : Int) :
    (a * a * V + b * b * U - 2 * a * b * D) + (U * V - D * D) =
      (a * a + U) * (b * b + V) - (a * b + D) * (a * b + D) := by
  have h1 : (a * a + U) * (b * b + V) =
      (a * a * (b * b) + a * a * V) + (U * (b * b) + U * V) := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add]
  have h2 : (a * b + D) * (a * b + D) =
      (a * a * (b * b) + 2 * a * b * D) + D * D := by
    have h2ab : (a * b) * D + D * (a * b) = 2 * a * b * D := by
      have h11 : (2 : Int) = 1 + 1 := rfl
      rw [Int.mul_comm D (a * b), h11, Int.add_mul, Int.one_mul, Int.add_mul, Int.add_mul]
    rw [Int.add_mul, Int.mul_add, Int.mul_add, int_mul4 a b a b,
        Int.add_assoc (a * a * (b * b)), ← Int.add_assoc ((a * b) * D) (D * (a * b)) (D * D),
        h2ab, ← Int.add_assoc (a * a * (b * b)) (2 * a * b * D) (D * D)]
  have h3 : U * (b * b) = b * b * U := Int.mul_comm U (b * b)
  rw [h1, h2, h3]
  have hsub_cancel (k p q : Int) : (k + p) - (k + q) = p - q := by
    rw [Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.neg_add,
        Int.add_assoc k p (-k + -q), Int.add_left_comm p (-k) (-q),
        ← Int.add_assoc k (-k) (p + -q), Int.add_right_neg, Int.zero_add]
  have haddsub (p1 q1 p2 q2 : Int) : (p1 - q1) + (p2 - q2) = (p1 + p2) - (q1 + q2) := by
    rw [Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.neg_add]
    rw [Int.add_assoc p1 (-q1) (p2 + -q2), Int.add_left_comm (-q1) p2 (-q2),
        ← Int.add_assoc p1 p2 (-q1 + -q2)]
  have hrearr1 :
      (a * a * (b * b) + a * a * V) + (b * b * U + U * V) =
      a * a * (b * b) + ((a * a * V + b * b * U) + U * V) := by
    rw [Int.add_assoc (a * a * (b * b)), Int.add_assoc (a * a * V)]
  have hrearr2 :
      (a * a * (b * b) + 2 * a * b * D) + D * D =
      a * a * (b * b) + (2 * a * b * D + D * D) := by
    rw [Int.add_assoc (a * a * (b * b))]
  rw [hrearr1, hrearr2, hsub_cancel, haddsub]

/-- Exact upper-triangular Lagrange identity on equal-length integer lists:
    `∑_{i < j} (x_i y_j - y_i x_j)^2 = (∑ x_i^2)(∑ y_i^2) - (∑ x_i y_i)^2`. -/
theorem lagrange_identity_list :
    ∀ (xs ys : List Int), xs.length = ys.length →
      lagrangePairsSum xs ys =
        normSqIntList xs * normSqIntList ys - dotIntList xs ys * dotIntList xs ys
  | [], [], _ => rfl
  | [], _ :: _, h => Nat.noConfusion h
  | _ :: _, [], h => Nat.noConfusion h
  | a :: as, b :: bs, h => by
    have hlen : as.length = bs.length := Nat.succ.inj h
    show lagrangeCrossSum a b as bs + lagrangePairsSum as bs =
      (a * a + normSqIntList as) * (b * b + normSqIntList bs) -
        (a * b + dotIntList as bs) * (a * b + dotIntList as bs)
    rw [lagrange_cross_identity a b as bs hlen, lagrange_identity_list as bs hlen]
    exact lagrange_step_algebra a b (normSqIntList as) (normSqIntList bs) (dotIntList as bs)

/-- Constructive integer Cauchy-Schwarz inequality over finite lists (`0 Classical.choice`). -/
theorem cauchy_schwarz_sq_list :
    ∀ (xs ys : List Int),
      dotIntList xs ys * dotIntList xs ys ≤ normSqIntList xs * normSqIntList ys
  | [], ys => by
    show (0 : Int) * 0 ≤ 0 * normSqIntList ys
    rw [Int.zero_mul, Int.zero_mul]
    exact Int.le_refl 0
  | a :: as, [] => by
    show (0 : Int) * 0 ≤ normSqIntList (a :: as) * 0
    rw [Int.zero_mul, Int.mul_zero]
    exact Int.le_refl 0
  | a :: as, b :: bs => by
    show (a * b + dotIntList as bs) * (a * b + dotIntList as bs) ≤
      (a * a + normSqIntList as) * (b * b + normSqIntList bs)
    have hcross : (0 : Int) ≤
        a * a * normSqIntList bs + b * b * normSqIntList as - 2 * a * b * dotIntList as bs :=
      Int.sub_nonneg.mpr (lagrange_cross_nonneg a b as bs)
    have htail : (0 : Int) ≤
        normSqIntList as * normSqIntList bs - dotIntList as bs * dotIntList as bs :=
      Int.sub_nonneg.mpr (cauchy_schwarz_sq_list as bs)
    have hsum : (0 : Int) ≤
        (a * a * normSqIntList bs + b * b * normSqIntList as - 2 * a * b * dotIntList as bs) +
        (normSqIntList as * normSqIntList bs - dotIntList as bs * dotIntList as bs) :=
      Int.add_nonneg hcross htail
    rw [lagrange_step_algebra] at hsum
    exact Int.sub_nonneg.mp hsum

private theorem dotIntList_map_ofNat :
    ∀ (xs ys : List Nat),
      dotIntList (xs.map Int.ofNat) (ys.map Int.ofNat) = ((dotNatList xs ys : Nat) : Int)
  | [], _ => rfl
  | _ :: _, [] => rfl
  | a :: as, b :: bs => by
    show (a : Int) * (b : Int) + dotIntList (as.map Int.ofNat) (bs.map Int.ofNat) =
      ((a * b + dotNatList as bs : Nat) : Int)
    rw [dotIntList_map_ofNat as bs, Int.natCast_add, Int.natCast_mul]

/-- Constructive `Nat` Cauchy-Schwarz inequality over finite lists (`0 Classical.choice`). -/
theorem cauchy_schwarz_sq_nat (xs ys : List Nat) :
    dotNatList xs ys * dotNatList xs ys ≤ normSqNatList xs * normSqNatList ys := by
  have hi := cauchy_schwarz_sq_list (xs.map Int.ofNat) (ys.map Int.ofNat)
  unfold normSqIntList at hi
  rw [dotIntList_map_ofNat xs ys, dotIntList_map_ofNat xs xs, dotIntList_map_ofNat ys ys] at hi
  rw [← Int.natCast_mul, ← Int.natCast_mul] at hi
  exact Int.ofNat_le.mp hi

/-! ### 3. Exact Lossless Residual-Frame Bijection (`ZipBack` / Wire Framing Motif) -/

/-- Structural-recursion `d`-bit bitwise XOR on `Nat` (`0` axioms). -/
def xorBits : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | d + 1, a, b => ((a % 2 + b % 2) % 2) + 2 * xorBits d (a / 2) (b / 2)

/-- Bit-exact 16-bit XOR on `UInt16` via structural recursion (`0` axioms; avoids Lean's
    `Classical.choice`-dependent `Nat.bitwise`). -/
def xorU16 (k k_hat : UInt16) : UInt16 :=
  UInt16.ofNat (xorBits 16 k.toNat k_hat.toNat)

/-- High byte of a `UInt16` (`x >>> 8`, `0` axioms). -/
def splitHiU16 (x : UInt16) : UInt8 :=
  UInt8.ofNat (x.toNat / 256)

/-- Low byte of a `UInt16` (`x &&& 0xFF`, `0` axioms). -/
def splitLoU16 (x : UInt16) : UInt8 :=
  UInt8.ofNat (x.toNat % 256)

/-- Combined high/low bitplane split `(hi, lo)` of a `UInt16` (`0` axioms). -/
def splitU16 (x : UInt16) : UInt8 × UInt8 :=
  (splitHiU16 x, splitLoU16 x)

/-- Exact high/low byte join `(hi << 8) | lo` into a `UInt16` (`0` axioms). -/
def joinU16 (hi lo : UInt8) : UInt16 :=
  UInt16.ofNat (hi.toNat * 256 + lo.toNat)

private theorem uint16_eq_of_toNat_eq {a b : UInt16} (h : a.toNat = b.toNat) : a = b := by
  cases a with | ofBitVec ba =>
  cases b with | ofBitVec bb =>
  cases ba with | ofFin fa =>
  cases bb with | ofFin fb =>
  cases fa with | mk va ha =>
  cases fb with | mk vb hb =>
  have hv : va = vb := h
  subst hv
  rfl

private theorem uint8_eq_of_toNat_eq {a b : UInt8} (h : a.toNat = b.toNat) : a = b := by
  cases a with | ofBitVec ba =>
  cases b with | ofBitVec bb =>
  cases ba with | ofFin fa =>
  cases bb with | ofFin fb =>
  cases fa with | mk va ha =>
  cases fb with | mk vb hb =>
  have hv : va = vb := h
  subst hv
  rfl

private theorem nat_div_lt_of_lt_mul {a m k : Nat} (h : a < m * k) : a / m < k := by
  cases Nat.lt_or_ge (a / m) k with
  | inl hlt => exact hlt
  | inr hge =>
    have h1 : m * k ≤ m * (a / m) := Nat.mul_le_mul_left m hge
    have h2 : m * (a / m) ≤ m * (a / m) + a % m := Nat.le_add_right _ _
    rw [Nat.div_add_mod] at h2
    exact False.elim (Nat.not_lt.mpr (Nat.le_trans h1 h2) h)

private theorem uint16_toNat_lt (x : UInt16) : x.toNat < 65536 := x.toBitVec.toFin.isLt

private theorem uint8_toNat_lt (x : UInt8) : x.toNat < 256 := x.toBitVec.toFin.isLt

private theorem bit_xor_involutive (a b : Nat) :
    ((a % 2 + b % 2) % 2 + b % 2) % 2 = a % 2 := by
  have ha : a % 2 < 2 := Nat.mod_lt a (by decide : 0 < 2)
  have hb : b % 2 < 2 := Nat.mod_lt b (by decide : 0 < 2)
  cases hma : a % 2 with
  | zero =>
    cases hmb : b % 2 with
    | zero => rfl
    | succ k =>
      cases k with
      | zero => rfl
      | succ m =>
        rw [hmb] at hb
        exact False.elim (Nat.not_lt.mpr (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le m))) hb)
  | succ j =>
    cases j with
    | zero =>
      cases hmb : b % 2 with
      | zero => rfl
      | succ k =>
        cases k with
        | zero => rfl
        | succ m =>
          rw [hmb] at hb
          exact False.elim (Nat.not_lt.mpr (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le m))) hb)
    | succ m =>
      rw [hma] at ha
      exact False.elim (Nat.not_lt.mpr (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le m))) ha)

private theorem bit_xor_self (a : Nat) : (a % 2 + a % 2) % 2 = 0 := by
  have h1 : a % 2 + a % 2 = 2 * (a % 2) := by
    have h2 : 2 = 1 + 1 := rfl
    rw [h2, Nat.add_mul, Nat.one_mul]
  rw [h1, Nat.mul_mod_right]

private theorem add_two_mul_mod2 (r q : Nat) (hr : r < 2) : (r + 2 * q) % 2 = r := by
  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr]

private theorem add_two_mul_div2 (r q : Nat) (hr : r < 2) : (r + 2 * q) / 2 = q := by
  rw [Nat.add_mul_div_left r q (by decide : 0 < 2), Nat.div_eq_of_lt hr, Nat.zero_add]

theorem xorBits_lt : ∀ (d a b : Nat), xorBits d a b < 2 ^ d
  | 0, _, _ => Nat.zero_lt_one
  | d + 1, a, b => by
    show ((a % 2 + b % 2) % 2) + 2 * xorBits d (a / 2) (b / 2) < 2 ^ (d + 1)
    have hbit : (a % 2 + b % 2) % 2 < 2 := Nat.mod_lt _ (by decide : 0 < 2)
    have ih : xorBits d (a / 2) (b / 2) < 2 ^ d := xorBits_lt d (a / 2) (b / 2)
    have hpow : 2 ^ (d + 1) = 2 * 2 ^ d := by
      rw [Nat.pow_succ, Nat.mul_comm]
    rw [hpow]
    have hle : xorBits d (a / 2) (b / 2) + 1 ≤ 2 ^ d := ih
    have hmul : 2 * (xorBits d (a / 2) (b / 2) + 1) ≤ 2 * 2 ^ d := Nat.mul_le_mul_left 2 hle
    rw [Nat.mul_add, Nat.mul_one] at hmul
    have h1 : (a % 2 + b % 2) % 2 + 2 * xorBits d (a / 2) (b / 2) <
        2 + 2 * xorBits d (a / 2) (b / 2) := Nat.add_lt_add_right hbit _
    rw [Nat.add_comm 2 _] at h1
    exact Nat.lt_of_lt_of_le h1 hmul

theorem xorBits_involutive : ∀ (d a b : Nat), a < 2 ^ d → xorBits d (xorBits d a b) b = a
  | 0, a, _, ha => by
    have ha0 : a = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ ha)
    exact ha0.symm
  | d + 1, a, b, ha => by
    show (((xorBits (d + 1) a b) % 2 + b % 2) % 2) +
      2 * xorBits d ((xorBits (d + 1) a b) / 2) (b / 2) = a
    have hbit : (a % 2 + b % 2) % 2 < 2 := Nat.mod_lt _ (by decide : 0 < 2)
    have hmod : (xorBits (d + 1) a b) % 2 = (a % 2 + b % 2) % 2 :=
      add_two_mul_mod2 _ _ hbit
    have hdiv : (xorBits (d + 1) a b) / 2 = xorBits d (a / 2) (b / 2) :=
      add_two_mul_div2 _ _ hbit
    have hadiv : a / 2 < 2 ^ d := by
      have hpow : 2 ^ (d + 1) = 2 * 2 ^ d := by rw [Nat.pow_succ, Nat.mul_comm]
      rw [hpow] at ha
      exact nat_div_lt_of_lt_mul ha
    rw [hmod, hdiv, bit_xor_involutive, xorBits_involutive d (a / 2) (b / 2) hadiv]
    rw [Nat.add_comm]
    exact Nat.div_add_mod a 2

theorem xorBits_comm : ∀ (d a b : Nat), xorBits d a b = xorBits d b a
  | 0, _, _ => rfl
  | d + 1, a, b => by
    show ((a % 2 + b % 2) % 2) + 2 * xorBits d (a / 2) (b / 2) =
         ((b % 2 + a % 2) % 2) + 2 * xorBits d (b / 2) (a / 2)
    rw [Nat.add_comm (a % 2) (b % 2), xorBits_comm d (a / 2) (b / 2)]

theorem xorBits_self : ∀ (d a : Nat), xorBits d a a = 0
  | 0, _ => rfl
  | d + 1, a => by
    show ((a % 2 + a % 2) % 2) + 2 * xorBits d (a / 2) (a / 2) = 0
    rw [bit_xor_self, xorBits_self d (a / 2)]

/-- Exact lossless `UInt16` XOR residual-frame round-trip: `xorU16 (xorU16 k k_hat) k_hat = k`. -/
theorem xor_residual_u16_roundtrip (k k_hat : UInt16) :
    xorU16 (xorU16 k k_hat) k_hat = k := by
  apply uint16_eq_of_toNat_eq
  show (xorBits 16 ((xorBits 16 k.toNat k_hat.toNat) % 65536) k_hat.toNat) % 65536 = k.toNat
  have hlt1 : xorBits 16 k.toNat k_hat.toNat < 65536 := xorBits_lt 16 k.toNat k_hat.toNat
  rw [Nat.mod_eq_of_lt hlt1]
  have hinv : xorBits 16 (xorBits 16 k.toNat k_hat.toNat) k_hat.toNat = k.toNat :=
    xorBits_involutive 16 k.toNat k_hat.toNat (uint16_toNat_lt k)
  rw [hinv, Nat.mod_eq_of_lt (uint16_toNat_lt k)]

theorem xor_residual_u16_comm (a b : UInt16) : xorU16 a b = xorU16 b a := by
  apply uint16_eq_of_toNat_eq
  show (xorBits 16 a.toNat b.toNat) % 65536 = (xorBits 16 b.toNat a.toNat) % 65536
  rw [xorBits_comm]

theorem xor_residual_u16_self (a : UInt16) : xorU16 a a = 0 := by
  apply uint16_eq_of_toNat_eq
  show (xorBits 16 a.toNat a.toNat) % 65536 = 0
  rw [xorBits_self]

/-- Exact high/low byte split-then-join bijection on `UInt16`. -/
theorem bitplane_u16_split_join_exact (x : UInt16) :
    joinU16 (splitHiU16 x) (splitLoU16 x) = x := by
  apply uint16_eq_of_toNat_eq
  show ((x.toNat / 256) % 256 * 256 + (x.toNat % 256) % 256) % 65536 = x.toNat
  have hhi : x.toNat / 256 < 256 := nat_div_lt_of_lt_mul (uint16_toNat_lt x)
  have hlo : x.toNat % 256 < 256 := Nat.mod_lt x.toNat (by decide : 0 < 256)
  rw [Nat.mod_eq_of_lt hhi, Nat.mod_eq_of_lt hlo]
  have hdm : (x.toNat / 256) * 256 + x.toNat % 256 = x.toNat := by
    rw [Nat.mul_comm]
    exact Nat.div_add_mod x.toNat 256
  rw [hdm, Nat.mod_eq_of_lt (uint16_toNat_lt x)]

/-- Exact join-then-split converse bijection on `UInt8 × UInt8`. -/
theorem bitplane_u16_join_split_exact (hi lo : UInt8) :
    splitU16 (joinU16 hi lo) = (hi, lo) := by
  have hsum_lt : hi.toNat * 256 + lo.toNat < 65536 := by
    have hhi : hi.toNat + 1 ≤ 256 := uint8_toNat_lt hi
    have hlo : lo.toNat < 256 := uint8_toNat_lt lo
    have hmul : (hi.toNat + 1) * 256 ≤ 256 * 256 := Nat.mul_le_mul_right 256 hhi
    rw [Nat.add_mul, Nat.one_mul] at hmul
    exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left hlo (hi.toNat * 256)) hmul
  have hhi_eq : splitHiU16 (joinU16 hi lo) = hi := by
    apply uint8_eq_of_toNat_eq
    show (((hi.toNat * 256 + lo.toNat) % 65536) / 256) % 256 = hi.toNat
    rw [Nat.mod_eq_of_lt hsum_lt, Nat.add_comm, Nat.mul_comm hi.toNat 256]
    rw [Nat.add_mul_div_left lo.toNat hi.toNat (by decide : 0 < 256)]
    rw [Nat.div_eq_of_lt (uint8_toNat_lt lo), Nat.zero_add, Nat.mod_eq_of_lt (uint8_toNat_lt hi)]
  have hlo_eq : splitLoU16 (joinU16 hi lo) = lo := by
    apply uint8_eq_of_toNat_eq
    show (((hi.toNat * 256 + lo.toNat) % 65536) % 256) % 256 = lo.toNat
    rw [Nat.mod_eq_of_lt hsum_lt, Nat.add_comm, Nat.mul_comm hi.toNat 256]
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (uint8_toNat_lt lo),
        Nat.mod_eq_of_lt (uint8_toNat_lt lo)]
  show (splitHiU16 (joinU16 hi lo), splitLoU16 (joinU16 hi lo)) = (hi, lo)
  rw [hhi_eq, hlo_eq]

/-! ### 4. Exact Mod-k / Mod-4 / Mod-8 Step Lifting Motif -/

/-- Additive form of modular step lifting: if `e < U`, `e % m = U % m`, and `0 < m`,
    then `e + m ≤ U`. -/
theorem step_improvement_add_of_mod_eq {e U m : Nat}
    (hlt : e < U) (hmod : e % m = U % m) (hm : 0 < m) : e + m ≤ U := by
  have _ := hm
  have hdiv_lt : e / m < U / m := by
    cases Nat.lt_or_ge (e / m) (U / m) with
    | inl h => exact h
    | inr hge =>
      have hmul : m * (U / m) ≤ m * (e / m) := Nat.mul_le_mul_left m hge
      have hle : m * (U / m) + U % m ≤ m * (e / m) + e % m := by
        rw [hmod]
        exact Nat.add_le_add_right hmul (U % m)
      rw [Nat.div_add_mod U m, Nat.div_add_mod e m] at hle
      exact False.elim (Nat.not_lt.mpr hle hlt)
  have hsucc : e / m + 1 ≤ U / m := hdiv_lt
  have hmul : m * (e / m + 1) ≤ m * (U / m) := Nat.mul_le_mul_left m hsucc
  rw [Nat.mul_add, Nat.mul_one] at hmul
  have hadd := Nat.add_le_add_right hmul (e % m)
  rw [Nat.add_right_comm (m * (e / m)) m (e % m), Nat.div_add_mod e m] at hadd
  rw [hmod, Nat.div_add_mod U m] at hadd
  exact hadd

/-- Subtractive form of modular step lifting: if `e < U`, `e % m = U % m`, and `0 < m`,
    then `e ≤ U - m`. -/
theorem step_improvement_of_mod_eq {e U m : Nat}
    (hlt : e < U) (hmod : e % m = U % m) (hm : 0 < m) : e ≤ U - m :=
  Nat.le_sub_of_add_le (step_improvement_add_of_mod_eq hlt hmod hm)

/-- Mod-4 step-4 lifting instantiation (e.g., LABS parity / Ising step-4 bounds). -/
theorem step4_improvement_of_mod4_eq {e U : Nat}
    (hlt : e < U) (hmod : e % 4 = U % 4) : e ≤ U - 4 :=
  step_improvement_of_mod_eq hlt hmod (by decide : 0 < 4)

/-- Mod-8 step-8 lifting instantiation (e.g., Deletion-LABS / autocorrelation step-8 bounds). -/
theorem step8_improvement_of_mod8_eq {e U : Nat}
    (hlt : e < U) (hmod : e % 8 = U % 8) : e ≤ U - 8 :=
  step_improvement_of_mod_eq hlt hmod (by decide : 0 < 8)

/-! ### 5. Zero-Axiom Concrete Non-Vacuity Witnesses (`ESC-05` Cure) -/

/-- Zero-axiom concrete witness for `fenchelCheckListCert` on a 2-lag residual certificate
    (strictly tight on lag 1 and positive margin overall, `[]` axioms). -/
theorem fenchel_dual_concrete_witness :
    fenchelCheckListCert 2 50
      [⟨3, 5, -1, -1, 1, 1⟩, ⟨-2, -7, 1, 0, 1, 1⟩] = true := rfl

/-- Zero-axiom concrete witness for list/Nat Cauchy-Schwarz non-vacuity (`[]` axioms). -/
theorem cauchy_schwarz_concrete_witness :
    decide (dotIntList [3, -4, 5] [2, 1, -2] * dotIntList [3, -4, 5] [2, 1, -2] ≤
      normSqIntList [3, -4, 5] * normSqIntList [2, 1, -2]) = true ∧
    decide (dotNatList [3, 4, 5] [2, 1, 6] * dotNatList [3, 4, 5] [2, 1, 6] ≤
      normSqNatList [3, 4, 5] * normSqNatList [2, 1, 6]) = true :=
  ⟨rfl, rfl⟩

/-- Zero-axiom concrete witness for `UInt16` XOR residual-frame round-trip and bitplane split/join (`[]` axioms). -/
theorem xor_residual_concrete_witness :
    xorU16 (xorU16 0xCAFE 0xBEEF) 0xBEEF = 0xCAFE ∧
    joinU16 (splitHiU16 0xCAFE) (splitLoU16 0xCAFE) = 0xCAFE ∧
    splitU16 (joinU16 0xCA 0xFE) = (0xCA, 0xFE) :=
  ⟨rfl, rfl, rfl⟩

/-- Zero-axiom concrete witness for mod-8 step-8 lifting (`[]` axioms). -/
theorem step8_mod8_concrete_witness :
    decide (19 < 35 ∧ 19 % 8 = 35 % 8 ∧ 19 ≤ 35 - 8) = true := rfl

end ConstellationCore.FenchelDual
