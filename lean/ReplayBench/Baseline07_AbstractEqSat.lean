/-
  Baseline 07 (Inline Pure-Init proof without ConstellationCore.AbstractEqSat):
  Re-implements the 3-state Sign lattice, symbolic term evaluator, abstract interpreter,
  2x2 Schur PSD, weighted Young, abs triangle, and preorder path checker inline.
-/
namespace ReplayBench.Baseline07

private def intAbs (x : Int) : Int := if 0 ≤ x then x else -x

private theorem int_sq_nonneg (x : Int) : 0 ≤ x * x := by
  by_cases h : 0 ≤ x
  · exact Int.mul_nonneg h h
  · have hn : 0 ≤ -x := by omega
    have hmul : 0 ≤ (-x) * (-x) := Int.mul_nonneg hn hn
    rw [Int.neg_mul, Int.mul_neg, Int.neg_neg] at hmul
    exact hmul

private theorem int_mul_pos {a b : Int} (ha : 0 < a) (hb : 0 < b) : 0 < a * b := by
  have ha1 : 0 ≤ a - 1 := by omega
  have hb1 : 0 ≤ b - 1 := by omega
  have hm : 0 ≤ (a - 1) * (b - 1) := Int.mul_nonneg ha1 hb1
  rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.one_mul, Int.mul_one] at hm
  omega

private theorem int_le_of_mul_right {a b c : Int} (h : a * c ≤ b * c) (hc : 0 < c) : a ≤ b := by
  by_cases hab : a ≤ b
  · exact hab
  · have hlt : 0 < a - b := by omega
    have hp : 0 < (a - b) * c := int_mul_pos hlt hc
    rw [Int.sub_mul] at hp
    omega

private theorem mul_pair_swap (p q r s : Int) : (p * q) * (r * s) = (p * r) * (q * s) := by
  have h1 : (p * q) * (r * s) = p * (q * (r * s)) := Int.mul_assoc p q (r * s)
  have h2 : q * (r * s) = r * (q * s) := by
    rw [← Int.mul_assoc q r s, Int.mul_comm q r, Int.mul_assoc r q s]
  rw [h1, h2, ← Int.mul_assoc p r (q * s)]

private inductive Sign where
  | pos | nonNeg | unknown
  deriving DecidableEq

private def Sign.holds : Sign → Int → Prop
  | .pos, v => 0 < v
  | .nonNeg, v => 0 ≤ v
  | .unknown, _ => True

private def Sign.add : Sign → Sign → Sign
  | .pos, .pos | .pos, .nonNeg | .nonNeg, .pos => .pos
  | .nonNeg, .nonNeg => .nonNeg
  | _, _ => .unknown

private def Sign.mul : Sign → Sign → Sign
  | .pos, .pos => .pos
  | .pos, .nonNeg | .nonNeg, .pos | .nonNeg, .nonNeg => .nonNeg
  | _, _ => .unknown

private def Sign.sq : Sign → Sign
  | .pos => .pos
  | _ => .nonNeg

private def Sign.abs : Sign → Sign
  | .pos => .pos
  | _ => .nonNeg

private def Sign.ofInt (n : Int) : Sign :=
  if 0 < n then .pos else if 0 ≤ n then .nonNeg else .unknown

private def Sign.isNonNeg : Sign → Bool
  | .pos => true
  | .nonNeg => true
  | .unknown => false

private inductive ATerm where
  | num (c : Int) | var (i : Nat) | sq (t : ATerm) | abs (t : ATerm)
  | add (a b : ATerm) | mul (a b : ATerm)
  deriving DecidableEq

private def evalTerm (env : Nat → Int) : ATerm → Int
  | .num c => c
  | .var i => env i
  | .sq t => let v := evalTerm env t; v * v
  | .abs t => intAbs (evalTerm env t)
  | .add a b => evalTerm env a + evalTerm env b
  | .mul a b => evalTerm env a * evalTerm env b

private def evalSign (ctx : Nat → Sign) : ATerm → Sign
  | .num c => Sign.ofInt c
  | .var i => ctx i
  | .sq t => Sign.sq (evalSign ctx t)
  | .abs t => Sign.abs (evalSign ctx t)
  | .add a b => Sign.add (evalSign ctx a) (evalSign ctx b)
  | .mul a b => Sign.mul (evalSign ctx a) (evalSign ctx b)

private theorem evalSign_sound (ctx : Nat → Sign) (env : Nat → Int)
    (hctx : ∀ i, (ctx i).holds (env i)) :
    ∀ t : ATerm, (evalSign ctx t).holds (evalTerm env t)
  | .num c => by
    unfold evalSign ReplayBench.Baseline07.Sign.ofInt evalTerm
    by_cases hp : 0 < c
    · simp [hp, Sign.holds]
    · by_cases hn : 0 ≤ c <;> simp [hp, hn, Sign.holds]
  | .var i => hctx i
  | .sq t => by
    have ih := evalSign_sound ctx env hctx t
    unfold evalSign evalTerm
    cases hs : evalSign ctx t with
    | pos =>
      rw [hs] at ih
      show 0 < evalTerm env t * evalTerm env t
      exact int_mul_pos ih ih
    | nonNeg =>
      show 0 ≤ evalTerm env t * evalTerm env t
      exact int_sq_nonneg (evalTerm env t)
    | unknown =>
      show 0 ≤ evalTerm env t * evalTerm env t
      exact int_sq_nonneg (evalTerm env t)
  | .abs t => by
    have ih := evalSign_sound ctx env hctx t
    unfold evalSign evalTerm
    cases hs : evalSign ctx t with
    | pos =>
      rw [hs] at ih
      show 0 < intAbs (evalTerm env t)
      unfold intAbs; have hnn : 0 ≤ evalTerm env t := Int.le_of_lt ih; simp [hnn]; exact ih
    | nonNeg =>
      show 0 ≤ intAbs (evalTerm env t)
      unfold intAbs; by_cases hnn : 0 ≤ evalTerm env t <;> simp [hnn] <;> omega
    | unknown =>
      show 0 ≤ intAbs (evalTerm env t)
      unfold intAbs; by_cases hnn : 0 ≤ evalTerm env t <;> simp [hnn] <;> omega
  | .add a b => by
    have iha := evalSign_sound ctx env hctx a
    have ihb := evalSign_sound ctx env hctx b
    cases ha : evalSign ctx a <;> cases hb : evalSign ctx b <;>
      simp [ha, hb, evalSign, Sign.add, Sign.holds, evalTerm] at iha ihb ⊢ <;> omega
  | .mul a b => by
    have iha := evalSign_sound ctx env hctx a
    have ihb := evalSign_sound ctx env hctx b
    cases ha : evalSign ctx a <;> cases hb : evalSign ctx b <;>
      simp [ha, hb, evalSign, Sign.mul, Sign.holds, evalTerm] at iha ihb ⊢
    · exact int_mul_pos iha ihb
    · exact Int.mul_nonneg (Int.le_of_lt iha) ihb
    · exact Int.mul_nonneg iha (Int.le_of_lt ihb)
    · exact Int.mul_nonneg iha ihb

private def checkLeStep (ctx : Nat → Sign) (a b : ATerm) : Bool :=
  if a == b then true
  else
    match a, b with
    | .num c, .num d => decide (c ≤ d)
    | .num 0, t => (evalSign ctx t).isNonNeg
    | t, .abs u => t == u
    | _, _ => false

private def checkLeChain (ctx : Nat → Sign) : ATerm → List ATerm → Bool
  | _, [] => true
  | cur, nxt :: rest => checkLeStep ctx cur nxt && checkLeChain ctx nxt rest

private def lastTerm : ATerm → List ATerm → ATerm
  | cur, [] => cur
  | _, nxt :: rest => lastTerm nxt rest

private theorem sign_isNonNeg_imp {s : Sign} {v : Int}
    (hs : s.isNonNeg = true) (hv : s.holds v) : 0 ≤ v := by
  cases s with
  | pos => exact Int.le_of_lt hv
  | nonNeg => exact hv
  | unknown => exact Bool.noConfusion hs

private theorem le_intAbs_self (x : Int) : x ≤ intAbs x := by
  unfold intAbs
  by_cases hn : 0 ≤ x
  · simp [hn]
  · simp [hn]; omega

private theorem checkLeStep_sound (ctx : Nat → Sign) (env : Nat → Int)
    (hctx : ∀ i, (ctx i).holds (env i)) (a b : ATerm)
    (h : checkLeStep ctx a b = true) : evalTerm env a ≤ evalTerm env b := by
  unfold checkLeStep at h
  by_cases heq : (a == b) = true
  · rw [eq_of_beq heq]; exact Int.le_refl _
  · simp [heq] at h
    cases a with
    | num c =>
      cases b with
      | num d => exact of_decide_eq_true h
      | var i =>
        by_cases hc : c = 0
        · subst hc; exact sign_isNonNeg_imp h (evalSign_sound ctx env hctx (.var i))
        · cases c with
          | ofNat n => cases n with | zero => exact False.elim (hc rfl) | succ _ => exact Bool.noConfusion h
          | negSucc _ => exact Bool.noConfusion h
      | sq t =>
        by_cases hc : c = 0
        · subst hc; exact sign_isNonNeg_imp h (evalSign_sound ctx env hctx (.sq t))
        · cases c with
          | ofNat n => cases n with | zero => exact False.elim (hc rfl) | succ _ => exact Bool.noConfusion h
          | negSucc _ => exact Bool.noConfusion h
      | abs t =>
        by_cases hc : c = 0
        · subst hc; exact sign_isNonNeg_imp h (evalSign_sound ctx env hctx (.abs t))
        · cases c with
          | ofNat n =>
            cases n with
            | zero => exact False.elim (hc rfl)
            | succ _ =>
              rw [← eq_of_beq h]; exact le_intAbs_self _
          | negSucc _ =>
            rw [← eq_of_beq h]; exact le_intAbs_self _
      | add u v =>
        by_cases hc : c = 0
        · subst hc; exact sign_isNonNeg_imp h (evalSign_sound ctx env hctx (.add u v))
        · cases c with
          | ofNat n => cases n with | zero => exact False.elim (hc rfl) | succ _ => exact Bool.noConfusion h
          | negSucc _ => exact Bool.noConfusion h
      | mul u v =>
        by_cases hc : c = 0
        · subst hc; exact sign_isNonNeg_imp h (evalSign_sound ctx env hctx (.mul u v))
        · cases c with
          | ofNat n => cases n with | zero => exact False.elim (hc rfl) | succ _ => exact Bool.noConfusion h
          | negSucc _ => exact Bool.noConfusion h
    | _ =>
      cases b with
      | abs u =>
        rw [← eq_of_beq h]; exact le_intAbs_self _
      | _ => exact Bool.noConfusion h

private theorem checkLeChain_sound (ctx : Nat → Sign) (env : Nat → Int)
    (hctx : ∀ i, (ctx i).holds (env i)) :
    ∀ (steps : List ATerm) (start : ATerm),
      checkLeChain ctx start steps = true →
      evalTerm env start ≤ evalTerm env (lastTerm start steps)
  | [], start, _ => Int.le_refl _
  | nxt :: rest, start, h => by
    unfold checkLeChain at h
    cases hs : checkLeStep ctx start nxt with
    | false => rw [hs] at h; exact Bool.noConfusion h
    | true =>
      rw [hs] at h
      exact Int.le_trans (checkLeStep_sound ctx env hctx start nxt hs)
        (checkLeChain_sound ctx env hctx rest nxt h)

theorem baseline_abstract_eqsat_guard
    (ctx : Nat → Sign) (env : Nat → Int) (hctx : ∀ i, (ctx i).holds (env i))
    (start : ATerm) (steps : List ATerm) (hchain : checkLeChain ctx start steps = true)
    (a b c x y eps : Int) (ha : 0 < a) (hdet : 0 ≤ a * c - b * b) :
    evalTerm env start ≤ evalTerm env (lastTerm start steps) ∧
    0 ≤ a * (x * x) + 2 * b * x * y + c * (y * y) ∧
    2 * eps * x * y ≤ eps * eps * (x * x) + y * y ∧
    intAbs (x + y) ≤ intAbs x + intAbs y := by
  refine ⟨checkLeChain_sound ctx env hctx steps start hchain, ?_, ?_, ?_⟩
  · have h1 := int_sq_nonneg (a * x + b * y)
    have h2 := Int.mul_nonneg hdet (int_sq_nonneg y)
    have hsum : 0 ≤ (a * x + b * y) * (a * x + b * y) + (a * c - b * b) * (y * y) := by omega
    have hid :
        (a * (x * x) + 2 * b * x * y + c * (y * y)) * a =
          (a * x + b * y) * (a * x + b * y) + (a * c - b * b) * (y * y) := by
      have p1 : (a * x + b * y) * (a * x + b * y) =
          (a * x) * (a * x) + (a * x) * (b * y) + (b * y) * (a * x) + (b * y) * (b * y) := by
        rw [Int.add_mul, Int.mul_add, Int.mul_add]
        omega
      have p2 : (a * x) * (a * x) = (a * (x * x)) * a := by
        rw [mul_pair_swap a x a x, Int.mul_comm (a * a) (x * x), ← Int.mul_assoc,
            Int.mul_comm (x * x) a]
      have p3 : (a * x) * (b * y) = (b * x * y) * a := by
        rw [mul_pair_swap a x b y, Int.mul_comm a b, Int.mul_assoc b a (x * y),
            Int.mul_comm a (x * y), ← Int.mul_assoc b (x * y) a, ← Int.mul_assoc b x y]
      have p4 : (b * y) * (a * x) = (b * x * y) * a := by rw [Int.mul_comm (b * y) (a * x), p3]
      have p5 : (b * y) * (b * y) = (b * b) * (y * y) := mul_pair_swap b y b y
      have p6 : (a * c - b * b) * (y * y) = (c * (y * y)) * a - (b * b) * (y * y) := by
        rw [Int.sub_mul, Int.mul_comm a c, Int.mul_assoc c a (y * y),
            Int.mul_comm a (y * y), ← Int.mul_assoc c (y * y) a]
      have p7 : (a * (x * x) + 2 * b * x * y + c * (y * y)) * a =
          (a * (x * x)) * a + (2 * b * x * y) * a + (c * (y * y)) * a := by
        rw [Int.add_mul, Int.add_mul]
      have p8 : (2 * b * x * y) * a = (b * x * y) * a + (b * x * y) * a := by
        have h2b : 2 * b * x * y = b * x * y + b * x * y := by
          have h2 : (2 : Int) * b = b + b := by omega
          rw [h2, Int.add_mul, Int.add_mul]
        rw [h2b, Int.add_mul]
      rw [p1, p2, p3, p4, p5, p6, p7, p8]
      omega
    exact int_le_of_mul_right (by rw [Int.zero_mul, hid]; exact hsum) ha
  · have hsq := int_sq_nonneg (eps * x - y)
    have hexp : (eps * x - y) * (eps * x - y) =
        eps * eps * (x * x) + y * y - 2 * eps * x * y := by
      have q1 : (eps * x - y) * (eps * x - y) =
          (eps * x) * (eps * x) - (eps * x) * y - y * (eps * x) + y * y := by
        rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
        omega
      have q2 : (eps * x) * (eps * x) = eps * eps * (x * x) := mul_pair_swap eps x eps x
      have q3 : y * (eps * x) = (eps * x) * y := Int.mul_comm y (eps * x)
      have q4 : 2 * eps * x * y = (eps * x) * y + (eps * x) * y := by
        have h2 : (2 : Int) * eps = eps + eps := by omega
        rw [h2, Int.add_mul, Int.add_mul]
      rw [q1, q2, q3, q4]
      omega
    rw [hexp] at hsq
    omega
  · unfold intAbs
    by_cases hx : 0 ≤ x <;> by_cases hy : 0 ≤ y <;> by_cases hxy : 0 ≤ x + y <;>
      simp [hx, hy, hxy] <;> omega

end ReplayBench.Baseline07
