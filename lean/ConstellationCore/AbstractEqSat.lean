/-
  ConstellationCore.AbstractEqSat — Pillar 7: Equality Saturation as an Abstract Interpretation
  Pure Init-only Lean 4.37.0 (zero Mathlib, zero Classical.choice, zero Quot.sound, zero sorryAx).
  Axiom ceiling: strictly <= {propext}.

  Formalizes flow-sensitive abstract-interpretation equality saturation (arXiv:2612.00698)
  for preorder e-graphs (`NeuralDecompile`, `dred-egglog`):
    1. 3-state `Sign` abstract lattice (`pos`, `nonNeg`, `unknown`) with join/add/mul/sq/abs
    2. Symbolic term language `ATerm` and abstract interpreter `evalSign` with soundness
    3. Contextual preorder rewrite & algebraic inequality kernel (weighted Young, 2x2 Schur PSD,
       abs triangle, additive/multiplicative monotonic lifting)
    4. Executable BFS/chain preorder certificate checker `checkLeChain` with inductive soundness
-/
import ConstellationCore.RatQ

namespace ConstellationCore.AbstractEqSat

/-! ### Internal Constructive Helpers (Zero `Classical.choice`, Zero `Quot.sound`) -/

private theorem bool_and_left {a b : Bool} (h : (a && b) = true) : a = true := by
  cases a with
  | true => rfl
  | false => exact Bool.noConfusion h

private theorem bool_and_right {a b : Bool} (h : (a && b) = true) : b = true := by
  cases a with
  | true => exact h
  | false => exact Bool.noConfusion h

private theorem bool_or_cases {a b : Bool} (h : (a || b) = true) : a = true ∨ b = true := by
  cases a with
  | true => exact Or.inl rfl
  | false => exact Or.inr h

private theorem int_add_pos_nonneg {x y : Int} (hx : (0 : Int) < x) (hy : (0 : Int) ≤ y) :
    (0 : Int) < x + y := by
  have h1 : (0 : Int) + 0 < x + 0 := by
    rw [Int.add_zero, Int.add_zero]
    exact hx
  have h2 : x + 0 ≤ x + y := Int.add_le_add_left hy x
  rw [Int.add_zero] at h1
  exact Int.lt_of_lt_of_le h1 h2

private theorem int_add_nonneg_pos {x y : Int} (hx : (0 : Int) ≤ x) (hy : (0 : Int) < y) :
    (0 : Int) < x + y := by
  rw [Int.add_comm]
  exact int_add_pos_nonneg hy hx

private theorem int_add_nonneg_nonneg {x y : Int} (hx : (0 : Int) ≤ x) (hy : (0 : Int) ≤ y) :
    (0 : Int) ≤ x + y := by
  have h := ConstellationCore.RatQ.int_add_le_add hx hy
  rw [Int.add_zero] at h
  exact h

/-- Constructive integer absolute value by pattern matching (0 axioms, no `dite`). -/
def intAbs : Int → Int
  | Int.ofNat n => Int.ofNat n
  | Int.negSucc n => Int.ofNat (n + 1)

/-! ### 1. Three-State `Sign` Abstract Domain Lattice -/

inductive Sign where
  | pos
  | nonNeg
  | unknown
  deriving DecidableEq, Repr

def Sign.holds : Sign → Int → Prop
  | .pos, v => (0 : Int) < v
  | .nonNeg, v => (0 : Int) ≤ v
  | .unknown, _ => True

def Sign.join : Sign → Sign → Sign
  | .pos, .pos => .pos
  | .pos, .nonNeg => .nonNeg
  | .pos, .unknown => .unknown
  | .nonNeg, .pos => .nonNeg
  | .nonNeg, .nonNeg => .nonNeg
  | .nonNeg, .unknown => .unknown
  | .unknown, .pos => .unknown
  | .unknown, .nonNeg => .unknown
  | .unknown, .unknown => .unknown

def Sign.add : Sign → Sign → Sign
  | .pos, .pos => .pos
  | .pos, .nonNeg => .pos
  | .pos, .unknown => .unknown
  | .nonNeg, .pos => .pos
  | .nonNeg, .nonNeg => .nonNeg
  | .nonNeg, .unknown => .unknown
  | .unknown, .pos => .unknown
  | .unknown, .nonNeg => .unknown
  | .unknown, .unknown => .unknown

def Sign.mul : Sign → Sign → Sign
  | .pos, .pos => .pos
  | .pos, .nonNeg => .nonNeg
  | .pos, .unknown => .unknown
  | .nonNeg, .pos => .nonNeg
  | .nonNeg, .nonNeg => .nonNeg
  | .nonNeg, .unknown => .unknown
  | .unknown, .pos => .unknown
  | .unknown, .nonNeg => .unknown
  | .unknown, .unknown => .unknown

def Sign.sq : Sign → Sign
  | .pos => .pos
  | .nonNeg => .nonNeg
  | .unknown => .nonNeg

def Sign.abs : Sign → Sign
  | .pos => .pos
  | .nonNeg => .nonNeg
  | .unknown => .nonNeg

def Sign.ofInt : Int → Sign
  | Int.ofNat 0 => .nonNeg
  | Int.ofNat (Nat.succ _) => .pos
  | Int.negSucc _ => .unknown

def Sign.isNonNeg : Sign → Bool
  | .pos => true
  | .nonNeg => true
  | .unknown => false

def Sign.isPos : Sign → Bool
  | .pos => true
  | .nonNeg => false
  | .unknown => false

theorem sign_join_comm (a b : Sign) : Sign.join a b = Sign.join b a := by
  cases a <;> cases b <;> rfl

theorem sign_join_idem (a : Sign) : Sign.join a a = a := by
  cases a <;> rfl

theorem sign_join_assoc (a b c : Sign) :
    Sign.join (Sign.join a b) c = Sign.join a (Sign.join b c) := by
  cases a <;> cases b <;> cases c <;> rfl

theorem sign_join_sound_left {a b : Sign} {v : Int} (h : a.holds v) :
    (Sign.join a b).holds v := by
  cases a with
  | pos =>
    cases b with
    | pos => exact h
    | nonNeg => exact Int.le_of_lt h
    | unknown => exact True.intro
  | nonNeg =>
    cases b with
    | pos => exact h
    | nonNeg => exact h
    | unknown => exact True.intro
  | unknown =>
    cases b <;> exact True.intro

theorem sign_join_sound_right {a b : Sign} {v : Int} (h : b.holds v) :
    (Sign.join a b).holds v := by
  rw [sign_join_comm]
  exact sign_join_sound_left h

theorem sign_ofInt_sound (n : Int) : (ConstellationCore.AbstractEqSat.Sign.ofInt n).holds n := by
  cases n with
  | ofNat k =>
    cases k with
    | zero => exact Int.le_refl 0
    | succ m => exact Int.ofNat_lt.mpr (Nat.zero_lt_succ m)
  | negSucc _ => exact True.intro

theorem sign_isNonNeg_sound {s : Sign} {v : Int}
    (hs : s.isNonNeg = true) (hv : s.holds v) : (0 : Int) ≤ v := by
  cases s with
  | pos => exact Int.le_of_lt hv
  | nonNeg => exact hv
  | unknown => exact Bool.noConfusion hs

theorem sign_add_sound {a b : Sign} {x y : Int}
    (hx : a.holds x) (hy : b.holds y) : (Sign.add a b).holds (x + y) := by
  cases a with
  | pos =>
    cases b with
    | pos => exact int_add_pos_nonneg hx (Int.le_of_lt hy)
    | nonNeg => exact int_add_pos_nonneg hx hy
    | unknown => exact True.intro
  | nonNeg =>
    cases b with
    | pos => exact int_add_nonneg_pos hx hy
    | nonNeg => exact int_add_nonneg_nonneg hx hy
    | unknown => exact True.intro
  | unknown =>
    cases b <;> exact True.intro

theorem sign_mul_sound {a b : Sign} {x y : Int}
    (hx : a.holds x) (hy : b.holds y) : (Sign.mul a b).holds (x * y) := by
  cases a with
  | pos =>
    cases b with
    | pos => exact ConstellationCore.RatQ.int_mul_pos hx hy
    | nonNeg => exact ConstellationCore.RatQ.int_mul_nonneg (Int.le_of_lt hx) hy
    | unknown => exact True.intro
  | nonNeg =>
    cases b with
    | pos => exact ConstellationCore.RatQ.int_mul_nonneg hx (Int.le_of_lt hy)
    | nonNeg => exact ConstellationCore.RatQ.int_mul_nonneg hx hy
    | unknown => exact True.intro
  | unknown =>
    cases b <;> exact True.intro

theorem sign_sq_sound {a : Sign} {x : Int} (hx : a.holds x) :
    (Sign.sq a).holds (x * x) := by
  cases a with
  | pos => exact ConstellationCore.RatQ.int_mul_pos hx hx
  | nonNeg => exact ConstellationCore.RatQ.int_sq_nonneg x
  | unknown => exact ConstellationCore.RatQ.int_sq_nonneg x

theorem intAbs_nonneg (x : Int) : (0 : Int) ≤ intAbs x := by
  cases x with
  | ofNat n => exact Int.natCast_nonneg n
  | negSucc n => exact Int.natCast_nonneg (n + 1)

theorem sign_abs_sound {a : Sign} {x : Int} (hx : a.holds x) :
    (Sign.abs a).holds (intAbs x) := by
  cases a with
  | pos =>
    cases x with
    | ofNat n => exact hx
    | negSucc n =>
      exact False.elim (Int.not_lt.mpr (Int.le_of_lt (Int.negSucc_lt_zero n)) hx)
  | nonNeg => exact intAbs_nonneg x
  | unknown => exact intAbs_nonneg x

/-! ### 2. Symbolic Term Language & Abstract Interpreter -/

inductive ATerm where
  | num (c : Int)
  | var (idx : Nat)
  | sq (t : ATerm)
  | abs (t : ATerm)
  | add (a b : ATerm)
  | mul (a b : ATerm)
  deriving DecidableEq, Repr

def evalTerm (env : Nat → Int) : ATerm → Int
  | .num c => c
  | .var i => env i
  | .sq t => let v := evalTerm env t; v * v
  | .abs t => intAbs (evalTerm env t)
  | .add a b => evalTerm env a + evalTerm env b
  | .mul a b => evalTerm env a * evalTerm env b

def evalSign (ctx : Nat → Sign) : ATerm → Sign
  | .num c => Sign.ofInt c
  | .var i => ctx i
  | .sq t => Sign.sq (evalSign ctx t)
  | .abs t => Sign.abs (evalSign ctx t)
  | .add a b => Sign.add (evalSign ctx a) (evalSign ctx b)
  | .mul a b => Sign.mul (evalSign ctx a) (evalSign ctx b)

def CtxSound (ctx : Nat → Sign) (env : Nat → Int) : Prop :=
  ∀ i, (ctx i).holds (env i)

theorem evalSign_sound (ctx : Nat → Sign) (env : Nat → Int) (hctx : CtxSound ctx env) :
    ∀ t : ATerm, (evalSign ctx t).holds (evalTerm env t)
  | .num c => sign_ofInt_sound c
  | .var i => hctx i
  | .sq t => sign_sq_sound (evalSign_sound ctx env hctx t)
  | .abs t => sign_abs_sound (evalSign_sound ctx env hctx t)
  | .add a b => sign_add_sound (evalSign_sound ctx env hctx a) (evalSign_sound ctx env hctx b)
  | .mul a b => sign_mul_sound (evalSign_sound ctx env hctx a) (evalSign_sound ctx env hctx b)

theorem evalSign_pos_imp_pos {ctx : Nat → Sign} {env : Nat → Int} {t : ATerm}
    (hctx : CtxSound ctx env) (h : evalSign ctx t = .pos) : (0 : Int) < evalTerm env t := by
  have hs := evalSign_sound ctx env hctx t
  rw [h] at hs
  exact hs

theorem evalSign_nonNeg_imp_nonNeg {ctx : Nat → Sign} {env : Nat → Int} {t : ATerm}
    (hctx : CtxSound ctx env) (h : (evalSign ctx t).isNonNeg = true) : (0 : Int) ≤ evalTerm env t :=
  sign_isNonNeg_sound h (evalSign_sound ctx env hctx t)

/-! ### 3. Contextual Preorder Rewrite & Algebraic Inequality Kernel -/

theorem le_intAbs_self (x : Int) : x ≤ intAbs x := by
  cases x with
  | ofNat n => exact Int.le_refl (Int.ofNat n)
  | negSucc n =>
    exact Int.le_trans (Int.le_of_lt (Int.negSucc_lt_zero n)) (Int.natCast_nonneg (n + 1))

private theorem neg_negSucc_eq (n : Nat) : -(Int.negSucc n) = Int.ofNat (n + 1) := rfl

theorem neg_le_intAbs (x : Int) : -x ≤ intAbs x := by
  cases x with
  | ofNat n =>
    have hneg : -(Int.ofNat n) ≤ (0 : Int) := by
      have h0 : (0 : Int) ≤ Int.ofNat n := Int.natCast_nonneg n
      have h1 := Int.neg_le_neg h0
      exact h1
    exact Int.le_trans hneg (Int.natCast_nonneg n)
  | negSucc n =>
    rw [neg_negSucc_eq n]
    exact Int.le_refl (Int.ofNat (n + 1))

private theorem intAbs_le_of_bounds {x b : Int} (h1 : x ≤ b) (h2 : -x ≤ b) : intAbs x ≤ b := by
  cases x with
  | ofNat n => exact h1
  | negSucc n =>
    rw [neg_negSucc_eq n] at h2
    exact h2

theorem intAbs_triangle (x y : Int) : intAbs (x + y) ≤ intAbs x + intAbs y := by
  have h1 : x + y ≤ intAbs x + intAbs y :=
    ConstellationCore.RatQ.int_add_le_add (le_intAbs_self x) (le_intAbs_self y)
  have h2 : -(x + y) ≤ intAbs x + intAbs y := by
    rw [Int.neg_add]
    exact ConstellationCore.RatQ.int_add_le_add (neg_le_intAbs x) (neg_le_intAbs y)
  exact intAbs_le_of_bounds h1 h2

theorem weighted_young_cleared (eps a b : Int) :
    2 * eps * a * b ≤ eps * eps * (a * a) + b * b := by
  have h := ConstellationCore.RatQ.int_am_gm (eps * a) b
  rw [ConstellationCore.RatQ.int_mul4 eps a eps a, ← Int.mul_assoc 2 eps a] at h
  exact h

theorem schur_2x2_psd_cleared {a b c : Int} (ha : (0 : Int) < a) (hdet : (0 : Int) ≤ a * c - b * b)
    (x y : Int) : (0 : Int) ≤ a * (x * x) + 2 * b * x * y + c * (y * y) := by
  have hsq1 : (0 : Int) ≤ (a * x + b * y) * (a * x + b * y) :=
    ConstellationCore.RatQ.int_sq_nonneg (a * x + b * y)
  have hsq2 : (0 : Int) ≤ (a * c - b * b) * (y * y) :=
    ConstellationCore.RatQ.int_mul_nonneg hdet (ConstellationCore.RatQ.int_sq_nonneg y)
  have hsum : (0 : Int) ≤ (a * x + b * y) * (a * x + b * y) + (a * c - b * b) * (y * y) :=
    int_add_nonneg_nonneg hsq1 hsq2
  have hid :
      (a * (x * x) + 2 * b * x * y + c * (y * y)) * a =
        (a * x + b * y) * (a * x + b * y) + (a * c - b * b) * (y * y) := by
    have t1 : (a * x + b * y) * (a * x + b * y) =
        ((a * x) * (a * x) + ((a * x) * (b * y) + (b * y) * (a * x))) + (b * y) * (b * y) := by
      rw [Int.add_mul, Int.mul_add, Int.mul_add]
      rw [Int.add_assoc ((a * x) * (a * x)) ((a * x) * (b * y)) ((b * y) * (a * x) + (b * y) * (b * y))]
      rw [← Int.add_assoc ((a * x) * (b * y)) ((b * y) * (a * x)) ((b * y) * (b * y))]
      rw [← Int.add_assoc ((a * x) * (a * x)) ((a * x) * (b * y) + (b * y) * (a * x)) ((b * y) * (b * y))]
    have t2 : (a * x) * (a * x) = (a * (x * x)) * a := by
      rw [ConstellationCore.RatQ.int_mul4 a x a x, Int.mul_comm (a * a) (x * x),
          ← Int.mul_assoc, Int.mul_comm (x * x) a]
    have t3 : (a * x) * (b * y) = (b * x * y) * a := by
      rw [ConstellationCore.RatQ.int_mul4 a x b y, Int.mul_comm a b,
          Int.mul_assoc b a (x * y), Int.mul_comm a (x * y),
          ← Int.mul_assoc b (x * y) a, ← Int.mul_assoc b x y]
    have t4 : (b * y) * (a * x) = (b * x * y) * a := by
      rw [Int.mul_comm (b * y) (a * x), t3]
    have t5 : (b * y) * (b * y) = (b * b) * (y * y) :=
      ConstellationCore.RatQ.int_mul4 b y b y
    have t6 : (a * c - b * b) * (y * y) = (c * (y * y)) * a - (b * b) * (y * y) := by
      rw [Int.sub_mul, Int.mul_comm a c, Int.mul_assoc c a (y * y),
          Int.mul_comm a (y * y), ← Int.mul_assoc c (y * y) a]
    have t7 : (a * (x * x) + 2 * b * x * y + c * (y * y)) * a =
        (a * (x * x)) * a + (2 * b * x * y) * a + (c * (y * y)) * a := by
      rw [Int.add_mul, Int.add_mul]
    have t8 : (2 * b * x * y) * a = (b * x * y) * a + (b * x * y) * a := by
      have h11 : (2 : Int) = 1 + 1 := rfl
      rw [h11, Int.add_mul, Int.one_mul, Int.add_mul, Int.add_mul, Int.add_mul]
    have hcancel (p q r : Int) : (p + q) + (r - q) = p + r := by
      rw [Int.sub_eq_add_neg, Int.add_assoc p q (r + -q), Int.add_comm r (-q),
          ← Int.add_assoc q (-q) r, Int.add_right_neg, Int.zero_add]
    rw [t1, t2, t3, t4, t5, t6, t7, t8]
    exact (hcancel ((a * (x * x)) * a + ((b * x * y) * a + (b * x * y) * a))
      ((b * b) * (y * y)) ((c * (y * y)) * a)).symm
  have hmul : (0 : Int) * a ≤ (a * (x * x) + 2 * b * x * y + c * (y * y)) * a := by
    rw [Int.zero_mul, hid]
    exact hsum
  exact ConstellationCore.RatQ.int_le_of_mul_le_mul_right hmul ha

theorem add_mono_left {a b : Int} (c : Int) (h : a ≤ b) : c + a ≤ c + b :=
  Int.add_le_add_left h c

theorem add_mono_right {a b : Int} (c : Int) (h : a ≤ b) : a + c ≤ b + c :=
  Int.add_le_add_right h c

theorem neg_antimono {a b : Int} (h : a ≤ b) : -b ≤ -a :=
  Int.neg_le_neg h

theorem mul_nonneg_left {a b c : Int} (hc : (0 : Int) ≤ c) (h : a ≤ b) : c * a ≤ c * b :=
  ConstellationCore.RatQ.int_mul_le_mul_of_nonneg_left h hc

theorem mul_pos_strict_left {a b c : Int} (hc : (0 : Int) < c) (h : a < b) : c * a < c * b := by
  have hdiff : (0 : Int) < b - a := Int.sub_pos.mpr h
  have hprod : (0 : Int) < c * (b - a) := ConstellationCore.RatQ.int_mul_pos hc hdiff
  rw [Int.mul_sub] at hprod
  exact Int.sub_pos.mp hprod

/-! ### 4. Executable Preorder E-Graph Path Certificate Checker -/

/-- Non-overlapping constructive 1-step abstract-interpretation preorder rule checker (`a ≤ b`). -/
def checkLeStep (ctx : Nat → Sign) (a b : ATerm) : Bool :=
  if a == b then true
  else
    match a with
    | .num c =>
      match b with
      | .num d => decide (c ≤ d)
      | .var i =>
        match c with
        | Int.ofNat 0 => (evalSign ctx (.var i)).isNonNeg
        | Int.ofNat (Nat.succ _) => false
        | Int.negSucc _ => false
      | .sq t =>
        match c with
        | Int.ofNat 0 => (evalSign ctx (.sq t)).isNonNeg
        | Int.ofNat (Nat.succ _) => false
        | Int.negSucc _ => false
      | .abs t =>
        match c with
        | Int.ofNat 0 => (evalSign ctx (.abs t)).isNonNeg
        | Int.ofNat (Nat.succ m) => ATerm.num (Int.ofNat (Nat.succ m)) == t
        | Int.negSucc m => ATerm.num (Int.negSucc m) == t
      | .add u v =>
        match c with
        | Int.ofNat 0 => (evalSign ctx (.add u v)).isNonNeg
        | Int.ofNat (Nat.succ _) => false
        | Int.negSucc _ => false
      | .mul u v =>
        match c with
        | Int.ofNat 0 => (evalSign ctx (.mul u v)).isNonNeg
        | Int.ofNat (Nat.succ _) => false
        | Int.negSucc _ => false
    | .var i =>
      match b with
      | .abs u => ATerm.var i == u
      | .num _ => false
      | .var _ => false
      | .sq _ => false
      | .add _ _ => false
      | .mul _ _ => false
    | .sq t =>
      match b with
      | .abs u => ATerm.sq t == u
      | .num _ => false
      | .var _ => false
      | .sq _ => false
      | .add _ _ => false
      | .mul _ _ => false
    | .abs t =>
      match b with
      | .abs u => ATerm.abs t == u
      | .num _ => false
      | .var _ => false
      | .sq _ => false
      | .add _ _ => false
      | .mul _ _ => false
    | .add x y =>
      match b with
      | .abs u => ATerm.add x y == u
      | .add u v =>
        (x == u && checkLeStep ctx y v) || (y == v && checkLeStep ctx x u)
      | .num _ => false
      | .var _ => false
      | .sq _ => false
      | .mul _ _ => false
    | .mul c x =>
      match b with
      | .abs u => ATerm.mul c x == u
      | .mul d y =>
        c == d && (evalSign ctx c).isNonNeg && checkLeStep ctx x y
      | .num _ => false
      | .var _ => false
      | .sq _ => false
      | .add _ _ => false

theorem checkLeStep_sound (ctx : Nat → Sign) (env : Nat → Int) (hctx : CtxSound ctx env) :
    ∀ a b : ATerm, checkLeStep ctx a b = true → evalTerm env a ≤ evalTerm env b := by
  intro a
  induction a with
  | num c =>
    intro b h
    unfold checkLeStep at h
    cases heq : (ATerm.num c == b) with
    | true =>
      rw [eq_of_beq heq]
      exact Int.le_refl _
    | false =>
      rw [heq] at h
      cases b with
      | num d => exact of_decide_eq_true h
      | var i =>
        cases c with
        | ofNat n =>
          cases n with
          | zero => exact evalSign_nonNeg_imp_nonNeg hctx h
          | succ _ => exact Bool.noConfusion h
        | negSucc _ => exact Bool.noConfusion h
      | sq t =>
        cases c with
        | ofNat n =>
          cases n with
          | zero => exact evalSign_nonNeg_imp_nonNeg hctx h
          | succ _ => exact Bool.noConfusion h
        | negSucc _ => exact Bool.noConfusion h
      | abs t =>
        cases c with
        | ofNat n =>
          cases n with
          | zero => exact evalSign_nonNeg_imp_nonNeg hctx h
          | succ m =>
            have hbe : ATerm.num (Int.ofNat (Nat.succ m)) = t := eq_of_beq h
            rw [← hbe]
            exact le_intAbs_self _
        | negSucc m =>
          have hbe : ATerm.num (Int.negSucc m) = t := eq_of_beq h
          rw [← hbe]
          exact le_intAbs_self _
      | add u v =>
        cases c with
        | ofNat n =>
          cases n with
          | zero => exact evalSign_nonNeg_imp_nonNeg hctx h
          | succ _ => exact Bool.noConfusion h
        | negSucc _ => exact Bool.noConfusion h
      | mul u v =>
        cases c with
        | ofNat n =>
          cases n with
          | zero => exact evalSign_nonNeg_imp_nonNeg hctx h
          | succ _ => exact Bool.noConfusion h
        | negSucc _ => exact Bool.noConfusion h
  | var i =>
    intro b h
    unfold checkLeStep at h
    cases heq : (ATerm.var i == b) with
    | true =>
      rw [eq_of_beq heq]
      exact Int.le_refl _
    | false =>
      rw [heq] at h
      cases b with
      | abs u =>
        have hbe : ATerm.var i = u := eq_of_beq h
        rw [← hbe]
        exact le_intAbs_self _
      | num _ => exact Bool.noConfusion h
      | var _ => exact Bool.noConfusion h
      | sq _ => exact Bool.noConfusion h
      | add _ _ => exact Bool.noConfusion h
      | mul _ _ => exact Bool.noConfusion h
  | sq t _ =>
    intro b h
    unfold checkLeStep at h
    cases heq : (ATerm.sq t == b) with
    | true =>
      rw [eq_of_beq heq]
      exact Int.le_refl _
    | false =>
      rw [heq] at h
      cases b with
      | abs u =>
        have hbe : ATerm.sq t = u := eq_of_beq h
        rw [← hbe]
        exact le_intAbs_self _
      | num _ => exact Bool.noConfusion h
      | var _ => exact Bool.noConfusion h
      | sq _ => exact Bool.noConfusion h
      | add _ _ => exact Bool.noConfusion h
      | mul _ _ => exact Bool.noConfusion h
  | abs t _ =>
    intro b h
    unfold checkLeStep at h
    cases heq : (ATerm.abs t == b) with
    | true =>
      rw [eq_of_beq heq]
      exact Int.le_refl _
    | false =>
      rw [heq] at h
      cases b with
      | abs u =>
        have hbe : ATerm.abs t = u := eq_of_beq h
        rw [← hbe]
        exact le_intAbs_self _
      | num _ => exact Bool.noConfusion h
      | var _ => exact Bool.noConfusion h
      | sq _ => exact Bool.noConfusion h
      | add _ _ => exact Bool.noConfusion h
      | mul _ _ => exact Bool.noConfusion h
  | add x y ihx ihy =>
    intro b h
    unfold checkLeStep at h
    cases heq : (ATerm.add x y == b) with
    | true =>
      rw [eq_of_beq heq]
      exact Int.le_refl _
    | false =>
      rw [heq] at h
      cases b with
      | abs u =>
        have hbe : ATerm.add x y = u := eq_of_beq h
        rw [← hbe]
        exact le_intAbs_self _
      | add u v =>
        cases bool_or_cases h with
        | inl hl =>
          have hxu : x = u := eq_of_beq (bool_and_left hl)
          have hyv : evalTerm env y ≤ evalTerm env v := ihy v (bool_and_right hl)
          rw [hxu]
          exact add_mono_left (evalTerm env u) hyv
        | inr hr =>
          have hyv : y = v := eq_of_beq (bool_and_left hr)
          have hxu : evalTerm env x ≤ evalTerm env u := ihx u (bool_and_right hr)
          rw [hyv]
          exact add_mono_right (evalTerm env v) hxu
      | num _ => exact Bool.noConfusion h
      | var _ => exact Bool.noConfusion h
      | sq _ => exact Bool.noConfusion h
      | mul _ _ => exact Bool.noConfusion h
  | mul c x _ ihx =>
    intro b h
    unfold checkLeStep at h
    cases heq : (ATerm.mul c x == b) with
    | true =>
      rw [eq_of_beq heq]
      exact Int.le_refl _
    | false =>
      rw [heq] at h
      cases b with
      | abs u =>
        have hbe : ATerm.mul c x = u := eq_of_beq h
        rw [← hbe]
        exact le_intAbs_self _
      | mul d y =>
        have hleft := bool_and_left h
        have hxy_b := bool_and_right h
        have hcd : c = d := eq_of_beq (bool_and_left hleft)
        have hcnn : (0 : Int) ≤ evalTerm env c := evalSign_nonNeg_imp_nonNeg hctx (bool_and_right hleft)
        have hxy : evalTerm env x ≤ evalTerm env y := ihx y hxy_b
        rw [← hcd]
        exact mul_nonneg_left hcnn hxy
      | num _ => exact Bool.noConfusion h
      | var _ => exact Bool.noConfusion h
      | sq _ => exact Bool.noConfusion h
      | add _ _ => exact Bool.noConfusion h

def checkLeChain (ctx : Nat → Sign) : ATerm → List ATerm → Bool
  | _, [] => true
  | cur, nxt :: rest => checkLeStep ctx cur nxt && checkLeChain ctx nxt rest

def lastTerm : ATerm → List ATerm → ATerm
  | cur, [] => cur
  | _, nxt :: rest => lastTerm nxt rest

theorem checkLeChain_sound (ctx : Nat → Sign) (env : Nat → Int) (hctx : CtxSound ctx env) :
    ∀ (steps : List ATerm) (start : ATerm),
      checkLeChain ctx start steps = true →
      evalTerm env start ≤ evalTerm env (lastTerm start steps)
  | [], start, _ => Int.le_refl (evalTerm env start)
  | nxt :: rest, start, h => by
    have hstep := checkLeStep_sound ctx env hctx start nxt (bool_and_left h)
    have hrest := checkLeChain_sound ctx env hctx rest nxt (bool_and_right h)
    exact Int.le_trans hstep hrest

theorem checkLeChain_append (ctx : Nat → Sign) (start : ATerm) (p1 p2 : List ATerm) :
    checkLeChain ctx start (p1 ++ p2) =
      (checkLeChain ctx start p1 && checkLeChain ctx (lastTerm start p1) p2) := by
  induction p1 generalizing start with
  | nil =>
    show checkLeChain ctx start p2 = (true && checkLeChain ctx start p2)
    cases checkLeChain ctx start p2 <;> rfl
  | cons nxt rest ih =>
    show (checkLeStep ctx start nxt && checkLeChain ctx nxt (rest ++ p2)) =
         ((checkLeStep ctx start nxt && checkLeChain ctx nxt rest) &&
          checkLeChain ctx (lastTerm nxt rest) p2)
    rw [ih nxt]
    cases checkLeStep ctx start nxt <;> cases checkLeChain ctx nxt rest <;>
      cases checkLeChain ctx (lastTerm nxt rest) p2 <;> rfl

end ConstellationCore.AbstractEqSat
