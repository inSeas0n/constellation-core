/-
  Baseline18_GaloisControl — Conservative standalone Pure-Init lower-bound baseline proving
  finite Galois adjunction and weighted surface partition without ConstellationCore
  (omits the RatQ e-process / Ville conjuncts, so the measured compression ratio is strictly conservative).
-/
namespace ReplayBench.Baseline18

abbrev Mask (n : Nat) := Fin n → Bool

def allFin : (n : Nat) → (Fin n → Bool) → Bool
  | 0, _ => true
  | n + 1, p => p ⟨n, Nat.lt_succ_self n⟩ && allFin n (fun i => p ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)

def anyFin : (n : Nat) → (Fin n → Bool) → Bool
  | 0, _ => false
  | n + 1, p => p ⟨n, Nat.lt_succ_self n⟩ || anyFin n (fun i => p ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)

def maskLe {n : Nat} (a b : Mask n) : Prop := ∀ i : Fin n, a i = true → b i = true

def galoisAlpha {m n : Nat} (rel : Fin m → Fin n → Bool) (C : Mask m) : Mask n :=
  fun t => anyFin m (fun c => C c && rel c t)

def galoisGamma {m n : Nat} (rel : Fin m → Fin n → Bool) (T : Mask n) : Mask m :=
  fun c => allFin n (fun t => !rel c t || T t)

def finSum : (n : Nat) → (Fin n → Int) → Int
  | 0, _ => 0
  | n + 1, f => finSum n (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) + f ⟨n, Nat.lt_succ_self n⟩

def coveredSurface (n : Nat) (w : Fin n → Int) (cov : Mask n) : Int :=
  finSum n (fun t => if cov t then w t else 0)

def residualSurface (n : Nat) (w : Fin n → Int) (cov : Mask n) : Int :=
  finSum n (fun t => if cov t then 0 else w t)

private theorem b_and_l {a b : Bool} (h : (a && b) = true) : a = true := by
  cases a with | true => rfl | false => exact Bool.noConfusion h

private theorem b_and_r {a b : Bool} (h : (a && b) = true) : b = true := by
  cases a with | true => exact h | false => exact Bool.noConfusion h

private theorem b_or {a b : Bool} (h : (a || b) = true) : a = true ∨ b = true := by
  cases a with | true => exact Or.inl rfl | false => exact Or.inr h

private theorem b_imp (a b : Bool) : (!a || b) = true ↔ (a = true → b = true) := by
  cases a <;> cases b <;> constructor <;> intro h <;> first | rfl | exact fun _ => rfl | (intro ht; exact Bool.noConfusion ht) | (exact h rfl) | exact Bool.noConfusion h

private theorem allFin_iff (n : Nat) (p : Fin n → Bool) :
    allFin n p = true ↔ ∀ i : Fin n, p i = true := by
  induction n with
  | zero => exact ⟨fun _ i => False.elim (Nat.not_lt_zero i.val i.isLt), fun _ => rfl⟩
  | succ k ih =>
    constructor
    · intro h i
      cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ i.isLt) with
      | inl hlt => exact (ih _).1 (b_and_r h) ⟨i.val, hlt⟩
      | inr heq => cases i with | mk v hv => dsimp only at heq; subst heq; exact b_and_l h
    · intro h
      show (p ⟨k, Nat.lt_succ_self k⟩ && allFin k (fun j => p ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩)) = true
      rw [h ⟨k, Nat.lt_succ_self k⟩, (ih _).2 (fun j => h ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩)]; rfl

private theorem anyFin_iff (n : Nat) (p : Fin n → Bool) :
    anyFin n p = true ↔ ∃ i : Fin n, p i = true := by
  induction n with
  | zero => exact ⟨fun h => False.elim (Bool.noConfusion h), fun ⟨i, _⟩ => False.elim (Nat.not_lt_zero i.val i.isLt)⟩
  | succ k ih =>
    constructor
    · intro h
      cases b_or h with
      | inl hl => exact ⟨⟨k, Nat.lt_succ_self k⟩, hl⟩
      | inr hr => rcases (ih _).1 hr with ⟨j, hj⟩; exact ⟨⟨j.val, Nat.lt_succ_of_lt j.isLt⟩, hj⟩
    · intro ⟨i, hi⟩
      show (p ⟨k, Nat.lt_succ_self k⟩ || anyFin k (fun j => p ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩)) = true
      cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ i.isLt) with
      | inl hlt =>
        rw [(ih _).2 ⟨⟨i.val, hlt⟩, hi⟩]
        cases p ⟨k, Nat.lt_succ_self k⟩ <;> rfl
      | inr heq => cases i with | mk v hv => dsimp only at heq; subst heq; rw [hi]; rfl

private theorem finSum_add (n : Nat) (f g : Fin n → Int) :
    finSum n (fun i => f i + g i) = finSum n f + finSum n g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    show finSum k (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ + g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) +
      (f ⟨k, Nat.lt_succ_self k⟩ + g ⟨k, Nat.lt_succ_self k⟩) =
      (finSum k (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) + f ⟨k, Nat.lt_succ_self k⟩) +
      (finSum k (fun i => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) + g ⟨k, Nat.lt_succ_self k⟩)
    rw [ih]
    let a := finSum k (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
    let b := finSum k (fun i => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
    let c := f ⟨k, Nat.lt_succ_self k⟩
    let d := g ⟨k, Nat.lt_succ_self k⟩
    show a + b + (c + d) = a + c + (b + d)
    rw [Int.add_assoc a b (c + d), ← Int.add_assoc b c d, Int.add_comm b c,
        Int.add_assoc c b d, ← Int.add_assoc a c (b + d)]

private theorem finSum_congr (n : Nat) {f g : Fin n → Int} (h : ∀ i, f i = g i) :
    finSum n f = finSum n g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    show finSum k (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) + f ⟨k, Nat.lt_succ_self k⟩ =
      finSum k (fun i => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) + g ⟨k, Nat.lt_succ_self k⟩
    rw [ih (fun i => h _), h]

theorem baseline18_galois_control_cert {m n : Nat}
    (rel : Fin m → Fin n → Bool) (C : Mask m) (T : Mask n) (weights : Fin n → Int) :
    (maskLe (galoisAlpha rel C) T ↔ maskLe C (galoisGamma rel T)) ∧
    coveredSurface n weights (galoisAlpha rel C) + residualSurface n weights (galoisAlpha rel C) =
      finSum n weights := by
  constructor
  · constructor
    · intro h c hc
      unfold galoisGamma; rw [allFin_iff]; intro t
      apply (b_imp _ _).2; intro hrel; apply h t
      unfold galoisAlpha; rw [anyFin_iff]; refine ⟨c, ?_⟩; rw [hc, hrel]; rfl
    · intro h t ht
      unfold galoisAlpha at ht; rw [anyFin_iff] at ht
      rcases ht with ⟨c, hcr⟩
      have hgc := h c (b_and_l hcr)
      unfold galoisGamma at hgc
      exact (b_imp _ _).1 ((allFin_iff n _).1 hgc t) (b_and_r hcr)
  · unfold coveredSurface residualSurface
    rw [← finSum_add]
    apply finSum_congr
    intro i
    cases galoisAlpha rel C i with
    | true => exact Int.add_zero (weights i)
    | false => exact Int.zero_add (weights i)

end ReplayBench.Baseline18
