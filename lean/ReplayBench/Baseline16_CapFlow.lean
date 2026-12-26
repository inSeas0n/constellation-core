/-
  Baseline16_CapFlow — Standalone Pure-Init baseline proving the same capability lattice,
  policy monotonicity, and strict-pc trusted-trace noninterference without ConstellationCore.
-/
namespace ReplayBench.Baseline16

inductive Taint where
  | trusted
  | untrusted
  deriving DecidableEq

def taintJoin : Taint → Taint → Taint
  | .trusted, .trusted => .trusted
  | .trusted, .untrusted => .untrusted
  | .untrusted, .trusted => .untrusted
  | .untrusted, .untrusted => .untrusted

def readerInter : List Bool → List Bool → List Bool
  | [], _ => []
  | _ :: _, [] => []
  | a :: as, b :: bs => (a && b) :: readerInter as bs

def readerSubsetB : List Bool → List Bool → Bool
  | [], _ => true
  | a :: as, [] => !a && readerSubsetB as []
  | a :: as, b :: bs => (!a || b) && readerSubsetB as bs

structure Cap where
  taint : Taint
  readers : List Bool
  deriving DecidableEq

def capJoin (c1 c2 : Cap) : Cap := ⟨taintJoin c1.taint c2.taint, readerInter c1.readers c2.readers⟩

def policyAllows (c : Cap) (req : List Bool) : Bool :=
  match c.taint with
  | .trusted => readerSubsetB req c.readers
  | .untrusted => false

structure TaggedEvent (α : Type u) where
  cap : Cap
  payload : α

def filterTrustedEvents {α : Type u} : List (TaggedEvent α) → List (TaggedEvent α)
  | [] => []
  | e :: es =>
    match e.cap.taint with
    | .trusted => e :: filterTrustedEvents es
    | .untrusted => filterTrustedEvents es

def StrictPcTraceInv {α : Type u} (pc1 pc2 : Cap) (tr1 tr2 : List (TaggedEvent α)) : Prop :=
  (pc1 = pc2 ∧ tr1 = tr2) ∨
    (pc1.taint = .untrusted ∧ pc2.taint = .untrusted ∧
      filterTrustedEvents tr1 = filterTrustedEvents tr2)

private theorem b_l {a b : Bool} (h : (a && b) = true) : a = true := by
  cases a with | true => rfl | false => exact Bool.noConfusion h

private theorem b_r {a b : Bool} (h : (a && b) = true) : b = true := by
  cases a with | true => exact h | false => exact Bool.noConfusion h

private theorem subset_nil_false (xs ys : List Bool) (h : readerSubsetB xs [] = true) :
    readerSubsetB xs ys = true := by
  induction xs generalizing ys with
  | nil => rfl
  | cons a as ih =>
    cases ys with
    | nil => exact h
    | cons b bs =>
      show ((!a || b) && readerSubsetB as bs) = true
      rw [b_l h, ih bs (b_r h)]; rfl

private theorem subset_trans {a b c : List Bool}
    (hab : readerSubsetB a b = true) (hbc : readerSubsetB b c = true) :
    readerSubsetB a c = true := by
  induction a generalizing b c with
  | nil => rfl
  | cons x xs ih =>
    cases b with
    | nil => exact subset_nil_false (x :: xs) c hab
    | cons y ys =>
      cases c with
      | nil =>
        have hx : (!x) = true := by
          have h1 := b_l hab; have h2 := b_l hbc
          cases x <;> cases y <;> first | rfl | exact Bool.noConfusion h1 | exact Bool.noConfusion h2
        show (!x && readerSubsetB xs []) = true
        rw [hx, ih (b_r hab) (b_r hbc)]; rfl
      | cons z zs =>
        have hxz : (!x || z) = true := by
          have h1 := b_l hab; have h2 := b_l hbc
          cases x <;> cases y <;> cases z <;> first | rfl | exact Bool.noConfusion h1 | exact Bool.noConfusion h2
        show ((!x || z) && readerSubsetB xs zs) = true
        rw [hxz, ih (b_r hab) (b_r hbc)]; rfl

private theorem inter_sub_left (r1 r2 : List Bool) : readerSubsetB (readerInter r1 r2) r1 = true := by
  induction r1 generalizing r2 with
  | nil => rfl
  | cons a as ih =>
    cases r2 with
    | nil => rfl
    | cons b bs =>
      show ((!(a && b) || a) && readerSubsetB (readerInter as bs) as) = true
      have h : (!(a && b) || a) = true := by cases a <;> cases b <;> rfl
      rw [h, ih bs]; rfl

private theorem inter_sub_right (r1 r2 : List Bool) : readerSubsetB (readerInter r1 r2) r2 = true := by
  induction r1 generalizing r2 with
  | nil => rfl
  | cons a as ih =>
    cases r2 with
    | nil => rfl
    | cons b bs =>
      show ((!(a && b) || b) && readerSubsetB (readerInter as bs) bs) = true
      have h : (!(a && b) || b) = true := by cases a <;> cases b <;> rfl
      rw [h, ih bs]; rfl

private theorem filterTrusted_append {α : Type u} (xs ys : List (TaggedEvent α)) :
    filterTrustedEvents (xs ++ ys) = filterTrustedEvents xs ++ filterTrustedEvents ys := by
  induction xs with
  | nil => rfl
  | cons e es ih =>
    cases ht : e.cap.taint with
    | trusted =>
      show (match e.cap.taint with
        | .trusted => e :: filterTrustedEvents (es ++ ys)
        | .untrusted => filterTrustedEvents (es ++ ys)) =
        (match e.cap.taint with
          | .trusted => e :: filterTrustedEvents es
          | .untrusted => filterTrustedEvents es) ++ filterTrustedEvents ys
      rw [ht, ih]; rfl
    | untrusted =>
      show (match e.cap.taint with
        | .trusted => e :: filterTrustedEvents (es ++ ys)
        | .untrusted => filterTrustedEvents (es ++ ys)) =
        (match e.cap.taint with
          | .trusted => e :: filterTrustedEvents es
          | .untrusted => filterTrustedEvents es) ++ filterTrustedEvents ys
      rw [ht, ih]

theorem baseline16_capflow_strict_pc_cert {α : Type u}
    (pc1 pc2 c1 c2 v : Cap) (req : List Bool) (p : α)
    (tr1 tr2 : List (TaggedEvent α))
    (hallow : policyAllows (capJoin c1 c2) req = true)
    (hinv : StrictPcTraceInv pc1 pc2 tr1 tr2)
    (hpc1 : pc1.taint = .untrusted) :
    policyAllows c1 req = true ∧
    policyAllows c2 req = true ∧
    filterTrustedEvents (tr1 ++ [⟨capJoin pc1 v, p⟩]) = filterTrustedEvents tr2 := by
  have ⟨h1, h2⟩ : policyAllows c1 req = true ∧ policyAllows c2 req = true := by
    cases ht1 : c1.taint with
    | untrusted =>
      unfold policyAllows capJoin at hallow
      rw [ht1] at hallow
      cases ht2 : c2.taint <;> rw [ht2] at hallow <;> exact False.elim (Bool.noConfusion hallow)
    | trusted =>
      cases ht2 : c2.taint with
      | untrusted =>
        unfold policyAllows capJoin at hallow
        rw [ht1, ht2] at hallow
        exact False.elim (Bool.noConfusion hallow)
      | trusted =>
        unfold policyAllows capJoin at hallow
        rw [ht1, ht2] at hallow
        constructor
        · unfold policyAllows; rw [ht1]; exact subset_trans hallow (inter_sub_left c1.readers c2.readers)
        · unfold policyAllows; rw [ht2]; exact subset_trans hallow (inter_sub_right c1.readers c2.readers)
  have he : (capJoin pc1 v).taint = .untrusted := by
    show taintJoin pc1.taint v.taint = .untrusted
    rw [hpc1]; cases v.taint <;> rfl
  have htr : filterTrustedEvents (tr1 ++ [⟨capJoin pc1 v, p⟩]) = filterTrustedEvents tr1 := by
    rw [filterTrusted_append]
    have hs : filterTrustedEvents ([TaggedEvent.mk (capJoin pc1 v) p]) = [] := by
      show (match (capJoin pc1 v).taint with
        | .trusted => [TaggedEvent.mk (capJoin pc1 v) p]
        | .untrusted => []) = []
      rw [he]
    rw [hs, List.append_nil]
  refine ⟨h1, h2, ?_⟩
  cases hinv with
  | inl hs => rw [htr, hs.2]
  | inr hi => rw [htr, hi.2.2]

end ReplayBench.Baseline16
