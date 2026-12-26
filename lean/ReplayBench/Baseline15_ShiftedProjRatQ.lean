/-
  Baseline15_ShiftedProjRatQ — Inline Pure-Init baseline proving the same ShiftedProj,
  RatQ congruence/positivity, and JSON array escape safety theorem without ConstellationCore.
-/

namespace ReplayBench.Baseline15

structure BRat where
  num : Int
  den : Nat
  den_pos : 0 < den

def bZero : BRat := ⟨0, 1, Nat.zero_lt_one⟩
def bEqv (a b : BRat) : Prop := a.num * (b.den : Int) = b.num * (a.den : Int)
def bLe (a b : BRat) : Prop := a.num * (b.den : Int) ≤ b.num * (a.den : Int)
def bLt (a b : BRat) : Prop := a.num * (b.den : Int) < b.num * (a.den : Int)
def bMul (a b : BRat) : BRat := ⟨a.num * b.num, a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩
def bSq (a : BRat) : BRat := bMul a a

private theorem bIntSqNonneg (x : Int) : (0 : Int) ≤ x * x := by
  cases x with
  | ofNat n =>
    show (0 : Int) ≤ (n : Int) * (n : Int)
    rw [← Int.natCast_mul]
    exact Int.natCast_nonneg (n * n)
  | negSucc n =>
    have h : Int.negSucc n * Int.negSucc n = (((n + 1) * (n + 1) : Nat) : Int) := rfl
    rw [h]
    exact Int.natCast_nonneg ((n + 1) * (n + 1))

private theorem bDenPos (a : BRat) : (0 : Int) < (a.den : Int) :=
  Int.ofNat_lt.mpr a.den_pos

private theorem bLeOfMulLeft {k x y : Int} (hk : (0 : Int) < k) (h : k * x ≤ k * y) : x ≤ y :=
  Int.le_of_mul_le_mul_left h hk

private theorem bLeTrans {a b c : BRat} (hab : bLe a b) (hbc : bLe b c) : bLe a c := by
  have hb : (0 : Int) < (b.den : Int) := bDenPos b
  have h1 : a.num * (b.den : Int) * (c.den : Int) ≤ b.num * (a.den : Int) * (c.den : Int) :=
    Int.mul_le_mul_of_nonneg_right hab (Int.le_of_lt (bDenPos c))
  have h2 : b.num * (c.den : Int) * (a.den : Int) ≤ c.num * (b.den : Int) * (a.den : Int) :=
    Int.mul_le_mul_of_nonneg_right hbc (Int.le_of_lt (bDenPos a))
  have hmid : b.num * (a.den : Int) * (c.den : Int) = b.num * (c.den : Int) * (a.den : Int) := by
    rw [Int.mul_assoc, Int.mul_comm (a.den : Int) (c.den : Int), ← Int.mul_assoc]
  have h3 : a.num * (b.den : Int) * (c.den : Int) ≤ c.num * (b.den : Int) * (a.den : Int) :=
    Int.le_trans h1 (hmid ▸ h2)
  have hl : (b.den : Int) * (a.num * (c.den : Int)) = a.num * (b.den : Int) * (c.den : Int) := by
    rw [Int.mul_left_comm, ← Int.mul_assoc]
  have hr : (b.den : Int) * (c.num * (a.den : Int)) = c.num * (b.den : Int) * (a.den : Int) := by
    rw [Int.mul_left_comm, ← Int.mul_assoc]
  exact bLeOfMulLeft hb (hl.symm ▸ hr.symm ▸ h3)

private theorem bMulEqvMul {a b c d : BRat} (hab : bEqv a b) (hcd : bEqv c d) :
    bEqv (bMul a c) (bMul b d) := by
  show (a.num * c.num) * ((b.den * d.den : Nat) : Int) =
       (b.num * d.num) * ((a.den * c.den : Nat) : Int)
  rw [Int.natCast_mul, Int.natCast_mul]
  calc
    a.num * c.num * ((b.den : Int) * (d.den : Int))
        = (a.num * (b.den : Int)) * (c.num * (d.den : Int)) := by
          rw [Int.mul_assoc a.num c.num, Int.mul_left_comm c.num (b.den : Int), ← Int.mul_assoc]
    _ = (b.num * (a.den : Int)) * (d.num * (c.den : Int)) := by rw [hab, hcd]
    _ = b.num * d.num * ((a.den : Int) * (c.den : Int)) := by
          rw [Int.mul_assoc b.num (a.den : Int), Int.mul_left_comm (a.den : Int) d.num, ← Int.mul_assoc]

private theorem bLeOfEqvLeft {a b c : BRat} (hab : bEqv a b) (hac : bLe a c) : bLe b c :=
  bLeTrans (Int.le_of_eq hab.symm) hac

private theorem bMulPos {a b : BRat} (ha : bLt bZero a) (hb : bLt bZero b) : bLt bZero (bMul a b) := by
  have ha' : (0 : Int) < a.num := by
    have h : (0 : Int) * (a.den : Int) < a.num * ((1 : Nat) : Int) := ha
    rw [Int.zero_mul, Int.natCast_one, Int.mul_one] at h
    exact h
  have hb' : (0 : Int) < b.num := by
    have h : (0 : Int) * (b.den : Int) < b.num * ((1 : Nat) : Int) := hb
    rw [Int.zero_mul, Int.natCast_one, Int.mul_one] at h
    exact h
  show (0 : Int) * ((a.den * b.den : Nat) : Int) < (a.num * b.num) * ((1 : Nat) : Int)
  rw [Int.zero_mul, Int.natCast_one, Int.mul_one]
  exact Int.mul_pos ha' hb'

private theorem bSqNonneg (a : BRat) : bLe bZero (bSq a) := by
  show (0 : Int) * ((a.den * a.den : Nat) : Int) ≤ (a.num * a.num) * ((1 : Nat) : Int)
  rw [Int.zero_mul, Int.natCast_one, Int.mul_one]
  exact bIntSqNonneg a.num

structure BShiftedProj where
  shift : Nat
  coords : List Nat

def bDotShifted (si sj : Int) : List Nat → List Nat → Int
  | [], [] => 0
  | [], _ :: _ => 0
  | _ :: _, [] => 0
  | a :: as, b :: bs => ((a : Int) - si) * ((b : Int) - sj) + bDotShifted si sj as bs

def bProjDot (p q : BShiftedProj) : Int :=
  bDotShifted (p.shift : Int) (q.shift : Int) p.coords q.coords

def bCheckBound (bound : Int) (p q : BShiftedProj) : Bool :=
  decide (p.shift = q.shift) &&
    decide (p.coords.length = q.coords.length) &&
    decide (bProjDot p q ≤ bound)

def bCheckRow (p : BShiftedProj → BShiftedProj → Bool) (x : BShiftedProj) : List BShiftedProj → Bool
  | [] => true
  | y :: ys => p x y && bCheckRow p x ys

def bCheckPairs (p : BShiftedProj → BShiftedProj → Bool) : List BShiftedProj → Bool
  | [] => true
  | x :: xs => bCheckRow p x xs && bCheckPairs p xs

private theorem bAndL {a b : Bool} (h : (a && b) = true) : a = true := by
  cases a with | false => exact Bool.noConfusion h | true => rfl

private theorem bAndR {a b : Bool} (h : (a && b) = true) : b = true := by
  cases a with | false => exact Bool.noConfusion h | true => exact h

private theorem bCheckRowSound (p : BShiftedProj → BShiftedProj → Bool) (x : BShiftedProj) :
    ∀ (ys : List BShiftedProj), bCheckRow p x ys = true →
      ∀ (j : Nat) (hj : j < ys.length), p x ys[j] = true
  | [], _, _, hj => False.elim (Nat.not_lt_zero _ hj)
  | _ :: _, h, 0, _ => bAndL h
  | _ :: tl, h, j + 1, hj => bCheckRowSound p x tl (bAndR h) j (Nat.lt_of_succ_lt_succ hj)

private theorem bCheckPairsSound (p : BShiftedProj → BShiftedProj → Bool) :
    ∀ (xs : List BShiftedProj), bCheckPairs p xs = true →
      ∀ (i j : Nat) (hi : i < xs.length) (hj : j < xs.length), i < j → p xs[i] xs[j] = true
  | [], _, _, _, hi, _, _ => False.elim (Nat.not_lt_zero _ hi)
  | _ :: _, _, 0, 0, _, _, hij => False.elim (Nat.lt_irrefl 0 hij)
  | _ :: tl, h, 0, j + 1, _, hj, _ =>
    bCheckRowSound p _ tl (bAndL h) j (Nat.lt_of_succ_lt_succ hj)
  | _ :: _, _, _ + 1, 0, _, _, hij => False.elim (Nat.not_lt_zero _ hij)
  | _ :: tl, h, i + 1, j + 1, hi, hj, hij =>
    bCheckPairsSound p tl (bAndR h) i j (Nat.lt_of_succ_lt_succ hi)
      (Nat.lt_of_succ_lt_succ hj) (Nat.lt_of_succ_lt_succ hij)

private theorem bDotSelfNonneg (s : Int) :
    ∀ (xs : List Nat), (0 : Int) ≤ bDotShifted s s xs xs
  | [] => Int.le_refl 0
  | a :: as => Int.add_nonneg (bIntSqNonneg ((a : Int) - s)) (bDotSelfNonneg s as)

def bNoRawCrLf : List Char → Bool
  | [] => true
  | c :: cs => decide (c ≠ '\r') && decide (c ≠ '\n') && bNoRawCrLf cs

def bEscChar (c : Char) : List Char :=
  if c = '"' then ['\\', '"']
  else if c = '\\' then ['\\', '\\']
  else if c = '\n' then ['\\', 'n']
  else if c = '\r' then ['\\', 'r']
  else if c = '\t' then ['\\', 't']
  else [c]

def bEscChars : List Char → List Char
  | [] => []
  | c :: cs => bEscChar c ++ bEscChars cs

def bRowChars (i l : List Char) (e : Bool) (p : List Char) : List Char :=
  ['{', '"', 'i', 'd', '"', ':', ' ', '"'] ++ bEscChars i ++
  ['"', ',', ' ', '"', 'l', 'a', 'b', 'e', 'l', '"', ':', ' ', '"'] ++ bEscChars l ++
  ['"', ',', ' ', '"', 'e', 'x', 'p', 'e', 'c', 't', 'e', 'd', '"', ':', ' '] ++
  (if e then ['t', 'r', 'u', 'e'] else ['f', 'a', 'l', 's', 'e']) ++
  [',', ' ', '"', 'p', 'a', 'r', 'a', 'm', 's', '"', ':', ' '] ++ p ++ ['}']

def bJoinRows : List (List Char) → List Char
  | [] => []
  | r :: [] => r
  | r :: r2 :: rs => r ++ [',', ' '] ++ bJoinRows (r2 :: rs)

def bBuildRows (rows : List (List Char × List Char × Bool × List Char)) : List Char :=
  ['['] ++ bJoinRows (rows.map fun r => bRowChars r.1 r.2.1 r.2.2.1 r.2.2.2) ++ [']']

private theorem bNoRawCrLfAppend :
    ∀ (xs ys : List Char), bNoRawCrLf xs = true → bNoRawCrLf ys = true →
      bNoRawCrLf (xs ++ ys) = true
  | [], _, _, hy => hy
  | c :: cs, ys, hx, hy => by
    show (decide (c ≠ '\r') && decide (c ≠ '\n') && bNoRawCrLf (cs ++ ys)) = true
    rw [bAndL hx, bNoRawCrLfAppend cs ys (bAndR hx) hy]
    rfl

private theorem bEscCharOk (c : Char) : bNoRawCrLf (bEscChar c) = true := by
  unfold bEscChar
  split
  · rfl
  · split
    · rfl
    · split
      · rfl
      · split
        · rfl
        · split
          · rfl
          · next h5 =>
            rename_i h4 h3 h2 h1
            have _ := h5; have _ := h4; have _ := h3
            show (decide (c ≠ '\r') && decide (c ≠ '\n') && true) = true
            rw [decide_eq_true h1, decide_eq_true h2]
            rfl

private theorem bEscCharsOk : ∀ cs : List Char, bNoRawCrLf (bEscChars cs) = true
  | [] => rfl
  | c :: cs => bNoRawCrLfAppend (bEscChar c) (bEscChars cs) (bEscCharOk c) (bEscCharsOk cs)

private theorem bBoolOk (e : Bool) :
    bNoRawCrLf (if e then ['t', 'r', 'u', 'e'] else ['f', 'a', 'l', 's', 'e']) = true := by
  cases e <;> rfl

private theorem bRowOk (i l : List Char) (e : Bool) (p : List Char) (hp : bNoRawCrLf p = true) :
    bNoRawCrLf (bRowChars i l e p) = true := by
  unfold bRowChars
  exact bNoRawCrLfAppend _ _
    (bNoRawCrLfAppend _ _
      (bNoRawCrLfAppend _ _
        (bNoRawCrLfAppend _ _
          (bNoRawCrLfAppend _ _
            (bNoRawCrLfAppend _ _
              (bNoRawCrLfAppend _ _
                (bNoRawCrLfAppend _ _ rfl (bEscCharsOk i)) rfl)
              (bEscCharsOk l)) rfl)
          (bBoolOk e)) rfl)
      hp)
    rfl

private theorem bJoinOk :
    ∀ rs : List (List Char), (∀ r, r ∈ rs → bNoRawCrLf r = true) →
      bNoRawCrLf (bJoinRows rs) = true
  | [], _ => rfl
  | r :: [], hr => hr r (List.Mem.head [])
  | r :: r2 :: rs, hr => by
    show bNoRawCrLf (r ++ [',', ' '] ++ bJoinRows (r2 :: rs)) = true
    exact bNoRawCrLfAppend _ _
      (bNoRawCrLfAppend _ _ (hr r (List.Mem.head _)) rfl)
      (bJoinOk (r2 :: rs) (fun x hx => hr x (List.Mem.tail _ hx)))

private theorem bMapOk :
    ∀ rows : List (List Char × List Char × Bool × List Char),
      (∀ r, r ∈ rows → bNoRawCrLf r.2.2.2 = true) →
      ∀ s, s ∈ rows.map (fun r => bRowChars r.1 r.2.1 r.2.2.1 r.2.2.2) → bNoRawCrLf s = true
  | [], _, _, hs => by cases hs
  | r :: rs, hr, s, hs => by
    cases hs with
    | head => exact bRowOk r.1 r.2.1 r.2.2.1 r.2.2.2 (hr r (List.Mem.head _))
    | tail _ hm => exact bMapOk rs (fun x hx => hr x (List.Mem.tail _ hx)) s hm

theorem baseline15_shifted_proj_and_ratq_cert
    (ps : List BShiftedProj) (bound : Int) (p : BShiftedProj)
    (hPairs : bCheckPairs (bCheckBound bound) ps = true)
    (a b c d : BRat) (hab : bEqv a b) (hcd : bEqv c d)
    (ha : bLt bZero a) (hc : bLt bZero c) (hac : bLe a c)
    (rows : List (List Char × List Char × Bool × List Char))
    (hRows : ∀ r, r ∈ rows → bNoRawCrLf r.2.2.2 = true) :
    (∀ (i j : Nat) (hi : i < ps.length) (hj : j < ps.length),
      i < j → ps[i].shift = ps[j].shift ∧
        ps[i].coords.length = ps[j].coords.length ∧
        bProjDot ps[i] ps[j] ≤ bound) ∧
    (0 : Int) ≤ bProjDot p p ∧
    bEqv (bMul a c) (bMul b d) ∧
    bLe b c ∧
    bLt bZero (bMul a c) ∧
    bLe bZero (bSq a) ∧
    bNoRawCrLf (bBuildRows rows) = true :=
  ⟨fun i j hi hj hij =>
     let h := bCheckPairsSound (bCheckBound bound) ps hPairs i j hi hj hij
     ⟨of_decide_eq_true (bAndL (bAndL h)),
      of_decide_eq_true (bAndR (bAndL h)),
      of_decide_eq_true (bAndR h)⟩,
   bDotSelfNonneg (p.shift : Int) p.coords,
   bMulEqvMul hab hcd,
   bLeOfEqvLeft hab hac,
   bMulPos ha hc,
   bSqNonneg a,
   bNoRawCrLfAppend _ _ (bNoRawCrLfAppend _ _ rfl (bJoinOk _ (bMapOk rows hRows))) rfl⟩

end ReplayBench.Baseline15
