/-
  ReplayBench 14 (Inline Pure-Init Baseline WITHOUT ConstellationCore):
  Re-implements RatQ arithmetic, equivalence/distributivity, half/convex e-value bound,
  Fin/List sums with cardinality upper bounds, JSON-safe byte predicate & soundness,
  and SHA-256 64-byte block-alignment padding completely inline.
-/
namespace ReplayBench.Baseline14

private structure Q where
  num : Int
  den : Nat
  den_pos : 0 < den

private def qAdd (a b : Q) : Q :=
  ⟨a.num * (b.den : Int) + b.num * (a.den : Int), a.den * b.den,
    Nat.mul_pos a.den_pos b.den_pos⟩

private def qMul (a b : Q) : Q :=
  ⟨a.num * b.num, a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩

private def qHalf (a : Q) : Q :=
  ⟨a.num, 2 * a.den, Nat.mul_pos (by decide) a.den_pos⟩

private def qEquiv (a b : Q) : Prop :=
  a.num * (b.den : Int) = b.num * (a.den : Int)

private def qLe (a b : Q) : Prop :=
  a.num * (b.den : Int) ≤ b.num * (a.den : Int)

private theorem int_mul4_b (a b c d : Int) :
    (a * b) * (c * d) = (a * c) * (b * d) := by
  rw [Int.mul_assoc a b (c * d), Int.mul_left_comm b c d, ← Int.mul_assoc]

private theorem int_mul_le_right_b {x y z : Int} (h : x ≤ y) (hz : (0 : Int) ≤ z) :
    x * z ≤ y * z :=
  Int.mul_le_mul_of_nonneg_right h hz

private theorem int_mul_le_left_b {x y z : Int} (h : x ≤ y) (hz : (0 : Int) ≤ z) :
    z * x ≤ z * y :=
  Int.mul_le_mul_of_nonneg_left h hz

private theorem qLe_trans_b {a b c : Q} (hab : qLe a b) (hbc : qLe b c) : qLe a c := by
  have hc : (0 : Int) ≤ (c.den : Int) := Int.natCast_nonneg c.den
  have ha : (0 : Int) ≤ (a.den : Int) := Int.natCast_nonneg a.den
  have h1 := int_mul_le_right_b hab hc
  have h2 := int_mul_le_right_b hbc ha
  have s1 : a.num * (c.den : Int) * (b.den : Int) = a.num * (b.den : Int) * (c.den : Int) := by
    rw [Int.mul_assoc, Int.mul_comm (c.den : Int) (b.den : Int), ← Int.mul_assoc]
  have s2 : b.num * (a.den : Int) * (c.den : Int) = b.num * (c.den : Int) * (a.den : Int) := by
    rw [Int.mul_assoc, Int.mul_comm (a.den : Int) (c.den : Int), ← Int.mul_assoc]
  have s3 : c.num * (b.den : Int) * (a.den : Int) = c.num * (a.den : Int) * (b.den : Int) := by
    rw [Int.mul_assoc, Int.mul_comm (b.den : Int) (a.den : Int), ← Int.mul_assoc]
  rw [← s1, s2] at h1
  rw [s3] at h2
  have hcomb := Int.le_trans h1 h2
  have hbpos : (0 : Int) < (b.den : Int) := Int.ofNat_lt.mpr b.den_pos
  exact Int.le_of_mul_le_mul_right hcomb hbpos

private theorem qAdd_le_add_b {a b c d : Q} (hab : qLe a b) (hcd : qLe c d) :
    qLe (qAdd a c) (qAdd b d) := by
  show (a.num * (c.den : Int) + c.num * (a.den : Int)) * ((b.den * d.den : Nat) : Int) ≤
       (b.num * (d.den : Int) + d.num * (b.den : Int)) * ((a.den * c.den : Nat) : Int)
  rw [Int.natCast_mul, Int.natCast_mul, Int.add_mul, Int.add_mul]
  have hcdpos : (0 : Int) ≤ (c.den : Int) * (d.den : Int) :=
    Int.mul_nonneg (Int.natCast_nonneg c.den) (Int.natCast_nonneg d.den)
  have habpos : (0 : Int) ≤ (a.den : Int) * (b.den : Int) :=
    Int.mul_nonneg (Int.natCast_nonneg a.den) (Int.natCast_nonneg b.den)
  have h1 : a.num * (c.den : Int) * ((b.den : Int) * (d.den : Int)) ≤
            b.num * (d.den : Int) * ((a.den : Int) * (c.den : Int)) := by
    have hm := int_mul_le_right_b hab hcdpos
    rw [int_mul4_b a.num (c.den : Int) (b.den : Int) (d.den : Int),
        int_mul4_b b.num (d.den : Int) (a.den : Int) (c.den : Int),
        Int.mul_comm (d.den : Int) (c.den : Int)]
    exact hm
  have h2 : c.num * (a.den : Int) * ((b.den : Int) * (d.den : Int)) ≤
            d.num * (b.den : Int) * ((a.den : Int) * (c.den : Int)) := by
    have hm := int_mul_le_right_b hcd habpos
    rw [Int.mul_comm (b.den : Int) (d.den : Int),
        int_mul4_b c.num (a.den : Int) (d.den : Int) (b.den : Int),
        Int.mul_comm (a.den : Int) (c.den : Int),
        int_mul4_b d.num (b.den : Int) (c.den : Int) (a.den : Int),
        Int.mul_comm (b.den : Int) (a.den : Int)]
    exact hm
  exact Int.add_le_add h1 h2

private theorem qHalf_le_b {a b : Q} (h : qLe a b) : qLe (qHalf a) (qHalf b) := by
  show a.num * ((2 * b.den : Nat) : Int) ≤ b.num * ((2 * a.den : Nat) : Int)
  rw [Int.natCast_mul, Int.natCast_mul, Int.mul_left_comm a.num, Int.mul_left_comm b.num]
  exact int_mul_le_left_b h (by decide : (0 : Int) ≤ (2 : Nat))

private theorem qHalf_add_self_b (a : Q) : qLe (qHalf (qAdd a a)) a := by
  show (a.num * (a.den : Int) + a.num * (a.den : Int)) * (a.den : Int) ≤
       a.num * ((2 * (a.den * a.den) : Nat) : Int)
  rw [Int.natCast_mul, Int.natCast_mul]
  have h2 : a.num * (a.den : Int) + a.num * (a.den : Int) =
      ((2 : Nat) : Int) * (a.num * (a.den : Int)) := by
    show a.num * (a.den : Int) + a.num * (a.den : Int) = (1 + 1 : Int) * (a.num * (a.den : Int))
    rw [Int.add_mul, Int.one_mul]
  rw [h2, Int.mul_assoc, Int.mul_assoc a.num (a.den : Int) (a.den : Int),
      Int.mul_left_comm ((2 : Nat) : Int) a.num]
  exact Int.le_refl _

private theorem qMul_add_b (a b c : Q) : qEquiv (qMul a (qAdd b c)) (qAdd (qMul a b) (qMul a c)) := by
  show (a.num * (b.num * (c.den : Int) + c.num * (b.den : Int))) *
         (((a.den * b.den) * (a.den * c.den) : Nat) : Int) =
       ((a.num * b.num) * ((a.den * c.den : Nat) : Int) +
        (a.num * c.num) * ((a.den * b.den : Nat) : Int)) *
         ((a.den * (b.den * c.den) : Nat) : Int)
  have hnum :
      (a.num * b.num) * ((a.den * c.den : Nat) : Int) +
        (a.num * c.num) * ((a.den * b.den : Nat) : Int) =
      (a.den : Int) * (a.num * (b.num * (c.den : Int) + c.num * (b.den : Int))) := by
    rw [Int.natCast_mul, Int.natCast_mul, Int.mul_add, Int.mul_add]
    have ht1 : (a.num * b.num) * ((a.den : Int) * (c.den : Int)) =
               (a.den : Int) * (a.num * (b.num * (c.den : Int))) := by
      rw [Int.mul_assoc a.num b.num ((a.den : Int) * (c.den : Int)),
          Int.mul_left_comm b.num (a.den : Int) (c.den : Int),
          Int.mul_left_comm a.num (a.den : Int) (b.num * (c.den : Int))]
    have ht2 : (a.num * c.num) * ((a.den : Int) * (b.den : Int)) =
               (a.den : Int) * (a.num * (c.num * (b.den : Int))) := by
      rw [Int.mul_assoc a.num c.num ((a.den : Int) * (b.den : Int)),
          Int.mul_left_comm c.num (a.den : Int) (b.den : Int),
          Int.mul_left_comm a.num (a.den : Int) (c.num * (b.den : Int))]
    rw [ht1, ht2]
  have hden : (a.den * b.den) * (a.den * c.den) = a.den * (a.den * (b.den * c.den)) := by
    rw [Nat.mul_assoc a.den b.den (a.den * c.den),
        Nat.mul_left_comm b.den a.den c.den,
        Nat.mul_left_comm a.den a.den (b.den * c.den)]
  rw [hnum, hden, Int.natCast_mul, Int.mul_left_comm, ← Int.mul_assoc]

private def bFinSum : (n : Nat) → (Fin n → Int) → Int
  | 0, _ => 0
  | n + 1, f =>
    bFinSum n (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) + f ⟨n, Nat.lt_succ_self n⟩

private def bListSum : List Int → Int
  | [] => 0
  | x :: xs => x + bListSum xs

private theorem bFinSum_le_mul {n : Nat} {f : Fin n → Int} {bound : Int}
    (h : ∀ i, f i ≤ bound) : bFinSum n f ≤ bound * (n : Int) := by
  induction n with
  | zero =>
    show (0 : Int) ≤ bound * ((0 : Nat) : Int)
    rw [Int.natCast_zero, Int.mul_zero]
    exact Int.le_refl 0
  | succ n ih =>
    show bFinSum n (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) +
         f ⟨n, Nat.lt_succ_self n⟩ ≤ bound * ((n + 1 : Nat) : Int)
    rw [Int.natCast_succ, Int.mul_add, Int.mul_one]
    exact Int.add_le_add (ih (fun i => h ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩))
      (h ⟨n, Nat.lt_succ_self n⟩)

private theorem bListSum_le_mul {xs : List Int} {bound : Int}
    (h : ∀ x, x ∈ xs → x ≤ bound) : bListSum xs ≤ bound * (xs.length : Int) := by
  induction xs with
  | nil =>
    show (0 : Int) ≤ bound * ((0 : Nat) : Int)
    rw [Int.natCast_zero, Int.mul_zero]
    exact Int.le_refl 0
  | cons x xs ih =>
    show x + bListSum xs ≤ bound * ((xs.length + 1 : Nat) : Int)
    rw [Int.natCast_succ, Int.mul_add, Int.mul_one, Int.add_comm (bound * (xs.length : Int)) bound]
    exact Int.add_le_add (h x (List.Mem.head xs)) (ih (fun y hy => h y (List.Mem.tail x hy)))

private def bJsonSafe : List Nat → Bool
  | [] => true
  | b :: bs =>
    decide (32 ≤ b) && decide (b ≤ 126) && decide (b ≠ 34) && decide (b ≠ 92) && bJsonSafe bs

private theorem bJsonSafe_sound {bs : List Nat} (h : bJsonSafe bs = true) :
    ∀ b, b ∈ bs → 32 ≤ b ∧ b ≤ 126 ∧ b ≠ 34 ∧ b ≠ 92 := by
  induction bs with
  | nil => intro _ hb; cases hb
  | cons x xs ih =>
    have h1 := (Bool.and_eq_true _ _).mp h
    have h2 := (Bool.and_eq_true _ _).mp h1.1
    have h3 := (Bool.and_eq_true _ _).mp h2.1
    have h4 := (Bool.and_eq_true _ _).mp h3.1
    intro b hb
    cases hb with
    | head =>
      exact ⟨of_decide_eq_true h4.1, of_decide_eq_true h4.2,
        of_decide_eq_true h3.2, of_decide_eq_true h2.2⟩
    | tail _ hm => exact ih h1.2 b hm

private def bZeros : Nat → List Nat
  | 0 => []
  | n + 1 => 0 :: bZeros n

private theorem bZeros_len : ∀ n : Nat, (bZeros n).length = n
  | 0 => rfl
  | n + 1 => congrArg Nat.succ (bZeros_len n)

private def bUint64BE (v : Nat) : List Nat :=
  [ (v / (2 ^ 56)) % 256, (v / (2 ^ 48)) % 256, (v / (2 ^ 40)) % 256, (v / (2 ^ 32)) % 256,
    (v / (2 ^ 24)) % 256, (v / (2 ^ 16)) % 256, (v / (2 ^ 8)) % 256, v % 256 ]

private theorem bUint64BE_len (v : Nat) : (bUint64BE v).length = 8 := rfl

private def bPadSha256 (msg : List Nat) : List Nat :=
  let rem := (msg.length + 1) % 64
  let padZeros := if rem ≤ 56 then 56 - rem else 120 - rem
  msg ++ (0x80 :: (bZeros padZeros ++ bUint64BE (msg.length * 8)))

private theorem bPadSha256_mod64 (msg : List Nat) : (bPadSha256 msg).length % 64 = 0 := by
  unfold bPadSha256
  rw [List.length_append, List.length_cons, List.length_append, bZeros_len, bUint64BE_len]
  have hre : msg.length + ((if (msg.length + 1) % 64 ≤ 56 then 56 - (msg.length + 1) % 64 else 120 - (msg.length + 1) % 64) + 8 + 1) =
      (msg.length + 1) + (if (msg.length + 1) % 64 ≤ 56 then 56 - (msg.length + 1) % 64 else 120 - (msg.length + 1) % 64) + 8 := by
    rw [Nat.add_comm ((if (msg.length + 1) % 64 ≤ 56 then 56 - (msg.length + 1) % 64 else 120 - (msg.length + 1) % 64) + 8) 1,
        ← Nat.add_assoc msg.length 1, ← Nat.add_assoc]
  rw [hre]
  have hdiv : msg.length + 1 = 64 * ((msg.length + 1) / 64) + (msg.length + 1) % 64 :=
    (Nat.div_add_mod (msg.length + 1) 64).symm
  have hr : (msg.length + 1) % 64 < 64 := Nat.mod_lt _ (by decide)
  split
  · rename_i hle
    have hmul : (msg.length + 1) + (56 - (msg.length + 1) % 64) + 8 = 64 * ((msg.length + 1) / 64 + 1) := by
      calc
        msg.length + 1 + (56 - (msg.length + 1) % 64) + 8
            = (64 * ((msg.length + 1) / 64) + (msg.length + 1) % 64) +
                (56 - (msg.length + 1) % 64) + 8 := by
              exact congrArg (fun x => x + (56 - (msg.length + 1) % 64) + 8) hdiv
        _ = 64 * ((msg.length + 1) / 64) +
              ((msg.length + 1) % 64 + (56 - (msg.length + 1) % 64)) + 8 := by
              rw [Nat.add_assoc (64 * ((msg.length + 1) / 64))]
        _ = 64 * ((msg.length + 1) / 64) + 56 + 8 := by rw [Nat.add_sub_of_le hle]
        _ = 64 * ((msg.length + 1) / 64) + 64 := by rw [Nat.add_assoc]
        _ = 64 * ((msg.length + 1) / 64 + 1) := (Nat.mul_succ 64 ((msg.length + 1) / 64)).symm
    rw [hmul, Nat.mul_comm 64]
    exact Nat.mul_mod_left _ 64
  · have hr120 : (msg.length + 1) % 64 ≤ 120 := Nat.le_trans (Nat.le_of_lt hr) (by decide)
    have hmul : (msg.length + 1) + (120 - (msg.length + 1) % 64) + 8 = 64 * ((msg.length + 1) / 64 + 2) := by
      calc
        msg.length + 1 + (120 - (msg.length + 1) % 64) + 8
            = (64 * ((msg.length + 1) / 64) + (msg.length + 1) % 64) +
                (120 - (msg.length + 1) % 64) + 8 := by
              exact congrArg (fun x => x + (120 - (msg.length + 1) % 64) + 8) hdiv
        _ = 64 * ((msg.length + 1) / 64) +
              ((msg.length + 1) % 64 + (120 - (msg.length + 1) % 64)) + 8 := by
              rw [Nat.add_assoc (64 * ((msg.length + 1) / 64))]
        _ = 64 * ((msg.length + 1) / 64) + 120 + 8 := by rw [Nat.add_sub_of_le hr120]
        _ = 64 * ((msg.length + 1) / 64) + 64 * 2 := by rw [Nat.add_assoc]
        _ = 64 * ((msg.length + 1) / 64 + 2) := (Nat.mul_add 64 ((msg.length + 1) / 64) 2).symm
    rw [hmul, Nat.mul_comm 64]
    exact Nat.mul_mod_left _ 64

theorem baseline_finsum_golden_cert
    (n : Nat) (f : Fin n → Int) (xs : List Int) (bound : Int)
    (a b c e1 e2 : Q) (bs msg : List Nat)
    (hf : ∀ i, f i ≤ bound)
    (hxs : ∀ x, x ∈ xs → x ≤ bound)
    (he1 : qLe e1 b) (he2 : qLe e2 b)
    (hsafe : bJsonSafe bs = true) :
    bFinSum n f ≤ bound * (n : Int) ∧
    bListSum xs ≤ bound * (xs.length : Int) ∧
    qEquiv (qMul a (qAdd b c)) (qAdd (qMul a b) (qMul a c)) ∧
    qLe (qHalf (qAdd e1 e2)) b ∧
    (∀ ch, ch ∈ bs → 32 ≤ ch ∧ ch ≤ 126 ∧ ch ≠ 34 ∧ ch ≠ 92) ∧
    (bPadSha256 msg).length % 64 = 0 :=
  ⟨bFinSum_le_mul hf,
   bListSum_le_mul hxs,
   qMul_add_b a b c,
   qLe_trans_b (qHalf_le_b (qAdd_le_add_b he1 he2)) (qHalf_add_self_b b),
   bJsonSafe_sound hsafe,
   bPadSha256_mod64 msg⟩

end ReplayBench.Baseline14
