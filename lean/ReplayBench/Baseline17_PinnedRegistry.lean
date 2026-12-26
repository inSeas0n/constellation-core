/-
  Baseline17_PinnedRegistry — Standalone Pure-Init baseline proving scoped non-shadowing
  and ASCII case-folding idempotence without ConstellationCore.
-/
namespace ReplayBench.Baseline17

structure Entry where
  scopeId : Nat
  entryId : Nat
  payload : List Nat
  tag : Nat
  deriving DecidableEq

def checkAll {α : Type u} (p : α → Bool) : List α → Bool
  | [] => true
  | x :: xs => p x && checkAll p xs

def checkAllDistinctPairs {α : Type u} (p : α → α → Bool) : List α → Bool
  | [] => true
  | x :: xs => checkAll (p x) xs && checkAllDistinctPairs p xs

def entriesDisjoint (e1 e2 : Entry) : Bool :=
  decide (e1.scopeId ≠ e2.scopeId ∨ e1.entryId ≠ e2.entryId)

def lookupScoped : List Entry → Nat → Nat → Option Entry
  | [], _, _ => none
  | e :: rest, sid, eid =>
    match Nat.beq e.scopeId sid && Nat.beq e.entryId eid with
    | true => some e
    | false => lookupScoped rest sid eid

def dispatchEntry (pinOk : Entry → Bool) (reg : List Entry) (sid eid : Nat) : Option Entry :=
  match lookupScoped reg sid eid with
  | none => none
  | some e => match pinOk e with | true => some e | false => none

def isAsciiUpper (b : Nat) : Bool := decide (65 ≤ b ∧ b ≤ 90)
def asciiLowerByte (b : Nat) : Nat := match isAsciiUpper b with | true => b + 32 | false => b
def asciiLowerBytes (bs : List Nat) : List Nat := bs.map asciiLowerByte

def asciiBytesEqIgnoreCase : List Nat → List Nat → Bool
  | [], [] => true
  | [], _ :: _ => false
  | _ :: _, [] => false
  | x :: xs, y :: ys => Nat.beq (asciiLowerByte x) (asciiLowerByte y) && asciiBytesEqIgnoreCase xs ys

private theorem bool_and_l {a b : Bool} (h : (a && b) = true) : a = true := by
  cases a with | true => rfl | false => exact Bool.noConfusion h

private theorem bool_and_r {a b : Bool} (h : (a && b) = true) : b = true := by
  cases a with | true => exact h | false => exact Bool.noConfusion h

private theorem checkAll_s {α : Type u} (p : α → Bool) (xs : List α)
    (h : checkAll p xs = true) : ∀ x, x ∈ xs → p x = true := by
  induction xs with
  | nil => intro _ hx; cases hx
  | cons hd tl ih =>
    intro x hx
    cases hx with
    | head => exact bool_and_l h
    | tail _ hm => exact ih (bool_and_r h) x hm

private theorem lower_idem (b : Nat) : asciiLowerByte (asciiLowerByte b) = asciiLowerByte b := by
  have hnot : isAsciiUpper (asciiLowerByte b) = false := by
    unfold asciiLowerByte
    cases hu : isAsciiUpper b with
    | false => exact hu
    | true =>
      dsimp only
      have hb : 65 ≤ b ∧ b ≤ 90 := of_decide_eq_true hu
      unfold isAsciiUpper; apply decide_eq_false; intro h2
      exact Nat.not_le_of_lt (by decide : 90 < 97) (Nat.le_trans (Nat.add_le_add_right hb.1 32) h2.2)
  show (match isAsciiUpper (asciiLowerByte b) with
    | true => asciiLowerByte b + 32 | false => asciiLowerByte b) = asciiLowerByte b
  rw [hnot]

private theorem ascii_eq_lower (xs : List Nat) :
    asciiBytesEqIgnoreCase xs (asciiLowerBytes xs) = true := by
  induction xs with
  | nil => rfl
  | cons hd tl ih =>
    show (Nat.beq (asciiLowerByte hd) (asciiLowerByte (asciiLowerByte hd)) &&
      asciiBytesEqIgnoreCase tl (asciiLowerBytes tl)) = true
    rw [lower_idem hd, Nat.beq_refl, ih]; rfl

theorem baseline17_pinned_registry_cert (pinOk : Entry → Bool)
    (reg : List Entry) (attacker e : Entry)
    (hall : checkAll pinOk reg = true)
    (hns : checkAllDistinctPairs entriesDisjoint reg = true)
    (hmem : e ∈ reg) (hne : attacker.scopeId ≠ e.scopeId) (hdr : List Nat) :
    dispatchEntry pinOk (attacker :: reg) e.scopeId e.entryId = some e ∧
    asciiBytesEqIgnoreCase hdr (asciiLowerBytes hdr) = true := by
  have hlu : lookupScoped reg e.scopeId e.entryId = some e := by
    induction reg with
    | nil => cases hmem
    | cons hd tl ih =>
      cases hmem with
      | head =>
        show (match Nat.beq e.scopeId e.scopeId && Nat.beq e.entryId e.entryId with
          | true => some e | false => lookupScoped tl e.scopeId e.entryId) = some e
        rw [Nat.beq_refl, Nat.beq_refl]; rfl
      | tail _ hmt =>
        have hdisj := checkAll_s (entriesDisjoint hd) tl (bool_and_l hns) e hmt
        have hdne : hd.scopeId ≠ e.scopeId ∨ hd.entryId ≠ e.entryId := of_decide_eq_true hdisj
        have hbf : (Nat.beq hd.scopeId e.scopeId && Nat.beq hd.entryId e.entryId) = false := by
          cases hb : (Nat.beq hd.scopeId e.scopeId && Nat.beq hd.entryId e.entryId) with
          | false => rfl
          | true =>
            have hs := Nat.eq_of_beq_eq_true (bool_and_l hb)
            have he := Nat.eq_of_beq_eq_true (bool_and_r hb)
            cases hdne with | inl h1 => exact False.elim (h1 hs) | inr h2 => exact False.elim (h2 he)
        show (match Nat.beq hd.scopeId e.scopeId && Nat.beq hd.entryId e.entryId with
          | true => some hd | false => lookupScoped tl e.scopeId e.entryId) = some e
        rw [hbf]
        exact ih (bool_and_r hall) (bool_and_r hns) hmt
  have hba : Nat.beq attacker.scopeId e.scopeId = false := by
    cases hb : Nat.beq attacker.scopeId e.scopeId with
    | false => rfl
    | true => exact False.elim (hne (Nat.eq_of_beq_eq_true hb))
  have hpin := checkAll_s pinOk reg hall e hmem
  refine ⟨?_, ascii_eq_lower hdr⟩
  unfold dispatchEntry
  have hcons : lookupScoped (attacker :: reg) e.scopeId e.entryId = lookupScoped reg e.scopeId e.entryId := by
    show (match Nat.beq attacker.scopeId e.scopeId && Nat.beq attacker.entryId e.entryId with
      | true => some attacker | false => lookupScoped reg e.scopeId e.entryId) = lookupScoped reg e.scopeId e.entryId
    rw [hba]; rfl
  rw [hcons, hlu]; dsimp only; rw [hpin]

end ReplayBench.Baseline17
