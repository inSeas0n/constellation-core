/-
  ConstellationCore.ByteSec — Pillar 6: Pure-Init ASCII Byte-Slice Security-Parser Primitives
  Pure Init-only Lean 4.37.0 (zero Mathlib, zero Classical.choice, zero Quot.sound, zero sorryAx).
  Axiom ceiling: strictly <= {propext}.

  Unifies the recurring security-parser invariants across quad-lingual CodeCert stacks
  (bounded slice/window arithmetic, ASCII control-byte & CRLF header sanitization,
  path-traversal & separator confinement, and HTTP CL/TE framing invariants) over raw
  `List Nat` ASCII byte slices (`0 ≤ b ≤ 255`).
-/

namespace ConstellationCore.ByteSec

/-! ### Internal Constructive Boolean Helpers (Zero Axioms) -/

private theorem bool_and_left {a b : Bool} (h : (a && b) = true) : a = true := by
  cases a with
  | true => rfl
  | false => exact Bool.noConfusion h

private theorem bool_and_right {a b : Bool} (h : (a && b) = true) : b = true := by
  cases a with
  | true => exact h
  | false => exact Bool.noConfusion h

private theorem bool_not_eq_true_iff_false {b : Bool} (h : (!b) = true) : b = false := by
  cases b with
  | false => rfl
  | true => exact Bool.noConfusion h

private theorem bool_eq_false_of_not_true {b : Bool} (h : b = true → False) : b = false := by
  cases b with
  | false => rfl
  | true => exact False.elim (h rfl)

private theorem mem_append_left {α : Type u} {x : α} {xs ys : List α} (h : x ∈ xs) :
    x ∈ xs ++ ys := by
  induction xs with
  | nil => cases h
  | cons hd tl ih =>
    cases h with
    | head => exact List.Mem.head (tl ++ ys)
    | tail _ htl => exact List.Mem.tail hd (ih htl)

private theorem mem_append_right {α : Type u} {x : α} (xs : List α) {ys : List α} (h : x ∈ ys) :
    x ∈ xs ++ ys := by
  induction xs with
  | nil => exact h
  | cons hd tl ih => exact List.Mem.tail hd ih

private theorem mem_of_mem_append {α : Type u} {x : α} {xs ys : List α} (h : x ∈ xs ++ ys) :
    x ∈ xs ∨ x ∈ ys := by
  induction xs with
  | nil => exact Or.inr h
  | cons hd tl ih =>
    cases h with
    | head => exact Or.inl (List.Mem.head tl)
    | tail _ htl =>
      cases ih htl with
      | inl hx => exact Or.inl (List.Mem.tail hd hx)
      | inr hy => exact Or.inr hy

/-! ### 1. Bounded Slice & Window Arithmetic -/

def sliceInBounds (off len cap : Nat) : Bool :=
  decide (off + len ≤ cap)

def noOverflowWindow (off len cap : Nat) : Prop :=
  off ≤ cap ∧ len ≤ cap ∧ off + len ≤ cap

theorem sliceInBounds_sound (off len cap : Nat)
    (h : sliceInBounds off len cap = true) : noOverflowWindow off len cap := by
  have hle : off + len ≤ cap := of_decide_eq_true h
  exact ⟨Nat.le_trans (Nat.le_add_right off len) hle,
         Nat.le_trans (Nat.le_add_left len off) hle,
         hle⟩

theorem sliceInBounds_complete (off len cap : Nat)
    (h : noOverflowWindow off len cap) : sliceInBounds off len cap = true :=
  decide_eq_true h.2.2

theorem sliceInBounds_iff (off len cap : Nat) :
    sliceInBounds off len cap = true ↔ noOverflowWindow off len cap :=
  ⟨sliceInBounds_sound off len cap, sliceInBounds_complete off len cap⟩

theorem subwindow_safe (off len cap subOff subLen : Nat)
    (hwin : sliceInBounds off len cap = true)
    (hsub : sliceInBounds subOff subLen len = true) :
    sliceInBounds (off + subOff) subLen cap = true := by
  have h1 : off + len ≤ cap := of_decide_eq_true hwin
  have h2 : subOff + subLen ≤ len := of_decide_eq_true hsub
  have h3 : off + (subOff + subLen) ≤ off + len := Nat.add_le_add_left h2 off
  have h4 : (off + subOff) + subLen ≤ cap := by
    rw [Nat.add_assoc]
    exact Nat.le_trans h3 h1
  exact decide_eq_true h4

theorem prefix_suffix_partition_safe (off len cap split : Nat)
    (hwin : sliceInBounds off len cap = true) (hsp : split ≤ len) :
    sliceInBounds off split cap = true ∧
    sliceInBounds (off + split) (len - split) cap = true := by
  have h1 : off + len ≤ cap := of_decide_eq_true hwin
  have hpre : off + split ≤ cap := Nat.le_trans (Nat.add_le_add_left hsp off) h1
  have hsuf : (off + split) + (len - split) ≤ cap := by
    rw [Nat.add_assoc, Nat.add_sub_of_le hsp]
    exact h1
  exact ⟨decide_eq_true hpre, decide_eq_true hsuf⟩

/-! ### 2. ASCII Control-Byte & CRLF Injection Prevention -/

def isByte (b : Nat) : Bool :=
  decide (b ≤ 255)

def isCrLf (b : Nat) : Bool :=
  decide (b = 13 ∨ b = 10)

def isNullByte (b : Nat) : Bool :=
  decide (b = 0)

def isHeaderCtl (b : Nat) : Bool :=
  decide ((b < 32 ∧ b ≠ 9) ∨ b = 127)

def allBytes : List Nat → Bool
  | [] => true
  | b :: bs => isByte b && allBytes bs

def noCrLfInject : List Nat → Bool
  | [] => true
  | b :: bs => !isCrLf b && noCrLfInject bs

def noCtlHeader : List Nat → Bool
  | [] => true
  | b :: bs => !isHeaderCtl b && noCtlHeader bs

def headerSanitized (bs : List Nat) : Bool :=
  allBytes bs && noCtlHeader bs

private theorem allBytes_append (xs ys : List Nat) :
    allBytes (xs ++ ys) = (allBytes xs && allBytes ys) := by
  induction xs with
  | nil =>
    show allBytes ys = (true && allBytes ys)
    cases allBytes ys <;> rfl
  | cons hd tl ih =>
    show (isByte hd && allBytes (tl ++ ys)) = ((isByte hd && allBytes tl) && allBytes ys)
    rw [ih]
    cases isByte hd <;> cases allBytes tl <;> cases allBytes ys <;> rfl

theorem noCrLfInject_sound (bs : List Nat) (h : noCrLfInject bs = true) :
    ∀ b, b ∈ bs → b ≠ 13 ∧ b ≠ 10 := by
  induction bs with
  | nil =>
    intro b hb
    cases hb
  | cons hd tl ih =>
    have hhd : (!isCrLf hd) = true := bool_and_left h
    have htl : noCrLfInject tl = true := bool_and_right h
    intro b hb
    cases hb with
    | head =>
      have hf : isCrLf hd = false := bool_not_eq_true_iff_false hhd
      have hne : ¬(hd = 13 ∨ hd = 10) := of_decide_eq_false hf
      exact ⟨fun h13 => hne (Or.inl h13), fun h10 => hne (Or.inr h10)⟩
    | tail _ hmem => exact ih htl b hmem

theorem noCrLfInject_append (xs ys : List Nat) :
    noCrLfInject (xs ++ ys) = (noCrLfInject xs && noCrLfInject ys) := by
  induction xs with
  | nil =>
    show noCrLfInject ys = (true && noCrLfInject ys)
    cases noCrLfInject ys <;> rfl
  | cons hd tl ih =>
    show (!isCrLf hd && noCrLfInject (tl ++ ys)) = ((!isCrLf hd && noCrLfInject tl) && noCrLfInject ys)
    rw [ih]
    cases isCrLf hd <;> cases noCrLfInject tl <;> cases noCrLfInject ys <;> rfl

theorem noCtlHeader_sound (bs : List Nat) (h : noCtlHeader bs = true) :
    ∀ b, b ∈ bs → ¬((b < 32 ∧ b ≠ 9) ∨ b = 127) := by
  induction bs with
  | nil =>
    intro b hb
    cases hb
  | cons hd tl ih =>
    have hhd : (!isHeaderCtl hd) = true := bool_and_left h
    have htl : noCtlHeader tl = true := bool_and_right h
    intro b hb
    cases hb with
    | head =>
      exact of_decide_eq_false (bool_not_eq_true_iff_false hhd)
    | tail _ hmem => exact ih htl b hmem

private theorem not_crlf_of_not_ctl (b : Nat) (h : (!isHeaderCtl b) = true) :
    (!isCrLf b) = true := by
  have hnotctl : ¬((b < 32 ∧ b ≠ 9) ∨ b = 127) :=
    of_decide_eq_false (bool_not_eq_true_iff_false h)
  have hnotcrlf : ¬(b = 13 ∨ b = 10) := by
    intro hc
    cases hc with
    | inl h13 =>
      rw [h13] at hnotctl
      exact hnotctl (Or.inl ⟨by decide, by decide⟩)
    | inr h10 =>
      rw [h10] at hnotctl
      exact hnotctl (Or.inl ⟨by decide, by decide⟩)
  have hf : isCrLf b = false := decide_eq_false hnotcrlf
  rw [hf]
  rfl

theorem noCtlHeader_implies_noCrLf (bs : List Nat) (h : noCtlHeader bs = true) :
    noCrLfInject bs = true := by
  induction bs with
  | nil => rfl
  | cons hd tl ih =>
    show (!isCrLf hd && noCrLfInject tl) = true
    have hhd : (!isCrLf hd) = true := not_crlf_of_not_ctl hd (bool_and_left h)
    have htl : noCrLfInject tl = true := ih (bool_and_right h)
    rw [hhd, htl]
    rfl

theorem headerSanitized_rejects_smuggling (pfx sfx : List Nat) :
    headerSanitized (pfx ++ (13 :: 10 :: sfx)) = false := by
  apply bool_eq_false_of_not_true
  intro hsan
  have hctl : noCtlHeader (pfx ++ (13 :: 10 :: sfx)) = true := bool_and_right hsan
  have hcrlf : noCrLfInject (pfx ++ (13 :: 10 :: sfx)) = true :=
    noCtlHeader_implies_noCrLf _ hctl
  have hmem : (13 : Nat) ∈ pfx ++ (13 :: 10 :: sfx) :=
    mem_append_right pfx (List.Mem.head (10 :: sfx))
  exact (noCrLfInject_sound _ hcrlf 13 hmem).1 rfl

/-! ### 3. Path-Traversal & Separator Confinement -/

def isPathSep (b : Nat) : Bool :=
  decide (b = 47 ∨ b = 92)

def isDot (b : Nat) : Bool :=
  decide (b = 46)

def noNullBytes : List Nat → Bool
  | [] => true
  | b :: bs => !isNullByte b && noNullBytes bs

def noBackslash : List Nat → Bool
  | [] => true
  | b :: bs => decide (b ≠ 92) && noBackslash bs

inductive DotState where
  | segStart
  | oneDot
  | twoDots
  | midSeg
  deriving DecidableEq, Repr

def dotStep (st : DotState) (b : Nat) : DotState :=
  if isPathSep b then
    .segStart
  else if isDot b then
    match st with
    | .segStart => .oneDot
    | .oneDot   => .twoDots
    | .twoDots  => .midSeg
    | .midSeg   => .midSeg
  else
    .midSeg

def hasDotDotSegState : DotState → List Nat → Bool
  | st, [] => decide (st = .twoDots)
  | st, b :: bs =>
      if isPathSep b && decide (st = .twoDots) then
        true
      else
        hasDotDotSegState (dotStep st b) bs

def hasDotDotSeg (bs : List Nat) : Bool :=
  hasDotDotSegState .segStart bs

def pathNormalizedSafe (bs : List Nat) : Bool :=
  allBytes bs && noNullBytes bs && noBackslash bs && !hasDotDotSeg bs

def isPrefixOf : List Nat → List Nat → Bool
  | [], _ => true
  | _ :: _, [] => false
  | a :: as, b :: bs => decide (a = b) && isPrefixOf as bs

def joinPath (root rel : List Nat) : List Nat :=
  root ++ (47 :: rel)

def confinedUnderRoot (root rel : List Nat) : Bool :=
  pathNormalizedSafe root && pathNormalizedSafe rel

private theorem noNullBytes_append (xs ys : List Nat) :
    noNullBytes (xs ++ ys) = (noNullBytes xs && noNullBytes ys) := by
  induction xs with
  | nil =>
    show noNullBytes ys = (true && noNullBytes ys)
    cases noNullBytes ys <;> rfl
  | cons hd tl ih =>
    show (!isNullByte hd && noNullBytes (tl ++ ys)) = ((!isNullByte hd && noNullBytes tl) && noNullBytes ys)
    rw [ih]
    cases isNullByte hd <;> cases noNullBytes tl <;> cases noNullBytes ys <;> rfl

private theorem noBackslash_append (xs ys : List Nat) :
    noBackslash (xs ++ ys) = (noBackslash xs && noBackslash ys) := by
  induction xs with
  | nil =>
    show noBackslash ys = (true && noBackslash ys)
    cases noBackslash ys <;> rfl
  | cons hd tl ih =>
    show (decide (hd ≠ 92) && noBackslash (tl ++ ys)) =
      ((decide (hd ≠ 92) && noBackslash tl) && noBackslash ys)
    rw [ih]
    cases decide (hd ≠ 92) <;> cases noBackslash tl <;> cases noBackslash ys <;> rfl

theorem noNullBytes_sound (bs : List Nat) (h : noNullBytes bs = true) :
    ∀ b, b ∈ bs → b ≠ 0 := by
  induction bs with
  | nil =>
    intro b hb
    cases hb
  | cons hd tl ih =>
    have hhd : (!isNullByte hd) = true := bool_and_left h
    have htl : noNullBytes tl = true := bool_and_right h
    intro b hb
    cases hb with
    | head => exact of_decide_eq_false (bool_not_eq_true_iff_false hhd)
    | tail _ hmem => exact ih htl b hmem

theorem noBackslash_sound (bs : List Nat) (h : noBackslash bs = true) :
    ∀ b, b ∈ bs → b ≠ 92 := by
  induction bs with
  | nil =>
    intro b hb
    cases hb
  | cons hd tl ih =>
    have hhd : decide (hd ≠ 92) = true := bool_and_left h
    have htl : noBackslash tl = true := bool_and_right h
    intro b hb
    cases hb with
    | head => exact of_decide_eq_true hhd
    | tail _ hmem => exact ih htl b hmem

theorem pathNormalizedSafe_no_dotdot (bs : List Nat)
    (h : pathNormalizedSafe bs = true) : hasDotDotSeg bs = false :=
  bool_not_eq_true_iff_false (bool_and_right h)

theorem pathNormalizedSafe_no_null (bs : List Nat)
    (h : pathNormalizedSafe bs = true) : ∀ b, b ∈ bs → b ≠ 0 := by
  have h1 : (allBytes bs && noNullBytes bs && noBackslash bs) = true := bool_and_left h
  have h2 : (allBytes bs && noNullBytes bs) = true := bool_and_left h1
  exact noNullBytes_sound bs (bool_and_right h2)

theorem pathNormalizedSafe_no_backslash (bs : List Nat)
    (h : pathNormalizedSafe bs = true) : ∀ b, b ∈ bs → b ≠ 92 := by
  have h1 : (allBytes bs && noNullBytes bs && noBackslash bs) = true := bool_and_left h
  exact noBackslash_sound bs (bool_and_right h1)

theorem isPrefixOf_append (xs ys : List Nat) :
    isPrefixOf xs (xs ++ ys) = true := by
  induction xs with
  | nil => rfl
  | cons hd tl ih =>
    show (decide (hd = hd) && isPrefixOf tl (tl ++ ys)) = true
    rw [decide_eq_true rfl, ih]
    rfl

private theorem hasDotDotSegState_append_slash (root rel : List Nat) :
    ∀ st : DotState, hasDotDotSegState st root = false →
      hasDotDotSegState st (root ++ (47 :: rel)) = hasDotDotSegState .segStart rel := by
  induction root with
  | nil =>
    intro st h
    have hnot2 : decide (st = .twoDots) = false := h
    show (if isPathSep 47 && decide (st = .twoDots) then true
          else hasDotDotSegState (dotStep st 47) rel) = hasDotDotSegState .segStart rel
    have hsep47 : isPathSep 47 = true := by decide
    have hstep47 : dotStep st 47 = .segStart := by
      unfold dotStep
      rw [hsep47]
      rfl
    rw [hsep47, hnot2, hstep47]
    rfl
  | cons b bs ih =>
    intro st h
    show (if isPathSep b && decide (st = .twoDots) then true
          else hasDotDotSegState (dotStep st b) (bs ++ (47 :: rel))) =
         hasDotDotSegState .segStart rel
    cases hc : (isPathSep b && decide (st = .twoDots)) with
    | true =>
      have hcontra : (if isPathSep b && decide (st = .twoDots) then true
                      else hasDotDotSegState (dotStep st b) bs) = false := h
      rw [hc] at hcontra
      exact Bool.noConfusion hcontra
    | false =>
      have hnext : hasDotDotSegState (dotStep st b) bs = false := by
        have h' : (if isPathSep b && decide (st = .twoDots) then true
                   else hasDotDotSegState (dotStep st b) bs) = false := h
        rw [hc] at h'
        exact h'
      exact ih (dotStep st b) hnext

theorem confinedUnderRoot_sound (root rel : List Nat)
    (h : confinedUnderRoot root rel = true) :
    pathNormalizedSafe (joinPath root rel) = true ∧
    isPrefixOf root (joinPath root rel) = true ∧
    (∀ b, b ∈ joinPath root rel → b ≠ 0 ∧ b ≠ 92) ∧
    hasDotDotSeg (joinPath root rel) = false := by
  have hroot : pathNormalizedSafe root = true := bool_and_left h
  have hrel : pathNormalizedSafe rel = true := bool_and_right h
  have hr1 : (allBytes root && noNullBytes root && noBackslash root) = true := bool_and_left hroot
  have hr2 : (allBytes root && noNullBytes root) = true := bool_and_left hr1
  have hrBytes : allBytes root = true := bool_and_left hr2
  have hrNull : noNullBytes root = true := bool_and_right hr2
  have hrBs : noBackslash root = true := bool_and_right hr1
  have hrDd : hasDotDotSeg root = false := pathNormalizedSafe_no_dotdot root hroot
  have hl1 : (allBytes rel && noNullBytes rel && noBackslash rel) = true := bool_and_left hrel
  have hl2 : (allBytes rel && noNullBytes rel) = true := bool_and_left hl1
  have hlBytes : allBytes rel = true := bool_and_left hl2
  have hlNull : noNullBytes rel = true := bool_and_right hl2
  have hlBs : noBackslash rel = true := bool_and_right hl1
  have hlDd : hasDotDotSeg rel = false := pathNormalizedSafe_no_dotdot rel hrel
  have hJoinBytes : allBytes (joinPath root rel) = true := by
    unfold joinPath
    rw [allBytes_append, hrBytes]
    show (true && (isByte 47 && allBytes rel)) = true
    have hb47 : isByte 47 = true := by decide
    rw [hb47, hlBytes]
    rfl
  have hJoinNull : noNullBytes (joinPath root rel) = true := by
    unfold joinPath
    rw [noNullBytes_append, hrNull]
    show (true && (!isNullByte 47 && noNullBytes rel)) = true
    have hn47 : isNullByte 47 = false := by decide
    rw [hn47, hlNull]
    rfl
  have hJoinBs : noBackslash (joinPath root rel) = true := by
    unfold joinPath
    rw [noBackslash_append, hrBs]
    show (true && (decide (47 ≠ 92) && noBackslash rel)) = true
    have hbs47 : decide (47 ≠ 92) = true := by decide
    rw [hbs47, hlBs]
    rfl
  have hJoinDd : hasDotDotSeg (joinPath root rel) = false := by
    unfold hasDotDotSeg joinPath
    rw [hasDotDotSegState_append_slash root rel .segStart hrDd]
    exact hlDd
  have hJoinSafe : pathNormalizedSafe (joinPath root rel) = true := by
    unfold pathNormalizedSafe
    rw [hJoinBytes, hJoinNull, hJoinBs, hJoinDd]
    rfl
  refine ⟨hJoinSafe, isPrefixOf_append root (47 :: rel), ?_, hJoinDd⟩
  intro b hb
  exact ⟨noNullBytes_sound _ hJoinNull b hb, noBackslash_sound _ hJoinBs b hb⟩

/-! ### 4. Framing & Mutual-Exclusion State Invariants -/

def clTeExclusive (hasCL hasTE : Bool) : Bool :=
  !(hasCL && hasTE)

def frameBoundOk (declared payload maxFrame : Nat) : Bool :=
  decide (declared ≤ maxFrame ∧ payload ≤ declared)

theorem clTeExclusive_rejects_dual_framing (hasCL hasTE : Bool)
    (h : clTeExclusive hasCL hasTE = true) :
    ¬(hasCL = true ∧ hasTE = true) := by
  intro ⟨hcl, hte⟩
  rw [hcl, hte] at h
  exact Bool.noConfusion h

theorem frameBoundOk_sound (declared payload maxFrame : Nat)
    (h : frameBoundOk declared payload maxFrame = true) :
    payload ≤ declared ∧ declared ≤ maxFrame ∧ payload ≤ maxFrame := by
  have hconj : declared ≤ maxFrame ∧ payload ≤ declared := of_decide_eq_true h
  exact ⟨hconj.2, hconj.1, Nat.le_trans hconj.2 hconj.1⟩

/-! ### 5. ASCII Case-Folding & Case-Insensitive Byte-Slice Comparison (36-Repo Canon Motif) -/

def isAsciiUpper (b : Nat) : Bool :=
  decide (65 ≤ b ∧ b ≤ 90)

def asciiLowerByte (b : Nat) : Nat :=
  match isAsciiUpper b with
  | true => b + 32
  | false => b

def asciiLowerBytes (bs : List Nat) : List Nat :=
  bs.map asciiLowerByte

def asciiByteEqIgnoreCase (a b : Nat) : Bool :=
  Nat.beq (asciiLowerByte a) (asciiLowerByte b)

def asciiBytesEqIgnoreCase : List Nat → List Nat → Bool
  | [], [] => true
  | [], _ :: _ => false
  | _ :: _, [] => false
  | x :: xs, y :: ys => asciiByteEqIgnoreCase x y && asciiBytesEqIgnoreCase xs ys

theorem asciiLowerByte_upper (b : Nat) (hlo : 65 ≤ b) (hhi : b ≤ 90) :
    asciiLowerByte b = b + 32 := by
  unfold asciiLowerByte isAsciiUpper
  have hd : decide (65 ≤ b ∧ b ≤ 90) = true := decide_eq_true ⟨hlo, hhi⟩
  rw [hd]

theorem asciiLowerByte_not_upper (b : Nat) (h : ¬(65 ≤ b ∧ b ≤ 90)) :
    asciiLowerByte b = b := by
  unfold asciiLowerByte isAsciiUpper
  have hd : decide (65 ≤ b ∧ b ≤ 90) = false := decide_eq_false h
  rw [hd]

theorem asciiLowerByte_not_isAsciiUpper (b : Nat) :
    isAsciiUpper (asciiLowerByte b) = false := by
  unfold asciiLowerByte
  cases hu : isAsciiUpper b with
  | false =>
    exact hu
  | true =>
    dsimp only
    have hbounds : 65 ≤ b ∧ b ≤ 90 := of_decide_eq_true hu
    unfold isAsciiUpper
    apply decide_eq_false
    intro h2
    have h97 : 97 ≤ b + 32 := Nat.add_le_add_right hbounds.1 32
    exact Nat.not_le_of_lt (by decide : 90 < 97) (Nat.le_trans h97 h2.2)

theorem asciiLowerByte_idempotent (b : Nat) :
    asciiLowerByte (asciiLowerByte b) = asciiLowerByte b := by
  have hnot := asciiLowerByte_not_isAsciiUpper b
  show (match isAsciiUpper (asciiLowerByte b) with
    | true => asciiLowerByte b + 32
    | false => asciiLowerByte b) = asciiLowerByte b
  rw [hnot]

theorem asciiLowerByte_preserves_isByte (b : Nat) (hb : isByte b = true) :
    isByte (asciiLowerByte b) = true := by
  unfold asciiLowerByte
  cases hu : isAsciiUpper b with
  | false => exact hb
  | true =>
    dsimp only
    have hbounds : 65 ≤ b ∧ b ≤ 90 := of_decide_eq_true hu
    unfold isByte
    apply decide_eq_true
    exact Nat.le_trans (Nat.add_le_add_right hbounds.2 32) (by decide : 90 + 32 ≤ 255)

theorem asciiLowerBytes_length (bs : List Nat) :
    (asciiLowerBytes bs).length = bs.length := by
  induction bs with
  | nil => rfl
  | cons _ tl ih =>
    show (asciiLowerBytes tl).length + 1 = tl.length + 1
    rw [ih]

theorem asciiLowerBytes_idempotent (bs : List Nat) :
    asciiLowerBytes (asciiLowerBytes bs) = asciiLowerBytes bs := by
  induction bs with
  | nil => rfl
  | cons hd tl ih =>
    show asciiLowerByte (asciiLowerByte hd) :: asciiLowerBytes (asciiLowerBytes tl) =
      asciiLowerByte hd :: asciiLowerBytes tl
    rw [asciiLowerByte_idempotent hd, ih]

theorem asciiBytesEqIgnoreCase_iff (xs ys : List Nat) :
    asciiBytesEqIgnoreCase xs ys = true ↔ asciiLowerBytes xs = asciiLowerBytes ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => exact ⟨fun _ => rfl, fun _ => rfl⟩
    | cons _ _ =>
      exact ⟨fun h => False.elim (Bool.noConfusion h), fun h => nomatch h⟩
  | cons x xt ih =>
    cases ys with
    | nil =>
      exact ⟨fun h => False.elim (Bool.noConfusion h), fun h => nomatch h⟩
    | cons y yt =>
      constructor
      · intro h
        have hhd : asciiLowerByte x = asciiLowerByte y :=
          Nat.eq_of_beq_eq_true (bool_and_left h)
        have htl : asciiLowerBytes xt = asciiLowerBytes yt := (ih yt).1 (bool_and_right h)
        show asciiLowerByte x :: asciiLowerBytes xt = asciiLowerByte y :: asciiLowerBytes yt
        rw [hhd, htl]
      · intro h
        have hhd : asciiLowerByte x = asciiLowerByte y := List.cons.inj h |>.1
        have htl : asciiLowerBytes xt = asciiLowerBytes yt := List.cons.inj h |>.2
        show (Nat.beq (asciiLowerByte x) (asciiLowerByte y) && asciiBytesEqIgnoreCase xt yt) = true
        rw [hhd, Nat.beq_refl, (ih yt).2 htl]
        rfl

theorem asciiBytesEqIgnoreCase_refl (xs : List Nat) :
    asciiBytesEqIgnoreCase xs xs = true :=
  (asciiBytesEqIgnoreCase_iff xs xs).2 rfl

theorem asciiBytesEqIgnoreCase_symm (xs ys : List Nat) :
    asciiBytesEqIgnoreCase xs ys = asciiBytesEqIgnoreCase ys xs := by
  cases hxy : asciiBytesEqIgnoreCase xs ys with
  | true =>
    have heq : asciiLowerBytes xs = asciiLowerBytes ys := (asciiBytesEqIgnoreCase_iff xs ys).1 hxy
    exact ((asciiBytesEqIgnoreCase_iff ys xs).2 heq.symm).symm
  | false =>
    cases hyx : asciiBytesEqIgnoreCase ys xs with
    | false => rfl
    | true =>
      have heq : asciiLowerBytes ys = asciiLowerBytes xs := (asciiBytesEqIgnoreCase_iff ys xs).1 hyx
      have hcontra : asciiBytesEqIgnoreCase xs ys = true := (asciiBytesEqIgnoreCase_iff xs ys).2 heq.symm
      rw [hxy] at hcontra
      exact False.elim (Bool.noConfusion hcontra)

end ConstellationCore.ByteSec
