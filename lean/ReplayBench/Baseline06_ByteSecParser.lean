/-
  ReplayBench 06 Baseline (Inline Self-Contained Pure-Init, zero ConstellationCore import):
  Re-implements bounded slice window arithmetic, ASCII control/CRLF header sanitization,
  4-state path-traversal confinement, and HTTP CL/TE mutual-exclusion framing inline.
-/

namespace ReplayBench.Baseline06

def sliceInBounds (off len cap : Nat) : Bool := decide (off + len ≤ cap)
def isByte (b : Nat) : Bool := decide (b ≤ 255)
def isCrLf (b : Nat) : Bool := decide (b = 13 ∨ b = 10)
def isNullByte (b : Nat) : Bool := decide (b = 0)
def isHeaderCtl (b : Nat) : Bool := decide ((b < 32 ∧ b ≠ 9) ∨ b = 127)
def isPathSep (b : Nat) : Bool := decide (b = 47 ∨ b = 92)
def isDot (b : Nat) : Bool := decide (b = 46)

def allBytes : List Nat → Bool
  | [] => true
  | b :: bs => isByte b && allBytes bs

def noCrLfInject : List Nat → Bool
  | [] => true
  | b :: bs => !isCrLf b && noCrLfInject bs

def noCtlHeader : List Nat → Bool
  | [] => true
  | b :: bs => !isHeaderCtl b && noCtlHeader bs

def headerSanitized (bs : List Nat) : Bool := allBytes bs && noCtlHeader bs

def noNullBytes : List Nat → Bool
  | [] => true
  | b :: bs => !isNullByte b && noNullBytes bs

def noBackslash : List Nat → Bool
  | [] => true
  | b :: bs => decide (b ≠ 92) && noBackslash bs

inductive DotState where
  | segStart | oneDot | twoDots | midSeg
  deriving DecidableEq

def dotStep (st : DotState) (b : Nat) : DotState :=
  if isPathSep b then .segStart
  else if isDot b then
    match st with
    | .segStart => .oneDot
    | .oneDot => .twoDots
    | .twoDots => .midSeg
    | .midSeg => .midSeg
  else .midSeg

def hasDotDotSegState : DotState → List Nat → Bool
  | st, [] => decide (st = .twoDots)
  | st, b :: bs =>
      if isPathSep b && decide (st = .twoDots) then true
      else hasDotDotSegState (dotStep st b) bs

def hasDotDotSeg (bs : List Nat) : Bool := hasDotDotSegState .segStart bs
def pathNormalizedSafe (bs : List Nat) : Bool :=
  allBytes bs && noNullBytes bs && noBackslash bs && !hasDotDotSeg bs
def joinPath (root rel : List Nat) : List Nat := root ++ (47 :: rel)
def confinedUnderRoot (root rel : List Nat) : Bool :=
  pathNormalizedSafe root && pathNormalizedSafe rel
def clTeExclusive (hasCL hasTE : Bool) : Bool := !(hasCL && hasTE)

private theorem bleft {a b : Bool} (h : (a && b) = true) : a = true := by
  cases a with | true => rfl | false => exact Bool.noConfusion h

private theorem bright {a b : Bool} (h : (a && b) = true) : b = true := by
  cases a with | true => exact h | false => exact Bool.noConfusion h

private theorem bnotf {b : Bool} (h : (!b) = true) : b = false := by
  cases b with | false => rfl | true => exact Bool.noConfusion h

private theorem mem_app_r {α : Type u} {x : α} (xs : List α) {ys : List α} (h : x ∈ ys) :
    x ∈ xs ++ ys := by
  induction xs with
  | nil => exact h
  | cons hd tl ih => exact List.Mem.tail hd ih

private theorem sub_ok (off len cap subOff subLen : Nat)
    (h1 : sliceInBounds off len cap = true) (h2 : sliceInBounds subOff subLen len = true) :
    sliceInBounds (off + subOff) subLen cap = true := by
  have ha : off + len ≤ cap := of_decide_eq_true h1
  have hb : subOff + subLen ≤ len := of_decide_eq_true h2
  have hc : (off + subOff) + subLen ≤ cap := by
    rw [Nat.add_assoc]
    exact Nat.le_trans (Nat.add_le_add_left hb off) ha
  exact decide_eq_true hc

private theorem ctl_sound (bs : List Nat) (h : noCtlHeader bs = true) :
    ∀ b, b ∈ bs → ¬((b < 32 ∧ b ≠ 9) ∨ b = 127) := by
  induction bs with
  | nil => intro _ hb; cases hb
  | cons hd tl ih =>
    intro b hb
    cases hb with
    | head => exact of_decide_eq_false (bnotf (bleft h))
    | tail _ hm => exact ih (bright h) b hm

private theorem smuggle_false (pfx sfx : List Nat) :
    headerSanitized (pfx ++ (13 :: 10 :: sfx)) = false := by
  cases hs : headerSanitized (pfx ++ (13 :: 10 :: sfx)) with
  | false => rfl
  | true =>
    have hctl : noCtlHeader (pfx ++ (13 :: 10 :: sfx)) = true := bright hs
    have hmem : (13 : Nat) ∈ pfx ++ (13 :: 10 :: sfx) := mem_app_r pfx (List.Mem.head (10 :: sfx))
    exact False.elim (ctl_sound _ hctl 13 hmem (Or.inl ⟨by decide, by decide⟩))

private theorem allBytes_app (xs ys : List Nat) :
    allBytes (xs ++ ys) = (allBytes xs && allBytes ys) := by
  induction xs with
  | nil => show allBytes ys = (true && allBytes ys); cases allBytes ys <;> rfl
  | cons hd tl ih =>
    show (isByte hd && allBytes (tl ++ ys)) = ((isByte hd && allBytes tl) && allBytes ys)
    rw [ih]; cases isByte hd <;> cases allBytes tl <;> cases allBytes ys <;> rfl

private theorem noNull_app (xs ys : List Nat) :
    noNullBytes (xs ++ ys) = (noNullBytes xs && noNullBytes ys) := by
  induction xs with
  | nil => show noNullBytes ys = (true && noNullBytes ys); cases noNullBytes ys <;> rfl
  | cons hd tl ih =>
    show (!isNullByte hd && noNullBytes (tl ++ ys)) = ((!isNullByte hd && noNullBytes tl) && noNullBytes ys)
    rw [ih]; cases isNullByte hd <;> cases noNullBytes tl <;> cases noNullBytes ys <;> rfl

private theorem noBs_app (xs ys : List Nat) :
    noBackslash (xs ++ ys) = (noBackslash xs && noBackslash ys) := by
  induction xs with
  | nil => show noBackslash ys = (true && noBackslash ys); cases noBackslash ys <;> rfl
  | cons hd tl ih =>
    show (decide (hd ≠ 92) && noBackslash (tl ++ ys)) = ((decide (hd ≠ 92) && noBackslash tl) && noBackslash ys)
    rw [ih]; cases decide (hd ≠ 92) <;> cases noBackslash tl <;> cases noBackslash ys <;> rfl

private theorem dd_app_slash (root rel : List Nat) :
    ∀ st : DotState, hasDotDotSegState st root = false →
      hasDotDotSegState st (root ++ (47 :: rel)) = hasDotDotSegState .segStart rel := by
  induction root with
  | nil =>
    intro st h
    show (if isPathSep 47 && decide (st = .twoDots) then true
          else hasDotDotSegState (dotStep st 47) rel) = hasDotDotSegState .segStart rel
    have hnot2 : decide (st = .twoDots) = false := h
    have hsep : isPathSep 47 = true := by decide
    have hst : dotStep st 47 = .segStart := by unfold dotStep; rw [hsep]; rfl
    rw [hsep, hnot2, hst]; rfl
  | cons b bs ih =>
    intro st h
    show (if isPathSep b && decide (st = .twoDots) then true
          else hasDotDotSegState (dotStep st b) (bs ++ (47 :: rel))) =
         hasDotDotSegState .segStart rel
    cases hc : (isPathSep b && decide (st = .twoDots)) with
    | true =>
      have h' : (if isPathSep b && decide (st = .twoDots) then true
                 else hasDotDotSegState (dotStep st b) bs) = false := h
      rw [hc] at h'; exact Bool.noConfusion h'
    | false =>
      have h' : (if isPathSep b && decide (st = .twoDots) then true
                 else hasDotDotSegState (dotStep st b) bs) = false := h
      rw [hc] at h'; exact ih (dotStep st b) h'

private theorem join_safe (root rel : List Nat) (h : confinedUnderRoot root rel = true) :
    pathNormalizedSafe (joinPath root rel) = true := by
  have hr := bleft h; have hl := bright h
  have hr1 := bleft hr; have hr2 := bleft hr1
  have hl1 := bleft hl; have hl2 := bleft hl1
  have hb : allBytes (joinPath root rel) = true := by
    unfold joinPath; rw [allBytes_app, bleft hr2]
    show (true && (isByte 47 && allBytes rel)) = true
    have h47 : isByte 47 = true := by decide
    rw [h47, bleft hl2]; rfl
  have hn : noNullBytes (joinPath root rel) = true := by
    unfold joinPath; rw [noNull_app, bright hr2]
    show (true && (!isNullByte 47 && noNullBytes rel)) = true
    have h47 : isNullByte 47 = false := by decide
    rw [h47, bright hl2]; rfl
  have hbs : noBackslash (joinPath root rel) = true := by
    unfold joinPath; rw [noBs_app, bright hr1]
    show (true && (decide (47 ≠ 92) && noBackslash rel)) = true
    have h47 : decide (47 ≠ 92) = true := by decide
    rw [h47, bright hl1]; rfl
  have hdd : hasDotDotSeg (joinPath root rel) = false := by
    unfold hasDotDotSeg joinPath
    rw [dd_app_slash root rel .segStart (bnotf (bright hr))]
    exact bnotf (bright hl)
  unfold pathNormalizedSafe; rw [hb, hn, hbs, hdd]; rfl

theorem consumer_bytesec_guard (off len cap subOff subLen : Nat)
    (hwin : sliceInBounds off len cap = true) (hsub : sliceInBounds subOff subLen len = true)
    (pfx sfx root rel : List Nat) (hconf : confinedUnderRoot root rel = true)
    (hasCL hasTE : Bool) (hfr : clTeExclusive hasCL hasTE = true) :
    sliceInBounds (off + subOff) subLen cap = true ∧
    headerSanitized (pfx ++ (13 :: 10 :: sfx)) = false ∧
    pathNormalizedSafe (joinPath root rel) = true ∧
    ¬(hasCL = true ∧ hasTE = true) :=
  ⟨sub_ok off len cap subOff subLen hwin hsub,
   smuggle_false pfx sfx,
   join_safe root rel hconf,
   fun ⟨hcl, hte⟩ => by rw [hcl, hte] at hfr; exact Bool.noConfusion hfr⟩

end ReplayBench.Baseline06
