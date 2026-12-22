/-
  ConstellationCore.MemLayout — Pillar 8: Systems Memory Alignment, Tensor Layout & Block Quantization
  Pure Init-only Lean 4.37.0 (zero Mathlib, zero Classical.choice, zero Quot.sound, zero sorryAx).
  Axiom ceiling: strictly <= {propext}.

  Distills recurring C/C++/Rust/Zig binary-format, tensor-shape, quantization-block, and
  mmap-region verification primitives proved across CodeCert stacks (notably #71 LlamaCppCodeCert):
    1. Power-of-two alignment certification (`isPow2Fuel`, `isPow2Nat`, `isPow2Nat_sound`)
    2. Overflow-free alignment padding (`alignPad` / `GGML_PAD` / page alignment, idempotency, monotonicity)
    3. Division-guarded multiplication and 4D tensor shape overflow guards (`mulFitsBound`, `shape4dFitsBound`)
    4. Fixed-block quantization divisibility and monotonic row-byte reconstruction (`blockDivisible`)
    5. Adjacent aligned span disjointness and page-aligned mmap subrange containment (`mmapSubrangeSafe`)
-/
import ConstellationCore.CertComb
import ConstellationCore.ByteSec

namespace ConstellationCore.MemLayout

open ConstellationCore.CertComb

/-! ### 1. Power-of-Two Alignment Certification -/

def isPow2Fuel : Nat → Nat → Bool
  | 0, a => decide (a = 1)
  | fuel + 1, a =>
    if a = 1 then true
    else if a = 0 then false
    else if a % 2 = 0 then isPow2Fuel fuel (a / 2)
    else false

def isPow2Nat (a : Nat) : Bool :=
  isPow2Fuel 64 a

theorem isPow2Fuel_sound :
    ∀ (fuel a : Nat), isPow2Fuel fuel a = true → 0 < a ∧ ∃ k, a = 2 ^ k
  | 0, a, h => by
    have h1 : a = 1 := of_decide_eq_true h
    rw [h1]
    exact ⟨Nat.zero_lt_one, ⟨0, rfl⟩⟩
  | fuel + 1, a, h => by
    unfold isPow2Fuel at h
    split at h
    · rename_i h1
      rw [h1]
      exact ⟨Nat.zero_lt_one, ⟨0, rfl⟩⟩
    · split at h
      · exact Bool.noConfusion h
      · split at h
        · rename_i _ hne0 hmod
          have ih := isPow2Fuel_sound fuel (a / 2) h
          cases ih.2 with
          | intro k hk =>
            have hdiv := Nat.div_add_mod a 2
            rw [hmod, Nat.add_zero, hk] at hdiv
            have hpow : 2 * 2 ^ k = 2 ^ (k + 1) := by
              rw [Nat.pow_succ, Nat.mul_comm]
            exact ⟨Nat.pos_of_ne_zero hne0, ⟨k + 1, hdiv.symm.trans hpow⟩⟩
        · exact Bool.noConfusion h

theorem isPow2Nat_sound (a : Nat) (h : isPow2Nat a = true) : 0 < a ∧ ∃ k, a = 2 ^ k :=
  isPow2Fuel_sound 64 a h

theorem isPow2Nat_pos (a : Nat) (h : isPow2Nat a = true) : 0 < a :=
  (isPow2Nat_sound a h).1

theorem isPow2Nat_zero_false : isPow2Nat 0 = false := rfl

theorem isPow2Nat_one_true : isPow2Nat 1 = true := rfl

/-! ### 2. Overflow-Free Alignment Padding (`alignPad` / `GGML_PAD` / Page Align) -/

def alignPad (nbytes align : Nat) : Nat :=
  if align = 0 then nbytes else ((nbytes + align - 1) / align) * align

def alignPadFits (nbytes align cap : Nat) : Bool :=
  isPow2Nat align &&
  decide (align - 1 ≤ cap) &&
  decide (nbytes ≤ cap - (align - 1)) &&
  decide (alignPad nbytes align ≤ cap)

private theorem alignPad_eq_of_pos (nbytes align : Nat) (hpos : 0 < align) :
    alignPad nbytes align = ((nbytes + align - 1) / align) * align := by
  have hne : align ≠ 0 := Nat.ne_of_gt hpos
  unfold alignPad
  split
  · exact False.elim (hne ‹_›)
  · rfl

theorem alignPad_ge_self (nbytes align : Nat) (hpos : 0 < align) :
    nbytes ≤ alignPad nbytes align := by
  rw [alignPad_eq_of_pos nbytes align hpos]
  have hmodlt : (nbytes + align - 1) % align < align := Nat.mod_lt _ hpos
  have hmodle : (nbytes + align - 1) % align ≤ align - 1 := Nat.le_sub_one_of_lt hmodlt
  have h1 : nbytes + (align - 1) =
      align * ((nbytes + align - 1) / align) + (nbytes + align - 1) % align :=
    Eq.trans (Nat.add_sub_assoc hpos nbytes).symm
      (Nat.div_add_mod (nbytes + align - 1) align).symm
  have h2 : nbytes + (align - 1) ≤ align * ((nbytes + align - 1) / align) + (align - 1) := by
    rw [h1]
    exact Nat.add_le_add_left hmodle _
  have h3 : nbytes ≤ align * ((nbytes + align - 1) / align) := Nat.le_of_add_le_add_right h2
  rw [Nat.mul_comm]
  exact h3

theorem alignPad_mod_zero (nbytes align : Nat) (hpos : 0 < align) :
    alignPad nbytes align % align = 0 := by
  rw [alignPad_eq_of_pos nbytes align hpos]
  exact Nat.mul_mod_left ((nbytes + align - 1) / align) align

theorem alignPad_ge_and_aligned (nbytes align : Nat) (hpos : 0 < align) :
    nbytes ≤ alignPad nbytes align ∧ alignPad nbytes align % align = 0 :=
  ⟨alignPad_ge_self nbytes align hpos, alignPad_mod_zero nbytes align hpos⟩

theorem alignPad_of_mod_zero (nbytes align : Nat) (hpos : 0 < align) (hmod : nbytes % align = 0) :
    alignPad nbytes align = nbytes := by
  rw [alignPad_eq_of_pos nbytes align hpos]
  have hdiv : align * (nbytes / align) = nbytes := by
    have hdm := Nat.div_add_mod nbytes align
    rw [hmod, Nat.add_zero] at hdm
    exact hdm
  have hsub : nbytes + align - 1 = (align - 1) + (nbytes / align) * align := by
    calc
      nbytes + align - 1 = nbytes + (align - 1) := Nat.add_sub_assoc hpos nbytes
      _ = (align - 1) + nbytes := Nat.add_comm nbytes (align - 1)
      _ = (align - 1) + align * (nbytes / align) := congrArg ((align - 1) + ·) hdiv.symm
      _ = (align - 1) + (nbytes / align) * align :=
        congrArg ((align - 1) + ·) (Nat.mul_comm align (nbytes / align))
  have hq : (nbytes + align - 1) / align = nbytes / align := by
    rw [hsub, Nat.add_mul_div_right (align - 1) (nbytes / align) hpos]
    have hlt : align - 1 < align := Nat.sub_lt hpos Nat.zero_lt_one
    rw [Nat.div_eq_of_lt hlt, Nat.zero_add]
  rw [hq, Nat.mul_comm, hdiv]

theorem alignPad_idempotent (nbytes align : Nat) (hpos : 0 < align) :
    alignPad (alignPad nbytes align) align = alignPad nbytes align :=
  alignPad_of_mod_zero (alignPad nbytes align) align hpos (alignPad_mod_zero nbytes align hpos)

theorem alignPad_mono {n1 n2 align : Nat} (hpos : 0 < align) (hle : n1 ≤ n2) :
    alignPad n1 align ≤ alignPad n2 align := by
  rw [alignPad_eq_of_pos n1 align hpos, alignPad_eq_of_pos n2 align hpos]
  have h1 : n1 + align - 1 ≤ n2 + align - 1 :=
    Nat.sub_le_sub_right (Nat.add_le_add_right hle align) 1
  exact Nat.mul_le_mul_right align (Nat.div_le_div_right h1)

theorem alignPadFits_sound (nbytes align cap : Nat) (h : alignPadFits nbytes align cap = true) :
    (0 < align ∧ ∃ k, align = 2 ^ k) ∧
    nbytes + (align - 1) ≤ cap ∧
    alignPad nbytes align ≤ cap := by
  unfold alignPadFits at h
  have h3 := bool_and_left h
  have hPadLe : alignPad nbytes align ≤ cap := of_decide_eq_true (bool_and_right h)
  have h2 := bool_and_left h3
  have hNLe : nbytes ≤ cap - (align - 1) := of_decide_eq_true (bool_and_right h3)
  have hPow : isPow2Nat align = true := bool_and_left h2
  have hA1Le : align - 1 ≤ cap := of_decide_eq_true (bool_and_right h2)
  have hNoWrap : nbytes + (align - 1) ≤ cap := by
    have hadd := Nat.add_le_add_right hNLe (align - 1)
    rw [Nat.sub_add_cancel hA1Le] at hadd
    exact hadd
  exact ⟨isPow2Nat_sound align hPow, hNoWrap, hPadLe⟩

/-! ### 3. Division-Guarded Multiplication & 4D Tensor Shape Overflow Guards -/

theorem nat_mul_le_of_le_div {a b m : Nat} (h : a ≤ m / b) : a * b ≤ m :=
  Nat.le_trans (Nat.mul_le_mul_right b h) (Nat.div_mul_le_self m b)

theorem nat_mul_le_self_of_pos_factor {a b : Nat} (hb : 1 ≤ b) : a ≤ a * b := by
  have h := Nat.mul_le_mul_left a hb
  rw [Nat.mul_one] at h
  exact h

def mulFitsBound (cur factor cap : Nat) : Bool :=
  if 1 < factor then decide (cur ≤ cap / factor) else decide (cur ≤ cap)

theorem mulFitsBound_sound {cur factor cap : Nat}
    (hcur : cur ≤ cap) (hfit : mulFitsBound cur factor cap = true) :
    cur * factor ≤ cap := by
  unfold mulFitsBound at hfit
  split at hfit
  · exact nat_mul_le_of_le_div (of_decide_eq_true hfit)
  · rename_i hnot
    have hle1 : factor ≤ 1 := Nat.not_lt.mp hnot
    cases factor with
    | zero =>
      rw [Nat.mul_zero]
      exact Nat.zero_le cap
    | succ d =>
      cases d with
      | zero =>
        rw [Nat.mul_one]
        exact hcur
      | succ d' =>
        exact False.elim (Nat.not_le.mpr (Nat.succ_lt_succ (Nat.zero_lt_succ d')) hle1)

def shape4dFitsBound (d0 d1 d2 d3 cap : Nat) : Bool :=
  decide (d0 ≤ cap) &&
  mulFitsBound d0 d1 cap &&
  mulFitsBound (d0 * d1) d2 cap &&
  mulFitsBound (d0 * d1 * d2) d3 cap

theorem shape4dFitsBound_prefix_bounds (d0 d1 d2 d3 cap : Nat)
    (h : shape4dFitsBound d0 d1 d2 d3 cap = true) :
    d0 ≤ cap ∧ d0 * d1 ≤ cap ∧ d0 * d1 * d2 ≤ cap ∧ d0 * d1 * d2 * d3 ≤ cap := by
  unfold shape4dFitsBound at h
  have h3 := bool_and_left h
  have hM3 := bool_and_right h
  have h2 := bool_and_left h3
  have hM2 := bool_and_right h3
  have hD0 : d0 ≤ cap := of_decide_eq_true (bool_and_left h2)
  have hM1 := bool_and_right h2
  have h01 : d0 * d1 ≤ cap := mulFitsBound_sound hD0 hM1
  have h012 : d0 * d1 * d2 ≤ cap := mulFitsBound_sound h01 hM2
  have h0123 : d0 * d1 * d2 * d3 ≤ cap := mulFitsBound_sound h012 hM3
  exact ⟨hD0, h01, h012, h0123⟩

theorem shape4dFitsBound_sound (d0 d1 d2 d3 cap : Nat)
    (h : shape4dFitsBound d0 d1 d2 d3 cap = true) :
    d0 * d1 * d2 * d3 ≤ cap :=
  (shape4dFitsBound_prefix_bounds d0 d1 d2 d3 cap h).2.2.2

/-! ### 4. Fixed-Block Quantization Divisibility & Monotonic Row Bytes -/

def blockDivisible (elems blck : Nat) : Bool :=
  decide (0 < blck ∧ elems % blck = 0)

theorem blockDivisible_sound (elems blck : Nat) (h : blockDivisible elems blck = true) :
    0 < blck ∧ elems % blck = 0 :=
  of_decide_eq_true h

theorem blockDivisible_reconstruct (elems blck : Nat) (h : blockDivisible elems blck = true) :
    (elems / blck) * blck = elems := by
  have hs := blockDivisible_sound elems blck h
  have hdm := Nat.div_add_mod elems blck
  rw [hs.2, Nat.add_zero, Nat.mul_comm] at hdm
  exact hdm

theorem blockDivisible_rejects_zero (elems : Nat) : blockDivisible elems 0 = false := rfl

theorem blockRowBytes_mono {e1 e2 blck typeSz : Nat} (hle : e1 ≤ e2) :
    (e1 / blck) * typeSz ≤ (e2 / blck) * typeSz :=
  Nat.mul_le_mul_right typeSz (Nat.div_le_div_right hle)

/-! ### 5. Adjacent Aligned Span Disjointness & Mmap Subrange Containment -/

def spansDisjoint (off1 len1 off2 : Nat) : Prop :=
  off1 + len1 ≤ off2

theorem adjacent_aligned_spans_disjoint (off1 len1 align : Nat) (hpos : 0 < align) :
    spansDisjoint off1 len1 (off1 + alignPad len1 align) :=
  Nat.add_le_add_left (alignPad_ge_self len1 align hpos) off1

def mmapSubrangeSafe (baseOff subOff subLen totalCap align : Nat) : Bool :=
  isPow2Nat align &&
  decide (baseOff % align = 0) &&
  decide (subOff % align = 0) &&
  ByteSec.sliceInBounds baseOff (subOff + subLen) totalCap

theorem mmapSubrangeSafe_sound (baseOff subOff subLen totalCap align : Nat)
    (h : mmapSubrangeSafe baseOff subOff subLen totalCap align = true) :
    (0 < align ∧ ∃ k, align = 2 ^ k) ∧
    baseOff % align = 0 ∧
    subOff % align = 0 ∧
    ByteSec.noOverflowWindow (baseOff + subOff) subLen totalCap := by
  unfold mmapSubrangeSafe at h
  have h3 := bool_and_left h
  have hWin := ByteSec.sliceInBounds_sound baseOff (subOff + subLen) totalCap (bool_and_right h)
  have h2 := bool_and_left h3
  have hSubMod : subOff % align = 0 := of_decide_eq_true (bool_and_right h3)
  have hPow : isPow2Nat align = true := bool_and_left h2
  have hBaseMod : baseOff % align = 0 := of_decide_eq_true (bool_and_right h2)
  have hSum : (baseOff + subOff) + subLen ≤ totalCap := by
    rw [Nat.add_assoc]
    exact hWin.2.2
  have hSubWin : ByteSec.noOverflowWindow (baseOff + subOff) subLen totalCap :=
    ⟨Nat.le_trans (Nat.le_add_right (baseOff + subOff) subLen) hSum,
     Nat.le_trans (Nat.le_add_left subLen (baseOff + subOff)) hSum,
     hSum⟩
  exact ⟨isPow2Nat_sound align hPow, hBaseMod, hSubMod, hSubWin⟩

theorem mmapSubrange_subwindow_safe (baseOff windowLen subOff subLen totalCap : Nat)
    (hwin : ByteSec.sliceInBounds baseOff windowLen totalCap = true)
    (hsub : ByteSec.sliceInBounds subOff subLen windowLen = true) :
    ByteSec.noOverflowWindow (baseOff + subOff) subLen totalCap :=
  ByteSec.sliceInBounds_sound (baseOff + subOff) subLen totalCap
    (ByteSec.subwindow_safe baseOff windowLen totalCap subOff subLen hwin hsub)

end ConstellationCore.MemLayout
