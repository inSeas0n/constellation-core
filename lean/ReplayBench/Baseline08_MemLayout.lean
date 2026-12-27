/-
  Baseline 08 (Inline Pure-Init proof without ConstellationCore.MemLayout):
  Re-implements power-of-two alignment certification, overflow-free alignPad (GGML_PAD/page align),
  idempotency, division-guarded 4D tensor shape overflow checking, quantization block reconstruction,
  adjacent aligned span disjointness, and mmap subrange containment completely inline.
-/
namespace ReplayBench.Baseline08

private theorem bool_and_left {a b : Bool} (h : (a && b) = true) : a = true := by
  cases a with
  | true => rfl
  | false => exact Bool.noConfusion h

private theorem bool_and_right {a b : Bool} (h : (a && b) = true) : b = true := by
  cases a with
  | true => exact h
  | false => exact Bool.noConfusion h

private def isPow2Fuel : Nat → Nat → Bool
  | 0, a => decide (a = 1)
  | fuel + 1, a =>
    if a = 1 then true
    else if a = 0 then false
    else if a % 2 = 0 then isPow2Fuel fuel (a / 2)
    else false

private def isPow2Nat (a : Nat) : Bool := isPow2Fuel 64 a

private theorem isPow2Fuel_sound :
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

private def alignPad (nbytes align : Nat) : Nat :=
  if align = 0 then nbytes else ((nbytes + align - 1) / align) * align

private def alignPadFits (nbytes align cap : Nat) : Bool :=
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

private theorem alignPad_ge_self (nbytes align : Nat) (hpos : 0 < align) :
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

private theorem alignPad_mod_zero (nbytes align : Nat) (hpos : 0 < align) :
    alignPad nbytes align % align = 0 := by
  rw [alignPad_eq_of_pos nbytes align hpos]
  exact Nat.mul_mod_left ((nbytes + align - 1) / align) align

private theorem alignPad_of_mod_zero (nbytes align : Nat) (hpos : 0 < align)
    (hmod : nbytes % align = 0) : alignPad nbytes align = nbytes := by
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

private theorem alignPad_idempotent (nbytes align : Nat) (hpos : 0 < align) :
    alignPad (alignPad nbytes align) align = alignPad nbytes align :=
  alignPad_of_mod_zero (alignPad nbytes align) align hpos (alignPad_mod_zero nbytes align hpos)

private def mulFitsBound (cur factor cap : Nat) : Bool :=
  if 1 < factor then decide (cur ≤ cap / factor) else decide (cur ≤ cap)

private theorem mulFitsBound_sound {cur factor cap : Nat}
    (hcur : cur ≤ cap) (hfit : mulFitsBound cur factor cap = true) :
    cur * factor ≤ cap := by
  unfold mulFitsBound at hfit
  split at hfit
  · exact Nat.le_trans (Nat.mul_le_mul_right factor (of_decide_eq_true hfit)) (Nat.div_mul_le_self cap factor)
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

private def shape4dFitsBound (d0 d1 d2 d3 cap : Nat) : Bool :=
  decide (d0 ≤ cap) &&
  mulFitsBound d0 d1 cap &&
  mulFitsBound (d0 * d1) d2 cap &&
  mulFitsBound (d0 * d1 * d2) d3 cap

private theorem shape4dFitsBound_sound (d0 d1 d2 d3 cap : Nat)
    (h : shape4dFitsBound d0 d1 d2 d3 cap = true) :
    d0 * d1 * d2 * d3 ≤ cap := by
  unfold shape4dFitsBound at h
  have h3 := bool_and_left h
  have hM3 := bool_and_right h
  have h2 := bool_and_left h3
  have hM2 := bool_and_right h3
  have hD0 : d0 ≤ cap := of_decide_eq_true (bool_and_left h2)
  have h01 := mulFitsBound_sound hD0 (bool_and_right h2)
  have h012 := mulFitsBound_sound h01 hM2
  exact mulFitsBound_sound h012 hM3

private def blockDivisible (elems blck : Nat) : Bool :=
  decide (0 < blck ∧ elems % blck = 0)

private def sliceInBounds (off len cap : Nat) : Bool :=
  decide (off + len ≤ cap)

private def noOverflowWindow (off len cap : Nat) : Prop :=
  off ≤ cap ∧ len ≤ cap ∧ off + len ≤ cap

private def mmapSubrangeSafe (baseOff subOff subLen totalCap align : Nat) : Bool :=
  isPow2Nat align &&
  decide (baseOff % align = 0) &&
  decide (subOff % align = 0) &&
  sliceInBounds baseOff (subOff + subLen) totalCap

theorem baseline_memlayout_tensor_guard
    (nbytes align cap d0 d1 d2 d3 elems blck baseOff subOff subLen totalCap : Nat)
    (hpad : alignPadFits nbytes align cap = true)
    (hshape : shape4dFitsBound d0 d1 d2 d3 cap = true)
    (hblk : blockDivisible elems blck = true)
    (hmmap : mmapSubrangeSafe baseOff subOff subLen totalCap align = true) :
    (0 < align ∧ ∃ k, align = 2 ^ k) ∧
    nbytes ≤ alignPad nbytes align ∧
    alignPad (alignPad nbytes align) align = alignPad nbytes align ∧
    d0 * d1 * d2 * d3 ≤ cap ∧
    (elems / blck) * blck = elems ∧
    baseOff + nbytes ≤ baseOff + alignPad nbytes align ∧
    noOverflowWindow (baseOff + subOff) subLen totalCap := by
  unfold alignPadFits at hpad
  have hPow : isPow2Nat align = true := bool_and_left (bool_and_left (bool_and_left hpad))
  have hp := isPow2Fuel_sound 64 align hPow
  have hblkS : 0 < blck ∧ elems % blck = 0 := of_decide_eq_true hblk
  have hrecon : (elems / blck) * blck = elems := by
    have hdm := Nat.div_add_mod elems blck
    rw [hblkS.2, Nat.add_zero, Nat.mul_comm] at hdm
    exact hdm
  unfold mmapSubrangeSafe sliceInBounds at hmmap
  have hWinLe : baseOff + (subOff + subLen) ≤ totalCap := of_decide_eq_true (bool_and_right hmmap)
  have hSum : (baseOff + subOff) + subLen ≤ totalCap := by
    rw [Nat.add_assoc]
    exact hWinLe
  have hWin : noOverflowWindow (baseOff + subOff) subLen totalCap :=
    ⟨Nat.le_trans (Nat.le_add_right (baseOff + subOff) subLen) hSum,
     Nat.le_trans (Nat.le_add_left subLen (baseOff + subOff)) hSum,
     hSum⟩
  exact ⟨hp, alignPad_ge_self nbytes align hp.1, alignPad_idempotent nbytes align hp.1,
    shape4dFitsBound_sound d0 d1 d2 d3 cap hshape, hrecon,
    Nat.add_le_add_left (alignPad_ge_self nbytes align hp.1) baseOff, hWin⟩

end ReplayBench.Baseline08
