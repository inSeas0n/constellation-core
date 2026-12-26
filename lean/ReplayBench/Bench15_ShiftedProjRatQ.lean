/-
  Bench15_ShiftedProjRatQ — ConstellationCore consumer proof for ShiftedProj pairwise
  bounds, RatQ multiplicative/order congruence & positivity, and JSON array escape safety.
-/
import ConstellationCore.RatQ
import ConstellationCore.WireJson
import ConstellationCore.PairwiseWitness

namespace ReplayBench.Bench15

open ConstellationCore
open ConstellationCore.RatQ
open ConstellationCore.WireJson
open ConstellationCore.PairwiseWitness

theorem bench15_shifted_proj_and_ratq_cert
    (ps : List ShiftedProj) (bound : Int) (p : ShiftedProj)
    (hPairs : checkAllShiftedProjPairs bound ps = true)
    (a b c d : RatQ) (hab : eqv a b) (hcd : eqv c d)
    (ha : lt zero a) (hc : lt zero c) (hac : le a c)
    (rows : List (List Char × List Char × Bool × List Char))
    (hRows : ∀ r, r ∈ rows → noRawCrLfChars r.2.2.2 = true) :
    (∀ (i j : Nat) (hi : i < ps.length) (hj : j < ps.length),
      i < j → ps[i].shift = ps[j].shift ∧
        ps[i].coords.length = ps[j].coords.length ∧
        shiftedProjDot ps[i] ps[j] ≤ bound) ∧
    (0 : Int) ≤ shiftedProjDot p p ∧
    eqv (mul a c) (mul b d) ∧
    le b c ∧
    lt zero (mul a c) ∧
    le zero (sq a) ∧
    noRawCrLfChars (Golden.buildGoldenRowsChars rows) = true :=
  ⟨checkAllShiftedProjPairs_sound bound ps hPairs,
   shiftedProjDot_self_nonneg p,
   mul_eqv_mul hab hcd,
   le_of_eqv_left hab hac,
   mul_pos ha hc,
   sq_nonneg a,
   Golden.buildGoldenRowsChars_noRawCrLf rows hRows⟩

end ReplayBench.Bench15
