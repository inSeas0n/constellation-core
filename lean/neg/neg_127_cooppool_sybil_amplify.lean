/- Negative control: Sybil-splitting weight 2 into [1, 1] under r=5, d=2 CANNOT amplify credit (must fail rc=1). -/
import ConstellationCore.CoopPoolReciprocity

theorem neg_cooppool_sybil_amplify :
    (5 * ConstellationCore.CoopPoolReciprocity.sumWeights [1, 1]) / 2 <
      ConstellationCore.CoopPoolReciprocity.sybilSplitCredit 5 2 [1, 1] := by
  decide
