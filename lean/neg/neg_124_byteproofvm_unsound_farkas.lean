import ConstellationCore.ByteProofVM
open ConstellationCore.ByteProofVM in
theorem neg_124_byteproofvm_unsound_farkas :
    checkFarkasCert
      [{ coeffs := [1, 1], rhs := 3 }, { coeffs := [-1, -1], rhs := -2 }]
      [1, 1] 2 = true := by
  decide
