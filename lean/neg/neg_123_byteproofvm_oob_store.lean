import ConstellationCore.ByteProofVM
open ConstellationCore.ByteProofVM in
theorem neg_123_byteproofvm_oob_store :
    validateCode { memBytes := 16, grantedCaps := 7, fuel := 10 }
      [.push 42, .store32 16, .halt] = true := by
  decide
