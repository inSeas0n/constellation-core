/-
  Negative Control 68: An active adversary tampering a party's homomorphic commitment hash MUST be
  rejected by `PQThreshold.verifyThresholdAgg` (`arXiv:2608.26792` Remark 2).
-/
import ConstellationCore.PQThreshold

open ConstellationCore.CryptoPrim
open ConstellationCore.PQThreshold

theorem neg_68_pqthreshold_tampered_commit :
    verifyThresholdAgg
      [⟨1, [3, -2, 4], nistEmptyDigest⟩, ⟨2, [-1, 5, -2], sha256IV⟩]
      [sha256IV, sha256IV] 2 6 8 = true := by
  decide
