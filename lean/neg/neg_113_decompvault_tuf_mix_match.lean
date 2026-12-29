/-
  Negative control: TUF mix-and-match attack where Timestamp pins snapshot hash 99011
  but the presented Snapshot has hash 99012 MUST be rejected by `tufFourRoleAdmit`.
-/
import ConstellationCore.DecompVault

open ConstellationCore.DecompVault in
example :
    tufFourRoleAdmit
      { rootSigs := 3, rootThresh := 2, tsSigs := 2, tsThresh := 2,
        snapSigs := 2, snapThresh := 2, tgtSigs := 2, tgtThresh := 2,
        nowEpoch := 100, tsExpiry := 120, snapExpiry := 150, tgtExpiry := 200,
        prevTsVer := 14, currTsVer := 15, prevSnapVer := 9, currSnapVer := 10,
        prevTgtVer := 4, currTgtVer := 5, tsPinnedSnapHash := 99011,
        actualSnapHash := 99012, snapPinnedTgtHash := 88022, actualTgtHash := 88022,
        tgtPinnedArtifactLen := 65536, downloadedBytes := 65536,
        metadataBytes := 4096, maxMetadataBytes := 65536 } = true := by
  decide
