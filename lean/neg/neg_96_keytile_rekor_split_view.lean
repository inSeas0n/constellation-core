-- Negative Control 77: Sigstore Rekor v2 tiled transparency log MUST reject split-view equivocation (sizeA == sizeB && rootA != rootB).
import ConstellationCore.KeyTileFabric

open ConstellationCore.KeyTileFabric

theorem neg_77_keytile_rekor_split_view_admitted :
    rekorTileAdmit
      { leafDomainTag := 0
        nodeDomainTag := 1
        leafIdx := 515
        oldTreeSize := 512
        treeSize := 768
        tileWidth := 256
        tileIndex := 2
        checkpointSizeA := 768
        checkpointRootA := 887766
        checkpointSizeB := 768
        checkpointRootB := 999999
        witnessSigs := 3
        witnessQuorum := 2
        slsaV11HashedRekordValid := true
        artifactDigestMatch := true } = true := by
  decide
