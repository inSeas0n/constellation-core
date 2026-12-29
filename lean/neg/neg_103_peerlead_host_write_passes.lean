-- Negative Control 97: PeerLeadFabric MUST reject a peer bundle whose effective capability retains `writeHost := true`.
import ConstellationCore.PeerLeadFabric

open ConstellationCore.PeerLeadFabric

theorem neg_103_peerlead_host_write_passes :
    peerLeadFabricAdmit
      { parentCap := { readSpec := true, execVerify := true, proposeClaim := true,
                       delegateCap := true, writeHost := true, privEsc := false }
        policyCap := { readSpec := true, execVerify := true, proposeClaim := true,
                       delegateCap := false, writeHost := true, privEsc := false }
        effectiveCap := { readSpec := true, execVerify := true, proposeClaim := true,
                          delegateCap := false, writeHost := true, privEsc := false }
        c00 := 8, c01 := 2, c10 := 1, c11 := 9
        nNodes := 7, fByz := 2, q1 := 5, q2 := 5
        oldSecret := 42, delta0 := 19, qMod := 97 } = true := by
  decide
