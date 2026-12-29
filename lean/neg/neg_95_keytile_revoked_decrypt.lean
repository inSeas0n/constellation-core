-- Negative Control 95: Keyhive/Beehive revoke-wins CRDT + CGKA MUST reject revoked peer & transitive delegatee decryption.
import ConstellationCore.KeyTileFabric

open ConstellationCore.KeyTileFabric

theorem neg_95_keytile_revoked_decrypt :
    keyhiveCgkaAdmit
      { peerId := 9
        revokedPeers := [7]
        delegationEdges := [(7, 8), (8, 9)]
        revClosureFuel := 2
        parentCap := .admin
        attenuationCap := .edit
        grantedCap := .edit
        requiredCap := .read
        prevEpoch := 4
        currEpoch := 5
        revokedMemberRemoved := true
        freshEntropyInjected := true
        oldEpochKeyZeroized := true
        retainedOldKeys := 0 } = true := by
  decide
