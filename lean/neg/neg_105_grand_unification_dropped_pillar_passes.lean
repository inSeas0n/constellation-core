-- Negative Control 99: GrandUnification MUST reject a six-pillar bundle when ANY single pillar (here Learning RLVR mutant kill) is dropped.
import ConstellationCore.GrandUnification

open ConstellationCore.GrandUnification

theorem neg_105_grand_unification_dropped_pillar_passes :
    grandSixPillarAdmit
      { canonicalGrandBundle with
        learning := { canonicalGrandLearning with
          rlvr := { canonicalGrandLearning.rlvr with mutantKilled := false } } } = true := by
  decide
