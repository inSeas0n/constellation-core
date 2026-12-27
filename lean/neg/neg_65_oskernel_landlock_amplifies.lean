/-
  Negative Control 65: Landlock LSM child domain MUST NOT amplify or retain a right stripped by a
  stacked ruleset layer (`landlock_restrict_self` monotonicity).
-/
import ConstellationCore.OSKernel

open ConstellationCore.OSKernel

theorem neg_65_oskernel_landlock_amplifies :
    landlockAllowAccess [true, true, false] [[true, false, true]] [true, true, false]
      [47, 97] [47, 97, 47, 98] = true := by
  decide
