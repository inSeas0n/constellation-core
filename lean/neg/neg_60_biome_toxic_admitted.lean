/-
  Negative Control 60: A tainted/toxic detritus record (`toxicFlag = true`) MUST NEVER be admitted
  by `BiomeCalculus.admitNutrient` (Law BM-3 zero-toxic quarantine).
-/
import ConstellationCore.BiomeCalculus

open ConstellationCore.BiomeCalculus

theorem neg_60_biome_toxic_admitted :
    admitNutrient ⟨100, 30, 70, true, true⟩ = true := by
  decide
