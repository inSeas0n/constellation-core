-- Negative Control 76: VeriFence MUST reject an unfenced critical Spectre-STL stack store.
import ConstellationCore.Wave87Canon

open ConstellationCore.Wave87Canon

theorem neg_76_wave87_verifence_unfenced_stl_accepted :
    (evalVeriFenceCase [.stackStore .scalar .ptr] false).accept = true := by
  decide
