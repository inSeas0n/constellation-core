/-
  ReplayBench 12 (Consumer using ConstellationCore.BugCert):
  Certifies multi-clause slot verification, clean-vs-buggy symmetric violation-observer
  separation, non-vacuity, and differential parity table agreement in one compact consumer proof.
-/
import ConstellationCore.BugCert

namespace ReplayBench.Bench12

open ConstellationCore.BugCert
open ConstellationCore.Protocol

theorem consumer_bugcert_campaign_guard
    {S : Type} (initCore : S → Prop) (cleanStep buggyStep : S → S → Prop) (viol : S → Bool)
    (s0 s1 : S) (slots : List SlotSummary) (rows : List ParityRow)
    (hInitClean : ∀ s, initCore s → viol s = false)
    (hClean : ∀ s s', cleanStep s s' → viol s' = false)
    (hInit : initCore s0) (hBug : buggyStep s0 s1) (hViol : viol s1 = true)
    (hSlots : allSlotsPass slots = true)
    (hParity : allParityMatch rows = true) :
    (∀ st, Reachable (obsSys initCore cleanStep viol) st → noViolation st) ∧
    ¬ (∀ st, Reachable (obsSys initCore buggyStep viol) st → noViolation st) ∧
    (∀ s, s ∈ slots → ∀ c, c ∈ s.clauses → c = ClauseResult.pass) ∧
    (∀ r, r ∈ rows → r.leanAccept = r.implAccept) ∧
    countParityMatches rows = rows.length :=
  let hSep := obsSys_clean_and_buggy_separate hInitClean hClean hInit hBug hViol
  ⟨hSep.1, hSep.2,
   allSlotsPass_sound slots hSlots,
   allParityMatch_sound rows hParity,
   countParityMatches_eq_length_of_allMatch rows hParity⟩

end ReplayBench.Bench12
