/- Negative control: Unverified kernel receipt with advisorHint := true MUST mint 0 credit (must fail rc=1). -/
import ConstellationCore.CoopPoolReciprocity

theorem neg_cooppool_unverified_receipt_admit :
    0 < ConstellationCore.CoopPoolReciprocity.receiptCredit
      ⟨0xA1B2, 0xA1B2, false, true, 120, 999, true⟩ := by
  decide
