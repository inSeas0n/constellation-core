-- Negative Control 79: PESCO-RSI MUST reject truncation illusion (`compAccBp < baseCompAccBp` & `truncBp > maxTruncBp`).
import ConstellationCore.ProofChainRSI

open ConstellationCore.ProofChainRSI

theorem neg_79_pesco_truncation_illusion_admitted :
    pescoAdmit
      { ring0DigestPre := 777, ring0DigestPost := 777,
        exposuresPre := 0, exposuresPost := 1,
        wealthCur := 500, alphaSpend := 50, rejectGain := 100,
        compAccBp := 4538, baseCompAccBp := 7000,
        truncBp := 6562, maxTruncBp := 500,
        regressions := 0, rescues := 4 } = true := by
  decide
