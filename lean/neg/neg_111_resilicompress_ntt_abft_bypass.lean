-- Negative Control 76: ResiliTFHE Alg. 1 NTT ABFT MUST reject single-butterfly checksum mismatch (wM01).
import ConstellationCore.ResiliCompress

open ConstellationCore.ResiliCompress

theorem neg_111_resilicompress_ntt_abft_bypass :
    nttAbftAdmit wM01 = true := by
  decide
