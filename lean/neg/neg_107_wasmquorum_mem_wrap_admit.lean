-- Negative Control 80: WasmQuorumCert MUST reject 32-bit wrap-around linear-memory access.
import ConstellationCore.WasmQuorumCert

open ConstellationCore.WasmQuorumCert

theorem neg_107_wasmquorum_mem_wrap_admit :
    wasmMemBoundsOk
      { base := 4294967200, offset := 200, width := 4, memPages := 1 } = true := by
  decide
