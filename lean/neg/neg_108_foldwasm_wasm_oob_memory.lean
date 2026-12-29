-- Negative Control 97: Wasm 2.0 linear-memory bounds MUST reject out-of-bounds access into the guard page.
import ConstellationCore.FoldWasmProof

open ConstellationCore.FoldWasmProof

theorem neg_97_foldwasm_wasm_oob_memory_admitted :
    wasmMemInBounds 131000 64 16 2 = true := by
  decide
