/-
  ReplayBench — Umbrella target compiling all 11 ConstellationCore consumer proofs
  and their 11 inline Pure-Init baselines (verifying >= 60% LOC compression with 0 warnings).
-/
import ReplayBench.Bench01_RatQMargin
import ReplayBench.Baseline01_RatQMargin
import ReplayBench.Bench02_CauchyGram
import ReplayBench.Baseline02_CauchyGram
import ReplayBench.Bench03_WitnessCert
import ReplayBench.Baseline03_WitnessCert
import ReplayBench.Bench04_QuorumEpoch
import ReplayBench.Baseline04_QuorumEpoch
import ReplayBench.Bench05_Sha256Limb
import ReplayBench.Baseline05_Sha256Limb
import ReplayBench.Bench06_ByteSecParser
import ReplayBench.Baseline06_ByteSecParser
import ReplayBench.Bench07_AbstractEqSat
import ReplayBench.Baseline07_AbstractEqSat
import ReplayBench.Bench08_MemLayout
import ReplayBench.Baseline08_MemLayout
import ReplayBench.Bench09_Consensus
import ReplayBench.Baseline09_Consensus
import ReplayBench.Bench10_WireJson
import ReplayBench.Baseline10_WireJson
import ReplayBench.Bench11_PairwiseWitness
import ReplayBench.Baseline11_PairwiseWitness
