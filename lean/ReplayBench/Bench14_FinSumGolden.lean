/-
  ReplayBench 14 (Consumer using ConstellationCore.FinSum + RatQ + WireJson + CryptoPrim):
  Certifies bounded finite/list aggregation, rational distributive/convex e-value safety,
  JSON-safe byte guards for GoldenVector rows, and 64-byte SHA-256 pad alignment.
-/
import ConstellationCore.FinSum
import ConstellationCore.WireJson

namespace ReplayBench.Bench14

open ConstellationCore
open ConstellationCore.RatQ
open ConstellationCore.FinSum
open ConstellationCore.WireJson
open ConstellationCore.WireJson.Golden
open ConstellationCore.CryptoPrim

theorem consumer_finsum_golden_cert
    (n : Nat) (f : Fin n → Int) (xs : List Int) (bound : Int)
    (a b c e1 e2 : RatQ) (bs msg : List Nat)
    (hf : ∀ i, f i ≤ bound)
    (hxs : ∀ x, x ∈ xs → x ≤ bound)
    (he1 : RatQ.le e1 b) (he2 : RatQ.le e2 b)
    (hsafe : checkJsonSafeBytes bs = true) :
    finSum n f ≤ bound * (n : Int) ∧
    listSum xs ≤ bound * (xs.length : Int) ∧
    RatQ.equiv (RatQ.mul a (RatQ.add b c)) (RatQ.add (RatQ.mul a b) (RatQ.mul a c)) ∧
    RatQ.le (RatQ.half (RatQ.add e1 e2)) b ∧
    (∀ ch, ch ∈ bs → 32 ≤ ch ∧ ch ≤ 126 ∧ ch ≠ 34 ∧ ch ≠ 92) ∧
    (padSha256 msg).length % 64 = 0 :=
  ⟨finSum_le_mul_card hf,
   listSum_le_mul_len hxs,
   RatQ.mul_add_eqv a b c,
   RatQ.eValue_convex_avg_le he1 he2,
   checkJsonSafeBytes_sound hsafe,
   padSha256_len_mod_64 msg⟩

end ReplayBench.Bench14
