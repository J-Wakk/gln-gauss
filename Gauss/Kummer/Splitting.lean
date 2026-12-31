import Gauss.Kummer.Defs
import ForMathlib.LFunction.Artin.Chebotarev

/-!
# Primes that split completely in `K q` (Agent B1)
-/

namespace Gauss

/-- If `q ∣ p - 1` and `10^((p-1)/q) = 1` in `ZMod p` (and `p ∤ 10`), then `p` splits completely
in `K q`: there are `[K q : ℚ]` primes of norm `p`, so gln's von Mangoldt function of `K q` at `p`
is at least `[K q : ℚ] · log p`. -/
theorem le_vonMangoldt_K {q p : ℕ} (hq : q.Prime) (hp : p.Prime) (h10 : ¬p ∣ 10)
    (hqp : q ∣ p - 1) (hpow : (10 : ZMod p) ^ ((p - 1) / q) = 1) :
    (Module.finrank ℚ (K q) : ℝ) * Real.log p ≤ NumberField.vonMangoldt (K q) p := by
  sorry

end Gauss
