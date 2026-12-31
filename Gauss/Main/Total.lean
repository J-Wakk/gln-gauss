import Gauss.Bridge
import Gauss.WeightsBasic
import Gauss.Analytic.SmoothedCount

/-!
# The primes carry total mass `1 - o(1)` (Agent F1)
-/

open Filter

namespace Gauss

theorem eventually_mass_primes_ge {δ : ℕ} (hδ : 1 ≤ δ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, 1 - ε ≤ mass δ k {p : ℕ | p.Prime} := by
  sorry

end Gauss
