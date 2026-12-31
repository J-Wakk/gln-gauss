import Gauss.Bridge
import Gauss.Ranges
import Gauss.WeightsBasic
import Gauss.Analytic.SmoothedCount
import Gauss.Kummer.Splitting
import Gauss.Kummer.Degree
import Gauss.Kummer.Discr

/-!
# Range (ii): witnesses `q ≤ e^{a k}` via the weighted prime ideal theorem for `K q` (Agent F2)
-/

open Filter

namespace Gauss

/-- `∑_{q ≤ e^{ak}} mass(Split q) ≤ ∑_q 1/(q(q-1)) + o(1) ≤ 17/20 + ε`, provided
`e^a δ < δ + 1/2`. -/
theorem eventually_sum_mass_Split_le {δ : ℕ} (hδ : 1 ≤ δ) {a : ℝ} (ha : 0 ≤ a)
    (hδa : Real.exp a * δ < δ + 1 / 2) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k : ℕ in atTop,
      ∑ q ∈ smallPrimes (Real.exp (a * k)), mass δ k (Split q) ≤ 17 / 20 + ε := by
  sorry

end Gauss
