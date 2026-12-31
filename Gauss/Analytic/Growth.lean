import ForMathlib.LFunction.Artin.Chebotarev

/-!
# Logarithmic derivative of the entire Dedekind zeta at `1 + δ` under RH (Agent C1)

Generalises gln's `NumberField.RiemannHypothesis.norm_iteratedDeriv_logDeriv_entireZeta_le`
(centre `2`, radius `5/4`) to centre `1 + δ` and any radius `r < δ + 1/2`, with the dependence on
the field linear in `[F : ℚ] + log |disc F|`.
-/

open NumberField

namespace Gauss

theorem norm_iteratedDeriv_logDeriv_entireZeta_le {δ : ℕ} (hδ : 1 ≤ δ) {r : ℝ} (hr₀ : 0 < r)
    (hr : r < δ + 1 / 2) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (F : Type) [Field F] [NumberField F], RiemannHypothesis F → ∀ k : ℕ,
      ‖iteratedDeriv k (logDeriv (entireZeta F)) ((δ : ℂ) + 1)‖ ≤
        A * (Module.finrank ℚ F + Real.log |(discr F : ℝ)|) * (k + 1).factorial / r ^ k := by
  sorry

end Gauss
