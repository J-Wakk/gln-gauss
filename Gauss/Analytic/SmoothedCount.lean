import Gauss.Weights
import Gauss.Analytic.Growth

/-!
# Weighted prime ideal theorem under RH (Agent C2)

Generalises gln's `NumberField.RiemannHypothesis.abs_smoothedCount_sub_one_le` from `s = 2`
to `s = 1 + δ`.
-/

open NumberField

namespace Gauss

theorem summable_vonMangoldt_mul_w_field (F : Type) [Field F] [NumberField F] {δ : ℕ}
    (hδ : 1 ≤ δ) (k : ℕ) : Summable (fun n : ℕ => vonMangoldt F n * w δ k n) := by
  sorry

/-- Under RH for `F`, `∑ Λ_F(n) w δ k n = 1 + O((k+1) ([F:ℚ] + log|d_F|) (δ/r)^k)` for every
`r < δ + 1/2`, with the implied constant depending only on `δ` and `r`. -/
theorem abs_tsum_vonMangoldt_mul_w_sub_one_le {δ : ℕ} (hδ : 1 ≤ δ) {r : ℝ} (hr₀ : 0 < r)
    (hr : r < δ + 1 / 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (F : Type) [Field F] [NumberField F], RiemannHypothesis F → ∀ k : ℕ,
      |∑' n : ℕ, vonMangoldt F n * w δ k n - 1| ≤
        C * (k + 1) * (Module.finrank ℚ F + Real.log |(discr F : ℝ)|) * ((δ : ℝ) / r) ^ k := by
  sorry

end Gauss
