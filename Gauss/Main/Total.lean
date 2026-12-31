import Gauss.Bridge
import Gauss.WeightsBasic
import Gauss.Analytic.SmoothedCount

/-!
# The primes carry total mass `1 - o(1)` (Agent F1)
-/

open Filter Topology

namespace Gauss

/-- The von Mangoldt function of the number field `ℚ` is at most the classical one. -/
theorem vonMangoldt_rat_le (n : ℕ) :
    NumberField.vonMangoldt ℚ n ≤ ArithmeticFunction.vonMangoldt n := by
  simpa using NumberField.vonMangoldt_le (F := ℚ) n

theorem eventually_mass_primes_ge {δ : ℕ} (hδ : 1 ≤ δ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, 1 - ε ≤ mass δ k {p : ℕ | p.Prime} := by
  have hd : (0 : ℝ) < δ := by exact_mod_cast hδ
  obtain ⟨C, -, hC⟩ := abs_tsum_vonMangoldt_mul_w_sub_one_le hδ
    (r := (δ : ℝ) + 1 / 4) (by positivity) (by linarith)
  have hC := hC ℚ (dedekindRH ℚ)
  set D : ℝ := Module.finrank ℚ ℚ + Real.log |(NumberField.discr ℚ : ℝ)|
  set ρ : ℝ := (δ : ℝ) / (δ + 1 / 4) with hρ
  have hρ0 : 0 < ρ := by positivity
  have hρ1 : ρ < 1 := (div_lt_one (by positivity)).2 (by linarith)
  have hlim : Tendsto (fun k : ℕ => C * (k + 1) * D * ρ ^ k) atTop (𝓝 0) := by
    have h := (tendsto_succ_mul_pow hρ0.le hρ1).const_mul (C * D / ρ)
    rw [mul_zero] at h
    refine h.congr fun k => ?_
    rw [pow_succ]
    field_simp
  filter_upwards [hlim.eventually_lt_const (half_pos hε),
    (tendsto_vonMangoldt_sub_mass_primes hδ).eventually_lt_const (half_pos hε)] with k h1 h2
  have h3 := (abs_le.1 (hC k)).1
  have h4 : ∑' n : ℕ, NumberField.vonMangoldt ℚ n * w δ k n ≤
      ∑' n : ℕ, ArithmeticFunction.vonMangoldt n * w δ k n :=
    (summable_vonMangoldt_mul_w_field ℚ hδ k).tsum_le_tsum
      (fun n => mul_le_mul_of_nonneg_right (vonMangoldt_rat_le n) (w_nonneg δ k n))
      (summable_vonMangoldt_mul_w hδ k)
  linarith

end Gauss
