import Gauss.Weights
import Gauss.Analytic.Growth

/-!
# Weighted prime ideal theorem under RH (Agent C2)

Generalises gln's `NumberField.RiemannHypothesis.abs_smoothedCount_sub_one_le` from `s = 2`
to `s = 1 + δ`.
-/

open NumberField

namespace Gauss

open Complex LSeries in
/-- The `k`-th derivative of an L-series at `δ + 1`, in terms of the weights `w δ k`. -/
theorem summable_and_iteratedDeriv_LSeries_eq {a : ℕ → ℝ}
    (ha : (fun n => (a n : ℂ)) =O[⊤] fun n => (ArithmeticFunction.vonMangoldt n : ℝ))
    {δ : ℕ} (hδ : 1 ≤ δ) (k : ℕ) :
    Summable (fun n : ℕ => a n * w δ k n) ∧
      (δ : ℂ) ^ (k + 1) * iteratedDeriv k (LSeries (a ·)) ((δ : ℂ) + 1) =
        (-1) ^ k * k.factorial * ((∑' n : ℕ, a n * w δ k n : ℝ) : ℂ) := by
  have hre : (2 : ℂ).re ≤ ((δ : ℂ) + 1).re := by
    have : (1 : ℝ) ≤ δ := mod_cast hδ
    simp only [add_re, natCast_re, one_re, re_ofNat]
    linarith
  have abscissa : abscissaOfAbsConv (a ·) < (((δ : ℂ) + 1).re : EReal) :=
    (abscissaOfAbsConv_lt_two ha).trans_le (mod_cast hre)
  have hd : (δ : ℂ) ≠ 0 := mod_cast (by omega : δ ≠ 0)
  have ne : (k.factorial : ℂ) ≠ 0 := mod_cast k.factorial_ne_zero
  have ne' : (k.factorial : ℂ) / (δ : ℂ) ^ (k + 1) ≠ 0 := div_ne_zero ne (pow_ne_zero _ hd)
  have term_eq : term (logMul^[k] (a ·)) ((δ : ℂ) + 1) =
      fun n => (k.factorial : ℂ) / (δ : ℂ) ^ (k + 1) * ((a n * w δ k n : ℝ) : ℂ) :=
    funext fun n => by
    have iterate (j : ℕ) : logMul^[j] (a ·) n = Real.log n ^ j * a n := by
      induction j <;> simp [Function.iterate_succ_apply', logMul, pow_succ', mul_assoc, *]
    have hs : (δ : ℂ) + 1 ≠ 0 := mod_cast δ.succ_ne_zero
    have hpow : (n : ℂ) ^ ((δ : ℂ) + 1) = (n : ℂ) ^ (δ + 1) := by
      rw [← cpow_natCast]; push_cast; rfl
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [w]
    have hn' : (n : ℂ) ≠ 0 := mod_cast hn.ne'
    rw [term_of_ne_zero hn.ne', iterate, hpow, w]
    push_cast
    field_simp
  have summable : Summable (term (logMul^[k] (a ·)) ((δ : ℂ) + 1)) :=
    LSeriesSummable_of_abscissaOfAbsConv_lt_re (abscissaOfAbsConv_logPowMul.trans_lt abscissa)
  rw [term_eq, summable_mul_left_iff ne', summable_ofReal] at summable
  refine ⟨summable, ?_⟩
  rw [LSeries_iteratedDeriv k abscissa, LSeries, term_eq, tsum_mul_left, ← ofReal_tsum]
  field_simp

theorem summable_vonMangoldt_mul_w_field (F : Type) [Field F] [NumberField F] {δ : ℕ}
    (hδ : 1 ≤ δ) (k : ℕ) : Summable (fun n : ℕ => vonMangoldt F n * w δ k n) :=
  (summable_and_iteratedDeriv_LSeries_eq (isBigO_vonMangoldt F) hδ k).1

open Complex LSeries in
/-- `∑ Λ_F(n) w δ k n - 1` as a normalised derivative of `logDeriv (entireZeta F)` at `δ + 1`. -/
theorem iteratedDeriv_logDeriv_entireZeta_eq (F : Type) [Field F] [NumberField F] {δ : ℕ}
    (hδ : 1 ≤ δ) (k : ℕ) :
    (δ : ℂ) ^ (k + 1) * iteratedDeriv k (logDeriv (entireZeta F)) ((δ : ℂ) + 1) =
      (-1) ^ (k + 1) * k.factorial * ((∑' n : ℕ, vonMangoldt F n * w δ k n - 1 : ℝ) : ℂ) := by
  have bounded := isBigO_vonMangoldt F
  have h1 : (1 : ℝ) ≤ δ := mod_cast hδ
  have hd : (δ : ℂ) ≠ 0 := mod_cast (by omega : δ ≠ 0)
  have abscissa : abscissaOfAbsConv (vonMangoldt F ·) < (((δ : ℂ) + 1).re : EReal) := by
    refine (abscissaOfAbsConv_lt_two bounded).trans_le (EReal.coe_le_coe_iff.2 ?_)
    simp only [add_re, natCast_re, one_re, re_ofNat]
    linarith
  have near : logDeriv (entireZeta F) =ᶠ[nhds ((δ : ℂ) + 1)]
      fun s => (s - 1)⁻¹ - LSeries (vonMangoldt F ·) s := by
    filter_upwards [(continuous_re.tendsto ((δ : ℂ) + 1)).eventually_const_lt (u := 1)
      (by simp; omega)] with s hs
    simpa using logDeriv_eq_of_eq_zpow_mul_ofLogDeriv bounded (entireZeta_eq_mul_exp F) hs
  have pole : (δ : ℂ) ^ (k + 1) * iteratedDeriv k (fun s : ℂ => (s - 1)⁻¹) ((δ : ℂ) + 1) =
      (-1) ^ k * k.factorial := by
    have h := congrFun (iter_deriv_inv_linear_sub k (1 : ℂ) 1) ((δ : ℂ) + 1)
    simp only [one_mul, one_pow, mul_one, add_sub_cancel_right] at h
    rw [iteratedDeriv_eq_iterate, h, show (-1 - k : ℤ) = -((k + 1 : ℕ) : ℤ) by push_cast; ring,
      zpow_neg, zpow_natCast]
    field_simp
  rw [near.iteratedDeriv_eq, iteratedDeriv_fun_sub
    (by fun_prop (disch := simpa using hd))
    (LSeries_analyticOnNhd _ _ abscissa).contDiffAt, mul_sub, pole,
    (summable_and_iteratedDeriv_LSeries_eq bounded hδ k).2]
  push_cast
  ring

/-- Under RH for `F`, `∑ Λ_F(n) w δ k n = 1 + O((k+1) ([F:ℚ] + log|d_F|) (δ/r)^k)` for every
`r < δ + 1/2`, with the implied constant depending only on `δ` and `r`. -/
theorem abs_tsum_vonMangoldt_mul_w_sub_one_le {δ : ℕ} (hδ : 1 ≤ δ) {r : ℝ} (hr₀ : 0 < r)
    (hr : r < δ + 1 / 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (F : Type) [Field F] [NumberField F], RiemannHypothesis F → ∀ k : ℕ,
      |∑' n : ℕ, vonMangoldt F n * w δ k n - 1| ≤
        C * (k + 1) * (Module.finrank ℚ F + Real.log |(discr F : ℝ)|) * ((δ : ℝ) / r) ^ k := by
  obtain ⟨A, hA, bound⟩ := norm_iteratedDeriv_logDeriv_entireZeta_le hδ hr₀ hr
  refine ⟨A * δ, by positivity, fun F _ _ hF k => ?_⟩
  have h := congrArg norm (iteratedDeriv_logDeriv_entireZeta_eq F hδ k)
  simp only [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, Complex.norm_natCast,
    Complex.norm_real, Real.norm_eq_abs] at h
  have hk : (0 : ℝ) < k.factorial := mod_cast k.factorial_pos
  refine le_of_mul_le_mul_left ?_ hk
  rw [← h]
  refine (mul_le_mul_of_nonneg_left (bound F hF k) (by positivity)).trans_eq ?_
  rw [k.factorial_succ, div_pow]
  push_cast
  field_simp
  ring

end Gauss
