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

theorem vonMangoldt_field_nonneg (F : Type) [Field F] [NumberField F] (n : ℕ) :
    0 ≤ NumberField.vonMangoldt F n :=
  Finset.sum_nonneg fun x _ => x.1.logNorm_pos.le

theorem cast_finrank_K {q : ℕ} (hq : q.Prime) :
    (Module.finrank ℚ (K q) : ℝ) = q * (q - 1) := by
  rw [finrank_K hq, Nat.cast_mul, Nat.cast_sub hq.one_le, Nat.cast_one]

/-- `[K q : ℚ] · mass(Split q) ≤ ∑ Λ_{K q}(n) w(n)`. -/
theorem finrank_mul_mass_Split_le {δ : ℕ} (hδ : 1 ≤ δ) (k : ℕ) {q : ℕ} (hq : q.Prime) :
    (Module.finrank ℚ (K q) : ℝ) * mass δ k (Split q) ≤
      ∑' n : ℕ, NumberField.vonMangoldt (K q) n * w δ k n := by
  unfold mass
  rw [← tsum_mul_left]
  refine (((summable_W hδ k).indicator _).mul_left _).tsum_le_tsum (fun p => ?_)
    (summable_vonMangoldt_mul_w_field (K q) hδ k)
  by_cases hp : p ∈ Split q
  · rw [Set.indicator_of_mem hp, W, ← mul_assoc]
    obtain ⟨h1, h2, h3, h4⟩ := hp
    exact mul_le_mul_of_nonneg_right (le_vonMangoldt_K hq h1 h2 h3 h4) (w_nonneg δ k p)
  · rw [Set.indicator_of_notMem hp, mul_zero]
    exact mul_nonneg (vonMangoldt_field_nonneg _ _) (w_nonneg δ k p)

/-- Bound for a single `q`, with constant uniform in `q` and `k`. -/
theorem exists_mass_Split_le {δ : ℕ} (hδ : 1 ≤ δ) {r : ℝ} (hr₀ : 0 < r) (hr : r < δ + 1 / 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ q : ℕ, q.Prime → ∀ k : ℕ, mass δ k (Split q) ≤
      1 / ((q : ℝ) * (q - 1)) + C * (k + 1) * (1 + 24 * Real.log q) * ((δ : ℝ) / r) ^ k := by
  obtain ⟨C, hC, h⟩ := abs_tsum_vonMangoldt_mul_w_sub_one_le hδ hr₀ hr
  refine ⟨C, hC, fun q hq k => ?_⟩
  have h1 := (abs_le.1 (h (K q) (dedekindRH (K q)) k)).2
  have h2 := finrank_mul_mass_Split_le hδ k hq
  have h3 := log_abs_discr_K_le hq
  rw [cast_finrank_K hq] at h1 h2
  have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hq.two_le
  have hlog : 0 ≤ Real.log q := Real.log_natCast_nonneg q
  have hN : 0 < (q : ℝ) * (q - 1) := mul_pos (by linarith) (by linarith)
  have h4 : (q : ℝ) * (q - 1) + Real.log |(NumberField.discr (K q) : ℝ)| ≤
      (q : ℝ) * (q - 1) * (1 + 24 * Real.log q) := by
    have : (q : ℝ) ^ 2 ≤ 2 * ((q : ℝ) * (q - 1)) := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right this hlog]
  have h5 : C * (k + 1) * ((q : ℝ) * (q - 1) + Real.log |(NumberField.discr (K q) : ℝ)|)
      * ((δ : ℝ) / r) ^ k ≤
      C * (k + 1) * ((q : ℝ) * (q - 1) * (1 + 24 * Real.log q)) * ((δ : ℝ) / r) ^ k := by
    gcongr
  refine le_of_mul_le_mul_left ?_ hN
  calc _ ≤ 1 + C * (k + 1) * ((q : ℝ) * (q - 1) * (1 + 24 * Real.log q))
        * ((δ : ℝ) / r) ^ k := by linarith
    _ = _ := by rw [mul_add (_ * _) (1 / _), mul_one_div_cancel hN.ne']; ring

theorem sum_Icc_one_div_le (m : ℕ) :
    ∑ n ∈ Finset.Icc 11 (m + 10), 1 / ((n : ℝ) * (n - 1)) ≤ 1 / 10 - 1 / (m + 10) := by
  induction m with
  | zero => norm_num
  | succ m ih =>
    rw [show m + 1 + 10 = (m + 10) + 1 by ring, Finset.sum_Icc_succ_top (by omega)]
    refine (add_le_add_left ih _).trans (le_of_eq ?_)
    have h1 : (m : ℝ) + 10 ≠ 0 := by positivity
    have h2 : (m : ℝ) + 10 + 1 ≠ 0 := by positivity
    have h3 : (m : ℝ) + 1 + 10 ≠ 0 := by positivity
    push_cast
    rw [add_sub_cancel_right]
    field_simp
    ring

/-- `∑_{q ∈ P} 1/(q(q-1)) ≤ 353/420 ≤ 17/20` for every finite set `P` of primes. -/
theorem sum_primes_one_div_le {P : Finset ℕ} (hP : ∀ q ∈ P, q.Prime) :
    ∑ q ∈ P, 1 / ((q : ℝ) * (q - 1)) ≤ 17 / 20 := by
  have hnn : ∀ n : ℕ, 0 ≤ 1 / ((n : ℝ) * (n - 1)) := by
    intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    exact div_nonneg zero_le_one (mul_nonneg (by linarith) (by linarith))
  have hsub : P ⊆ ({2, 3, 5, 7} : Finset ℕ) ∪ Finset.Icc 11 (P.sup id + 10) := by
    intro q hq
    have hp := hP q hq
    have hle : q ≤ P.sup id := Finset.le_sup (f := id) hq
    rw [Finset.mem_union, Finset.mem_Icc]
    by_cases h : 11 ≤ q
    · right; omega
    · left
      have : q < 11 := by omega
      interval_cases q <;> first | decide | (exfalso; revert hp; decide)
  have hdisj : Disjoint ({2, 3, 5, 7} : Finset ℕ) (Finset.Icc 11 (P.sup id + 10)) := by
    rw [Finset.disjoint_left]
    intro n hn hn'
    rw [Finset.mem_Icc] at hn'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hn
    omega
  refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun n _ _ => hnn n).trans ?_
  rw [Finset.sum_union hdisj]
  have h1 := sum_Icc_one_div_le (P.sup id)
  have h2 : (0 : ℝ) ≤ 1 / ((P.sup id : ℕ) + 10) := by positivity
  have h3 : ∑ n ∈ ({2, 3, 5, 7} : Finset ℕ), 1 / ((n : ℝ) * (n - 1)) = 311 / 420 := by
    norm_num
  linarith

theorem tendsto_error_small (C a : ℝ) {x : ℝ} (hx : 0 ≤ x) (hx1 : x < 1) :
    Tendsto (fun k : ℕ => C * (k + 1) * (1 + 24 * (a * k)) * x ^ k) atTop (nhds 0) := by
  have h (i : ℕ) := tendsto_pow_const_mul_const_pow_of_lt_one i hx hx1
  have := (((h 2).const_mul (C * 24 * a)).add ((h 1).const_mul (C * (24 * a + 1)))).add
    ((h 0).const_mul C)
  simp only [mul_zero, add_zero] at this
  exact this.congr fun k => by ring

/-- `∑_{q ≤ e^{ak}} mass(Split q) ≤ ∑_q 1/(q(q-1)) + o(1) ≤ 17/20 + ε`, provided
`e^a δ < δ + 1/2`. -/
theorem eventually_sum_mass_Split_le {δ : ℕ} (hδ : 1 ≤ δ) {a : ℝ} (ha : 0 ≤ a)
    (hδa : Real.exp a * δ < δ + 1 / 2) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k : ℕ in atTop,
      ∑ q ∈ smallPrimes (Real.exp (a * k)), mass δ k (Split q) ≤ 17 / 20 + ε := by
  have hd : (0 : ℝ) < δ := by exact_mod_cast hδ
  obtain ⟨r, hr1, hr2⟩ := exists_between hδa
  have hr₀ : 0 < r := (mul_pos (Real.exp_pos a) hd).trans hr1
  obtain ⟨C, hC, hmass⟩ := exists_mass_Split_le hδ hr₀ hr2
  have hx1 : Real.exp a * (δ / r) < 1 := by
    rw [← mul_div_assoc]; exact (div_lt_one hr₀).2 hr1
  filter_upwards [(tendsto_error_small C a (by positivity) hx1).eventually_le_const hε] with k hk
  have hprime : ∀ q ∈ smallPrimes (Real.exp (a * k)), q.Prime := fun q hq =>
    (Finset.mem_filter.1 hq).2
  have hak : 0 ≤ a * k := by positivity
  set E := C * (k + 1) * (1 + 24 * (a * k)) * ((δ : ℝ) / r) ^ k with hE
  have hE0 : 0 ≤ E := by positivity
  have hterm : ∀ q ∈ smallPrimes (Real.exp (a * k)),
      mass δ k (Split q) ≤ 1 / ((q : ℝ) * (q - 1)) + E := by
    intro q hq
    have hp := hprime q hq
    have hq0 : (0 : ℝ) < q := by exact_mod_cast hp.pos
    have hle : (q : ℝ) ≤ Real.exp (a * k) :=
      (Nat.le_floor_iff (Real.exp_pos _).le).1 (Finset.mem_Icc.1 (Finset.mem_filter.1 hq).1).2
    have hlog : Real.log q ≤ a * k := (Real.log_le_iff_le_exp hq0).2 hle
    refine (hmass q hp k).trans ?_
    rw [hE]
    gcongr
  have hcard : ((smallPrimes (Real.exp (a * k))).card : ℝ) ≤ Real.exp (a * k) := by
    refine le_trans ?_ (Nat.floor_le (Real.exp_pos (a * k)).le)
    exact_mod_cast (Finset.card_filter_le _ _).trans (by simp)
  have hexp : Real.exp (a * k) = Real.exp a ^ k := by
    rw [← Real.exp_nat_mul, mul_comm]
  calc _ ≤ ∑ q ∈ smallPrimes (Real.exp (a * k)), (1 / ((q : ℝ) * (q - 1)) + E) :=
        Finset.sum_le_sum hterm
    _ = ∑ q ∈ smallPrimes (Real.exp (a * k)), 1 / ((q : ℝ) * (q - 1))
        + (smallPrimes (Real.exp (a * k))).card * E := by
        rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
    _ ≤ 17 / 20 + Real.exp (a * k) * E :=
        add_le_add (sum_primes_one_div_le hprime) (mul_le_mul_of_nonneg_right hcard hE0)
    _ ≤ 17 / 20 + ε := by
        gcongr
        refine le_trans (le_of_eq ?_) hk
        rw [hE, hexp, mul_pow]
        ring

end Gauss
