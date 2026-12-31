import Gauss.Ranges
import Gauss.WeightsBasic

/-!
# Range (iv): primes dividing `10^j - 1` for small `j` (Agent E3)
-/

open Filter Topology

namespace Gauss

/-- `10^j - 1` has at most `4 j` distinct prime factors. -/
private lemma card_primeFactors_ten_pow_sub_one_le (j : ℕ) :
    (10 ^ j - 1 : ℕ).primeFactors.card ≤ 4 * j := by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · simp
  have h10 : 1 < 10 ^ j := Nat.one_lt_pow hj.ne' (by norm_num)
  have hm : 10 ^ j - 1 ≠ 0 := by omega
  have h : 2 ^ (10 ^ j - 1 : ℕ).primeFactors.card ≤ 2 ^ (4 * j) :=
    calc 2 ^ (10 ^ j - 1 : ℕ).primeFactors.card
        ≤ ∏ p ∈ (10 ^ j - 1 : ℕ).primeFactors, p :=
          Finset.pow_card_le_prod _ _ _ fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le
      _ ≤ 10 ^ j - 1 :=
          Nat.le_of_dvd (Nat.pos_of_ne_zero hm) (Nat.prod_primeFactors_dvd _)
      _ ≤ 16 ^ j := (Nat.sub_le _ _).trans (Nat.pow_le_pow_left (by norm_num) j)
      _ = 2 ^ (4 * j) := by rw [pow_mul]; norm_num
  exact (Nat.pow_le_pow_iff_right (by norm_num)).1 h

/-- `Bad4 J` is covered by the prime factors of `10^j - 1`, `1 ≤ j ≤ ⌊J⌋₊`. -/
private lemma Bad4_subset (J : ℝ) :
    Bad4 J ⊆ ↑((Finset.Icc 1 ⌊J⌋₊).biUnion fun j => (10 ^ j - 1 : ℕ).primeFactors) := by
  rintro p ⟨hp, j, hj, hjJ, hdvd⟩
  have h10 : 1 < 10 ^ j := Nat.one_lt_pow (by omega) (by norm_num)
  rw [Finset.mem_coe, Finset.mem_biUnion]
  exact ⟨j, Finset.mem_Icc.2 ⟨hj, Nat.le_floor hjJ⟩,
    Nat.mem_primeFactors.2 ⟨hp, hdvd, by omega⟩⟩

private lemma sum_Icc_four_mul (n : ℕ) : ∑ j ∈ Finset.Icc 1 n, 4 * j = 2 * n * (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih]
    ring

theorem finite_Bad4 (J : ℝ) : (Bad4 J).Finite :=
  (Finset.finite_toSet _).subset (Bad4_subset J)

/-- `#Bad4 J ≤ ∑_{j ≤ J} ω(10^j - 1) ≤ 4 J²`. -/
theorem ncard_Bad4_le {J : ℝ} (hJ : 1 ≤ J) : ((Bad4 J).ncard : ℝ) ≤ 4 * J ^ 2 := by
  have h1 : (Bad4 J).ncard ≤ 2 * ⌊J⌋₊ * (⌊J⌋₊ + 1) := by
    refine (Set.ncard_le_ncard (Bad4_subset J) (Finset.finite_toSet _)).trans ?_
    rw [Set.ncard_coe_finset, ← sum_Icc_four_mul]
    exact Finset.card_biUnion_le.trans
      (Finset.sum_le_sum fun j _ => card_primeFactors_ten_pow_sub_one_le j)
  have hn : (1 : ℝ) ≤ (⌊J⌋₊ : ℝ) := by
    exact_mod_cast Nat.le_floor (by exact_mod_cast hJ : ((1 : ℕ) : ℝ) ≤ J)
  have hnJ : (⌊J⌋₊ : ℝ) ≤ J := Nat.floor_le (zero_le_one.trans hJ)
  have h2 : ((Bad4 J).ncard : ℝ) ≤ 2 * (⌊J⌋₊ : ℝ) * ((⌊J⌋₊ : ℝ) + 1) := by
    exact_mod_cast h1
  nlinarith

/-- If `e^{2a} δ < δ + 1` then the mass of `Bad4 (e^{a k})` tends to `0`. -/
theorem tendsto_mass_Bad4 {δ : ℕ} (hδ : 1 ≤ δ) {a : ℝ} (ha : 0 ≤ a)
    (hδa : Real.exp (2 * a) * δ < δ + 1) :
    Tendsto (fun k : ℕ => mass δ k (Bad4 (Real.exp (a * k)))) atTop (𝓝 0) := by
  set r : ℝ := (δ : ℝ) / (δ + 1) with hr
  set ρ : ℝ := Real.exp (2 * a) * r with hρ
  have hδ1 : (0 : ℝ) < δ + 1 := by positivity
  have hr0 : 0 ≤ r := by positivity
  have hρ0 : 0 ≤ ρ := by positivity
  have hρ1 : ρ < 1 := by
    rw [hρ, hr, mul_div_assoc', div_lt_one hδ1]
    exact hδa
  have hlim : Tendsto (fun k : ℕ => 4 * r * ((k : ℝ) * ρ ^ k + ρ ^ k)) atTop (𝓝 0) := by
    simpa using ((tendsto_self_mul_const_pow_of_lt_one hρ0 hρ1).add
      (tendsto_pow_atTop_nhds_zero_of_lt_one hρ0 hρ1)).const_mul (4 * r)
  refine squeeze_zero (fun k => mass_nonneg _ _ _) (fun k => ?_) hlim
  have hJ : (1 : ℝ) ≤ Real.exp (a * k) := Real.one_le_exp (by positivity)
  have hexp : Real.exp (a * k) ^ 2 = Real.exp (2 * a) ^ k := by
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  refine (mass_le_ncard_mul hδ k (finite_Bad4 _)).trans ?_
  rw [← hr]
  refine (mul_le_mul_of_nonneg_right (ncard_Bad4_le hJ)
    (mul_nonneg (by positivity) (pow_nonneg hr0 _))).trans_eq ?_
  rw [hexp, hρ, mul_pow, pow_succ]
  ring

end Gauss
