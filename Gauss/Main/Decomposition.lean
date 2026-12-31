import Gauss.Ranges

/-!
# Every prime is good, or lies in one of the exceptional sets (Agent F0)
-/

namespace Gauss

theorem primes_subset {ξ₂ ξ₃ J : ℝ} (hJ : 0 ≤ J) :
    {p : ℕ | p.Prime} ⊆ Good ∪ {2, 5} ∪ (⋃ q ∈ smallPrimes ξ₂, Split q) ∪
      (⋃ q ∈ midPrimes ξ₂ ξ₃, Mid q J) ∪ Bad4 J ∪ {n : ℕ | ξ₃ * J < n} := by
  intro p (hp : p.Prime)
  have : Fact p.Prime := ⟨hp⟩
  simp only [Set.mem_union, Set.mem_iUnion, exists_prop]
  by_cases h10 : p ∣ 10
  · have h25 : p = 2 ∨ p = 5 := by
      have : p ∣ 2 * 5 := h10
      rcases hp.dvd_mul.mp this with h | h
      · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h)
      · exact Or.inr ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_five).mp h)
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h25))))
  have h0 : (10 : ZMod p) ≠ 0 := by
    intro h
    apply h10
    rw [← ZMod.natCast_eq_zero_iff]
    exact_mod_cast h
  by_cases hgood : orderOf (10 : ZMod p) = p - 1
  · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl ⟨hp, hgood⟩))))
  have hp1 : 0 < p - 1 := by have := hp.two_le; omega
  have hx : (10 : ZMod p) ^ (p - 1) = 1 := ZMod.pow_card_sub_one_eq_one h0
  obtain ⟨q, hq, hqd, hq1⟩ : ∃ q : ℕ, q.Prime ∧ q ∣ p - 1 ∧
      (10 : ZMod p) ^ ((p - 1) / q) = 1 := by
    by_contra h
    exact hgood (orderOf_eq_of_pow_and_pow_div_prime hp1 hx
      fun q hq hqd hq1 => h ⟨q, hq, hqd, hq1⟩)
  by_cases hsmall : q ≤ ⌊ξ₂⌋₊
  · refine Or.inl (Or.inl (Or.inl (Or.inr ⟨q, ?_, hp, h10, hqd, hq1⟩)))
    simp only [smallPrimes, Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨hq.one_lt.le, hsmall⟩, hq⟩
  obtain ⟨j, hj⟩ := hqd
  have hdiv : (p - 1) / q = j := by rw [hj, Nat.mul_div_cancel_left _ hq.pos]
  have hj1 : 1 ≤ j := by
    rcases Nat.eq_zero_or_pos j with h | h
    · rw [h, mul_zero] at hj; omega
    · exact h
  by_cases hjJ : (j : ℝ) ≤ J
  · refine Or.inl (Or.inr ⟨hp, j, hj1, hjJ, ?_⟩)
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub (Nat.one_le_pow _ _ (by norm_num))]
    push_cast
    rw [← hdiv, hq1, sub_self]
  have hJj : J < (j : ℝ) := lt_of_not_ge hjJ
  have hqJ : (q : ℝ) * J < p := by
    have h1 : q * j < p := by omega
    have h2 : (q : ℝ) * j < p := by exact_mod_cast h1
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hJj.le (Nat.cast_nonneg q)) h2
  by_cases hmid : q ≤ ⌊ξ₃⌋₊
  · refine Or.inl (Or.inl (Or.inr ⟨q, ?_, hp, ?_, hqJ⟩))
    · simp only [midPrimes, Finset.mem_filter, Finset.mem_Ioc]
      exact ⟨⟨lt_of_not_ge hsmall, hmid⟩, hq⟩
    · exact ((Nat.modEq_iff_dvd' hp.one_lt.le).mpr ⟨j, hj⟩).symm
  refine Or.inr (show ξ₃ * J < (p : ℝ) from ?_)
  have h3 : ξ₃ < (q : ℝ) := Nat.lt_of_floor_lt (lt_of_not_ge hmid)
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right h3.le hJ) hqJ

end Gauss
