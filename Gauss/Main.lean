import Gauss.Statement
import Gauss.LargeRange
import Gauss.Main.Decomposition
import Gauss.Main.Total
import Gauss.Main.SmallRange
import Gauss.Main.MiddleRange

/-!
# Infinitely many full reptend primes (Agent F4)

Parameters: `δ = 2000`, `a = 999/4000000`, `b = 1002/4000000` (see `Gauss/BLUEPRINT.md`).
-/

open Filter

namespace Gauss

/-- `e^x A < B` as soon as `A < B (1 - x)`, for `0 ≤ B`. -/
private theorem exp_mul_lt {x A B : ℝ} (hB : 0 ≤ B) (h : A < B * (1 - x)) :
    Real.exp x * A < B := by
  have h1 : 1 - x ≤ Real.exp (-x) := by linarith [Real.add_one_le_exp (-x)]
  calc Real.exp x * A < Real.exp x * (B * Real.exp (-x)) :=
        mul_lt_mul_of_pos_left (h.trans_le (mul_le_mul_of_nonneg_left h1 hB)) (Real.exp_pos x)
    _ = B * (Real.exp x * Real.exp (-x)) := by ring
    _ = B := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]

/-- The decomposition of the primes, in terms of masses. -/
private theorem mass_primes_le {δ : ℕ} (hδ : 1 ≤ δ) (a b : ℝ) (k : ℕ) :
    mass δ k {p : ℕ | p.Prime} ≤ mass δ k Good + mass δ k {2, 5}
      + ∑ q ∈ smallPrimes (Real.exp (a * k)), mass δ k (Split q)
      + ∑ q ∈ midPrimes (Real.exp (a * k)) (Real.exp (b * k)),
          mass δ k (Mid q (Real.exp (a * k)))
      + mass δ k (Bad4 (Real.exp (a * k)))
      + mass δ k {n : ℕ | Real.exp ((a + b) * k) < n} := by
  have h := primes_subset (ξ₂ := Real.exp (a * k)) (ξ₃ := Real.exp (b * k))
    (Real.exp_pos (a * k)).le
  have he : Real.exp (b * k) * Real.exp (a * k) = Real.exp ((a + b) * k) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [he] at h
  refine (mass_mono hδ k h).trans ?_
  refine (mass_union_le hδ k _ _).trans (add_le_add_left ?_ _)
  refine (mass_union_le hδ k _ _).trans (add_le_add_left ?_ _)
  refine (mass_union_le hδ k _ _).trans (add_le_add ?_ (mass_biUnion_le hδ k _ _))
  refine (mass_union_le hδ k _ _).trans (add_le_add ?_ (mass_biUnion_le hδ k _ _))
  exact mass_union_le hδ k _ _

/-- The primes with `10` as a primitive root keep a positive proportion of the mass. -/
private theorem eventually_mass_Good_ge :
    ∀ᶠ k : ℕ in atTop, (1 / 10 : ℝ) ≤ mass 2000 k Good := by
  have hδ : 1 ≤ 2000 := by norm_num
  have hε : (0 : ℝ) < 1 / 1000 := by norm_num
  have h1 := eventually_mass_primes_ge hδ hε
  have h2 := (tendsto_mass_finite hδ (Set.toFinite ({2, 5} : Set ℕ))).eventually_le_const hε
  have h3 := eventually_sum_mass_Split_le hδ (a := 999 / 4000000) (by norm_num)
    (exp_mul_lt (by positivity) (by norm_num)) hε
  have h4 := eventually_sum_mass_Mid_le hδ (a := 999 / 4000000) (b := 1002 / 4000000)
    (by norm_num) (by norm_num) hε
  have h5 := (tendsto_mass_Bad4 hδ (a := 999 / 4000000) (by norm_num)
    (exp_mul_lt (by positivity) (by norm_num))).eventually_le_const hε
  have h6 := (tendsto_mass_tail hδ (c := 999 / 4000000 + 1002 / 4000000)
    (by norm_num)).eventually_le_const hε
  have hlog : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    norm_num
  have hnum : 4 * Real.log 4 * ((1002 / 4000000 : ℝ) / (999 / 4000000) - 1)
      / (999 / 4000000 * ((2000 : ℕ) : ℝ)) ≤ 1 / 25 := by
    have := Real.log_two_lt_d9
    rw [hlog, div_le_iff₀ (by norm_num)]
    norm_num
    linarith
  filter_upwards [h1, h2, h3, h4, h5, h6] with k h1 h2 h3 h4 h5 h6
  have h := mass_primes_le hδ (999 / 4000000) (1002 / 4000000) k
  linarith

theorem infinite_full_reptend_primes :
    {p : ℕ | p.Prime ∧ orderOf (10 : ZMod p) = p - 1}.Infinite := by
  intro hfin
  have h0 := (tendsto_mass_finite (δ := 2000) (by norm_num)
    (show Good.Finite from hfin)).eventually_lt_const (show (0 : ℝ) < 1 / 100 by norm_num)
  obtain ⟨k, hk, hk'⟩ := (h0.and eventually_mass_Good_ge).exists
  linarith

end Gauss
