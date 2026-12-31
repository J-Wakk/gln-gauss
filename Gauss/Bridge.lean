import GaussianModel.Foundations.RiemannHypothesisAndCodes
import ForMathlib.LFunction.Dedekind.Zeros

/-!
# GRH bridge (Agent A)

From gln's `GaussianFoundations.Main.hecke` (GRH for all Hecke L-functions, stated as non-vanishing)
to gln's `NumberField.RiemannHypothesis F` (zeros of the completed Dedekind zeta lie on `Re = 1/2`).
-/

namespace Gauss

open NumberField GaussianFoundations.Statement

/-- The trivial Hecke character is not a power of the norm with exponent of nonzero real part. -/
theorem not_isPower_one (F : Type) [Field F] [NumberField F] {s : ℂ} (hs : s.re ≠ 0) :
    ¬(1 : Hecke F).IsPower s := by
  intro h
  have two_ne : (Ideal.span {(2 : 𝓞 F)}) ≠ ⊥ := by simp
  have eq := h _ two_ne (Hecke.coprime_top _)
  rw [Hecke.one_χ two_ne] at eq
  have norm_eq : Ideal.absNorm (Ideal.span {(2 : 𝓞 F)}) = 2 ^ Module.finrank ℚ F := by
    have := Algebra.norm_algebraMap (R := ℤ) (S := 𝓞 F) 2
    rw [map_ofNat, RingOfIntegers.rank] at this
    rw [Ideal.absNorm_span_singleton, this]
    simp [Int.natAbs_pow]
  have one_lt : 1 < Ideal.absNorm (Ideal.span {(2 : 𝓞 F)}) := by
    rw [norm_eq]
    exact Nat.one_lt_two_pow Module.finrank_pos.ne'
  have norm := congrArg norm eq
  rw [norm_one, Complex.norm_natCast_cpow_of_pos (one_pos.trans one_lt)] at norm
  rw [← Real.rpow_zero (Ideal.absNorm (Ideal.span {(2 : 𝓞 F)}) : ℝ)] at norm
  exact hs ((Real.rpow_right_inj (mod_cast one_pos.trans one_lt) (mod_cast one_lt.ne')).1 norm).symm

/-- GRH for the trivial Hecke character: `(s - 1) ζ_F(s)` has no zeros in `Re s > 1/2`. -/
theorem entireZeta_ne_zero_of_half_lt (F : Type) [Field F] [NumberField F] {s : ℂ}
    (hs : 1 / 2 < s.re) : entireZeta F s ≠ 0 := by
  obtain le | lt := le_or_gt 1 s.re
  · exact entireZeta_ne_zero F le
  obtain ⟨L, hL, ne⟩ := GaussianFoundations.Main.hecke F 1
  have power := not_isPower_one F (s := s - 1) (by simpa [sub_eq_zero] using lt.ne)
  have s_ne : s - 1 ≠ 0 := fun h => by simp [sub_eq_zero.1 h] at lt
  have entire := differentiable_entireZeta F
  have eq (z : ℂ) (hz : 1 < z.re) : L z = entireZeta F z / (z - 1) := by
    have z_ne : z - 1 ≠ 0 := fun h => by simp [sub_eq_zero.1 h] at hz
    have z_ne' : z ≠ 0 := fun h => by simp [h] at hz; linarith
    rw [entireZeta_eq_sub_one_mul_dedekindZeta F hz, mul_div_cancel_left₀ _ z_ne]
    refine (hL.hasSum z hz).unique ((hasSum_dedekindZeta F hz).congr_fun fun 𝔞 => ?_)
    by_cases h : 𝔞 = ⊥
    · subst h
      rw [Ideal.absNorm_bot, show (1 : Hecke F).χ ⊥ = 0 from map_zero _, Nat.cast_zero, zero_div,
        Complex.zero_cpow (neg_ne_zero.2 z_ne')]
    · rw [Hecke.one_χ h, Complex.cpow_neg, one_div]
  have value : L s = entireZeta F s / (s - 1) :=
    hL.meromorphic.eq_of_eqOn_one_lt_re (g := fun z => entireZeta F z / (z - 1))
      (fun z _ => (entire.analyticAt z).meromorphicAt.div (by fun_prop))
      isPreconnected_univ trivial eq trivial (hL.analytic s power)
      ((entire.analyticAt s).div (by fun_prop) s_ne)
  intro zero
  exact ne s hs power (by rw [value, zero, zero_div])

theorem dedekindRH (F : Type) [Field F] [NumberField F] : NumberField.RiemannHypothesis F := by
  have right {s : ℂ} (hs : 1 / 2 < s.re) : dedekindXi F s ≠ 0 :=
    (dedekindXi_eq_zero_iff (one_half_pos.trans hs)).not.2 (entireZeta_ne_zero_of_half_lt F hs)
  intro s zero
  obtain lt | eq | gt := lt_trichotomy s.re (1 / 2)
  · refine absurd ((dedekindXi_one_sub F s).trans zero) (right ?_)
    rw [Complex.sub_re, Complex.one_re]
    linarith
  · exact eq
  · exact absurd zero (right gt)

end Gauss
