import ForMathlib.LFunction.Artin.Chebotarev

/-!
# Logarithmic derivative of the entire Dedekind zeta at `1 + δ` under RH (Agent C1)

Generalises gln's `NumberField.RiemannHypothesis.norm_iteratedDeriv_logDeriv_entireZeta_le`
(centre `2`, radius `5/4`) to centre `1 + δ` and any radius `r < δ + 1/2`, with the dependence on
the field linear in `[F : ℚ] + log |disc F|`.
-/

open NumberField

namespace Gauss

open Complex NumberField.InfinitePlace
open scoped Real

section Gamma

variable (F : Type*) [Field F] [NumberField F]

/-- The recurrence `Γ_F(s+2) = |d_F| (s/2π)^(r₁+r₂) ((s+1)/2π)^(r₂) Γ_F(s)`. -/
theorem dedekindGammaFactor_add_two {s : ℂ} (hs : 0 < s.re) :
    dedekindGammaFactor F (s + 2) = |(discr F : ℝ)| *
      ((s / (2 * π)) ^ Fintype.card (InfinitePlace F) * ((s + 1) / (2 * π)) ^ nrComplexPlaces F) *
        dedekindGammaFactor F s := by
  have square : exp (2 * Real.log √|(discr F : ℝ)|) = |(discr F : ℝ)| := by
    simp [Real.log_sqrt, mul_div_cancel₀, ← ofReal_exp, Real.exp_log_eq_abs, discr_ne_zero]
  simp only [dedekindGammaFactor_eq, add_right_comm s 2, add_mul, exp_add, square,
    Gammaℝ_add_two (ne_zero_of_re_pos hs),
    Gammaℝ_add_two (ne_zero_of_re_pos (s := s + 1) (add_pos hs one_pos)), div_div, mul_div_assoc,
    mul_pow]
  ring

theorem norm_dedekindGammaFactor_add_two_le' {s : ℂ} (hs : 0 < s.re) {M : ℝ}
    (hM : ‖s‖ + 1 ≤ M) :
    ‖dedekindGammaFactor F (s + 2)‖ ≤
      |(discr F : ℝ)| * M ^ Module.finrank ℚ F * ‖dedekindGammaFactor F s‖ := by
  have small (z : ℂ) : ‖z / (2 * π)‖ ≤ ‖z‖ := by
    rw [norm_div, norm_mul, Complex.norm_two, Complex.norm_of_nonneg Real.pi_pos.le]
    exact div_le_self (norm_nonneg _) (by nlinarith [Real.pi_gt_three])
  have M0 : 0 ≤ ‖s‖ := norm_nonneg _
  have first : ‖(s / (2 * π)) ^ Fintype.card (InfinitePlace F)‖ ≤
      M ^ Fintype.card (InfinitePlace F) := by
    rw [norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) ((small s).trans (by linarith)) _
  have second : ‖((s + 1) / (2 * π)) ^ nrComplexPlaces F‖ ≤ M ^ nrComplexPlaces F := by
    rw [norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _)
      ((small _).trans ((norm_add_le _ _).trans (by simpa using hM))) _
  have rank : Fintype.card (InfinitePlace F) + nrComplexPlaces F = Module.finrank ℚ F := by
    rw [← card_add_two_mul_card_eq_rank, card_eq_nrRealPlaces_add_nrComplexPlaces]
    ring
  rw [dedekindGammaFactor_add_two F hs, norm_mul, norm_mul, norm_mul, ← rank, pow_add]
  have : ‖((|(discr F : ℝ)| : ℝ) : ℂ)‖ = |(discr F : ℝ)| := by simp
  rw [this]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (mul_le_mul first second (norm_nonneg _) (pow_nonneg (by linarith) _)) (abs_nonneg _))
    (norm_nonneg _)

theorem norm_dedekindGammaFactor_add_two_mul_le {s : ℂ} (hs : 0 < s.re) {M : ℝ} (j : ℕ)
    (hM : ‖s‖ + 2 * j + 1 ≤ M) :
    ‖dedekindGammaFactor F (s + 2 * j)‖ ≤
      (|(discr F : ℝ)| * M ^ Module.finrank ℚ F) ^ j * ‖dedekindGammaFactor F s‖ := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hM' : ‖s‖ + 2 * j + 1 ≤ M := by push_cast at hM; linarith
    have re : 0 < (s + 2 * j).re := by simp; positivity
    have two : ‖(2 : ℂ) * j‖ = 2 * j := by simp
    have norm : ‖s + 2 * j‖ + 1 ≤ M := by
      grw [norm_add_le, two]; push_cast at hM; linarith
    calc ‖dedekindGammaFactor F (s + 2 * ↑(j + 1))‖
        = ‖dedekindGammaFactor F ((s + 2 * j) + 2)‖ := by push_cast; ring_nf
      _ ≤ |(discr F : ℝ)| * M ^ Module.finrank ℚ F * ‖dedekindGammaFactor F (s + 2 * j)‖ :=
          norm_dedekindGammaFactor_add_two_le' F re norm
      _ ≤ |(discr F : ℝ)| * M ^ Module.finrank ℚ F *
            ((|(discr F : ℝ)| * M ^ Module.finrank ℚ F) ^ j * ‖dedekindGammaFactor F s‖) := by
          have M0 : 0 ≤ M := by linarith [norm_nonneg s]
          exact mul_le_mul_of_nonneg_left (ih hM') (by positivity)
      _ = _ := by ring

end Gamma

section Xi

variable (F : Type*) [Field F] [NumberField F]

/-- General-`b` version of gln's `norm_dedekindXi_sub_le`: on the strip `1 - b ≤ Re s ≤ b`,
`‖ξ s‖ ≤ (‖s‖‖s - 1‖ + 1) ‖ξ b‖` (when `b (b - 1) ≥ 1`). -/
theorem norm_dedekindXi_le_of_re_mem {b : ℝ} (hb : 1 < b) (hb1 : 1 ≤ b * (b - 1)) {s : ℂ}
    (hs : s.re ∈ Set.Icc (1 - b) b) {P : ℝ} (hP : ‖s‖ * ‖s - 1‖ ≤ P) :
    ‖dedekindXi F s‖ ≤ (P + 1) * ‖dedekindXi F b‖ := by
  obtain ⟨-, -, E, h, eq : ∀ s, dedekindXi F s = _, -, largest⟩ :=
    (exists_entire_completed_dedekindZeta F).choose_spec
  have hE := largest b hb s hs
  have e0 : 0 ≤ (E b).re :=
    (norm_nonneg _).trans (largest b hb b (by simp; linarith))
  have value : dedekindXi F b = ((b * (b - 1) : ℝ) : ℂ) * E b + ((h : ℝ) : ℂ) := by
    rw [eq]; push_cast; ring
  have at_b : b * (b - 1) * (E b).re + h ≤ ‖dedekindXi F b‖ := by
    refine le_of_eq_of_le ?_ (re_le_norm _)
    rw [value, add_re, re_ofReal_mul, ofReal_re]
  have at_s : ‖dedekindXi F s‖ ≤ ‖s‖ * ‖s - 1‖ * (E b).re + h := by
    rw [eq]
    refine (norm_add_le _ _).trans ?_
    have : ‖((h : ℝ) : ℂ)‖ = h := by simp
    simp only [norm_mul]
    have hh : ‖(h : ℂ)‖ = h := by simp
    rw [hh]
    gcongr
  have P0 : 0 ≤ P := (by positivity : (0 : ℝ) ≤ ‖s‖ * ‖s - 1‖).trans hP
  have h0 : (0 : ℝ) ≤ h := h.2
  nlinarith [mul_le_mul_of_nonneg_right hP e0, mul_nonneg P0 e0, mul_nonneg P0 h0,
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hb1 e0) P0]

theorem norm_dedekindXi_add_two_mul_le {x : ℝ} (hx : 1 < x) (j : ℕ) {M : ℝ}
    (hM : x + 2 * j + 1 ≤ M) :
    ‖dedekindXi F ((x : ℂ) + 2 * j)‖ * (x * (x - 1)) ≤
      (x + 2 * j) * (x + 2 * j - 1) * (|(discr F : ℝ)| * M ^ Module.finrank ℚ F) ^ j *
        ‖dedekindXi F x‖ := by
  have x0 : 0 < (x : ℂ).re := by simp; linarith
  have re : 1 < ((x : ℂ) + 2 * j).re := by
    have := j.cast_nonneg (α := ℝ)
    simp; linarith
  have cast : ((x : ℂ) + 2 * j) = ((x + 2 * j : ℝ) : ℂ) := by push_cast; ring
  have gamma := norm_dedekindGammaFactor_add_two_mul_le F x0 j (M := M)
    (by rw [Complex.norm_of_nonneg (by linarith)]; exact hM)
  have zeta : ‖dedekindZeta F ((x : ℂ) + 2 * j)‖ ≤ ‖dedekindZeta F x‖ :=
    norm_dedekindZeta_le F hx (by simp)
  rw [dedekindXi_eq F re, dedekindXi_eq F (by simpa using hx)]
  simp only [norm_mul]
  have n1 : ‖(x : ℂ) + 2 * j‖ = x + 2 * j := by
    rw [cast, Complex.norm_of_nonneg (by positivity)]
  have n2 : ‖(x : ℂ) + 2 * j - 1‖ = x + 2 * j - 1 := by
    rw [cast, ← ofReal_one, ← ofReal_sub, Complex.norm_of_nonneg (by linarith)]
  have n3 : ‖(x : ℂ)‖ = x := Complex.norm_of_nonneg (by linarith)
  have n4 : ‖(x : ℂ) - 1‖ = x - 1 := by
    rw [← ofReal_one, ← ofReal_sub, Complex.norm_of_nonneg (by linarith)]
  rw [n1, n2, n3, n4]
  have a0 : 0 ≤ x * (x - 1) := by nlinarith
  have b0 : 0 ≤ (x + 2 * j) * (x + 2 * j - 1) := by
    have : (0 : ℝ) ≤ j := j.cast_nonneg
    nlinarith
  calc (x + 2 * j) * (x + 2 * j - 1) *
        (‖dedekindGammaFactor F (↑x + 2 * ↑j)‖ * ‖dedekindZeta F (↑x + 2 * ↑j)‖) * (x * (x - 1))
      ≤ (x + 2 * j) * (x + 2 * j - 1) *
        (((|(discr F : ℝ)| * M ^ Module.finrank ℚ F) ^ j * ‖dedekindGammaFactor F x‖) *
          ‖dedekindZeta F x‖) * (x * (x - 1)) := by
        have M0 : 0 ≤ M := by linarith [j.cast_nonneg (α := ℝ)]
        have nn : 0 ≤ (|(discr F : ℝ)| * M ^ Module.finrank ℚ F) ^ j * ‖dedekindGammaFactor F x‖ :=
          mul_nonneg (pow_nonneg (mul_nonneg (abs_nonneg _) (pow_nonneg M0 _)) _) (norm_nonneg _)
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (mul_le_mul gamma zeta (norm_nonneg _) nn) b0) a0
    _ = _ := by ring

/-- The key factorisation behind gln's `norm_entireZeta_mul_le`, with shift `2 j`. -/
theorem norm_mul_entireZeta_mul_le {s : ℂ} (hs : 0 < s.re) {j : ℕ} (hj : 1 ≤ j) {M : ℝ}
    (hM : ‖s‖ + 2 * j + 1 ≤ M) :
    ‖s‖ * ‖entireZeta F s * dedekindXi F (s + 2 * j)‖ ≤
      ‖dedekindXi F s‖ * (‖s + 2 * j‖ * ‖s + 2 * j - 1‖) *
        (|(discr F : ℝ)| * M ^ Module.finrank ℚ F) ^ j * ‖dedekindZeta F (s + 2 * j)‖ := by
  have re : 1 < (s + 2 * j).re := by
    have : (1 : ℝ) ≤ j := by exact_mod_cast hj
    simp; linarith
  have gamma := norm_dedekindGammaFactor_add_two_mul_le F hs j hM
  rw [dedekindXi_eq F re, dedekindXi_eq_mul_entireZeta F hs]
  simp only [norm_mul]
  calc ‖s‖ * (‖entireZeta F s‖ * (‖s + 2 * ↑j‖ * ‖s + 2 * ↑j - 1‖ *
        (‖dedekindGammaFactor F (s + 2 * ↑j)‖ * ‖dedekindZeta F (s + 2 * ↑j)‖)))
      ≤ ‖s‖ * (‖entireZeta F s‖ * (‖s + 2 * ↑j‖ * ‖s + 2 * ↑j - 1‖ *
        (((|(discr F : ℝ)| * M ^ Module.finrank ℚ F) ^ j * ‖dedekindGammaFactor F s‖) *
          ‖dedekindZeta F (s + 2 * ↑j)‖))) := by gcongr
    _ = _ := by ring

end Xi

section Arith

theorem arith_g₁ {G z X Y P Zz Q Ξ a b : ℝ} (hz : 1 / 2 ≤ z) (hG : 0 ≤ G)
    (h : z * G ≤ X * Y * P * Zz) (hX : X ≤ a * Ξ) (hY : Y ≤ b) (hZ : Zz ≤ Q)
    (Y0 : 0 ≤ Y) (P0 : 0 ≤ P) (Z0 : 0 ≤ Zz) (a0 : 0 ≤ a) (Ξ0 : 0 ≤ Ξ) :
    G ≤ 2 * a * b * P * (Q * Ξ) := by
  have b0 : 0 ≤ b := Y0.trans hY
  have step : X * Y * P * Zz ≤ a * Ξ * b * P * Q :=
    mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul hX hY Y0 (mul_nonneg a0 Ξ0)) P0) hZ Z0
      (by positivity)
  nlinarith

theorem log_mul_pow_pow {K d T : ℝ} {n j : ℕ} (K1 : 1 ≤ K) (d1 : 1 ≤ d) (T1 : 1 ≤ T) :
    Real.log (K * (d * T ^ n) ^ j) = Real.log K + j * (Real.log d + n * Real.log T) := by
  have : 0 < T := by linarith
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_mul (by positivity)
    (by positivity), Real.log_pow]

end Arith

set_option maxHeartbeats 2000000 in
open Metric Filter Topology in
theorem norm_iteratedDeriv_logDeriv_entireZeta_le {δ : ℕ} (hδ : 1 ≤ δ) {r : ℝ} (hr₀ : 0 < r)
    (hr : r < δ + 1 / 2) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (F : Type) [Field F] [NumberField F], RiemannHypothesis F → ∀ k : ℕ,
      ‖iteratedDeriv k (logDeriv (entireZeta F)) ((δ : ℂ) + 1)‖ ≤
        A * (Module.finrank ℚ F + Real.log |(discr F : ℝ)|) * (k + 1).factorial / r ^ k := by
  set c : ℝ := δ + 1 with hc
  have hδ' : (1 : ℝ) ≤ δ := by exact_mod_cast hδ
  have c2 : 2 ≤ c := by linarith
  have c0 : 0 < c := by linarith
  set R : ℝ := (r + (δ + 1 / 2)) / 2 with hR
  have rR : r < R := by linarith
  have R_lt : R < c - 1 / 2 := by linarith
  have R0 : 0 < R := by linarith
  set j : ℕ := δ + 1 with hjdef
  have hj : (j : ℝ) = c := by simp [j, c]
  have hjC : (j : ℂ) = (c : ℂ) := by simp [j, c]
  have hj1 : 1 ≤ j := by omega
  set T : ℝ := 6 * c with hT
  have T1 : 1 ≤ T := by linarith
  set K₁ : ℝ := 2 * (4 * c ^ 2 + 1) * (16 * c ^ 2) with hK₁
  set K₂ : ℝ := (16 * c ^ 2 + 1) * (25 * c ^ 2) with hK₂
  have K₁1 : 1 < K₁ := by nlinarith
  have K₂1 : 1 < K₂ := by nlinarith
  have lK₁ := Real.log_nonneg K₁1.le
  have lK₂ := Real.log_nonneg K₂1.le
  have lT := Real.log_nonneg T1
  have Rr : 0 < R - r := by linarith
  refine ⟨2 / (R - r) * (Real.log K₁ + Real.log K₂ + 2 * j * (1 + Real.log T)), by positivity,
    ?_⟩
  intro F _ _ hF k
  have d1 : (1 : ℝ) ≤ |(discr F : ℝ)| := mod_cast Int.one_le_abs (discr_ne_zero F)
  set n : ℕ := Module.finrank ℚ F with hn
  set d : ℝ := |(discr F : ℝ)| with hd
  have n1 : 1 ≤ n := Module.finrank_pos
  have L0 : 0 ≤ Real.log d := Real.log_nonneg d1
  set P : ℝ := (d * T ^ n) ^ j with hP
  have P1 : 1 ≤ P := one_le_pow₀ (one_le_mul_of_one_le_of_one_le d1 (one_le_pow₀ T1))
  set z₀ : ℂ := ((c : ℝ) : ℂ) with hz₀
  have hcentre : ((δ : ℂ) + 1) = z₀ := by simp [z₀, c]
  rw [hcentre]
  have nz₀ : ‖z₀‖ = c := Complex.norm_of_nonneg c0.le
  have nz₀1 : ‖z₀ - 1‖ = c - 1 := by
    rw [hz₀, ← ofReal_one, ← ofReal_sub, Complex.norm_of_nonneg (by linarith)]
  have facts (z : ℂ) (hz : z ∈ ball z₀ R) :
      1 / 2 < z.re ∧ z.re < 2 * c ∧ ‖z‖ < 2 * c ∧ ‖z - 1‖ < 2 * c := by
    have h := mem_ball_iff_norm.1 hz
    have hre : |z.re - c| < R := by
      have := (abs_re_le_norm (z - z₀)).trans_lt h
      simpa [z₀] using this
    have h1 : ‖z‖ < 2 * c := by
      have := norm_le_norm_sub_add z z₀
      linarith
    have h2 : ‖z - 1‖ < 2 * c := by
      have := norm_sub_le_norm_sub_add_norm_sub z z₀ 1
      linarith
    refine ⟨?_, ?_, h1, h2⟩ <;> linarith [abs_lt.1 hre]
  have ξ_ne {z : ℂ} (hz : 1 / 2 < z.re) : dedekindXi F z ≠ 0 := fun zero => hz.ne' (hF z zero)
  have zeta_ne (z) (hz : z ∈ ball z₀ R) : entireZeta F z ≠ 0 :=
    (dedekindXi_eq_zero_iff (one_half_pos.trans (facts z hz).1)).not.1 (ξ_ne (facts z hz).1)
  let η (z : ℂ) := dedekindXi F (z + 2 * j)
  have η_ne (z) (hz : z ∈ ball z₀ R) : η z ≠ 0 :=
    ξ_ne (by have := (facts z hz).1; simp; linarith [j.cast_nonneg (α := ℝ)])
  have centre3 : z₀ + 2 * j = ((3 * c : ℝ) : ℂ) := by rw [hjC, hz₀]; push_cast; ring
  have n2j : ‖(2 : ℂ) * j‖ = 2 * c := by
    rw [hjC, norm_mul, Complex.norm_two, Complex.norm_of_nonneg c0.le]
  have re2j (z : ℂ) : (z + 2 * j).re = z.re + 2 * c := by simp [hj]
  have P0 : (0 : ℝ) ≤ P := by linarith
  have Ξ5 : ‖dedekindXi F ((5 * c : ℝ) : ℂ)‖ ≤ 25 * c ^ 2 * P * ‖dedekindXi F ((3 * c : ℝ) : ℂ)‖ := by
    have h := norm_dedekindXi_add_two_mul_le F (x := 3 * c) (by linarith) j (M := T)
      (by rw [hj]; linarith)
    have e : ((3 * c : ℝ) : ℂ) + 2 * j = ((5 * c : ℝ) : ℂ) := by rw [hjC]; push_cast; ring
    rw [e, hj] at h
    have a1 : 1 ≤ 3 * c * (3 * c - 1) := by nlinarith
    have b1 : (3 * c + 2 * c) * (3 * c + 2 * c - 1) ≤ 25 * c ^ 2 := by nlinarith
    have X5 := norm_nonneg (dedekindXi F ((5 * c : ℝ) : ℂ))
    have X3 := norm_nonneg (dedekindXi F ((3 * c : ℝ) : ℂ))
    nlinarith [mul_le_mul_of_nonneg_right b1 (mul_nonneg P0 X3), mul_nonneg X5 (sub_nonneg.2 a1)]
  have η_le (z) (hz : z ∈ ball z₀ R) : ‖η z‖ ≤ K₂ * P * ‖η z₀‖ := by
    obtain ⟨h1, h2, h3, h4⟩ := facts z hz
    have hw : ‖z + 2 * j‖ ≤ 4 * c := by
      have := norm_add_le z (2 * j); linarith
    have hw1 : ‖z + 2 * j - 1‖ ≤ 4 * c := by
      have := norm_add_le (z - 1) (2 * j)
      rw [sub_add_eq_add_sub] at this; linarith
    have hre : (z + 2 * j).re ∈ Set.Icc (1 - 5 * c) (5 * c) := by
      rw [re2j]; constructor <;> linarith
    have b1 : 1 < 5 * c := by linarith
    have bb : 1 ≤ 5 * c * (5 * c - 1) := by nlinarith
    have hP' : ‖z + 2 * j‖ * ‖z + 2 * j - 1‖ ≤ 16 * c ^ 2 :=
      (mul_le_mul hw hw1 (norm_nonneg _) (by positivity)).trans_eq (by ring)
    have hξ := norm_dedekindXi_le_of_re_mem F b1 bb hre hP'
    show ‖dedekindXi F (z + 2 * j)‖ ≤ K₂ * P * ‖dedekindXi F (z₀ + 2 * j)‖
    rw [centre3]
    calc ‖dedekindXi F (z + 2 * j)‖ ≤ (16 * c ^ 2 + 1) * ‖dedekindXi F ((5 * c : ℝ) : ℂ)‖ := hξ
      _ ≤ (16 * c ^ 2 + 1) * (25 * c ^ 2 * P * ‖dedekindXi F ((3 * c : ℝ) : ℂ)‖) := by
          gcongr
      _ = _ := by rw [hK₂]; ring
  have g₁_le (z) (hz : z ∈ ball z₀ R) :
      ‖(entireZeta F * η) z‖ ≤ K₁ * P * ‖(entireZeta F * η) z₀‖ := by
    obtain ⟨h1, h2, h3, h4⟩ := facts z hz
    have key := norm_mul_entireZeta_mul_le F (s := z) (by linarith) hj1 (M := T)
      (by rw [hj]; linarith)
    have b1 : 1 < 3 * c := by linarith
    have bb : 1 ≤ 3 * c * (3 * c - 1) := by nlinarith
    have hre : z.re ∈ Set.Icc (1 - 3 * c) (3 * c) := ⟨by linarith, by linarith⟩
    have hP' : ‖z‖ * ‖z - 1‖ ≤ 4 * c ^ 2 :=
      (mul_le_mul h3.le h4.le (norm_nonneg _) (by positivity)).trans_eq (by ring)
    have hξ := norm_dedekindXi_le_of_re_mem F b1 bb hre hP'
    have hw : ‖z + 2 * j‖ ≤ 4 * c := by
      have := norm_add_le z (2 * j); linarith
    have hw1 : ‖z + 2 * j - 1‖ ≤ 4 * c := by
      have := norm_add_le (z - 1) (2 * j)
      rw [sub_add_eq_add_sub] at this; linarith
    have hY : ‖z + 2 * j‖ * ‖z + 2 * j - 1‖ ≤ 16 * c ^ 2 :=
      (mul_le_mul hw hw1 (norm_nonneg _) (by positivity)).trans_eq (by ring)
    have hZ : ‖dedekindZeta F (z + 2 * j)‖ ≤ ‖dedekindZeta F (c : ℂ)‖ :=
      norm_dedekindZeta_le F (x := c) (by linarith) (by rw [re2j]; linarith)
    have centre : ‖(entireZeta F * η) z₀‖ =
        (c - 1) * ‖dedekindZeta F (c : ℂ)‖ * ‖dedekindXi F ((3 * c : ℝ) : ℂ)‖ := by
      simp only [Pi.mul_apply, η, norm_mul, centre3]
      rw [entireZeta_eq_sub_one_mul_dedekindZeta F (by simp [z₀]; linarith), norm_mul, nz₀1]
    have Q0 := norm_nonneg (dedekindZeta F (c : ℂ))
    have Ξ0 := norm_nonneg (dedekindXi F ((3 * c : ℝ) : ℂ))
    have main := arith_g₁ (G := ‖(entireZeta F * η) z‖) (z := ‖z‖)
      (by linarith [re_le_norm z]) (norm_nonneg _) key hξ hY hZ (by positivity) P0
      (norm_nonneg _) (by positivity) Ξ0
    rw [centre]
    have QΞ : ‖dedekindZeta F (c : ℂ)‖ * ‖dedekindXi F ((3 * c : ℝ) : ℂ)‖ ≤
        (c - 1) * ‖dedekindZeta F (c : ℂ)‖ * ‖dedekindXi F ((3 * c : ℝ) : ℂ)‖ := by
      have := mul_nonneg Q0 Ξ0
      nlinarith
    calc _ ≤ 2 * (4 * c ^ 2 + 1) * (16 * c ^ 2) * P *
          (‖dedekindZeta F (c : ℂ)‖ * ‖dedekindXi F ((3 * c : ℝ) : ℂ)‖) := main
      _ ≤ 2 * (4 * c ^ 2 + 1) * (16 * c ^ 2) * P *
          ((c - 1) * ‖dedekindZeta F (c : ℂ)‖ * ‖dedekindXi F ((3 * c : ℝ) : ℂ)‖) :=
          mul_le_mul_of_nonneg_left QΞ (by positivity)
      _ = _ := by rw [hK₁]
  have bound {f : ℂ → ℂ} {C : ℝ} (hC : 1 < C) (hf : Differentiable ℂ f)
      (ne : ∀ z ∈ ball z₀ R, f z ≠ 0) (le : ∀ z ∈ ball z₀ R, ‖f z‖ ≤ C * ‖f z₀‖) :
      ContDiffAt ℂ k (logDeriv f) z₀ ∧ ‖iteratedDeriv k (logDeriv f) z₀‖ ≤
        (k + 1).factorial * (2 * r / (R - r) * Real.log C) / r ^ (k + 1) :=
    ⟨((hf.analyticAt z₀).deriv.div (hf.analyticAt z₀) (ne z₀ (mem_ball_self R0))).contDiffAt,
      norm_iteratedDeriv_logDeriv_le hC hf.differentiableOn ne le hr₀ rR k⟩
  have quotient : logDeriv (entireZeta F) =ᶠ[𝓝 z₀] logDeriv (entireZeta F * η) - logDeriv η := by
    filter_upwards [ball_mem_nhds z₀ R0] with z hz
    simp [Pi.mul_def, CompatibilityTheory.logDeriv_mul z (zeta_ne z hz) (η_ne z hz)
      (by fun_prop) (by fun_prop)]
  have C₁1 : 1 < K₁ * P := by nlinarith
  have C₂1 : 1 < K₂ * P := by nlinarith
  obtain ⟨smooth, le⟩ := bound C₁1 (f := entireZeta F * η) (by fun_prop)
    (by simp +contextual [zeta_ne, η_ne]) g₁_le
  obtain ⟨smooth', le'⟩ := bound C₂1 (by fun_prop) η_ne η_le
  rw [quotient.iteratedDeriv_eq, iteratedDeriv_sub smooth smooth']
  refine (norm_sub_le_of_le le le').trans ?_
  have l1 : Real.log (K₁ * P) = Real.log K₁ + j * (Real.log d + n * Real.log T) :=
    log_mul_pow_pow K₁1.le d1 T1
  have l2 : Real.log (K₂ * P) = Real.log K₂ + j * (Real.log d + n * Real.log T) :=
    log_mul_pow_pow K₂1.le d1 T1
  have nR : (1 : ℝ) ≤ n := by exact_mod_cast n1
  have j0 : (0 : ℝ) ≤ j := j.cast_nonneg
  have key : 2 / (R - r) * (Real.log (K₁ * P) + Real.log (K₂ * P)) ≤
      2 / (R - r) * ((Real.log K₁ + Real.log K₂ + 2 * j * (1 + Real.log T)) *
        (n + Real.log d)) := by
    refine mul_le_mul_of_nonneg_left ?_ (div_pos two_pos Rr).le
    rw [l1, l2]
    have h1 : Real.log K₁ + Real.log K₂ ≤ (Real.log K₁ + Real.log K₂) * (n + Real.log d) := by
      nlinarith
    nlinarith [mul_nonneg (mul_nonneg j0 lT) L0, mul_nonneg j0 (by linarith : (0 : ℝ) ≤ n),
      mul_nonneg j0 L0]
  have r0 : r ≠ 0 := hr₀.ne'
  have rk : 0 < r ^ k := pow_pos hr₀ k
  calc _ = (k + 1).factorial * (2 / (R - r) * (Real.log (K₁ * P) + Real.log (K₂ * P))) /
        r ^ k := by
        rw [pow_succ]; field_simp
    _ ≤ (k + 1).factorial * (2 / (R - r) * ((Real.log K₁ + Real.log K₂ +
        2 * j * (1 + Real.log T)) * (n + Real.log d))) / r ^ k := by
        refine div_le_div_of_nonneg_right ?_ rk.le
        exact mul_le_mul_of_nonneg_left key (Nat.cast_nonneg _)
    _ = _ := by ring

end Gauss
