import Gauss.Weights

/-!
# Partial summation against the weights, and a Mertens-type upper bound (Agent E2)

For `mass_le_of_count_le` we replace the unimodal weight by its antitone envelope
`t ↦ Vr δ k (max t t*)` (`t*` the peak), apply discrete Abel summation to the envelope and
compare the resulting sum with an integral.
-/

open MeasureTheory Set

namespace Gauss

/-- The weight as a function of `u = log t`. -/
private noncomputable def G (δ k : ℕ) (u : ℝ) : ℝ :=
  (δ : ℝ) ^ (k + 1) / k.factorial * (u ^ (k + 1) * Real.exp (-((δ + 1 : ℝ) * u)))

private lemma G_nonneg (δ k : ℕ) {u : ℝ} (hu : 0 ≤ u) : 0 ≤ G δ k u := by
  unfold G; positivity

private lemma W_eq_G (δ k : ℕ) {n : ℕ} (hn : 1 ≤ n) : W δ k n = G δ k (Real.log n) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h : Real.exp (-((δ + 1 : ℝ) * Real.log n)) = ((n : ℝ) ^ (δ + 1))⁻¹ := by
    rw [Real.exp_neg, show (δ + 1 : ℝ) * Real.log n = ((δ + 1 : ℕ) : ℝ) * Real.log n by push_cast; ring,
      Real.exp_nat_mul, Real.exp_log hn']
  unfold W w G
  rw [h, pow_succ (Real.log n)]
  field_simp

private lemma W_nonneg' (δ k n : ℕ) : 0 ≤ W δ k n := by
  have := Real.log_natCast_nonneg n
  unfold W w; positivity

/-- `(v/u)^m ≤ exp (m (v/u - 1))`. -/
private lemma pow_le_mul_exp {u v : ℝ} (hu : 0 < u) (hv : 0 ≤ v) (m : ℕ) :
    v ^ m ≤ u ^ m * Real.exp (m * (v / u - 1)) := by
  have h1 : v / u ≤ Real.exp (v / u - 1) := by
    have := Real.add_one_le_exp (v / u - 1); linarith
  have h2 := pow_le_pow_left₀ (by positivity) h1 m
  rw [← Real.exp_nat_mul, div_pow, div_le_iff₀ (by positivity)] at h2
  linarith

private lemma G_antitone (δ k : ℕ) {u v : ℝ} (hu : ((k : ℝ) + 1) / (δ + 1) ≤ u) (huv : u ≤ v) :
    G δ k v ≤ G δ k u := by
  have hu0 : 0 < u := lt_of_lt_of_le (by positivity) hu
  unfold G
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have h := pow_le_mul_exp hu0 (hu0.le.trans huv) (k + 1)
  calc v ^ (k + 1) * Real.exp (-((δ + 1 : ℝ) * v))
      ≤ u ^ (k + 1) * Real.exp (((k + 1 : ℕ) : ℝ) * (v / u - 1)) *
          Real.exp (-((δ + 1 : ℝ) * v)) := by gcongr
    _ = u ^ (k + 1) * Real.exp (((k + 1 : ℕ) : ℝ) * (v / u - 1) + -((δ + 1 : ℝ) * v)) := by
        rw [Real.exp_add]; ring
    _ ≤ _ := by
        gcongr
        rw [div_le_iff₀ (by positivity)] at hu
        have h3 : (k + 1 : ℝ) / u ≤ δ + 1 := by
          rw [div_le_iff₀ hu0]; linarith
        have h4 : ((k + 1 : ℕ) : ℝ) * (v / u - 1) = (k + 1 : ℝ) / u * (v - u) := by
          push_cast; field_simp
        rw [h4]
        nlinarith [mul_le_mul_of_nonneg_right h3 (sub_nonneg.2 huv)]

private lemma G_le_peak (δ k : ℕ) {u : ℝ} (hu : 0 ≤ u) :
    G δ k u ≤ G δ k (((k : ℝ) + 1) / (δ + 1)) := by
  set u₀ : ℝ := ((k : ℝ) + 1) / (δ + 1) with hu₀
  have hu0 : 0 < u₀ := by positivity
  unfold G
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have h := pow_le_mul_exp hu0 hu (k + 1)
  have h4 : ((k + 1 : ℕ) : ℝ) * (u / u₀ - 1) = (δ + 1 : ℝ) * u + -((δ + 1 : ℝ) * u₀) := by
    rw [hu₀]; push_cast; field_simp; ring
  rw [h4, Real.exp_add] at h
  calc u ^ (k + 1) * Real.exp (-((δ + 1 : ℝ) * u))
      ≤ u₀ ^ (k + 1) * (Real.exp ((δ + 1 : ℝ) * u) * Real.exp (-((δ + 1 : ℝ) * u₀))) *
          Real.exp (-((δ + 1 : ℝ) * u)) := by gcongr
    _ = _ := by rw [Real.exp_neg ((δ + 1 : ℝ) * u)]; field_simp

/-- `sup_t t W(t) ≤ √(k+1)`. -/
private lemma exp_mul_G_le {δ : ℕ} (k : ℕ) {u : ℝ} (hu : 0 ≤ u) :
    Real.exp u * G δ k u ≤ Real.sqrt (k + 1) := by
  have hm : (0 : ℝ) < (k + 1 : ℕ) := by positivity
  have h1 := pow_le_mul_exp hm (by positivity : 0 ≤ (δ : ℝ) * u) (k + 1)
  have h2 : ((k + 1 : ℕ) : ℝ) * (δ * u / (k + 1 : ℕ) - 1) = δ * u - (k + 1 : ℕ) := by
    field_simp
  rw [h2, Real.exp_sub] at h1
  have h3 := Stirling.le_factorial_stirling (k + 1)
  rw [div_pow, ← Real.exp_nat_mul, mul_one] at h3
  have h5 : ((k + 1 : ℕ) : ℝ) ≤ Real.sqrt (k + 1) * Real.sqrt (2 * Real.pi * (k + 1 : ℕ)) := by
    rw [← Real.sqrt_mul (by positivity)]
    apply Real.le_sqrt_of_sq_le
    push_cast
    nlinarith [Real.pi_gt_three, sq_nonneg ((k : ℝ) + 1)]
  have h6 : Real.exp u * G δ k u
      = (δ * u) ^ (k + 1) * Real.exp (-(δ * u)) / k.factorial := by
    unfold G
    rw [show -((δ + 1 : ℝ) * u) = -(δ * u) + -u by ring, Real.exp_add, Real.exp_neg u, mul_pow]
    field_simp
  rw [h6, div_le_iff₀ (by positivity)]
  set P : ℝ := ((k + 1 : ℕ) : ℝ) ^ (k + 1) / Real.exp (k + 1 : ℕ) with hP
  have hP0 : 0 ≤ P := by positivity
  have h7 : (δ * u) ^ (k + 1) * Real.exp (-(δ * u)) ≤ P := by
    calc _ ≤ ((k + 1 : ℕ) : ℝ) ^ (k + 1) * (Real.exp (δ * u) / Real.exp (k + 1 : ℕ)) *
          Real.exp (-(δ * u)) := by gcongr
      _ = P := by rw [Real.exp_neg, hP]; field_simp
  refine h7.trans ?_
  rw [Nat.factorial_succ, Nat.cast_mul] at h3
  have h8 : ((k + 1 : ℕ) : ℝ) * P ≤ ((k + 1 : ℕ) : ℝ) * (Real.sqrt (k + 1) * k.factorial) := by
    calc _ ≤ Real.sqrt (k + 1) * Real.sqrt (2 * Real.pi * (k + 1 : ℕ)) * P := by gcongr
      _ = Real.sqrt (k + 1) * (Real.sqrt (2 * Real.pi * (k + 1 : ℕ)) * P) := by ring
      _ ≤ Real.sqrt (k + 1) * (((k + 1 : ℕ) : ℝ) * k.factorial) := by gcongr
      _ = _ := by ring
  exact le_of_mul_le_mul_left h8 hm

private lemma integral_exp_mul_G {δ : ℕ} (hδ : 1 ≤ δ) (k : ℕ) :
    ∫ u in Ioi (0 : ℝ), Real.exp u * G δ k u = (k + 1) / δ := by
  have hd : (0 : ℝ) < δ := by exact_mod_cast hδ
  have key := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := ((k + 1 : ℕ) : ℝ) + 1) (r := δ)
    (by positivity) hd
  have h : ∀ u : ℝ, Real.exp u * G δ k u = (δ : ℝ) ^ (k + 1) / k.factorial *
      (u ^ (((k + 1 : ℕ) : ℝ) + 1 - 1) * Real.exp (-(δ * u))) := by
    intro u
    unfold G
    rw [add_sub_cancel_right, Real.rpow_natCast,
      show -((δ + 1 : ℝ) * u) = -(δ * u) + -u by ring, Real.exp_add, Real.exp_neg u]
    field_simp
  simp_rw [h]
  rw [integral_const_mul, key, Real.Gamma_nat_eq_factorial, Nat.factorial_succ,
    show ((k + 1 : ℕ) : ℝ) + 1 = ((k + 1 + 1 : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]
  rw [one_div, inv_pow, pow_succ (δ : ℝ) (k + 1)]
  push_cast
  field_simp

private lemma image_exp_Ioi : Real.exp '' Ioi 0 = Ioi 1 := by
  simp

/-- `∫₁^∞ W = (k+1)/δ`. -/
private lemma integral_G_log {δ : ℕ} (hδ : 1 ≤ δ) (k : ℕ) :
    ∫ t in Ioi (1 : ℝ), G δ k (Real.log t) = (k + 1) / δ := by
  rw [← image_exp_Ioi, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
    (fun x _ => (Real.hasDerivAt_exp x).hasDerivWithinAt) Real.exp_injective.injOn,
    ← integral_exp_mul_G hδ k]
  simp [abs_of_pos (Real.exp_pos _)]

private lemma integrableOn_G_log {δ : ℕ} (hδ : 1 ≤ δ) (k : ℕ) :
    IntegrableOn (fun t => G δ k (Real.log t)) (Ioi (1 : ℝ)) := by
  have hd : (0 : ℝ) < δ := by exact_mod_cast hδ
  refine .of_integral_ne_zero ?_
  rw [integral_G_log hδ k]
  positivity

/-- Discrete Abel summation with a linear bound on the partial sums. -/
private lemma abel_le {a U : ℕ → ℝ} {B : ℝ} (hU : Antitone U) (hU0 : ∀ n, 0 ≤ U n)
    (ha : ∀ n : ℕ, ∑ i ∈ Finset.range n, a i ≤ B * n) (n : ℕ) :
    ∑ i ∈ Finset.range n, a i * U i ≤ B * ∑ i ∈ Finset.range n, U i := by
  have key : ∀ n : ℕ, (B * n - ∑ i ∈ Finset.range n, a i) * U n
      ≤ B * ∑ i ∈ Finset.range n, U i - ∑ i ∈ Finset.range n, a i * U i := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have h1 := mul_le_mul_of_nonneg_left (hU (Nat.le_succ n)) (sub_nonneg.2 (ha (n + 1)))
      refine h1.trans ?_
      simp only [Finset.sum_range_succ, Nat.cast_add, Nat.cast_one] at *
      linarith
  have := mul_nonneg (sub_nonneg.2 (ha n)) (hU0 n)
  linarith [key n]

/-- The antitone envelope of the weight has total sum at most `√(k+1) + (k+1)/δ`. -/
private lemma sum_envelope_le {δ : ℕ} (hδ : 1 ≤ δ) (k : ℕ) {u₀ : ℝ}
    (hu₀ : u₀ = ((k : ℝ) + 1) / (δ + 1)) (N : ℕ) :
    ∑ i ∈ Finset.range N, G δ k (Real.log (max ((i + 1 : ℕ) : ℝ) (Real.exp u₀)))
      ≤ (k + 1) / δ + Real.sqrt (k + 1) := by
  have hu0 : 0 < u₀ := by rw [hu₀]; positivity
  have hT1 : 1 < Real.exp u₀ := Real.one_lt_exp_iff.2 hu0
  set T := Real.exp u₀ with hT
  have hT0 : 0 < T := Real.exp_pos _
  have hanti : Antitone (fun t : ℝ => G δ k (Real.log (max t T))) := by
    intro s t hst
    refine G_antitone δ k ?_ (Real.log_le_log (lt_max_of_lt_right hT0) (max_le_max_right _ hst))
    rw [← hu₀, Real.le_log_iff_exp_le (lt_max_of_lt_right hT0)]
    exact le_max_right _ _
  have h1 := (hanti.antitoneOn (Icc (0 : ℝ) (0 + N))).sum_le_integral
  simp only [zero_add] at h1
  refine h1.trans ?_
  rw [intervalIntegral.integral_of_le (Nat.cast_nonneg N)]
  have hnn : ∀ t : ℝ, 0 ≤ G δ k (Real.log (max t T)) := fun t =>
    G_nonneg δ k (Real.log_nonneg (hT1.le.trans (le_max_right _ _)))
  have hi1 : IntegrableOn (fun t : ℝ => G δ k (Real.log (max t T))) (Ioc 0 T) :=
    ((hanti.antitoneOn _).integrableOn_isCompact isCompact_Icc).mono_set Ioc_subset_Icc_self
  have hGi : IntegrableOn (fun t => G δ k (Real.log t)) (Ioi T) :=
    (integrableOn_G_log hδ k).mono_set (Ioi_subset_Ioi hT1.le)
  have heq : EqOn (fun t => G δ k (Real.log t)) (fun t : ℝ => G δ k (Real.log (max t T)))
      (Ioi T) := by
    intro t ht
    simp only [max_eq_left (le_of_lt (mem_Ioi.1 ht))]
  have hi2 : IntegrableOn (fun t : ℝ => G δ k (Real.log (max t T))) (Ioi T) :=
    hGi.congr_fun heq measurableSet_Ioi
  have hunion : Ioc 0 T ∪ Ioi T = Ioi (0 : ℝ) := Ioc_union_Ioi_eq_Ioi hT0.le
  have hi : IntegrableOn (fun t : ℝ => G δ k (Real.log (max t T))) (Ioi 0) := by
    rw [← hunion]; exact hi1.union hi2
  calc ∫ t in Ioc (0 : ℝ) N, G δ k (Real.log (max t T))
      ≤ ∫ t in Ioi (0 : ℝ), G δ k (Real.log (max t T)) :=
        setIntegral_mono_set hi (Filter.Eventually.of_forall hnn)
          (Filter.Eventually.of_forall Ioc_subset_Ioi_self)
    _ = (∫ t in Ioc 0 T, G δ k (Real.log (max t T)))
          + ∫ t in Ioi T, G δ k (Real.log (max t T)) := by
        rw [← hunion]
        exact setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi hi1 hi2
    _ ≤ Real.sqrt (k + 1) + (k + 1) / δ := by
        apply add_le_add
        · rw [setIntegral_congr_fun (g := fun _ => G δ k u₀) measurableSet_Ioc
            (fun t ht => by
              rw [max_eq_right ht.2, hT, Real.log_exp])]
          have := exp_mul_G_le (δ := δ) k hu0.le
          simpa [hT0.le, ← hT] using this
        · rw [← setIntegral_congr_fun measurableSet_Ioi heq, ← integral_G_log hδ k]
          refine setIntegral_mono_set (integrableOn_G_log hδ k) ?_
            (Filter.Eventually.of_forall (Ioi_subset_Ioi hT1.le))
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
          exact G_nonneg δ k (Real.log_nonneg (le_of_lt ht))
    _ = _ := add_comm _ _

/-- Weighted form of a linear counting bound.  If `S ⊆ (T₀, ∞)` and
`#{n ∈ S : n ≤ t} ≤ B t` for all `t ≥ T₀`, then `mass δ k S ≤ B ((k+1)/δ + √(k+1))`.
(`(k+1)/δ = ∫₁^∞ W`, and `√(k+1)` bounds `sup_t t·W(t)` via Stirling.) -/
theorem mass_le_of_count_le {δ : ℕ} (hδ : 1 ≤ δ) (k : ℕ) {S : Set ℕ} {B T₀ : ℝ} (hB : 0 ≤ B)
    (hT₀ : 1 ≤ T₀) (hS : ∀ n ∈ S, T₀ < (n : ℝ))
    (hcount : ∀ t : ℝ, T₀ ≤ t → ((S ∩ {n : ℕ | (n : ℝ) ≤ t}).ncard : ℝ) ≤ B * t) :
    mass δ k S ≤ B * ((k + 1) / δ + Real.sqrt (k + 1)) := by
  classical
  have hrhs : 0 ≤ B * ((k + 1) / δ + Real.sqrt (k + 1)) := by positivity
  unfold mass
  refine Real.tsum_le_of_sum_range_le
    (fun n => indicator_nonneg (fun m _ => W_nonneg' δ k m) n) (fun N => ?_)
  have h0 : (0 : ℕ) ∉ S := fun h => by have := hS 0 h; norm_num at this; linarith
  cases N with
  | zero => simpa using hrhs
  | succ N =>
  rw [Finset.sum_range_succ', indicator_of_notMem h0, add_zero]
  set u₀ : ℝ := ((k : ℝ) + 1) / (δ + 1) with hu₀
  have hu0 : 0 < u₀ := by positivity
  set U : ℕ → ℝ := fun i => G δ k (Real.log (max ((i + 1 : ℕ) : ℝ) (Real.exp u₀))) with hU
  have hpos : ∀ x : ℝ, 0 < max x (Real.exp u₀) := fun x => lt_max_of_lt_right (Real.exp_pos _)
  have hlog : ∀ x : ℝ, u₀ ≤ Real.log (max x (Real.exp u₀)) := fun x => by
    rw [Real.le_log_iff_exp_le (hpos x)]; exact le_max_right _ _
  have hUanti : Antitone U := by
    intro i j hij
    refine G_antitone δ k (hlog _) (Real.log_le_log (hpos _) (max_le_max_right _ ?_))
    exact_mod_cast Nat.succ_le_succ hij
  have hU0 : ∀ i, 0 ≤ U i := fun i => G_nonneg δ k (hu0.le.trans (hlog _))
  set a : ℕ → ℝ := fun i => if i + 1 ∈ S then 1 else 0 with ha
  have hterm : ∀ i, S.indicator (W δ k) (i + 1) ≤ a i * U i := by
    intro i
    by_cases hi : i + 1 ∈ S
    · rw [indicator_of_mem hi, W_eq_G δ k (Nat.succ_pos i)]
      simp only [ha, hi, ite_true, one_mul, hU]
      rcases le_total (Real.exp u₀) ((i + 1 : ℕ) : ℝ) with h | h
      · rw [max_eq_left h]
      · rw [max_eq_right h, Real.log_exp]
        exact G_le_peak δ k (Real.log_natCast_nonneg _)
    · simp [ha, hi]
  have hcnt : ∀ n : ℕ, ∑ i ∈ Finset.range n, a i ≤ B * n := by
    intro n
    have h1 : ∑ i ∈ Finset.range n, a i = ((S ∩ {m : ℕ | (m : ℝ) ≤ n}).ncard : ℝ) := by
      simp only [ha, Finset.sum_boole]
      congr 1
      rw [← Set.ncard_coe_finset, ← Set.ncard_image_of_injective _ (Nat.succ_injective)]
      congr 1
      ext m
      simp only [Finset.coe_filter, Finset.mem_range, mem_image, mem_ofPred_eq, mem_inter_iff,
        Nat.cast_le]
      constructor
      · rintro ⟨i, ⟨hi, hiS⟩, rfl⟩
        exact ⟨hiS, hi⟩
      · rintro ⟨hmS, hmn⟩
        obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (fun h => h0 (h ▸ hmS))
        exact ⟨i, ⟨hmn, hmS⟩, rfl⟩
    rw [h1]
    by_cases hn : T₀ ≤ n
    · exact hcount n hn
    · have : S ∩ {m : ℕ | (m : ℝ) ≤ n} = ∅ := by
        ext m
        simp only [mem_inter_iff, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
        intro hm hmn
        exact hn ((hS m hm).le.trans hmn)
      rw [this]; simp; positivity
  calc ∑ i ∈ Finset.range N, S.indicator (W δ k) (i + 1)
      ≤ ∑ i ∈ Finset.range N, a i * U i := Finset.sum_le_sum fun i _ => hterm i
    _ ≤ B * ∑ i ∈ Finset.range N, U i := abel_le hUanti hU0 hcnt N
    _ ≤ _ := mul_le_mul_of_nonneg_left (sum_envelope_le hδ k hu₀ N) hB

private lemma theta_succ (n : ℕ) : Chebyshev.theta ((n + 1 : ℕ) : ℝ)
    = Chebyshev.theta n + if (n + 1).Prime then Real.log ((n + 1 : ℕ) : ℝ) else 0 := by
  unfold Chebyshev.theta
  simp only [Nat.floor_natCast, Finset.sum_filter]
  rw [Finset.sum_Ioc_succ_top (Nat.zero_le n)]

private lemma sum_log_div_primes_le {Y Z : ℕ} (hY : 2 ≤ Y) (hYZ : Y ≤ Z) :
    ∑ q ∈ (Finset.Ioc Y Z).filter Nat.Prime, Real.log q / q
      ≤ Chebyshev.theta Z / Z + Real.log 4 * (Real.log Z - Real.log Y) := by
  induction Z, hYZ using Nat.le_induction with
  | base => simpa using div_nonneg (Chebyshev.theta_nonneg _) (Nat.cast_nonneg Y)
  | succ n hn ih =>
    have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    rw [Finset.sum_filter] at ih ⊢
    rw [Finset.sum_Ioc_succ_top hn, theta_succ]
    have hth := Chebyshev.theta_le_log4_mul_x hn0.le
    have hl4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
    have hlog : 1 / ((n + 1 : ℕ) : ℝ) ≤ Real.log ((n + 1 : ℕ) : ℝ) - Real.log n := by
      have h := Real.one_sub_inv_le_log_of_pos (x := ((n + 1 : ℕ) : ℝ) / n) (by positivity)
      rw [Real.log_div (by positivity) hn0.ne'] at h
      refine le_trans (le_of_eq ?_) h
      push_cast; field_simp; ring
    have h1 : Chebyshev.theta n / n
        ≤ Chebyshev.theta n / ((n + 1 : ℕ) : ℝ) + Real.log 4 * (1 / ((n + 1 : ℕ) : ℝ)) := by
      have : Chebyshev.theta n / n - Chebyshev.theta n / ((n + 1 : ℕ) : ℝ)
          = Chebyshev.theta n / n * (1 / ((n + 1 : ℕ) : ℝ)) := by
        push_cast; field_simp; ring
      have h2 : Chebyshev.theta n / n ≤ Real.log 4 := by rwa [div_le_iff₀ hn0]
      have h3 := mul_le_mul_of_nonneg_right h2 (by positivity : 0 ≤ 1 / ((n + 1 : ℕ) : ℝ))
      linarith
    have h4 := mul_le_mul_of_nonneg_left hlog hl4
    have h5 : (if (n + 1).Prime then Real.log ((n + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ) else 0)
        = (if (n + 1).Prime then Real.log ((n + 1 : ℕ) : ℝ) else 0) / ((n + 1 : ℕ) : ℝ) := by
      split_ifs <;> simp
    rw [h5, add_div]
    linarith

/-- Chebyshev-strength upper bound for the sum of reciprocals of primes in `(Y, Z]`. -/
theorem sum_inv_primes_le {Y Z : ℕ} (hY : 2 ≤ Y) (hYZ : Y ≤ Z) :
    ∑ q ∈ (Finset.Ioc Y Z).filter Nat.Prime, (1 : ℝ) / q
      ≤ Real.log 4 * (1 + Real.log Z - Real.log Y) / Real.log Y := by
  have hY1 : (1 : ℝ) < Y := by exact_mod_cast hY
  have hZ0 : (0 : ℝ) < Z := by exact_mod_cast (by omega : 0 < Z)
  have hlY : 0 < Real.log Y := Real.log_pos hY1
  rw [le_div_iff₀ hlY, Finset.sum_mul]
  calc ∑ q ∈ (Finset.Ioc Y Z).filter Nat.Prime, (1 : ℝ) / q * Real.log Y
      ≤ ∑ q ∈ (Finset.Ioc Y Z).filter Nat.Prime, Real.log q / q := by
        refine Finset.sum_le_sum fun q hq => ?_
        have hq' := (Finset.mem_Ioc.1 (Finset.mem_filter.1 hq).1).1
        have h1 : (Y : ℝ) ≤ q := by exact_mod_cast hq'.le
        have h2 := Real.log_le_log (by linarith) h1
        rw [one_div, inv_mul_eq_div]
        gcongr
    _ ≤ _ := sum_log_div_primes_le hY hYZ
    _ ≤ _ := by
        have : Chebyshev.theta Z / Z ≤ Real.log 4 := by
          rw [div_le_iff₀ hZ0]; exact Chebyshev.theta_le_log4_mul_x hZ0.le
        linarith

end Gauss
