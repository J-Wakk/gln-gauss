import Gauss.Weights

/-!
# Elementary facts about the weights (Agent E1)
-/

open Filter Topology

namespace Gauss

theorem w_nonneg (δ k n : ℕ) : 0 ≤ w δ k n := by
  have := Real.log_natCast_nonneg n
  unfold w
  positivity

theorem W_nonneg (δ k n : ℕ) : 0 ≤ W δ k n :=
  mul_nonneg (Real.log_natCast_nonneg n) (w_nonneg δ k n)

/-- `(log n)^m / m! ≤ n^A / A^m`. -/
theorem log_pow_div_factorial_le {A : ℝ} (hA : 0 < A) (m : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    Real.log n ^ m / m.factorial ≤ (n : ℝ) ^ A / A ^ m := by
  have h0 : (0 : ℝ) < n := by exact_mod_cast hn
  have h := Real.pow_div_factorial_le_exp _
    (mul_nonneg (Real.log_natCast_nonneg n) hA.le) m
  rw [← Real.rpow_def_of_pos h0, mul_pow] at h
  rw [le_div_iff₀ (by positivity)]
  calc _ = Real.log n ^ m * A ^ m / m.factorial := by ring
    _ ≤ _ := h

theorem rpow_div_pow_succ {A : ℝ} (δ : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    (n : ℝ) ^ A / (n : ℝ) ^ (δ + 1) = (n : ℝ) ^ (A - δ - 1) := by
  have h0 : (0 : ℝ) < n := by exact_mod_cast hn
  rw [← Real.rpow_natCast (n : ℝ) (δ + 1), ← Real.rpow_sub h0]
  congr 1
  push_cast
  ring

theorem w_le_rpow {A : ℝ} (hA : 0 < A) (δ k n : ℕ) :
    w δ k n ≤ δ * ((δ : ℝ) / A) ^ k * (n : ℝ) ^ (A - δ - 1) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have : w δ k 0 = 0 := by simp [w]
    rw [this]
    positivity
  have h0 : (0 : ℝ) < n := by exact_mod_cast hn
  rw [← rpow_div_pow_succ δ hn]
  calc w δ k n = (δ : ℝ) ^ (k + 1) * (Real.log n ^ k / k.factorial) / (n : ℝ) ^ (δ + 1) := by
        unfold w; field_simp
    _ ≤ (δ : ℝ) ^ (k + 1) * ((n : ℝ) ^ A / A ^ k) / (n : ℝ) ^ (δ + 1) := by
        have := log_pow_div_factorial_le hA k hn
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left this (by positivity))
          (by positivity)
    _ = _ := by rw [div_pow, pow_succ]; ring

theorem W_le_rpow {A : ℝ} (hA : 0 < A) (δ k n : ℕ) :
    W δ k n ≤ (k + 1) * ((δ : ℝ) / A) ^ (k + 1) * (n : ℝ) ^ (A - δ - 1) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have : W δ k 0 = 0 := by simp [W]
    rw [this]
    positivity
  have h0 : (0 : ℝ) < n := by exact_mod_cast hn
  rw [← rpow_div_pow_succ δ hn]
  calc W δ k n = (k + 1) * (δ : ℝ) ^ (k + 1) * (Real.log n ^ (k + 1) / (k + 1).factorial)
          / (n : ℝ) ^ (δ + 1) := by
        unfold W w
        rw [Nat.factorial_succ]
        push_cast
        field_simp
        ring
    _ ≤ (k + 1) * (δ : ℝ) ^ (k + 1) * ((n : ℝ) ^ A / A ^ (k + 1)) / (n : ℝ) ^ (δ + 1) := by
        have := log_pow_div_factorial_le hA (k + 1) hn
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left this (by positivity))
          (by positivity)
    _ = _ := by rw [div_pow]; ring

theorem summable_W {δ : ℕ} (hδ : 1 ≤ δ) (k : ℕ) : Summable (W δ k) := by
  have h1 : (1 : ℝ) ≤ δ := by exact_mod_cast hδ
  refine Summable.of_nonneg_of_le (W_nonneg δ k)
    (W_le_rpow (A := 1 / 2) (by norm_num) δ k) (Summable.mul_left _ ?_)
  exact Real.summable_nat_rpow.2 (by linarith)

theorem mass_nonneg (δ k : ℕ) (S : Set ℕ) : 0 ≤ mass δ k S :=
  tsum_nonneg fun n => Set.indicator_nonneg (fun _ _ => W_nonneg δ k _) n

theorem mass_mono {δ : ℕ} (hδ : 1 ≤ δ) (k : ℕ) {S T : Set ℕ} (h : S ⊆ T) :
    mass δ k S ≤ mass δ k T :=
  ((summable_W hδ k).indicator S).tsum_le_tsum
    (fun n => Set.indicator_le_indicator_of_subset h (W_nonneg δ k) n)
    ((summable_W hδ k).indicator T)

theorem mass_union_le {δ : ℕ} (hδ : 1 ≤ δ) (k : ℕ) (S T : Set ℕ) :
    mass δ k (S ∪ T) ≤ mass δ k S + mass δ k T := by
  have hS := (summable_W hδ k).indicator S
  have hT := (summable_W hδ k).indicator T
  unfold mass
  rw [← hS.tsum_add hT]
  refine ((summable_W hδ k).indicator (S ∪ T)).tsum_le_tsum (fun n => ?_) (hS.add hT)
  have := W_nonneg δ k n
  by_cases h1 : n ∈ S <;> by_cases h2 : n ∈ T <;> simp [h1, h2, this]

theorem mass_biUnion_le {δ : ℕ} (hδ : 1 ≤ δ) (k : ℕ) {ι : Type*} (s : Finset ι) (f : ι → Set ℕ) :
    mass δ k (⋃ i ∈ s, f i) ≤ ∑ i ∈ s, mass δ k (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [mass]
  | insert a s ha ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
    exact (mass_union_le hδ k _ _).trans (by gcongr)

/-- Uniform bound: `W δ k n ≤ (k+1) (δ/(δ+1))^(k+1)`. -/
theorem W_le {δ : ℕ} (hδ : 1 ≤ δ) (k n : ℕ) :
    W δ k n ≤ (k + 1) * ((δ : ℝ) / (δ + 1)) ^ (k + 1) := by
  have h := W_le_rpow (A := (δ : ℝ) + 1) (by positivity) δ k n
  have h2 : (δ : ℝ) + 1 - δ - 1 = 0 := by ring
  rwa [h2, Real.rpow_zero, mul_one] at h

theorem mass_le_ncard_mul {δ : ℕ} (hδ : 1 ≤ δ) (k : ℕ) {S : Set ℕ} (hS : S.Finite) :
    mass δ k S ≤ S.ncard * ((k + 1) * ((δ : ℝ) / (δ + 1)) ^ (k + 1)) := by
  have h : mass δ k S = ∑ n ∈ hS.toFinset, W δ k n := by
    unfold mass
    rw [tsum_eq_sum (s := hS.toFinset)]
    · exact Finset.sum_congr rfl fun n hn => Set.indicator_of_mem (by simpa using hn) _
    · exact fun n hn => Set.indicator_of_notMem (by simpa using hn) _
  rw [h, Set.ncard_eq_toFinset_card S hS, ← nsmul_eq_mul]
  exact Finset.sum_le_card_nsmul _ _ _ fun n _ => W_le hδ k n

theorem tendsto_succ_mul_pow {r : ℝ} (hr : 0 ≤ r) (h1 : r < 1) :
    Tendsto (fun k : ℕ => ((k : ℝ) + 1) * r ^ (k + 1)) atTop (𝓝 0) := by
  have := (tendsto_self_mul_const_pow_of_lt_one hr h1).comp (tendsto_add_atTop_nat 1)
  refine this.congr fun k => ?_
  simp

/-- A fixed finite set has mass tending to `0`. -/
theorem tendsto_mass_finite {δ : ℕ} (hδ : 1 ≤ δ) {S : Set ℕ} (hS : S.Finite) :
    Tendsto (fun k : ℕ => mass δ k S) atTop (𝓝 0) := by
  have h := (tendsto_succ_mul_pow (r := (δ : ℝ) / (δ + 1)) (by positivity)
    ((div_lt_one (by positivity)).2 (by linarith))).const_mul (S.ncard : ℝ)
  rw [mul_zero] at h
  exact squeeze_zero (fun k => mass_nonneg δ k S) (fun k => mass_le_ncard_mul hδ k hS) h

/-- Upper tail (Chernoff): integers beyond `exp (c k)` with `c > 1/δ` carry negligible mass. -/
theorem tendsto_mass_tail {δ : ℕ} (hδ : 1 ≤ δ) {c : ℝ} (hc : 1 / (δ : ℝ) < c) :
    Tendsto (fun k : ℕ => mass δ k {n : ℕ | Real.exp (c * k) < n}) atTop (𝓝 0) := by
  have hd : (0 : ℝ) < δ := by exact_mod_cast hδ
  -- choose `1/δ < c' < c`, then `τ` with `δ < (δ - τ) (1 + c' τ)`, and `σ = τ (1 - c'/c)`
  obtain ⟨c', hc1, hc2⟩ := exists_between hc
  have hc'0 : 0 < c' := (by positivity : 0 < 1 / (δ : ℝ)).trans hc1
  have hc0 : 0 < c := hc'0.trans hc2
  have hinv : 1 / c' < δ := by
    rw [div_lt_iff₀ hc'0]
    rwa [div_lt_iff₀ hd, mul_comm] at hc1
  obtain ⟨τ, hτ0, hτ1⟩ := exists_between (sub_pos.2 hinv)
  have hcinv : 0 < 1 / c' := by positivity
  have hτδ : 0 < δ - τ := by linarith
  set σ := τ * (1 - c' / c) with hσ
  have hσ0 : 0 < σ := mul_pos hτ0 (sub_pos.2 ((div_lt_one hc0).2 hc2))
  have hcσ : c * (τ - σ) = c' * τ := by rw [hσ]; field_simp; ring
  have hστ : 0 < τ - σ := by
    have : 0 < c * (τ - σ) := hcσ ▸ mul_pos hc'0 hτ0
    exact (mul_pos_iff_of_pos_left hc0).1 this
  set r := (δ : ℝ) / (δ - τ) * Real.exp (-(c' * τ)) with hr
  have hr0 : 0 ≤ r := by positivity
  have hr1 : r < 1 := by
    have h1 : (δ : ℝ) < (δ - τ) * (1 + c' * τ) := by
      have h2 : 1 < c' * (δ - τ) := by
        have : 1 / c' < δ - τ := by linarith
        rw [div_lt_iff₀ hc'0] at this
        linarith
      nlinarith
    have h3 : 1 + c' * τ ≤ Real.exp (c' * τ) := by
      have := Real.add_one_le_exp (c' * τ); linarith
    rw [hr, Real.exp_neg, ← div_eq_mul_inv, div_div, div_lt_one (by positivity)]
    exact h1.trans_le (by gcongr)
  have hsum : Summable fun n : ℕ => (n : ℝ) ^ (-1 - σ) :=
    Real.summable_nat_rpow.2 (by linarith)
  set C := ∑' n : ℕ, (n : ℝ) ^ (-1 - σ)
  have hC : 0 ≤ C := tsum_nonneg fun n => by positivity
  have hb : ∀ k : ℕ, mass δ k {n : ℕ | Real.exp (c * k) < n} ≤
      ((k : ℝ) + 1) * r ^ (k + 1) * (Real.exp (c' * τ) * C) := by
    intro k
    rw [← mul_assoc, ← tsum_mul_left]
    refine ((summable_W hδ k).indicator _).tsum_le_tsum (fun n => ?_) (hsum.mul_left _)
    by_cases hn : n ∈ {n : ℕ | Real.exp (c * k) < n}
    swap
    · rw [Set.indicator_of_notMem hn]; positivity
    rw [Set.indicator_of_mem hn]
    have hn' : Real.exp (c * k) < n := hn
    have hn0 : (0 : ℝ) < n := (Real.exp_pos _).trans hn'
    have h1 := W_le_rpow hτδ δ k n
    have e1 : (δ : ℝ) - τ - δ - 1 = -(τ - σ) + (-1 - σ) := by ring
    rw [e1, Real.rpow_add hn0] at h1
    have h2 : (n : ℝ) ^ (-(τ - σ)) ≤ Real.exp (-(c' * τ)) ^ k := by
      calc (n : ℝ) ^ (-(τ - σ)) ≤ Real.exp (c * k) ^ (-(τ - σ)) :=
            Real.rpow_le_rpow_of_nonpos (Real.exp_pos _) hn'.le (by linarith)
        _ = Real.exp (-(c' * τ)) ^ k := by
            rw [← Real.exp_mul, ← Real.exp_nat_mul, ← hcσ]
            congr 1; ring
    have h3 : Real.exp (-(c' * τ)) * Real.exp (c' * τ) = 1 := by
      rw [← Real.exp_add]; simp
    calc W δ k n ≤ _ := h1
      _ ≤ (k + 1) * ((δ : ℝ) / (δ - τ)) ^ (k + 1) *
          (Real.exp (-(c' * τ)) ^ k * (n : ℝ) ^ (-1 - σ)) := by gcongr
      _ = (k + 1) * ((δ : ℝ) / (δ - τ)) ^ (k + 1) *
          (Real.exp (-(c' * τ)) ^ k * (Real.exp (-(c' * τ)) * Real.exp (c' * τ))
            * (n : ℝ) ^ (-1 - σ)) := by rw [h3, mul_one]
      _ = _ := by rw [hr, mul_pow]; ring
  have hlim := (tendsto_succ_mul_pow hr0 hr1).mul_const (Real.exp (c' * τ) * C)
  rw [zero_mul] at hlim
  exact squeeze_zero (fun k => mass_nonneg δ k _) hb hlim

theorem summable_vonMangoldt_mul_w {δ : ℕ} (hδ : 1 ≤ δ) (k : ℕ) :
    Summable (fun n : ℕ => ArithmeticFunction.vonMangoldt n * w δ k n) :=
  Summable.of_nonneg_of_le
    (fun n => mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (w_nonneg δ k n))
    (fun n => mul_le_mul_of_nonneg_right ArithmeticFunction.vonMangoldt_le_log (w_nonneg δ k n))
    (summable_W hδ k)

/-- `∑ Λ(n) n^(-3/4)` over non-primes converges. -/
theorem summable_vonMangoldt_nonprime :
    Summable ({p : ℕ | p.Prime}ᶜ.indicator
      fun n : ℕ => ArithmeticFunction.vonMangoldt n * (n : ℝ) ^ (-(3 / 4) : ℝ)) := by
  set h : ℕ → ℝ := {p : ℕ | p.Prime}ᶜ.indicator
      fun n : ℕ => ArithmeticFunction.vonMangoldt n * (n : ℝ) ^ (-(3 / 4) : ℝ) with hh
  have hnn : ∀ n, 0 ≤ h n := fun n => Set.indicator_nonneg
    (fun n _ => mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (by positivity)) n
  set ρ : ℝ := (2 : ℝ) ^ (-(3 / 4) : ℝ) with hρ
  have hρ0 : 0 ≤ ρ := by positivity
  have hρ1 : ρ < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  let e : ℕ × ℕ → ℕ := fun x => x.1 ^ (x.2 + 2)
  -- the pullback to pairs `(m, i) ↦ m ^ (i + 2)` is summable
  have hpull : Summable (h ∘ e) := by
    have hs1 : Summable fun m : ℕ => 4 * (m : ℝ) ^ (-(5 / 4) : ℝ) :=
      (Real.summable_nat_rpow.2 (by norm_num)).mul_left 4
    refine Summable.of_nonneg_of_le (fun x => hnn _) (fun x => ?_)
      (hs1.mul_of_nonneg (summable_geometric_of_lt_one hρ0 hρ1)
        (fun m => by positivity) (fun i => by positivity))
    obtain ⟨m, i⟩ := x
    have hle : h (m ^ (i + 2)) ≤
        ArithmeticFunction.vonMangoldt m * ((m ^ (i + 2) : ℕ) : ℝ) ^ (-(3 / 4) : ℝ) := by
      rw [← ArithmeticFunction.vonMangoldt_apply_pow (n := m) (k := i + 2) (by omega)]
      exact Set.indicator_le_self' (fun n _ =>
        mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (by positivity)) _
    refine hle.trans ?_
    rcases Nat.lt_or_ge m 2 with hm | hm
    · have : ArithmeticFunction.vonMangoldt m = 0 := by
        interval_cases m <;> simp
      rw [this, zero_mul]; positivity
    have hm0 : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
    have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast hm
    have h1 : ArithmeticFunction.vonMangoldt m ≤ 4 * (m : ℝ) ^ (1 / 4 : ℝ) := by
      have := Real.log_le_rpow_div hm0.le (ε := 1 / 4) (by norm_num)
      exact (ArithmeticFunction.vonMangoldt_le_log).trans (this.trans_eq (by ring))
    have h2 : ((m ^ (i + 2) : ℕ) : ℝ) ^ (-(3 / 4) : ℝ) =
        ((m : ℝ) ^ (-(3 / 4) : ℝ)) ^ i * (m : ℝ) ^ (-(3 / 2) : ℝ) := by
      rw [← Real.rpow_natCast _ i, ← Real.rpow_mul hm0.le, ← Real.rpow_add hm0]
      push_cast
      rw [← Real.rpow_natCast _ (i + 2), ← Real.rpow_mul hm0.le]
      congr 1; push_cast; ring
    have h3 : (m : ℝ) ^ (-(3 / 4) : ℝ) ≤ ρ :=
      Real.rpow_le_rpow_of_nonpos (by norm_num) hm2 (by norm_num)
    have h4 : (m : ℝ) ^ (1 / 4 : ℝ) * (m : ℝ) ^ (-(3 / 2) : ℝ) = (m : ℝ) ^ (-(5 / 4) : ℝ) := by
      rw [← Real.rpow_add hm0]; norm_num
    rw [h2]
    calc _ ≤ 4 * (m : ℝ) ^ (1 / 4 : ℝ) * (ρ ^ i * (m : ℝ) ^ (-(3 / 2) : ℝ)) := by gcongr
      _ = 4 * ((m : ℝ) ^ (1 / 4 : ℝ) * (m : ℝ) ^ (-(3 / 2) : ℝ)) * ρ ^ i := by ring
      _ = _ := by rw [h4]
  -- every `n` in the support is such a power
  have hsec : ∀ n : Function.support h, ∃ x, e x = n := by
    rintro ⟨n, hn⟩
    have hn1 : n ∈ {p : ℕ | p.Prime}ᶜ := Set.mem_of_indicator_ne_zero hn
    have hn2 : ArithmeticFunction.vonMangoldt n ≠ 0 := by
      intro h0
      apply hn
      rw [hh, Set.indicator_of_mem hn1, h0, zero_mul]
    obtain ⟨p, j, hp, hj, rfl⟩ :=
      (isPrimePow_nat_iff n).1 (ArithmeticFunction.vonMangoldt_ne_zero_iff.1 hn2)
    have : j ≠ 1 := by
      rintro rfl
      exact hn1 (by simpa using hp)
    exact ⟨(p, j - 2), by simp only [e]; congr 1; omega⟩
  choose s hs using hsec
  have hinj : Function.Injective s := fun a b hab => Subtype.ext (by rw [← hs a, ← hs b, hab])
  have := hpull.comp_injective hinj
  have h5 : Summable (h ∘ ((↑) : Function.support h → ℕ)) :=
    this.congr fun n => by simp [hs]
  have h6 := summable_subtype_iff_indicator.1 h5
  rwa [Set.indicator_support] at h6

/-- Proper prime powers carry negligible mass:
`∑ Λ(n) w(n) - ∑_{p prime} log p · w(p) → 0`. -/
theorem tendsto_vonMangoldt_sub_mass_primes {δ : ℕ} (hδ : 1 ≤ δ) :
    Tendsto (fun k : ℕ => ∑' n : ℕ, ArithmeticFunction.vonMangoldt n * w δ k n
      - mass δ k {p : ℕ | p.Prime}) atTop (𝓝 0) := by
  have hd : (0 : ℝ) < δ := by exact_mod_cast hδ
  set S := ∑' n : ℕ, {p : ℕ | p.Prime}ᶜ.indicator
      (fun n : ℕ => ArithmeticFunction.vonMangoldt n * (n : ℝ) ^ (-(3 / 4) : ℝ)) n
  have key : ∀ k : ℕ, ∑' n : ℕ, ArithmeticFunction.vonMangoldt n * w δ k n
      - mass δ k {p : ℕ | p.Prime} = ∑' n : ℕ, {p : ℕ | p.Prime}ᶜ.indicator
        (fun n : ℕ => ArithmeticFunction.vonMangoldt n * w δ k n) n := by
    intro k
    unfold mass
    rw [← (summable_vonMangoldt_mul_w hδ k).tsum_sub ((summable_W hδ k).indicator _)]
    refine tsum_congr fun n => ?_
    by_cases hn : n.Prime
    · simp [hn, W, ArithmeticFunction.vonMangoldt_apply_prime hn]
    · simp [hn]
  have hlim : Tendsto (fun k : ℕ => (δ : ℝ) * ((δ : ℝ) / (δ + 1 / 4)) ^ k * S) atTop (𝓝 0) := by
    have := ((tendsto_pow_atTop_nhds_zero_of_lt_one (r := (δ : ℝ) / (δ + 1 / 4)) (by positivity)
      ((div_lt_one (by positivity)).2 (by linarith))).const_mul (δ : ℝ)).mul_const S
    simpa using this
  refine squeeze_zero (fun k => ?_) (fun k => ?_) hlim
  · rw [key]
    exact tsum_nonneg fun n => Set.indicator_nonneg
      (fun n _ => mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (w_nonneg δ k n)) n
  · rw [key, ← tsum_mul_left]
    refine ((summable_vonMangoldt_mul_w hδ k).indicator _).tsum_le_tsum (fun n => ?_)
      (summable_vonMangoldt_nonprime.mul_left _)
    by_cases hn : n.Prime
    · simp [hn]
    · have hn' : n ∈ {p : ℕ | p.Prime}ᶜ := hn
      rw [Set.indicator_of_mem hn', Set.indicator_of_mem hn']
      have h1 := w_le_rpow (A := (δ : ℝ) + 1 / 4) (by positivity) δ k n
      have e1 : (δ : ℝ) + 1 / 4 - δ - 1 = -(3 / 4) := by ring
      rw [e1] at h1
      calc _ ≤ ArithmeticFunction.vonMangoldt n * _ :=
            mul_le_mul_of_nonneg_left h1 ArithmeticFunction.vonMangoldt_nonneg
        _ = _ := by ring

end Gauss
