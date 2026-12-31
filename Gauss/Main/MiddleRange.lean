import Gauss.Ranges
import Gauss.WeightsBasic
import Gauss.PartialSummation
import Gauss.Sieve.BrunTitchmarsh

/-!
# Range (iii): witnesses `e^{a k} < q ≤ e^{b k}` via Brun–Titchmarsh (Agent F3)
-/

open Filter

namespace Gauss

/-- The bound for a single prime `q`, from Brun–Titchmarsh and partial summation. -/
lemma mass_Mid_le {δ : ℕ} (hδ : 1 ≤ δ) (k : ℕ) {M₀ J : ℝ} (hJ : 1 < J) (hM : M₀ ≤ J)
    (hBT : ∀ q : ℕ, q.Prime → ∀ t : ℝ, M₀ * q ≤ t →
      (({p : ℕ | p.Prime ∧ p ≡ 1 [MOD q] ∧ (p : ℝ) ≤ t}).ncard : ℝ) ≤
        4 * t / (((q : ℝ) - 1) * Real.log (t / q)))
    {q : ℕ} (hq : q.Prime) :
    mass δ k (Mid q J) ≤
      4 / (((q : ℝ) - 1) * Real.log J) * ((k + 1) / δ + Real.sqrt (k + 1)) := by
  have hq1 : (1 : ℝ) < q := by exact_mod_cast hq.one_lt
  have hq0 : (0 : ℝ) < q := by linarith
  have hq1' : 0 < (q : ℝ) - 1 := by linarith
  have hlJ : 0 < Real.log J := Real.log_pos hJ
  refine mass_le_of_count_le hδ k (T₀ := q * J) (by positivity) (by nlinarith)
    (fun n hn => hn.2.2) fun t ht => ?_
  have hJt : J ≤ t / q := by rw [le_div_iff₀ hq0]; linarith
  have ht0 : 0 < t := lt_of_lt_of_le (by positivity) ht
  have hfin : {p : ℕ | p.Prime ∧ p ≡ 1 [MOD q] ∧ (p : ℝ) ≤ t}.Finite :=
    (Set.finite_Iic ⌊t⌋₊).subset fun p hp => Nat.le_floor hp.2.2
  have hsub : Mid q J ∩ {n : ℕ | (n : ℝ) ≤ t} ⊆
      {p : ℕ | p.Prime ∧ p ≡ 1 [MOD q] ∧ (p : ℝ) ≤ t} :=
    fun p hp => ⟨hp.1.1, hp.1.2.1, hp.2⟩
  calc ((Mid q J ∩ {n : ℕ | (n : ℝ) ≤ t}).ncard : ℝ)
      ≤ ({p : ℕ | p.Prime ∧ p ≡ 1 [MOD q] ∧ (p : ℝ) ≤ t}.ncard : ℝ) := by
        exact_mod_cast Set.ncard_le_ncard hsub hfin
    _ ≤ 4 * t / (((q : ℝ) - 1) * Real.log (t / q)) := hBT q hq t (by nlinarith)
    _ ≤ 4 * t / (((q : ℝ) - 1) * Real.log J) := by gcongr
    _ = _ := by ring

/-- `∑ 1/(q-1)` over the primes in `(e^u, e^v]`. -/
lemma sum_inv_sub_one_midPrimes_le {u v : ℝ} (hu : 1 < u) (huv : u ≤ v) :
    ∑ q ∈ midPrimes (Real.exp u) (Real.exp v), 1 / ((q : ℝ) - 1) ≤
      (1 + 2 / u) * (Real.log 4 * (1 + v - (u - Real.log 2)) / (u - Real.log 2)) := by
  have hl2 : Real.log 2 < 1 := by linarith [Real.log_two_lt_d9]
  have hl4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have hexp : u + 1 ≤ Real.exp u := Real.add_one_le_exp u
  have hYZ : ⌊Real.exp u⌋₊ ≤ ⌊Real.exp v⌋₊ := Nat.floor_le_floor (Real.exp_le_exp.mpr huv)
  have hY2 : 2 ≤ ⌊Real.exp u⌋₊ := Nat.le_floor (by push_cast; linarith)
  have hlt : Real.exp u < ⌊Real.exp u⌋₊ + 1 := Nat.lt_floor_add_one _
  have hZle : (⌊Real.exp v⌋₊ : ℝ) ≤ Real.exp v := Nat.floor_le (Real.exp_pos v).le
  have hsum := sum_inv_primes_le hY2 hYZ
  unfold midPrimes
  set Y := ⌊Real.exp u⌋₊
  set Z := ⌊Real.exp v⌋₊
  have hY2' : (2 : ℝ) ≤ Y := by exact_mod_cast hY2
  have hZ0 : (0 : ℝ) < Z := by
    have : (Y : ℝ) ≤ Z := by exact_mod_cast hYZ
    linarith
  have hYhalf : Real.exp u / 2 ≤ Y := by linarith
  have hlogY : u - Real.log 2 ≤ Real.log Y := by
    have := Real.log_le_log (by positivity) hYhalf
    rwa [Real.log_div (Real.exp_pos u).ne' (by norm_num), Real.log_exp] at this
  have hlogZ : Real.log Z ≤ v := by
    have := Real.log_le_log hZ0 hZle
    rwa [Real.log_exp] at this
  have hu2 : 0 < u - Real.log 2 := by linarith
  have hYinv : 1 / (Y : ℝ) ≤ 2 / u := by
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    linarith
  calc ∑ q ∈ (Finset.Ioc Y Z).filter Nat.Prime, 1 / ((q : ℝ) - 1)
      ≤ ∑ q ∈ (Finset.Ioc Y Z).filter Nat.Prime, (1 + 2 / u) * (1 / (q : ℝ)) := by
        refine Finset.sum_le_sum fun q hq => ?_
        have hYq : (Y : ℝ) + 1 ≤ q := by
          exact_mod_cast (Finset.mem_Ioc.mp (Finset.mem_filter.mp hq).1).1
        have h1 : 0 < (q : ℝ) - 1 := by linarith
        have h2 : (q : ℝ) ≠ 0 := by linarith
        have h3 : 1 / ((q : ℝ) - 1) = (1 + 1 / ((q : ℝ) - 1)) * (1 / q) := by
          field_simp
          ring
        have h4 : 1 / ((q : ℝ) - 1) ≤ 1 / Y :=
          one_div_le_one_div_of_le (by linarith) (by linarith)
        rw [h3]
        exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = (1 + 2 / u) * ∑ q ∈ (Finset.Ioc Y Z).filter Nat.Prime, 1 / (q : ℝ) := by
        rw [Finset.mul_sum]
    _ ≤ (1 + 2 / u) * (Real.log 4 * (1 + v - (u - Real.log 2)) / (u - Real.log 2)) := by
        refine mul_le_mul_of_nonneg_left (hsum.trans ?_) (by positivity)
        have : 0 ≤ 1 + v - (u - Real.log 2) := by linarith [Real.log_two_gt_d9]
        exact div_le_div₀ (by positivity)
          (mul_le_mul_of_nonneg_left (by linarith) hl4.le) hu2 hlogY

theorem eventually_sum_mass_Mid_le {δ : ℕ} (hδ : 1 ≤ δ) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k : ℕ in atTop,
      ∑ q ∈ midPrimes (Real.exp (a * k)) (Real.exp (b * k)), mass δ k (Mid q (Real.exp (a * k)))
        ≤ 4 * Real.log 4 * (b / a - 1) / (a * δ) + ε := by
  obtain ⟨M₀, -, hBT⟩ := brunTitchmarsh
  have hδ0 : (0 : ℝ) < δ := by exact_mod_cast hδ
  -- the bound, as a function of `s = 1 / k`, continuous at `0`
  let G : ℝ → ℝ := fun s => 4 / a * ((1 + s) / δ + Real.sqrt (s + s ^ 2)) *
    ((1 + 2 * s / a) * (Real.log 4 * ((1 + Real.log 2) * s + (b - a)) / (a - Real.log 2 * s)))
  have hG0 : G 0 = 4 * Real.log 4 * (b / a - 1) / (a * δ) := by
    simp only [G]
    norm_num
    field_simp
  have hGc : ContinuousAt G 0 := by
    have h : a - Real.log 2 * 0 ≠ 0 := by simpa using ha.ne'
    simp only [G]
    fun_prop (disch := assumption)
  have hlim : Tendsto (fun k : ℕ => G (1 / (k : ℝ))) atTop (nhds (G 0)) :=
    hGc.tendsto.comp tendsto_one_div_atTop_nhds_zero_nat
  have hak : Tendsto (fun k : ℕ => a * (k : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop ha
  filter_upwards [hlim.eventually_lt_const (show G 0 < G 0 + ε by linarith),
    hak.eventually_gt_atTop 1, hak.eventually_ge_atTop M₀, eventually_ge_atTop 1]
    with k hk h1 hM hk1
  rw [← hG0]
  refine le_trans ?_ hk.le
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk1
  have hexp := Real.add_one_le_exp (a * k)
  have hl2 : Real.log 2 < 1 := by linarith [Real.log_two_lt_d9]
  have hR : 0 ≤ ((k : ℝ) + 1) / δ + Real.sqrt (k + 1) := by positivity
  have hsum := sum_inv_sub_one_midPrimes_le h1 (mul_le_mul_of_nonneg_right hab hk0.le)
  calc ∑ q ∈ midPrimes (Real.exp (a * k)) (Real.exp (b * k)), mass δ k (Mid q (Real.exp (a * k)))
      ≤ ∑ q ∈ midPrimes (Real.exp (a * k)) (Real.exp (b * k)),
          4 / (a * k) * ((k + 1) / δ + Real.sqrt (k + 1)) * (1 / ((q : ℝ) - 1)) := by
        refine Finset.sum_le_sum fun q hq => ?_
        refine (mass_Mid_le hδ k (by linarith) (by linarith) hBT
          (Finset.mem_filter.mp hq).2).trans_eq ?_
        rw [Real.log_exp, div_mul_eq_div_div_swap]
        ring
    _ = 4 / (a * k) * ((k + 1) / δ + Real.sqrt (k + 1)) *
          ∑ q ∈ midPrimes (Real.exp (a * k)) (Real.exp (b * k)), 1 / ((q : ℝ) - 1) := by
        rw [Finset.mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = G (1 / (k : ℝ)) := by
        have hs : Real.sqrt (1 / (k : ℝ) + (1 / (k : ℝ)) ^ 2) = Real.sqrt (k + 1) / k := by
          rw [show 1 / (k : ℝ) + (1 / (k : ℝ)) ^ 2 = (k + 1) / (k : ℝ) ^ 2 by field_simp,
            Real.sqrt_div (by positivity), Real.sqrt_sq hk0.le]
        have hd : a * k - Real.log 2 ≠ 0 := by linarith
        have hd' : a - Real.log 2 * (1 / (k : ℝ)) = (a * k - Real.log 2) / k := by field_simp
        simp only [G]
        rw [hs, hd']
        field_simp
        ring

end Gauss
