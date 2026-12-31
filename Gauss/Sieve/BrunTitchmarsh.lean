import Gauss.Sieve.Selberg

/-!
# Brun–Titchmarsh for the residue class `1` modulo a prime (Agent D)

We apply the Selberg sieve of `Gauss.Sieve.Selberg` to `{1 + q m : 1 ≤ m ≤ t / q}`, sifting by the
primes `p ≤ N`, `p ≠ q`, with `N ≈ (t / q) ^ (1 / 3)`.  The lower bound
`G(N) ≥ (1 - 1 / q) log (N + 1)` comes from grouping `∑_{n ≤ N} 1 / n` by the set of primes
other than `q` that divide `n`.
-/

open Finset Nat ArithmeticFunction

namespace Gauss.Sieve

/-- primes `≤ N` other than `q` -/
def sievePrimes (q N : ℕ) : Finset ℕ := (Icc 1 N).filter (fun p => p.Prime ∧ p ≠ q)

lemma prime_of_mem_sievePrimes {q N p : ℕ} (h : p ∈ sievePrimes q N) : p.Prime :=
  (mem_filter.mp h).2.1

lemma squarefree_prod_primes (T : Finset ℕ) (h : ∀ p ∈ T, p.Prime) :
    Squarefree (∏ p ∈ T, p) := by
  have := Nat.primeFactors_prod h
  have h0 : ∏ p ∈ T, p ≠ 0 := prod_ne_zero_iff.mpr fun p hp => (h p hp).ne_zero
  rw [Nat.squarefree_iff_factorization_le_one h0]
  intro p
  rw [Nat.factorization_prod fun p hp => (h p hp).ne_zero, Finsupp.finsetSum_apply]
  calc _ = ∑ i ∈ T, if i = p then 1 else 0 := by
        refine sum_congr rfl fun i hi => ?_
        rw [(h i hi).factorization, Finsupp.single_apply]
    _ ≤ 1 := by rw [sum_ite_eq']; split_ifs <;> simp

/-- The arithmetic function `n ↦ 1/n`. -/
noncomputable def invFun : ArithmeticFunction ℝ := ⟨fun n => (n : ℝ)⁻¹, by simp⟩

lemma invFun_apply (n : ℕ) : invFun n = (n : ℝ)⁻¹ := rfl

/-- The sieve problem for `{1 + q m : 1 ≤ m ≤ M}`. -/
noncomputable def btSieve (q N M : ℕ) : BoundingSieve where
  support := (Ioc 0 M).image (fun m => q * m + 1)
  prodPrimes := ∏ p ∈ sievePrimes q N, p
  prodPrimes_squarefree := squarefree_prod_primes _ fun _ => prime_of_mem_sievePrimes
  weights := fun _ => 1
  weights_nonneg := fun _ => zero_le_one
  totalMass := M
  nu := invFun
  nu_mult := ⟨by simp [invFun_apply], fun {m n} _ => by simp [invFun_apply, mul_comm]⟩
  nu_pos_of_prime := fun p hp _ => by
    rw [invFun_apply]; exact inv_pos.mpr (by exact_mod_cast hp.pos)
  nu_lt_one_of_prime := fun p hp _ => by
    rw [invFun_apply]; exact inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.one_lt)

lemma coprime_of_dvd {q N M d : ℕ} (hq : q.Prime) (hd : d ∣ (btSieve q N M).prodPrimes) :
    Nat.Coprime q d := by
  refine Nat.Coprime.coprime_dvd_right hd ?_
  change Nat.Coprime q (∏ p ∈ sievePrimes q N, p)
  refine Nat.Coprime.prod_right fun p hp => ?_
  exact (Nat.coprime_primes hq (prime_of_mem_sievePrimes hp)).mpr (mem_filter.mp hp).2.2.symm

lemma abs_rem_le {q N M d : ℕ} (hq : q.Prime) (hd : d ∣ (btSieve q N M).prodPrimes) :
    |(btSieve q N M).rem d| ≤ 1 := by
  have hcop := coprime_of_dvd hq hd
  have hd0 : 0 < d := Nat.pos_of_ne_zero
    (ne_zero_of_dvd_ne_zero BoundingSieve.prodPrimes_ne_zero hd)
  have : NeZero d := ⟨hd0.ne'⟩
  have hinj : Set.InjOn (fun m => q * m + 1) (Ioc 0 M : Finset ℕ) := by
    intro a _ b _ h
    exact Nat.eq_of_mul_eq_mul_left hq.pos (Nat.succ_injective h)
  set v : ℕ := (-(q : ZMod d)⁻¹).val
  have hv : ∀ m : ℕ, d ∣ q * m + 1 ↔ m ≡ v [MOD d] := by
    intro m
    have hu := ZMod.coe_mul_inv_eq_one q hcop
    rw [← ZMod.natCast_eq_zero_iff, ← ZMod.natCast_eq_natCast_iff, ZMod.natCast_zmod_val]
    push_cast
    constructor
    · intro h; linear_combination (q : ZMod d)⁻¹ * h - (m : ZMod d) * hu
    · intro h; rw [h]; linear_combination -hu
  have h1 : (btSieve q N M).multSum d = (#{m ∈ Ioc 0 M | m ≡ v [MOD d]} : ℝ) := by
    change ∑ n ∈ (Ioc 0 M).image (fun m => q * m + 1), (if d ∣ n then (1 : ℝ) else 0) = _
    rw [sum_image hinj]
    simp only [hv, sum_boole]
  have h2 := Nat.Ioc_filter_modEq_card 0 M hd0 v
  rw [max_eq_left (sub_nonneg.mpr (Int.floor_le_floor (by gcongr; simp)))] at h2
  have e1 := Int.floor_le (((M : ℚ) - v) / d)
  have e2 := Int.lt_floor_add_one (((M : ℚ) - v) / d)
  have e3 := Int.floor_le ((((0 : ℕ) : ℚ) - v) / d)
  have e4 := Int.lt_floor_add_one ((((0 : ℕ) : ℚ) - v) / d)
  have h3 : |((#{m ∈ Ioc 0 M | m ≡ v [MOD d]} : ℕ) : ℚ) - (M : ℚ) / d| ≤ 1 := by
    have h2' : ((#{m ∈ Ioc 0 M | m ≡ v [MOD d]} : ℕ) : ℚ) =
        (⌊((M : ℚ) - v) / d⌋ : ℚ) - ⌊(((0 : ℕ) : ℚ) - v) / d⌋ := by
      exact_mod_cast congrArg (Int.cast : ℤ → ℚ) h2
    rw [h2', abs_le]
    have h6 : (M : ℚ) / d = ((M : ℚ) - v) / d - (((0 : ℕ) : ℚ) - v) / d := by
      rw [← sub_div]; push_cast; ring
    rw [h6]
    constructor <;> linarith
  have h4 : |(#{m ∈ Ioc 0 M | m ≡ v [MOD d]} : ℝ) - (M : ℝ) / d| ≤ 1 := by
    have h5 := (Rat.cast_le (K := ℝ)).mpr h3
    push_cast at h5
    exact h5
  rw [BoundingSieve.rem, h1]
  change |_ - (d : ℝ)⁻¹ * (M : ℝ)| ≤ 1
  rwa [inv_mul_eq_div]

/-- `n ↦ 1/n` as a monoid hom. -/
noncomputable def invHom : ℕ →* ℝ where
  toFun n := (n : ℝ)⁻¹
  map_one' := by simp
  map_mul' a b := by simp [mul_comm]

/-- product of the primes dividing `n` other than `q` -/
def rad' (q n : ℕ) : ℕ := ∏ p ∈ n.primeFactors.erase q, p

lemma fiber_le {q N M l : ℕ} (hq : q.Prime) (hl : l ∣ (btSieve q N M).prodPrimes) :
    ∑ n ∈ Icc 1 N with rad' q n = l, (n : ℝ)⁻¹ ≤
      (1 - (q : ℝ)⁻¹)⁻¹ * (btSieve q N M).selbergTerms l := by
  have hcop := coprime_of_dvd hq hl
  have hl0 : l ≠ 0 := ne_zero_of_dvd_ne_zero BoundingSieve.prodPrimes_ne_zero hl
  have hqn : q ∉ l.primeFactors := fun h =>
    hq.one_lt.ne' (Nat.Coprime.eq_one_of_dvd hcop (Nat.dvd_of_mem_primeFactors h))
  set T := insert q l.primeFactors
  have hH := (EulerProduct.summable_and_hasSum_factoredNumbers_prod_filter_prime_geometric
    (f := invHom) (fun {p} hp => by
      change ‖(p : ℝ)⁻¹‖ < 1
      rw [norm_inv, Real.norm_natCast]
      exact inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.one_lt)) T).2
  have hT : T.filter Nat.Prime = T := filter_true_of_mem fun p hp => by
    rcases mem_insert.mp hp with rfl | h
    · exact hq
    · exact Nat.prime_of_mem_primeFactors h
  rw [hT, prod_insert hqn] at hH
  have hsel : (btSieve q N M).selbergTerms l =
      (l : ℝ)⁻¹ * ∏ p ∈ l.primeFactors, (1 - invHom p)⁻¹ :=
    BoundingSieve.selbergTerms_apply l
  rw [hsel, mul_left_comm]
  change _ ≤ (l : ℝ)⁻¹ * ((1 - invHom q)⁻¹ * _)
  have hfac : ∀ n ∈ (Icc 1 N).filter (fun n => rad' q n = l),
      ∃ m ∈ Nat.factoredNumbers T, n = l * m ∧ n / l = m := by
    intro n hn
    rw [mem_filter, mem_Icc] at hn
    have hn0 : n ≠ 0 := by omega
    have hln : l ∣ n := by
      rw [← hn.2]
      exact (prod_dvd_prod_of_subset _ _ _ (erase_subset _ _)).trans (Nat.prod_primeFactors_dvd n)
    obtain ⟨m, rfl⟩ := hln
    refine ⟨m, ?_, rfl, Nat.mul_div_cancel_left m (Nat.pos_of_ne_zero hl0)⟩
    have hm0 : m ≠ 0 := right_ne_zero_of_mul hn0
    refine Nat.mem_factoredNumbers_of_primeFactors_subset hm0 ?_
    have hpf : l.primeFactors = (l * m).primeFactors.erase q := by
      conv_lhs => rw [← hn.2]
      exact Nat.primeFactors_prod fun p hp => Nat.prime_of_mem_primeFactors (mem_of_mem_erase hp)
    intro p hp
    by_cases hpq : p = q
    · subst hpq; exact mem_insert_self _ _
    · refine mem_insert_of_mem ?_
      rw [hpf]
      exact mem_erase.mpr ⟨hpq, Nat.primeFactors_mono (dvd_mul_left m l) hn0 hp⟩
  have hsum : ∑ n ∈ Icc 1 N with rad' q n = l, (n : ℝ)⁻¹ =
      (l : ℝ)⁻¹ * ∑ n ∈ Icc 1 N with rad' q n = l, (((n / l : ℕ)) : ℝ)⁻¹ := by
    rw [mul_sum]
    refine sum_congr rfl fun n hn => ?_
    obtain ⟨m, -, rfl, h⟩ := hfac n hn
    rw [h]; push_cast; rw [mul_inv]
  rw [hsum]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hS := hasSum_subtype_iff_indicator.mp hH
  have hinj : Set.InjOn (fun n => n / l) ((Icc 1 N).filter (fun n => rad' q n = l) : Finset ℕ) := by
    intro a ha b hb h
    obtain ⟨m, -, rfl, h1⟩ := hfac a ha
    obtain ⟨m', -, rfl, h2⟩ := hfac b hb
    simp only [h1, h2] at h
    rw [h]
  calc _ = ∑ m ∈ ((Icc 1 N).filter (fun n => rad' q n = l)).image (fun n => n / l),
            (Nat.factoredNumbers T).indicator invHom m := by
        rw [sum_image hinj]
        refine sum_congr rfl fun n hn => ?_
        obtain ⟨m, hm, rfl, h1⟩ := hfac n hn
        simp only [h1]
        rw [Set.indicator_of_mem hm]; rfl
    _ ≤ _ := by
        refine sum_le_hasSum _ (fun m _ => ?_) hS
        refine Set.indicator_nonneg (fun m _ => ?_) m
        change 0 ≤ (m : ℝ)⁻¹
        positivity

lemma log_le_G {q N M : ℕ} (hq : q.Prime) :
    Real.log (N + 1) ≤ (1 - (q : ℝ)⁻¹)⁻¹ * G (btSieve q N M) N := by
  have h := log_add_one_le_harmonic N
  rw [harmonic_eq_sum_Icc] at h
  push_cast at h
  refine h.trans ?_
  have hP := BoundingSieve.prodPrimes_ne_zero (s := btSieve q N M)
  have hmaps : ∀ n ∈ Icc 1 N, rad' q n ∈ (btSieve q N M).prodPrimes.divisors.filter (· ≤ N) := by
    intro n hn
    rw [mem_Icc] at hn
    have hn0 : n ≠ 0 := by omega
    have hdvd : rad' q n ∣ n :=
      (prod_dvd_prod_of_subset _ _ _ (erase_subset _ _)).trans (Nat.prod_primeFactors_dvd n)
    refine mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨?_, hP⟩, (Nat.le_of_dvd (by omega) hdvd).trans hn.2⟩
    change ∏ p ∈ n.primeFactors.erase q, p ∣ ∏ p ∈ sievePrimes q N, p
    refine prod_dvd_prod_of_subset _ _ _ fun p hp => ?_
    have hp' := mem_erase.mp hp
    have hpp := Nat.prime_of_mem_primeFactors hp'.2
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hpp.one_lt.le, (Nat.le_of_mem_primeFactors hp'.2).trans hn.2⟩,
      hpp, hp'.1⟩
  rw [← sum_fiberwise_of_maps_to hmaps, G, mul_sum]
  exact sum_le_sum fun l hl => fiber_le hq (Nat.dvd_of_mem_divisors (mem_filter.mp hl).1)

lemma ncard_le {q N : ℕ} (hq : q.Prime) (hN : 1 ≤ N) {t : ℝ} (ht : 0 ≤ t) :
    (({p : ℕ | p.Prime ∧ p ≡ 1 [MOD q] ∧ (p : ℝ) ≤ t}).ncard : ℝ) ≤
      t / (((q : ℝ) - 1) * Real.log (N + 1)) + (N : ℝ) ^ 2 + N := by
  have hq1 : (1 : ℝ) < q := by exact_mod_cast hq.one_lt
  have hq0 : (0 : ℝ) < q := by linarith
  set M := ⌊t / q⌋₊
  have hM : (M : ℝ) ≤ t / q := Nat.floor_le (by positivity)
  set s := btSieve q N M
  have hsift := siftedSum_le (s := s) hN fun d hd => abs_rem_le hq hd
  have hG := G_pos (s := s) hN
  have hlog : 0 < Real.log (N + 1) := Real.log_pos (by
    have : (1 : ℝ) ≤ N := by exact_mod_cast hN
    linarith)
  have hmain : s.totalMass / G s N ≤ t / (((q : ℝ) - 1) * Real.log (N + 1)) := by
    change (M : ℝ) / G s N ≤ _
    have h1 := log_le_G (N := N) (M := M) hq
    have h2 : (1 - (q : ℝ)⁻¹)⁻¹ = q / (q - 1) := by
      have : (q : ℝ) - 1 ≠ 0 := by linarith
      field_simp
    rw [h2] at h1
    have h3 : ((q : ℝ) - 1) * Real.log (N + 1) ≤ q * G s N := by
      calc _ ≤ ((q : ℝ) - 1) * (q / (q - 1) * G s N) :=
            mul_le_mul_of_nonneg_left h1 (by linarith)
        _ = _ := by
            have : (q : ℝ) - 1 ≠ 0 := by linarith
            field_simp
    calc (M : ℝ) / G s N ≤ (t / q) / G s N := by gcongr
      _ = t / (q * G s N) := by rw [div_div]
      _ ≤ _ := div_le_div_of_nonneg_left ht (mul_pos (by linarith) hlog) h3
  have hcount : ({p : ℕ | p.Prime ∧ p ≡ 1 [MOD q] ∧ (p : ℝ) ≤ t}).ncard ≤
      #(s.support.filter (fun n => Nat.Coprime s.prodPrimes n)) + N := by
    have hsub : {p : ℕ | p.Prime ∧ p ≡ 1 [MOD q] ∧ (p : ℝ) ≤ t} ⊆
        ((s.support.filter (fun n => Nat.Coprime s.prodPrimes n) ∪ Icc 1 N : Finset ℕ) : Set ℕ) := by
      rintro p ⟨hp, hmod, hpt⟩
      rw [mem_coe, mem_union]
      by_cases hpN : p ≤ N
      · exact Or.inr (mem_Icc.mpr ⟨hp.one_lt.le, hpN⟩)
      · left
        refine mem_filter.mpr ⟨?_, ?_⟩
        · obtain ⟨m, hm⟩ := (Nat.modEq_iff_dvd' hp.one_lt.le).mp hmod.symm
          have hpm : q * m + 1 = p := by have := hp.one_lt; omega
          refine mem_image.mpr ⟨m, mem_Ioc.mpr ⟨?_, ?_⟩, hpm⟩
          · rcases Nat.eq_zero_or_pos m with rfl | h
            · exact absurd hpm.symm (by simpa using hp.one_lt.ne')
            · exact h
          · refine Nat.le_floor ?_
            rw [le_div_iff₀ hq0]
            have : (q : ℝ) * m + 1 = p := by exact_mod_cast hpm
            linarith
        · change Nat.Coprime (∏ r ∈ sievePrimes q N, r) p
          refine Nat.Coprime.prod_left fun r hr => ?_
          have hr' := mem_filter.mp hr
          refine (Nat.coprime_primes hr'.2.1 hp).mpr ?_
          have := (mem_Icc.mp hr'.1).2
          omega
    calc _ ≤ _ := Set.ncard_le_ncard hsub (Finset.finite_toSet _)
      _ = _ := Set.ncard_coe_finset _
      _ ≤ _ := card_union_le _ _
      _ = _ := by simp
  have hs : s.siftedSum = #(s.support.filter (fun n => Nat.Coprime s.prodPrimes n)) := by
    change ∑ d ∈ s.support, (if Nat.Coprime s.prodPrimes d then (1 : ℝ) else 0) = _
    rw [sum_boole]
  have hcount' : (({p : ℕ | p.Prime ∧ p ≡ 1 [MOD q] ∧ (p : ℝ) ≤ t}).ncard : ℝ) ≤
      s.siftedSum + N := by rw [hs]; exact_mod_cast hcount
  linarith

end Gauss.Sieve

namespace Gauss
open Gauss.Sieve

/-- Brun–Titchmarsh with constant `4`: for `q` prime and `t ≥ M₀ q`,
`#{p ≤ t prime : p ≡ 1 mod q} ≤ 4 t / ((q - 1) log (t / q))`. -/
theorem brunTitchmarsh : ∃ M₀ : ℝ, 1 < M₀ ∧ ∀ q : ℕ, q.Prime → ∀ t : ℝ, M₀ * q ≤ t →
    (({p : ℕ | p.Prime ∧ p ≡ 1 [MOD q] ∧ (p : ℝ) ≤ t}).ncard : ℝ) ≤
      4 * t / (((q : ℝ) - 1) * Real.log (t / q)) := by
  refine ⟨12 ^ 6, by norm_num, fun q hq t ht => ?_⟩
  have hq1 : (1 : ℝ) < q := by exact_mod_cast hq.one_lt
  have hq0 : (0 : ℝ) < q := by linarith
  have hx : (12 : ℝ) ^ 6 ≤ t / q := (le_div_iff₀ hq0).mpr ht
  set x := t / q
  have hx0 : 0 < x := lt_of_lt_of_le (by positivity) hx
  have htx : t = x * q := by simp only [x]; field_simp
  have ht0 : 0 < t := by rw [htx]; positivity
  -- `y = x ^ (1/6)`
  obtain ⟨y, hy0, hyx⟩ : ∃ y : ℝ, 0 < y ∧ y ^ 6 = x :=
    ⟨x ^ ((6 : ℕ) : ℝ)⁻¹, by positivity, Real.rpow_inv_natCast_pow hx0.le (by norm_num)⟩
  have hy : 12 ≤ y := by
    rw [← hyx] at hx
    exact (pow_le_pow_iff_left₀ (by norm_num) hy0.le (by norm_num)).mp hx
  have hly : Real.log y ≤ y := (Real.log_le_sub_one_of_pos hy0).trans (by linarith)
  have hly0 : 0 < Real.log y := Real.log_pos (by linarith)
  have hlx : Real.log x = 6 * Real.log y := by rw [← hyx, Real.log_pow]; norm_num
  set N := ⌊y ^ 2⌋₊
  have hN : 1 ≤ N := Nat.le_floor (by push_cast; nlinarith)
  have hNle : (N : ℝ) ≤ y ^ 2 := Nat.floor_le (by positivity)
  have hNlt : y ^ 2 < N + 1 := Nat.lt_floor_add_one _
  have hlogN : 2 * Real.log y ≤ Real.log (N + 1) := by
    have := Real.log_le_log (by positivity) hNlt.le
    rwa [Real.log_pow] at this
  refine (ncard_le hq hN ht0.le).trans ?_
  have hq1' : 0 < (q : ℝ) - 1 := by linarith
  have h1 : t / (((q : ℝ) - 1) * Real.log (N + 1)) ≤ 3 * (t / (((q : ℝ) - 1) * Real.log x)) := by
    calc _ ≤ t / (((q : ℝ) - 1) * (2 * Real.log y)) := by gcongr
      _ = _ := by rw [hlx]; field_simp; norm_num
  have h2 : (N : ℝ) ^ 2 + N ≤ t / (((q : ℝ) - 1) * Real.log x) := by
    rw [le_div_iff₀ (by rw [hlx]; positivity), hlx]
    have a1 : (N : ℝ) ^ 2 + N ≤ 2 * y ^ 4 := by
      have : (N : ℝ) ^ 2 ≤ (y ^ 2) ^ 2 := by gcongr
      nlinarith [sq_nonneg y, mul_self_nonneg (y ^ 2 - 1), sq_nonneg (y^2)]
    calc _ ≤ (2 * y ^ 4) * (q * (6 * y)) := by
          gcongr
          linarith
      _ = 12 * (y ^ 5 * q) := by ring
      _ ≤ y * (y ^ 5 * q) := by gcongr
      _ = t := by rw [htx, ← hyx]; ring
  have h3 : 4 * t / (((q : ℝ) - 1) * Real.log x) = 4 * (t / (((q : ℝ) - 1) * Real.log x)) := by
    rw [mul_div_assoc]
  rw [h3]; linarith

end Gauss
