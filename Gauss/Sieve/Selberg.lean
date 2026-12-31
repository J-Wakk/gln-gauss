import Mathlib

/-!
# Selberg's `Λ²` upper bound sieve (Agent D)

Completion of Mathlib's `Mathlib.NumberTheory.SelbergSieve`: the optimal weights, the bound
`|wt| ≤ 1`, and the resulting bound `siftedSum ≤ X / G(N) + N ^ 2` when all remainders are at
most `1` in absolute value.
-/

open scoped ArithmeticFunction.Moebius
open Finset Nat ArithmeticFunction

namespace Gauss.Sieve

/-- `∑_{l ∣ d ∣ m} μ d = μ l` if `l = m`, else `0`. -/
lemma sum_moebius_between {m l : ℕ} (hm : Squarefree m) (hl : l ∣ m) :
    ∑ d ∈ m.divisors with l ∣ d, (μ d : ℝ) = if l = m then (μ l : ℝ) else 0 := by
  obtain ⟨c, rfl⟩ := hl
  have h0 := hm.ne_zero
  have hl0 : l ≠ 0 := left_ne_zero_of_mul h0
  have hc0 : c ≠ 0 := right_ne_zero_of_mul h0
  have hcop : Nat.Coprime l c := Nat.coprime_of_squarefree_mul hm
  have : (l * c).divisors.filter (l ∣ ·) = c.divisors.image (l * ·) := by
    ext d
    simp only [mem_filter, Nat.mem_divisors, mem_image]
    constructor
    · rintro ⟨⟨h1, -⟩, e, rfl⟩
      exact ⟨e, ⟨Nat.dvd_of_mul_dvd_mul_left (Nat.pos_of_ne_zero hl0) h1, hc0⟩, rfl⟩
    · rintro ⟨e, ⟨he, -⟩, rfl⟩
      exact ⟨⟨Nat.mul_dvd_mul_left l he, h0⟩, dvd_mul_right _ _⟩
  rw [this, sum_image (fun a _ b _ h => Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hl0) h)]
  have h2 : ∀ e ∈ c.divisors, (μ (l * e) : ℝ) = μ l * (μ e : ℝ) := by
    intro e he
    rw [isMultiplicative_moebius.map_mul_of_coprime
      (hcop.coprime_dvd_right (Nat.dvd_of_mem_divisors he))]
    push_cast; rfl
  rw [sum_congr rfl h2, ← mul_sum]
  have h3 : ∑ e ∈ c.divisors, (μ e : ℝ) = if c = 1 then 1 else 0 := by
    have := congrArg (fun f : ArithmeticFunction ℤ => f c) moebius_mul_coe_zeta
    simp only [coe_mul_zeta_apply, one_apply] at this
    exact_mod_cast this
  rw [h3]
  have : l = l * c ↔ c = 1 := by
    constructor
    · intro h; exact (Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hl0) (by rw [mul_one]; exact h)).symm
    · rintro rfl; simp
  simp [this]

variable (s : BoundingSieve) (N : ℕ)

/-- Selberg's `G(N)`. -/
noncomputable def G : ℝ := ∑ l ∈ s.prodPrimes.divisors with l ≤ N, s.selbergTerms l

/-- Selberg's optimal weights. -/
noncomputable def wt (d : ℕ) : ℝ :=
  μ d * (s.nu d)⁻¹ * (G s N)⁻¹ * ∑ l ∈ s.prodPrimes.divisors with d ∣ l ∧ l ≤ N, s.selbergTerms l

variable {s N}

lemma G_pos (hN : 1 ≤ N) : 0 < G s N := by
  apply sum_pos
  · intro l hl
    exact BoundingSieve.selbergTerms_pos (Nat.dvd_of_mem_divisors (mem_filter.mp hl).1)
  · exact ⟨1, by simp [hN, BoundingSieve.prodPrimes_ne_zero]⟩

lemma wt_one (hN : 1 ≤ N) : wt s N 1 = 1 := by
  have h := (G_pos (s := s) hN).ne'
  have : ∑ l ∈ s.prodPrimes.divisors with 1 ∣ l ∧ l ≤ N, s.selbergTerms l = G s N := by
    simp [G]
  rw [wt, this, s.nu_mult.map_one]
  simp [h]

lemma wt_eq_zero {d : ℕ} (h : N < d) : wt s N d = 0 := by
  rw [wt, sum_eq_zero, mul_zero]
  intro l hl
  simp only [mem_filter, Nat.mem_divisors] at hl
  have := Nat.le_of_dvd (Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero hl.1.2 hl.1.1)) hl.2.1
  omega

lemma wt_diag {l : ℕ} (hl : l ∣ s.prodPrimes) :
    ∑ d ∈ s.prodPrimes.divisors, (if l ∣ d then s.nu d * wt s N d else 0) =
      (G s N)⁻¹ * if l ≤ N then μ l * s.selbergTerms l else 0 := by
  have h1 : ∀ d ∈ s.prodPrimes.divisors, (if l ∣ d then s.nu d * wt s N d else 0) =
      ∑ m ∈ s.prodPrimes.divisors with m ≤ N, (G s N)⁻¹ * s.selbergTerms m *
        (if d ∣ m ∧ l ∣ d then (μ d : ℝ) else 0) := by
    intro d hd
    have := BoundingSieve.nu_ne_zero (Nat.dvd_of_mem_divisors hd)
    by_cases hld : l ∣ d
    · simp only [hld, ite_true, and_true, wt, mul_ite, mul_zero]
      rw [← sum_filter, filter_filter, mul_sum, mul_sum]
      simp only [and_comm]
      refine sum_congr rfl fun m _ => ?_
      field_simp
    · simp [hld]
  rw [sum_congr rfl h1, sum_comm]
  have h2 : ∀ m ∈ s.prodPrimes.divisors.filter (· ≤ N),
      ∑ d ∈ s.prodPrimes.divisors, (G s N)⁻¹ * s.selbergTerms m *
        (if d ∣ m ∧ l ∣ d then (μ d : ℝ) else 0) =
      if l = m then (G s N)⁻¹ * (μ l * s.selbergTerms l) else 0 := by
    intro m hm
    have hmP := Nat.dvd_of_mem_divisors (mem_filter.mp hm).1
    rw [← mul_sum, ← sum_filter, ← filter_filter,
      Nat.divisors_filter_dvd_of_dvd BoundingSieve.prodPrimes_ne_zero hmP]
    by_cases hlm : l ∣ m
    · rw [sum_moebius_between (BoundingSieve.squarefree_of_dvd_prodPrimes hmP) hlm]
      split_ifs with h
      · subst h; ring
      · simp
    · rw [ite_eq_right (fun h : l = m => hlm (h ▸ dvd_rfl)), sum_eq_zero, mul_zero]
      intro d hd
      simp only [mem_filter, Nat.mem_divisors] at hd
      exact absurd (hd.2.trans hd.1.1) hlm
  rw [sum_congr rfl h2, sum_ite_eq]
  simp [hl, BoundingSieve.prodPrimes_ne_zero]

lemma mainSum_wt (hN : 1 ≤ N) :
    s.mainSum (BoundingSieve.lambdaSquared (wt s N)) = (G s N)⁻¹ := by
  rw [BoundingSieve.mainSum_lambdaSquared_eq_sum_mul_sum_sq]
  have : ∀ l ∈ s.prodPrimes.divisors, (s.selbergTerms l)⁻¹ *
      (∑ d ∈ s.prodPrimes.divisors, if l ∣ d then s.nu d * wt s N d else 0) ^ 2 =
      (G s N)⁻¹ ^ 2 * if l ≤ N then s.selbergTerms l else 0 := by
    intro l hl
    have hlP := Nat.dvd_of_mem_divisors hl
    rw [wt_diag hlP]
    have hg := (BoundingSieve.selbergTerms_pos hlP).ne'
    split_ifs
    · have hmu : (μ l : ℝ) ^ 2 = 1 := by
        exact_mod_cast moebius_sq_eq_one_of_squarefree
          (BoundingSieve.squarefree_of_dvd_prodPrimes hlP)
      field_simp
      rw [hmu]
    · simp
  rw [sum_congr rfl this, ← mul_sum, ← sum_filter]
  change _ * G s N = _
  have h := (G_pos (s := s) hN).ne'
  field_simp

lemma abs_wt_le_one (hN : 1 ≤ N) {d : ℕ} (hd : d ∣ s.prodPrimes) : |wt s N d| ≤ 1 := by
  have hG := G_pos (s := s) hN
  have hP := BoundingSieve.prodPrimes_ne_zero (s := s)
  have hd0 : 0 < d := Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero hP hd)
  have hnu := BoundingSieve.nu_pos_of_dvd_prodPrimes hd
  have hmu : |(μ d : ℝ)| ≤ 1 := by exact_mod_cast abs_moebius_le_one
  have hgn : ∀ l ∈ s.prodPrimes.divisors.filter (fun l => d ∣ l ∧ l ≤ N), 0 ≤ s.selbergTerms l :=
    fun l hl => (BoundingSieve.selbergTerms_pos (Nat.dvd_of_mem_divisors (mem_filter.mp hl).1)).le
  have key : (s.nu d)⁻¹ * ∑ l ∈ s.prodPrimes.divisors with d ∣ l ∧ l ≤ N, s.selbergTerms l
      ≤ G s N := by
    have hsum := BoundingSieve.sum_divisors_selbergTerms_eq_selbergTerms_mul_nu_inv hd
    rw [← sum_filter, Nat.divisors_filter_dvd_of_dvd hP hd] at hsum
    -- facts about l
    have hfac : ∀ l ∈ s.prodPrimes.divisors.filter (fun l => d ∣ l ∧ l ≤ N),
        ∃ e, l = d * e ∧ Nat.Coprime d e ∧ l / d = e := by
      intro l hl
      simp only [mem_filter, Nat.mem_divisors] at hl
      obtain ⟨e, rfl⟩ := hl.2.1
      exact ⟨e, rfl, Nat.coprime_of_squarefree_mul
        (BoundingSieve.squarefree_of_dvd_prodPrimes hl.1.1), Nat.mul_div_cancel_left e hd0⟩
    calc _ = ∑ l ∈ s.prodPrimes.divisors with d ∣ l ∧ l ≤ N, ∑ k ∈ d.divisors,
              s.selbergTerms (k * (l / d)) := by
            rw [mul_sum]
            refine sum_congr rfl fun l hl => ?_
            obtain ⟨e, rfl, hc, he⟩ := hfac l hl
            rw [he, BoundingSieve.selbergTerms_isMultiplicative.map_mul_of_coprime hc,
              ← mul_assoc, mul_comm (s.nu d)⁻¹, ← hsum, sum_mul]
            refine sum_congr rfl fun k hk => ?_
            rw [BoundingSieve.selbergTerms_isMultiplicative.map_mul_of_coprime
              (hc.coprime_dvd_left (Nat.dvd_of_mem_divisors hk))]
      _ = ∑ x ∈ (s.prodPrimes.divisors.filter (fun l => d ∣ l ∧ l ≤ N)) ×ˢ d.divisors,
              s.selbergTerms (x.2 * (x.1 / d)) := by rw [sum_product]
      _ = ∑ n ∈ ((s.prodPrimes.divisors.filter (fun l => d ∣ l ∧ l ≤ N)) ×ˢ d.divisors).image
              (fun x => x.2 * (x.1 / d)), s.selbergTerms n := by
            rw [sum_image]
            rintro ⟨l, k⟩ h ⟨l', k'⟩ h' heq
            simp only [coe_product, Set.mem_prod, mem_coe] at h h' heq
            obtain ⟨e, rfl, hc, he⟩ := hfac l h.1
            obtain ⟨e', rfl, hc', he'⟩ := hfac l' h'.1
            rw [he, he'] at heq
            have hk := Nat.dvd_of_mem_divisors h.2
            have hk' := Nat.dvd_of_mem_divisors h'.2
            have a1 : Nat.gcd d (k * e) = k := by
              rw [Nat.Coprime.gcd_mul_right_cancel_right _ hc.symm]; exact Nat.gcd_eq_right hk
            have a2 : Nat.gcd d (k' * e') = k' := by
              rw [Nat.Coprime.gcd_mul_right_cancel_right _ hc'.symm]; exact Nat.gcd_eq_right hk'
            have hkk : k = k' := by rw [← a1, ← a2, heq]
            subst hkk
            have : e = e' := Nat.eq_of_mul_eq_mul_left (Nat.pos_of_mem_divisors h.2) heq
            rw [this]
      _ ≤ G s N := by
            apply sum_le_sum_of_subset_of_nonneg
            · intro n hn
              obtain ⟨⟨l, k⟩, hx, rfl⟩ := mem_image.mp hn
              rw [mem_product] at hx
              obtain ⟨e, rfl, hc, he⟩ := hfac l hx.1
              have hx1 := hx.1
              simp only [mem_filter, Nat.mem_divisors] at hx1 ⊢
              have hk := Nat.dvd_of_mem_divisors hx.2
              simp only [he]
              exact ⟨⟨(Nat.mul_dvd_mul_right hk e).trans hx1.1.1, hP⟩,
                (Nat.mul_le_mul_right e (Nat.le_of_dvd hd0 hk)).trans hx1.2.2⟩
            · intro n hn _
              exact (BoundingSieve.selbergTerms_pos
                (Nat.dvd_of_mem_divisors (mem_filter.mp hn).1)).le
  have h0 : 0 ≤ (s.nu d)⁻¹ * ∑ l ∈ s.prodPrimes.divisors with d ∣ l ∧ l ≤ N, s.selbergTerms l :=
    mul_nonneg (inv_nonneg.mpr hnu.le) (sum_nonneg hgn)
  have : wt s N d = μ d * (((s.nu d)⁻¹ *
      ∑ l ∈ s.prodPrimes.divisors with d ∣ l ∧ l ≤ N, s.selbergTerms l) / G s N) := by
    rw [wt]; ring
  rw [this, abs_mul, abs_of_nonneg (div_nonneg h0 hG.le)]
  exact (mul_le_of_le_one_left (div_nonneg h0 hG.le) hmu).trans ((div_le_one hG).mpr key)

lemma sum_abs_wt_le (hN : 1 ≤ N) : ∑ d ∈ s.prodPrimes.divisors, |wt s N d| ≤ N := by
  calc _ = ∑ d ∈ s.prodPrimes.divisors with d ≤ N, |wt s N d| := by
        rw [sum_filter]
        refine sum_congr rfl fun d _ => ?_
        split_ifs with h
        · rfl
        · rw [wt_eq_zero (not_le.mp h), abs_zero]
    _ ≤ ∑ d ∈ s.prodPrimes.divisors with d ≤ N, (1 : ℝ) :=
        sum_le_sum fun d hd => abs_wt_le_one hN (Nat.dvd_of_mem_divisors (mem_filter.mp hd).1)
    _ ≤ N := by
        rw [sum_const, nsmul_eq_mul, mul_one]
        have : s.prodPrimes.divisors.filter (· ≤ N) ⊆ Icc 1 N := by
          intro d hd
          rw [mem_filter] at hd
          exact mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hd.1, hd.2⟩
        have := card_le_card this
        rw [Nat.card_Icc] at this
        exact_mod_cast (by omega : _ ≤ N)

/-- Selberg's sieve bound when all remainders are at most `1`. -/
theorem siftedSum_le (hN : 1 ≤ N) (hrem : ∀ d, d ∣ s.prodPrimes → |s.rem d| ≤ 1) :
    s.siftedSum ≤ s.totalMass / G s N + (N : ℝ) ^ 2 := by
  have h := BoundingSieve.siftedSum_le_mainSum_errSum_of_upperMoebius (s := s) _
    (BoundingSieve.upperMoebius_lambdaSquared (wt s N) (wt_one hN))
  rw [mainSum_wt hN, ← div_eq_mul_inv] at h
  refine h.trans (add_le_add_right ?_ _)
  have hP := BoundingSieve.prodPrimes_ne_zero (s := s)
  calc _ ≤ ∑ d ∈ s.prodPrimes.divisors, ∑ d1 ∈ s.prodPrimes.divisors,
            ∑ d2 ∈ s.prodPrimes.divisors,
              if d = Nat.lcm d1 d2 then |wt s N d1| * |wt s N d2| else 0 := by
        refine sum_le_sum fun d hd => ?_
        have hdP := Nat.dvd_of_mem_divisors hd
        have hsub := Nat.divisors_subset_of_dvd hP hdP
        refine (mul_le_of_le_one_right (abs_nonneg _) (hrem d hdP)).trans ?_
        have hnn : ∀ d1 d2, 0 ≤ if d = Nat.lcm d1 d2 then |wt s N d1| * |wt s N d2| else 0 := by
          intro d1 d2; split_ifs <;> positivity
        refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun d1 _ => ?_).trans
          (sum_le_sum_of_subset_of_nonneg hsub fun d1 _ _ => sum_nonneg fun d2 _ => hnn d1 d2))
        refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun d2 _ => ?_).trans
          (sum_le_sum_of_subset_of_nonneg hsub fun d2 _ _ => hnn d1 d2))
        split_ifs <;> simp [abs_mul]
    _ = ∑ d1 ∈ s.prodPrimes.divisors, ∑ d2 ∈ s.prodPrimes.divisors,
          |wt s N d1| * |wt s N d2| := by
        rw [sum_comm]
        refine sum_congr rfl fun d1 h1 => ?_
        rw [sum_comm]
        refine sum_congr rfl fun d2 h2 => ?_
        rw [sum_ite_eq', ite_eq_left]
        exact Nat.mem_divisors.mpr ⟨Nat.lcm_dvd (Nat.dvd_of_mem_divisors h1)
          (Nat.dvd_of_mem_divisors h2), hP⟩
    _ = (∑ d ∈ s.prodPrimes.divisors, |wt s N d|) ^ 2 := by rw [sq, sum_mul_sum]
    _ ≤ _ := by
        have := sum_abs_wt_le (s := s) hN
        gcongr
end Gauss.Sieve
