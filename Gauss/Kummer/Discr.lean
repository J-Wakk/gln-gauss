import Gauss.Kummer.Defs

/-!
# A bound for the discriminant of `K q` (Agent B3)
-/

open Polynomial NumberField Module

namespace Gauss

/-- A number field spanned by integral elements all of whose conjugates are bounded by `10`
has discriminant at most `n! (100 n)^n`. -/
theorem abs_discr_le_of_span {L : Type*} [Field L] [NumberField L] (S : Set L)
    (hint : ∀ x ∈ S, IsIntegral ℤ x) (hbd : ∀ x ∈ S, ∀ σ : L →ₐ[ℚ] ℂ, ‖σ x‖ ≤ 10)
    (hspan : ⊤ ≤ Submodule.span ℚ S) :
    |discr L| ≤ (finrank ℚ L).factorial * (100 * finrank ℚ L : ℤ) ^ finrank ℚ L ∧
      ∀ T : Finset L, S ⊆ T → finrank ℚ L ≤ T.card := by
  classical
  obtain ⟨t, htS, hts, hli⟩ := exists_linearIndependent ℚ S
  let b : Basis t ℚ L := Basis.mk hli (by rw [Subtype.range_coe, hts]; exact hspan)
  have hb : ∀ i, b i = (i : L) := fun i => by simp [b]
  have : Fintype t := FiniteDimensional.fintypeBasisIndex b
  have hcard : finrank ℚ L = Fintype.card t := finrank_eq_card_basis b
  refine ⟨?_, fun T hT => ?_⟩
  swap
  · rw [hcard, ← Set.toFinset_card]
    exact Finset.card_le_card fun x hx => hT (htS (by simpa using hx))
  have hrank : Fintype.card (Free.ChooseBasisIndex ℤ (𝓞 L)) = Fintype.card t := by
    rw [← hcard, ← finrank_eq_card_chooseBasisIndex, RingOfIntegers.rank]
  let o : Basis t ℤ (𝓞 L) := (RingOfIntegers.basis L).reindex (Fintype.equivOfCardEq hrank)
  let c : t → 𝓞 L := fun i => ⟨i, hint _ (htS i.2)⟩
  have hc : Algebra.discr ℤ c = (o.toMatrix c).det ^ 2 * discr L := by
    rw [← discr_eq_discr L o, ← Algebra.discr_of_matrix_vecMul]
    congr 1
    ext i
    simp only [Matrix.vecMul, dotProduct, Matrix.map_apply]
    conv_lhs => rw [← o.sum_repr (c i)]
    simp [Basis.toMatrix_apply, Algebra.smul_def, mul_comm]
  have hQ : ((Algebra.discr ℤ c : ℤ) : ℚ) = Algebra.discr ℚ b := by
    rw [Algebra.discr_def, Algebra.discr_def, ← eq_intCast (Int.castRingHom ℚ), RingHom.map_det]
    congr 1
    ext i j
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Algebra.traceMatrix_apply,
      Algebra.traceForm_apply, eq_intCast, Algebra.coe_trace_int, hb]
    rfl
  have hne : Algebra.discr ℤ c ≠ 0 := by
    intro h
    rw [h] at hQ
    exact Algebra.discr_not_zero_of_basis ℚ b (by simpa using hQ.symm)
  have h1 : |discr L| ≤ |Algebra.discr ℤ c| := by
    rw [hc, abs_mul, abs_of_nonneg (sq_nonneg (o.toMatrix c).det)]
    have : (o.toMatrix c).det ≠ 0 := by
      rintro h; rw [h] at hc; exact hne (by simpa using hc)
    have : 0 < (o.toMatrix c).det ^ 2 := by positivity
    nlinarith [abs_nonneg (discr L)]
  refine h1.trans ?_
  rw [Algebra.discr_def, hcard]
  have := Matrix.det_le (A := Algebra.traceMatrix ℤ c) (abv := AbsoluteValue.abs)
    (x := 100 * (Fintype.card t : ℤ)) ?_
  · simpa using this
  intro i j
  simp only [Algebra.traceMatrix_apply, Algebra.traceForm_apply, AbsoluteValue.abs_apply]
  have h2 : ((Algebra.trace ℤ (𝓞 L) (c i * c j) : ℤ) : ℂ) =
      ∑ σ : L →ₐ[ℚ] ℂ, σ ((i : L) * j) := by
    rw [← trace_eq_sum_embeddings (K := ℚ) ℂ]
    have := Algebra.coe_trace_int (K := L) (c i * c j)
    simp only [map_mul] at this
    rw [show ((i : L) * j) = algebraMap (𝓞 L) L (c i) * algebraMap (𝓞 L) L (c j) from rfl, ← this]
    simp
  have h3 : ‖((Algebra.trace ℤ (𝓞 L) (c i * c j) : ℤ) : ℂ)‖ ≤ 100 * (Fintype.card t : ℝ) := by
    rw [h2]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ 100 fun σ _ => ?_).trans ?_)
    · rw [map_mul, norm_mul]
      nlinarith [hbd _ (htS i.2) σ, hbd _ (htS j.2) σ, norm_nonneg (σ (i : L)),
        norm_nonneg (σ (j : L))]
    · rw [Finset.card_univ, AlgHom.card, hcard]; simp [mul_comm]
  rw [Complex.norm_intCast] at h3
  exact_mod_cast h3

/-- `K q` is spanned by the elements `y` with `y ^ q = 10 ^ r`, `r < q`. -/
theorem span_K {q : ℕ} (hq : q ≠ 0) :
    ⊤ ≤ Submodule.span ℚ {y : K q | ∃ r < q, y ^ q = 10 ^ r} := by
  have h : Algebra.adjoin ℚ ((X ^ q - C (10 : ℚ) : ℚ[X]).rootSet (K q)) = ⊤ :=
    SplittingField.adjoin_rootSet _
  rw [← Algebra.top_toSubmodule, ← h, Algebra.adjoin_eq_span, Submodule.span_le]
  intro x hx
  have h1 : ∃ m : ℕ, x ^ q = 10 ^ m := by
    induction hx using Submonoid.closure_induction with
    | mem x hx =>
      refine ⟨1, ?_⟩
      have := (mem_rootSet.1 hx).2
      simpa [sub_eq_zero] using this
    | one => exact ⟨0, by simp⟩
    | mul x y _ _ hx hy =>
      obtain ⟨m, hm⟩ := hx
      obtain ⟨n, hn⟩ := hy
      exact ⟨m + n, by rw [mul_pow, hm, hn, pow_add]⟩
  obtain ⟨m, hm⟩ := h1
  have h10 : (10 : K q) ≠ 0 := by norm_num
  have h2 : x = (10 ^ (m / q) : ℚ) • (x / 10 ^ (m / q)) := by
    rw [Algebra.smul_def]
    simp only [map_pow, map_ofNat]
    field_simp
  rw [h2]
  refine Submodule.smul_mem _ _ (Submodule.subset_span
    ⟨m % q, Nat.mod_lt _ (Nat.pos_of_ne_zero hq), ?_⟩)
  rw [div_pow, hm, div_eq_iff (by positivity), ← pow_mul, ← pow_add, mul_comm, Nat.mod_add_div]

/-- `log |disc K_q| ≤ 12 q² log q`.  (Hadamard-type bound on the discriminant of the integral
spanning set `ζ^i α^j`; any bound of the shape `O(q² log q)` would do.) -/
theorem log_abs_discr_K_le {q : ℕ} (hq : q.Prime) :
    Real.log |(NumberField.discr (K q) : ℝ)| ≤ 12 * (q : ℝ) ^ 2 * Real.log q := by
  classical
  have hq0 := hq.ne_zero
  obtain ⟨h1, h2⟩ := abs_discr_le_of_span {y : K q | ∃ r < q, y ^ q = 10 ^ r}
    (by
      rintro x ⟨r, -, hx⟩
      refine IsIntegral.of_pow hq.pos ?_
      rw [hx]
      exact_mod_cast (isIntegral_algebraMap (R := ℤ) (A := K q) (x := 10 ^ r)))
    (by
      rintro x ⟨r, hr, hx⟩ σ
      refine le_of_pow_le_pow_left₀ hq0 (by norm_num) ?_
      rw [← norm_pow, ← map_pow, hx]
      simp only [map_pow, map_ofNat, norm_pow, Complex.norm_ofNat]
      exact pow_le_pow_right₀ (by norm_num) hr.le)
    (span_K hq0)
  have hn : finrank ℚ (K q) ≤ q * q := by
    refine (h2 ((Finset.range q).biUnion fun r =>
      (nthRoots q ((10 : K q) ^ r)).toFinset) ?_).trans ?_
    · rintro x ⟨r, hr, hx⟩
      simp only [Finset.coe_biUnion, Set.mem_iUnion]
      exact ⟨r, by simpa using hr, by simpa [mem_nthRoots hq.pos] using hx⟩
    · refine (Finset.card_biUnion_le_card_mul _ _ q fun r _ =>
        (Multiset.toFinset_card_le _).trans (card_nthRoots _ _)).trans (by simp)
  set n := finrank ℚ (K q) with hndef
  have hn1 : 0 < n := finrank_pos
  have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hq.two_le
  have hd : 0 < |(discr (K q) : ℝ)| := abs_pos.2 (by exact_mod_cast discr_ne_zero (K q))
  have hle : |(discr (K q) : ℝ)| ≤ ((q : ℝ) ^ 12) ^ n := by
    have h3 : |(discr (K q) : ℝ)| ≤ n.factorial * (100 * n : ℝ) ^ n := by exact_mod_cast h1
    refine h3.trans ?_
    have h4 : (n.factorial : ℝ) ≤ (n : ℝ) ^ n := by exact_mod_cast n.factorial_le_pow
    have h5 : (n : ℝ) ≤ q ^ 2 := by rw [sq]; exact_mod_cast hn
    calc _ ≤ (n : ℝ) ^ n * (100 * n : ℝ) ^ n := by gcongr
      _ = (n * (100 * n) : ℝ) ^ n := by rw [← mul_pow]
      _ ≤ _ := by
        gcongr
        have h6 : (100 : ℝ) ≤ q ^ 8 := by
          calc (100 : ℝ) ≤ 2 ^ 8 := by norm_num
            _ ≤ _ := by gcongr
        calc (n * (100 * n) : ℝ) ≤ q ^ 2 * (q ^ 8 * q ^ 2) := by gcongr
          _ = _ := by ring
  have hlog : 0 ≤ Real.log q := Real.log_nonneg (by linarith)
  calc _ ≤ Real.log (((q : ℝ) ^ 12) ^ n) := Real.log_le_log hd hle
    _ = 12 * (n : ℝ) * Real.log q := by rw [Real.log_pow, Real.log_pow]; push_cast; ring
    _ ≤ _ := by
      gcongr
      rw [sq]; exact_mod_cast hn

end Gauss
