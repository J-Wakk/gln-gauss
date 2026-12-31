import Gauss.Kummer.Defs

/-!
# The degree of `K q` (Agent B2)
-/

open Polynomial IntermediateField

namespace Gauss

/-- `10` is not a `q`-th power in `ℚ`: look at the 2-adic valuation. -/
lemma rat_pow_ne_ten {q : ℕ} (hq : q.Prime) (b : ℚ) : b ^ q ≠ 10 := by
  intro h
  have h1 : padicValRat 2 (10 : ℚ) = 1 := by
    have h2 : padicValNat 2 10 = 1 := by
      rw [show (10 : ℕ) = 2 * 5 by norm_num, padicValNat.mul (by norm_num) (by norm_num),
        padicValNat.self (by norm_num), padicValNat.eq_zero_of_not_dvd (by norm_num)]
    have h3 := padicValRat.of_nat (p := 2) (n := 10)
    rw [h2] at h3
    exact_mod_cast h3
  have h4 := congrArg (padicValRat 2) h
  rw [padicValRat.pow, h1] at h4
  have h5 : (q : ℤ) ∣ 1 := ⟨_, h4.symm⟩
  exact hq.one_lt.ne' (by exact_mod_cast Int.eq_one_of_dvd_one (by positivity) h5)

lemma irreducible_X_pow_sub_ten {q : ℕ} (hq : q.Prime) :
    Irreducible (X ^ q - C (10 : ℚ) : ℚ[X]) :=
  X_pow_sub_C_irreducible_of_prime hq (rat_pow_ne_ten hq)

theorem finrank_K {q : ℕ} (hq : q.Prime) : Module.finrank ℚ (K q) = q * (q - 1) := by
  have hirr := irreducible_X_pow_sub_ten hq
  have hdeg : (X ^ q - C (10 : ℚ) : ℚ[X]).natDegree = q := natDegree_X_pow_sub_C
  have hmonic : (X ^ q - C (10 : ℚ) : ℚ[X]).Monic := monic_X_pow_sub_C _ hq.ne_zero
  have hroot : ∀ x : K q, x ∈ (X ^ q - C (10 : ℚ) : ℚ[X]).rootSet (K q) → x ^ q = 10 := by
    intro x hx
    have := (mem_rootSet.1 hx).2
    simpa [sub_eq_zero] using this
  -- two distinct roots
  have hcard : Fintype.card ((X ^ q - C (10 : ℚ) : ℚ[X]).rootSet (K q)) = q := by
    rw [card_rootSet_eq_natDegree hirr.separable (SplittingField.splits _), hdeg]
  obtain ⟨⟨α, hα⟩, ⟨β, hβ⟩, hne⟩ :=
    Fintype.one_lt_card_iff.1 (hcard.symm ▸ hq.one_lt)
  have hne' : β ≠ α := fun h => hne (Subtype.ext h.symm)
  have hαq := hroot α hα
  have hβq := hroot β hβ
  have hα0 : α ≠ 0 := by
    rintro rfl
    rw [zero_pow hq.ne_zero] at hαq
    norm_num at hαq
  -- their ratio is a primitive `q`-th root of unity
  have hζ : IsPrimitiveRoot (β / α) q := by
    have := Fact.mk hq
    rw [IsPrimitiveRoot.iff_orderOf]
    refine orderOf_eq_prime ?_ ?_
    · rw [div_pow, hαq, hβq, div_self (by norm_num)]
    · rwa [Ne, div_eq_one_iff_eq hα0]
  generalize β / α = ζ at hζ
  have hfα : Module.finrank ℚ ℚ⟮α⟯ = q := by
    rw [adjoin.finrank (Algebra.IsIntegral.isIntegral α),
      ← minpoly.eq_of_irreducible_of_monic hirr (mem_rootSet.1 hα).2 hmonic, hdeg]
  have hfζ : Module.finrank ℚ ℚ⟮ζ⟯ = q - 1 := by
    rw [adjoin.finrank (Algebra.IsIntegral.isIntegral ζ),
      ← cyclotomic_eq_minpoly_rat hζ hq.pos, natDegree_cyclotomic, Nat.totient_prime hq]
  -- the two generate
  have htop : ℚ⟮α⟯ ⊔ ℚ⟮ζ⟯ = ⊤ := by
    have hsub : (X ^ q - C (10 : ℚ) : ℚ[X]).rootSet (K q) ⊆
        ((ℚ⟮α⟯ ⊔ ℚ⟮ζ⟯ : IntermediateField ℚ (K q)) : Set (K q)) := by
      intro x hx
      have h1 : (x / α) ^ q = 1 := by
        rw [div_pow, hαq, hroot x hx, div_self (by norm_num)]
      have : NeZero q := ⟨hq.ne_zero⟩
      obtain ⟨i, -, hi⟩ := hζ.eq_pow_of_pow_eq_one h1
      have h2 : x = ζ ^ i * α := by rw [hi, div_mul_cancel₀ _ hα0]
      rw [h2]
      exact mul_mem (pow_mem ((le_sup_right : ℚ⟮ζ⟯ ≤ ℚ⟮α⟯ ⊔ ℚ⟮ζ⟯) (mem_adjoin_simple_self ℚ ζ)) i)
        ((le_sup_left : ℚ⟮α⟯ ≤ ℚ⟮α⟯ ⊔ ℚ⟮ζ⟯) (mem_adjoin_simple_self ℚ α))
    have h3 : Algebra.adjoin ℚ ((X ^ q - C (10 : ℚ) : ℚ[X]).rootSet (K q)) ≤
        (ℚ⟮α⟯ ⊔ ℚ⟮ζ⟯).toSubalgebra := Algebra.adjoin_le hsub
    rw [SplittingField.adjoin_rootSet] at h3
    exact eq_top_iff.2 fun x _ => h3 Algebra.mem_top
  have hle : Module.finrank ℚ (K q) ≤ q * (q - 1) := by
    have := finrank_sup_le ℚ⟮α⟯ ℚ⟮ζ⟯
    rwa [htop, finrank_top', hfα, hfζ] at this
  have hdvd : q * (q - 1) ∣ Module.finrank ℚ (K q) := by
    refine Nat.Coprime.mul_dvd_of_dvd_of_dvd ?_ ?_ ?_
    · exact (Nat.coprime_self_sub_right hq.one_le).2 (Nat.coprime_one_right q)
    · exact (dvd_of_eq hfα.symm).trans (Dvd.intro _ (Module.finrank_mul_finrank ℚ ℚ⟮α⟯ (K q)))
    · exact (dvd_of_eq hfζ.symm).trans (Dvd.intro _ (Module.finrank_mul_finrank ℚ ℚ⟮ζ⟯ (K q)))
  exact le_antisymm hle (Nat.le_of_dvd Module.finrank_pos hdvd)

end Gauss
