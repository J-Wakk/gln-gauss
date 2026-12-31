import Gauss.Kummer.Defs
import ForMathlib.LFunction.Artin.Chebotarev

/-!
# Primes that split completely in `K q` (Agent B1)
-/

open IsDedekindDomain NumberField Polynomial

namespace Gauss

section General

variable {L : Type} [Field L] [NumberField L]

/-- An automorphism acting as the `p`-th power map modulo a prime above `p` fixes the `q`-th roots
of `10`, provided `10` is a `q`-th power residue modulo `p`. -/
theorem smul_eq_of_actsAsPow {G : Type*} [Group G] [MulSemiringAction G L] {q p : ℕ}
    (hp : p.Prime) (h10 : ¬p ∣ 10) (hqp : q ∣ p - 1) (hpow : (10 : ZMod p) ^ ((p - 1) / q) = 1)
    {σ : G} {Q : HeightOneSpectrum (𝓞 L)} (hQ : Q.residueChar = p) (hσ : ActsAsPow σ p Q)
    {ρ : 𝓞 L} (hρ : ρ ^ q = 10) : σ • ρ = ρ := by
  have hq0 : 0 < q := Nat.pos_of_dvd_of_pos hqp (Nat.sub_pos_of_lt hp.one_lt)
  have hprime := Q.isPrime
  have ten_notMem : (10 : 𝓞 L) ∉ Q.asIdeal := by
    have := Q.natCast_mem_iff (n := 10)
    rw [hQ] at this
    exact fun h => h10 (this.1 (by exact_mod_cast h))
  have q_notMem : (q : 𝓞 L) ∉ Q.asIdeal := by
    rw [Q.natCast_mem_iff, hQ]
    intro h
    have h1 := Nat.le_of_dvd hq0 h
    have h2 := Nat.le_of_dvd (Nat.sub_pos_of_lt hp.one_lt) hqp
    have := hp.one_lt
    omega
  have ρ_notMem : ρ ∉ Q.asIdeal := fun h =>
    ten_notMem (hρ ▸ Ideal.pow_mem_of_mem _ h q hq0)
  have pow_sub_mem : (10 : 𝓞 L) ^ ((p - 1) / q) - 1 ∈ Q.asIdeal := by
    have hdvd : (p : ℤ) ∣ 10 ^ ((p - 1) / q) - 1 := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast
      rw [hpow, sub_self]
    obtain ⟨c, hc⟩ := hdvd
    have hc' : (10 : 𝓞 L) ^ ((p - 1) / q) - 1 = p * c := by exact_mod_cast congr((($hc : ℤ) : 𝓞 L))
    rw [hc']
    exact Ideal.mul_mem_right _ _ ((Q.residueChar_eq_iff hp).1 hQ)
  have ρ_pow : ρ ^ p - ρ ∈ Q.asIdeal := by
    have hp' : p = q * ((p - 1) / q) + 1 := by
      rw [Nat.mul_div_cancel' hqp]
      have := hp.one_lt
      omega
    have : ρ ^ p - ρ = ρ * (10 ^ ((p - 1) / q) - 1) := by
      conv_lhs => rw [hp', pow_succ, pow_mul, hρ]
      ring
    rw [this]
    exact Ideal.mul_mem_left _ _ pow_sub_mem
  have sub_mem : σ • ρ - ρ ∈ Q.asIdeal := by
    simpa using Ideal.add_mem _ (hσ ρ) ρ_pow
  by_contra ne
  have hσρ : (σ • ρ) ^ q = 10 := by
    rw [← smul_pow', hρ]
    exact map_ofNat (MulSemiringAction.toRingHom G (𝓞 L) σ) 10
  have sum_zero : ∑ i ∈ Finset.range q, (σ • ρ) ^ i * ρ ^ (q - 1 - i) = 0 := by
    have := (Commute.all (σ • ρ) ρ).geom_sum₂_mul q
    rw [hσρ, hρ, sub_self] at this
    exact (mul_eq_zero.1 this).resolve_right (sub_ne_zero.2 ne)
  have key : (q : 𝓞 L) * ρ ^ (q - 1) ∈ Q.asIdeal := by
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    have h := congr(Ideal.Quotient.mk Q.asIdeal $sum_zero)
    rw [map_sum, map_zero] at h
    rw [← h, map_mul, map_natCast, map_pow]
    have e := Ideal.Quotient.eq.2 sub_mem
    simp only [map_mul, map_pow, e]
    rw [Finset.sum_congr rfl (g := fun _ => Ideal.Quotient.mk Q.asIdeal ρ ^ (q - 1))]
    · simp
    · intro i hi
      rw [← pow_add]
      congr 1
      have := Finset.mem_range.1 hi
      omega
  rcases hprime.mem_or_mem key with h | h
  · exact q_notMem h
  · exact ρ_notMem (hprime.mem_of_pow_mem _ h)

theorem log_le_vonMangoldt_rat {p : ℕ} (hp : p.Prime) :
    Real.log p ≤ NumberField.vonMangoldt ℚ p := by
  have := Fact.mk hp
  obtain ⟨v, hv⟩ := NumberField.exists_residueChar_eq ℚ p
  have hmem := (v.residueChar_eq_iff hp).1 hv
  have hdvd : Ideal.absNorm v.asIdeal ∣ p := by
    have h := Ideal.absNorm_dvd_absNorm_of_le ((Ideal.span_singleton_le_iff_mem _).2 hmem)
    have h2 : Ideal.absNorm (Ideal.span {(p : 𝓞 ℚ)}) = p := by
      rw [Ideal.absNorm_span_singleton, ← map_natCast (algebraMap ℤ (𝓞 ℚ)), Algebra.norm_algebraMap,
        RingOfIntegers.rank]
      simp
    rwa [h2] at h
  have hnorm : Ideal.absNorm v.asIdeal = p :=
    (hp.eq_one_or_self_of_dvd _ hdvd).resolve_left (HeightOneSpectrum.one_lt_absNorm v).ne'
  have hv1 : (v, (1 : ℕ+)) ∈ primePowersOfNorm ℚ p := mem_primePowersOfNorm.2 (by simpa)
  have hle := Finset.single_le_sum (f := fun x : HeightOneSpectrum (𝓞 ℚ) × ℕ+ => x.1.logNorm)
    (fun x _ => x.1.logNorm_pos.le) hv1
  simpa [HeightOneSpectrum.logNorm, hnorm, NumberField.vonMangoldt] using hle

theorem frobeniusVonMangoldt_one {G : Type*} [Group G] [MulSemiringAction G L] (n : ℕ) :
    frobeniusVonMangoldt L (1 : G) n = NumberField.vonMangoldt L n := by
  have hs : Subsingleton Gal(L/L) :=
    ⟨fun σ τ => AlgEquiv.ext fun x => (σ.commutes x).trans (τ.commutes x).symm⟩
  have h := sum_frobeniusVonMangoldt (G := Gal(L/L)) L L n
  rw [Fintype.sum_subsingleton _ 1, Nat.card_unique, Nat.cast_one, one_mul] at h
  rw [← h]
  simp [frobeniusVonMangoldt, ActsAsPow]

theorem finrank_mul_log_le_vonMangoldt [IsGalois ℚ L] {q p : ℕ} (hq : q.Prime) (hp : p.Prime)
    (h10 : ¬p ∣ 10) (hqp : q ∣ p - 1) (hpow : (10 : ZMod p) ^ ((p - 1) / q) = 1)
    (hL : Algebra.adjoin ℚ {x : L | x ^ q = 10} = ⊤) :
    (Module.finrank ℚ L : ℝ) * Real.log p ≤ NumberField.vonMangoldt L p := by
  have h := sum_frobeniusVonMangoldt (G := Gal(L/ℚ)) ℚ L p
  rw [Finset.sum_eq_single 1, frobeniusVonMangoldt_one, IsGalois.card_aut_eq_finrank] at h
  · rw [h]
    gcongr
    exact log_le_vonMangoldt_rat hp
  · intro σ _ hσ
    rw [frobeniusVonMangoldt]
    refine finsum_mem_eq_zero_of_forall_eq_zero ?_
    rintro Q ⟨⟨i, hi, hQ⟩, hact⟩
    refine absurd ?_ hσ
    have hchar : Q.residueChar = p :=
      (Nat.prime_dvd_prime_iff_eq Q.residueChar_prime hp).1 (hQ ▸ dvd_pow_self _ hi.ne')
    have hext : (σ : L →ₐ[ℚ] L) = ((1 : Gal(L/ℚ)) : L →ₐ[ℚ] L) := by
      refine AlgHom.ext_of_adjoin_eq_top hL fun x hx => ?_
      have hx' : x ^ q = 10 := hx
      have hint : IsIntegral ℤ x := .of_pow hq.pos (by
        rw [hx', ← map_ofNat (algebraMap ℤ L) 10]; exact isIntegral_algebraMap)
      obtain ⟨ρ, rfl⟩ : ∃ ρ : 𝓞 L, algebraMap (𝓞 L) L ρ = x := ⟨⟨x, hint⟩, rfl⟩
      have hρ : ρ ^ q = 10 :=
        FaithfulSMul.algebraMap_injective (𝓞 L) L (by rw [map_pow, map_ofNat]; exact hx')
      exact congr(algebraMap (𝓞 L) L $(smul_eq_of_actsAsPow hp h10 hqp hpow hchar hact hρ))
    exact AlgEquiv.ext fun x => congr($hext x)
  · simp

end General

/-- If `q ∣ p - 1` and `10^((p-1)/q) = 1` in `ZMod p` (and `p ∤ 10`), then `p` splits completely
in `K q`: there are `[K q : ℚ]` primes of norm `p`, so gln's von Mangoldt function of `K q` at `p`
is at least `[K q : ℚ] · log p`. -/
theorem le_vonMangoldt_K {q p : ℕ} (hq : q.Prime) (hp : p.Prime) (h10 : ¬p ∣ 10)
    (hqp : q ∣ p - 1) (hpow : (10 : ZMod p) ^ ((p - 1) / q) = 1) :
    (Module.finrank ℚ (K q) : ℝ) * Real.log p ≤ NumberField.vonMangoldt (K q) p := by
  have hsep : (X ^ q - C (10 : ℚ) : ℚ[X]).Separable :=
    separable_X_pow_sub_C _ (mod_cast hq.ne_zero) (by norm_num)
  have hgal : IsGalois ℚ (K q) := IsGalois.of_separable_splitting_field hsep
  refine finrank_mul_log_le_vonMangoldt hq hp h10 hqp hpow ?_
  refine top_le_iff.1 ((SplittingField.adjoin_rootSet (X ^ q - C (10 : ℚ) : ℚ[X])).ge.trans
    (Algebra.adjoin_mono fun x hx => ?_))
  have := (mem_rootSet.1 hx).2
  simpa [sub_eq_zero] using this

end Gauss
