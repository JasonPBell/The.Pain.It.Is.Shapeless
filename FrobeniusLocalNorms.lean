module

public import FrobeniusDivisorDegrees
public import FrobeniusSeparableNorm

@[expose] public section


/-! The norm-order identity at one prime of a finite separable
extension of Dedekind domains. -/
noncomputable section
open scoped Polynomial RatFunc BigOperators Classical nonZeroDivisors
open Function Set IsDedekindDomain
namespace FrobeniusSubspace

section LocalNorm

variable (R S : Type*) [CommRing R] [IsDedekindDomain R] [CommRing S]
  [IsDedekindDomain S] [Algebra R S] [Module.Finite R S] [Module.IsTorsionFree R S]

attribute [local instance] FractionRing.liftAlgebra

def underPlace (q : HeightOneSpectrum S) : HeightOneSpectrum R where
  asIdeal := q.asIdeal.under R
  isPrime := inferInstance
  ne_bot := Ideal.under_ne_bot R q.ne_bot

theorem relNorm_prime [Algebra.IsSeparable (FractionRing R) (FractionRing S)]
    (q : HeightOneSpectrum S) :
    Ideal.relNorm R q.asIdeal = (underPlace R S q).asIdeal ^ q.asIdeal.inertiaDeg R := by
  have : q.asIdeal.IsMaximal := q.isMaximal
  have : (underPlace R S q).asIdeal.IsMaximal := (underPlace R S q).isMaximal
  have : q.asIdeal.LiesOver (underPlace R S q).asIdeal := ⟨rfl⟩
  exact relNorm_eq_pow_of_separable q.asIdeal _

/-- The prime count of a relative ideal norm is the inertia-weighted
sum of the prime counts above that prime. -/
theorem localRelNormCount [Algebra.IsSeparable (FractionRing R) (FractionRing S)]
    (P : HeightOneSpectrum R) (I : Ideal S) (hI : I ≠ 0) :
    FractionalIdeal.count (FractionRing R) P
      (Ideal.relNorm R I : Ideal R) =
      ∑ᶠ q : HeightOneSpectrum S,
        if underPlace R S q = P then (q.asIdeal.inertiaDeg R : ℤ) *
          FractionalIdeal.count (FractionRing S) q (I : FractionalIdeal S⁰ (FractionRing S))
        else 0 := by
  let count := fun q : HeightOneSpectrum S =>
    (Associates.mk q.asIdeal).count (Associates.mk I).factors
  have hc : HasFiniteSupport count := by
    apply (Ideal.finite_factors hI).subset
    intro q hq
    exact (Associates.count_ne_zero_iff_dvd hI q.irreducible).mp hq
  let s := hc.toFinset
  have hsf : ∀ q ∉ s, count q = 0 := by
    intro q hq
    by_contra h
    exact hq (hc.mem_toFinset.mpr h)
  have hprod : ∏ q ∈ s, q.asIdeal ^ count q = I := by
    rw [← Ideal.finprod_heightOneSpectrum_factorization hI]
    symm
    apply finprod_eq_prod_of_mulSupport_subset
    intro q hq
    by_contra h
    apply hq
    change q.asIdeal ^ count q = 1
    rw [hsf q h,pow_zero]
  have hn := congrArg (Ideal.relNorm R : Ideal S →*₀ Ideal R) hprod
  simp only [map_prod,map_pow,relNorm_prime R S] at hn
  rw [← hn]
  change FractionalIdeal.count (FractionRing R) P ((FractionalIdeal.coeIdealHom R⁰ (FractionRing R)) (∏ q ∈ s, ((underPlace R S q).asIdeal ^ q.asIdeal.inertiaDeg R) ^ count q)) = _
  rw [map_prod]
  simp only [map_pow]
  rw [FractionalIdeal.count_prod]
  · rw [finsum_eq_sum_of_support_subset _ (s := s)]
    · apply Finset.sum_congr rfl
      intro q _
      rw [FractionalIdeal.count_pow,FractionalIdeal.count_pow]
      change (count q : ℤ) * ((q.asIdeal.inertiaDeg R : ℤ) * FractionalIdeal.count (FractionRing R) P ((underPlace R S q).asIdeal : FractionalIdeal R⁰ (FractionRing R))) = _
      rw [FractionalIdeal.count_maximal,FractionalIdeal.count_coe _ _ hI]
      split <;> simp_all [count, Associates.factors', mul_comm]
    · intro q hq
      by_contra h
      apply hq
      dsimp only
      rw [FractionalIdeal.count_coe _ _ hI]
      change (if underPlace R S q = P then (q.asIdeal.inertiaDeg R : ℤ) * (count q : ℤ) else 0) = 0
      rw [hsf q h]
      simp
  · intro q _
    apply pow_ne_zero
    apply pow_ne_zero
    exact FractionalIdeal.coeIdeal_ne_zero.mpr (underPlace R S q).ne_bot


section Weighted
variable (k : Type*) [Field k] [Finite k] [Algebra k R] [Algebra k S]
  [Ring.HasFiniteQuotients R] [Ring.HasFiniteQuotients S]

omit [Module.IsTorsionFree R S] in
/-- Residue degree is multiplicative in the tower of residue fields. -/
theorem residueDegree_under (q : HeightOneSpectrum S) :
    residueDegree k S q = residueDegree k R (underPlace R S q) * q.asIdeal.inertiaDeg R := by
  have : q.asIdeal.IsMaximal := q.isMaximal
  have : (underPlace R S q).asIdeal.IsMaximal := (underPlace R S q).isMaximal
  have : q.asIdeal.LiesOver (underPlace R S q).asIdeal := ⟨rfl⟩
  have h := Ideal.cardQuot_pow_inertiaDeg (underPlace R S q).asIdeal q.asIdeal
  rw [residueCard_eq k R _,residueCard_eq k S _,← pow_mul] at h
  have hq : 2 ≤ Nat.card k := by
    let _ := Fintype.ofFinite k
    rw [Nat.card_eq_fintype_card]
    exact Fintype.one_lt_card
  exact (Nat.pow_right_injective hq h).symm

/-- The weighted local norm identity for any nonzero ideal. -/
theorem weightedLocalRelNormCount [Algebra.IsSeparable (FractionRing R) (FractionRing S)]
    (P : HeightOneSpectrum R) (I : Ideal S) (hI : I ≠ 0) :
    (residueDegree k R P : ℤ) * FractionalIdeal.count (FractionRing R) P
      (Ideal.relNorm R I : Ideal R) =
      ∑ᶠ q : HeightOneSpectrum S,
        if underPlace R S q = P then (residueDegree k S q : ℤ) *
          FractionalIdeal.count (FractionRing S) q (I : FractionalIdeal S⁰ (FractionRing S))
        else 0 := by
  rw [localRelNormCount R S P I hI,mul_finsum]
  apply finsum_congr
  intro q
  by_cases hq : underPlace R S q = P
  · rw [ite_eq_left hq,ite_eq_left hq,residueDegree_under R S k q,hq,Nat.cast_mul,mul_assoc]
  · simp [hq]


/-- Weighted local field-norm formula for nonzero integral elements. -/
theorem weightedLocalFieldNormIntegral
    [Algebra.IsSeparable (FractionRing R) (FractionRing S)]
    [FiniteDimensional (FractionRing R) (FractionRing S)]
    (P : HeightOneSpectrum R) (a : S) (ha : a ≠ 0) :
    (residueDegree k R P : ℤ) * intOrder (dedekindVal R (FractionRing R) P)
      (Algebra.norm (FractionRing R) (algebraMap S (FractionRing S) a)) =
      ∑ᶠ q : HeightOneSpectrum S,
        if underPlace R S q = P then (residueDegree k S q : ℤ) *
          intOrder (dedekindVal S (FractionRing S) q) (algebraMap S (FractionRing S) a)
        else 0 := by
  have hI : (Ideal.span {a} : Ideal S) ≠ 0 := Ideal.span_singleton_eq_bot.not.mpr ha
  have hna : Algebra.intNorm R S a ≠ 0 := Algebra.intNorm_ne_zero.mpr ha
  have hN : (Ideal.span {Algebra.intNorm R S a} : Ideal R) ≠ 0 :=
    Ideal.span_singleton_eq_bot.not.mpr hna
  have h := weightedLocalRelNormCount R S k P (Ideal.span {a}) hI
  rw [Ideal.relNorm_singleton,FractionalIdeal.count_coe _ _ hN] at h
  simp_rw [FractionalIdeal.count_coe _ _ hI] at h
  rw [← Algebra.algebraMap_intNorm_fractionRing,dedekindOrder_integer R _ P _ hna]
  simp_rw [dedekindOrder_integer S _ _ a ha]
  exact h


/-- Local norm formula for arbitrary nonzero elements of the fraction field. -/
theorem weightedLocalFieldNorm
    [Algebra.IsSeparable (FractionRing R) (FractionRing S)]
    [FiniteDimensional (FractionRing R) (FractionRing S)]
    (P : HeightOneSpectrum R) (x : FractionRing S) (hx : x ≠ 0) :
    (residueDegree k R P : ℤ) * intOrder (dedekindVal R (FractionRing R) P)
      (Algebra.norm (FractionRing R) x) =
      ∑ᶠ q : HeightOneSpectrum S,
        if underPlace R S q = P then (residueDegree k S q : ℤ) *
          intOrder (dedekindVal S (FractionRing S) q) x
        else 0 := by
  obtain ⟨a,b,hb,rfl⟩ := IsFractionRing.div_surjective S x
  have hbK : algebraMap S (FractionRing S) b ≠ 0 := by
    intro h
    exact nonZeroDivisors.ne_zero hb ((IsFractionRing.injective S (FractionRing S)) (h.trans (map_zero _).symm))
  have haK : algebraMap S (FractionRing S) a ≠ 0 := fun ha => hx (by simp [ha])
  have ha : a ≠ 0 := fun he => haK (by simp [he])
  have hb' : b ≠ 0 := nonZeroDivisors.ne_zero hb
  have haN := (Algebra.norm_ne_zero_iff (R := FractionRing R)).mpr haK
  have hbN := (Algebra.norm_ne_zero_iff (R := FractionRing R)).mpr hbK
  rw [div_eq_mul_inv,map_mul,Algebra.norm_inv,← div_eq_mul_inv,intOrder_div _ haN hbN,mul_sub,
    weightedLocalFieldNormIntegral R S k P a ha,
    weightedLocalFieldNormIntegral R S k P b hb']
  let f (c : S) (q : HeightOneSpectrum S) :=
    if underPlace R S q = P then (residueDegree k S q : ℤ) *
      intOrder (dedekindVal S (FractionRing S) q) (algebraMap S (FractionRing S) c)
    else 0
  have hf (c : S) : HasFiniteSupport (f c) := by
    apply (dedekindOrder_integer_finite S (FractionRing S) c).subset
    intro q hq
    by_contra hn
    apply hq
    have hn' : intOrder (dedekindVal S (FractionRing S) q) (algebraMap S (FractionRing S) c) = 0 := by simpa [Function.mem_support] using hn
    simp [f,hn']
  change (∑ᶠ q, f a q) - (∑ᶠ q, f b q) = _
  rw [← finsum_sub_distrib (hf a) (hf b)]
  apply finsum_congr
  intro q
  dsimp [f]
  rw [← div_eq_mul_inv,intOrder_div _ haK hbK]
  by_cases hq : underPlace R S q = P <;> simp [hq,mul_sub]

end Weighted

end LocalNorm
end FrobeniusSubspace

#print axioms FrobeniusSubspace.localRelNormCount

#print axioms FrobeniusSubspace.weightedLocalRelNormCount

#print axioms FrobeniusSubspace.weightedLocalFieldNormIntegral

#print axioms FrobeniusSubspace.weightedLocalFieldNorm
