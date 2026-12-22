module

public import FrobeniusLocalNorms

@[expose] public section

noncomputable section
open scoped BigOperators Classical nonZeroDivisors
open Function Set IsDedekindDomain
namespace FrobeniusSubspace
variable (R S : Type*) [CommRing R] [IsDedekindDomain R] [CommRing S]
  [IsDedekindDomain S] [Algebra R S] [Module.Finite R S] [Module.IsTorsionFree R S]
attribute [local instance] FractionRing.liftAlgebra
theorem localFieldNormIntegral
    [Algebra.IsSeparable (FractionRing R) (FractionRing S)]
    [FiniteDimensional (FractionRing R) (FractionRing S)]
    (P : HeightOneSpectrum R) (a : S) (ha : a ≠ 0) :
    intOrder (dedekindVal R (FractionRing R) P)
      (Algebra.norm (FractionRing R) (algebraMap S (FractionRing S) a)) =
      ∑ᶠ q : HeightOneSpectrum S,
        if underPlace R S q = P then (q.asIdeal.inertiaDeg R : ℤ) *
          intOrder (dedekindVal S (FractionRing S) q) (algebraMap S (FractionRing S) a)
        else 0 := by
  have hI : (Ideal.span {a} : Ideal S) ≠ 0 := Ideal.span_singleton_eq_bot.not.mpr ha
  have hna : Algebra.intNorm R S a ≠ 0 := Algebra.intNorm_ne_zero.mpr ha
  have hN : (Ideal.span {Algebra.intNorm R S a} : Ideal R) ≠ 0 :=
    Ideal.span_singleton_eq_bot.not.mpr hna
  have h := localRelNormCount R S P (Ideal.span {a}) hI
  rw [Ideal.relNorm_singleton,FractionalIdeal.count_coe _ _ hN] at h
  simp_rw [FractionalIdeal.count_coe _ _ hI] at h
  rw [← Algebra.algebraMap_intNorm_fractionRing,dedekindOrder_integer R _ P _ hna]
  simp_rw [dedekindOrder_integer S _ _ a ha]
  exact h


/-- Local norm formula for arbitrary nonzero elements of the fraction field. -/
theorem localFieldNorm
    [Algebra.IsSeparable (FractionRing R) (FractionRing S)]
    [FiniteDimensional (FractionRing R) (FractionRing S)]
    (P : HeightOneSpectrum R) (x : FractionRing S) (hx : x ≠ 0) :
    intOrder (dedekindVal R (FractionRing R) P)
      (Algebra.norm (FractionRing R) x) =
      ∑ᶠ q : HeightOneSpectrum S,
        if underPlace R S q = P then (q.asIdeal.inertiaDeg R : ℤ) *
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
  rw [div_eq_mul_inv,map_mul,Algebra.norm_inv,← div_eq_mul_inv,intOrder_div _ haN hbN,
    localFieldNormIntegral R S P a ha,
    localFieldNormIntegral R S P b hb']
  let f (c : S) (q : HeightOneSpectrum S) :=
    if underPlace R S q = P then (q.asIdeal.inertiaDeg R : ℤ) *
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

end FrobeniusSubspace
#print axioms FrobeniusSubspace.localFieldNorm
