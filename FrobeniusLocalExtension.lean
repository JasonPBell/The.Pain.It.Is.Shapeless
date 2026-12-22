module

public import FrobeniusDiscreteModels
public import FrobeniusUnweightedNorm
public import FrobeniusNormTransport
public import Mathlib.RingTheory.Valuation.AlgebraInstances

@[expose] public section


/-! Local extensions of a normalized discrete valuation along a finite
separable field extension. The residue fields need not be finite. -/
noncomputable section
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 150000
open scoped Classical WithZero BigOperators nonZeroDivisors
open Function Set IsDedekindDomain
namespace FrobeniusSubspace
section NormTransport
variable (R F K : Type*) [CommRing R] [IsDedekindDomain R] [Field F] [Field K]
  [Algebra R F] [IsFractionRing R F] [Algebra F K] [Algebra R K] [IsScalarTower R F K]
  [FiniteDimensional F K] [Algebra.IsSeparable F K]

variable (S : Type*) [CommRing S] [IsDedekindDomain S] [Algebra R S]
  [Module.Finite R S] [Module.IsTorsionFree R S] [Algebra S K] [IsFractionRing S K]
  [IsScalarTower R S K]

attribute [local instance] FractionRing.liftAlgebra

theorem localNorm_transport (P : HeightOneSpectrum R) (x : K) (hx : x ≠ 0) :
    intOrder (dedekindVal R F P) (Algebra.norm F x) =
      ∑ᶠ q : HeightOneSpectrum S, if underPlace R S q = P then
        (q.asIdeal.inertiaDeg R : ℤ) * intOrder (dedekindVal S K q) x else 0 := by
  let eF := FractionRing.algEquiv (A := R) F
  let eK := FractionRing.algEquiv (A := S) K
  have he : (algebraMap F K).comp eF.toRingEquiv.toRingHom =
      eK.toRingEquiv.toRingHom.comp (algebraMap (FractionRing R) (FractionRing S)) := by
    apply IsFractionRing.ringHom_ext (A := R)
    intro a
    change algebraMap F K (eF (algebraMap R _ a)) =
      eK (algebraMap (FractionRing R) (FractionRing S) (algebraMap R _ a))
    rw [eF.commutes,← IsScalarTower.algebraMap_apply R F K,
      ← IsScalarTower.algebraMap_apply R (FractionRing R) (FractionRing S),
      IsScalarTower.algebraMap_apply R S (FractionRing S),eK.commutes]
    exact (IsScalarTower.algebraMap_apply R S K a)
  let _ : Algebra.IsSeparable (FractionRing R) (FractionRing S) :=
    (Algebra.IsSeparable.iff_of_equiv_equiv eF.toRingEquiv eK.toRingEquiv he).mpr inferInstance
  let _ : Module.Finite (FractionRing R) (FractionRing S) :=
    Module.Finite.of_equiv_equiv eF.toRingEquiv.symm eK.toRingEquiv.symm (by
      ext a
      apply eK.injective
      have hh := RingHom.congr_fun he (eF.symm a)
      simpa [eF,eK] using hh.symm)
  have hn := Algebra.norm_eq_of_equiv_equiv eF.toRingEquiv eK.toRingEquiv he (eK.symm x)
  have h := localFieldNorm R S P (eK.symm x) (by simpa using hx)
  rw [hn] at h
  simp only [AlgEquiv.coe_ringEquiv,AlgEquiv.apply_symm_apply] at h
  rw [← dedekindOrder_equiv R (FractionRing R) F P eF] at h
  change intOrder (dedekindVal R F P) (eF (eF.symm (Algebra.norm F x))) = _ at h
  rw [eF.apply_symm_apply] at h
  simpa only [← dedekindOrder_equiv S (FractionRing S) K _ eK,
    AlgEquiv.apply_symm_apply] using h

end NormTransport

section Extension
variable {F K : Type*} [Field F] [Field K] [Algebra F K]
  [FiniteDimensional F K] [Algebra.IsSeparable F K]
variable (v : AddValuation F (WithTop ℤ)) [Fact (∃ π : F, π ≠ 0 ∧ intOrder v π = 1)]

local notation "R" => Subtype (fun x : F => x ∈ orderDVR v)
local notation "S" => integralClosure R K

instance localExtension_isDedekind : IsDedekindDomain S :=
  IsIntegralClosure.isDedekindDomain R F K S
instance localExtension_finite : Module.Finite R S := IsIntegralClosure.finite R F K S
instance localExtension_isFractionRing : IsFractionRing S K :=
  integralClosure.isFractionRing_of_finite_extension F K

abbrev LocalExtensionPlace := HeightOneSpectrum S

def localExtensionVal (q : LocalExtensionPlace (K := K) v) : AddValuation K (WithTop ℤ) :=
  dedekindVal S K q

def localExtensionDegree (q : LocalExtensionPlace (K := K) v) : ℤ := q.asIdeal.inertiaDeg R

theorem localExtensionNorm (x : K) :
    intOrder v (Algebra.norm F x) =
      ∑ᶠ q : LocalExtensionPlace (K := K) v, localExtensionDegree v q * intOrder (localExtensionVal v q) x := by
  by_cases hx : x = 0
  · subst x
    simp
  rw [← normalizedOrder_on_DVR v]
  have h := localNorm_transport R F K S (orderDVRPrime v) x hx
  have hq (q : LocalExtensionPlace (K := K) v) :
      underPlace R S q = orderDVRPrime v := orderDVRPrime_unique v _
  simpa [hq,localExtensionDegree,localExtensionVal] using h

end Extension
end FrobeniusSubspace

#print axioms FrobeniusSubspace.localExtensionNorm
