module

public import FrobeniusLocalNorms
public import FrobeniusRationalHeight

@[expose] public section


/-! Transport local norm identities to the given rational-field embedding. -/
noncomputable section
open scoped Polynomial RatFunc BigOperators Classical nonZeroDivisors
open Function Set IsDedekindDomain Polynomial
namespace FrobeniusSubspace

section Transport
variable (R : Type*) [CommRing R] [IsDedekindDomain R]
variable (F G : Type*) [Field F] [Field G] [Algebra R F] [Algebra R G]
  [IsFractionRing R F] [IsFractionRing R G]

theorem dedekindOrder_equiv (w : HeightOneSpectrum R) (e : F ≃ₐ[R] G) (x : F) :
    intOrder (dedekindVal R G w) (e x) = intOrder (dedekindVal R F w) x := by
  obtain ⟨a,b,hb,rfl⟩ := IsFractionRing.div_surjective R x
  simp only [map_div₀,AlgEquiv.commutes]
  by_cases ha : a = 0
  · simp [ha]
  have hb' := nonZeroDivisors.ne_zero hb
  rw [intOrder_div _ (fun h => ha ((IsFractionRing.injective R G) (h.trans (map_zero _).symm)))
    (fun h => hb' ((IsFractionRing.injective R G) (h.trans (map_zero _).symm))),
    intOrder_div _ (fun h => ha ((IsFractionRing.injective R F) (h.trans (map_zero _).symm)))
    (fun h => hb' ((IsFractionRing.injective R F) (h.trans (map_zero _).symm)))]
  simp only [dedekindOrder_integer R G w a ha,dedekindOrder_integer R G w b hb',
    dedekindOrder_integer R F w a ha,dedekindOrder_integer R F w b hb']
end Transport

section ChartNorm
variable (k K : Type*) [Field k] [Finite k] [Field K]
  [Algebra (RatFunc k) K] [FiniteDimensional (RatFunc k) K]
  [Algebra.IsSeparable (RatFunc k) K]

attribute [local instance] FractionRing.liftAlgebra

def chartParameterEquiv (b : Bool) : RatFunc k ≃+* RatFunc k :=
  if b then ratFuncInvert k else RingEquiv.refl _

theorem chartMap_eq (b : Bool) :
    (functionFieldChart k K b).fieldMap =
      (algebraMap (RatFunc k) K).comp (chartParameterEquiv k b).toRingHom := rfl

instance functionFieldChart_torsionFree (b : Bool) :
    Module.IsTorsionFree k[X] (functionFieldChart k K b).R := by
  let C := functionFieldChart k K b
  have hi : Injective (algebraMap k[X] C.R) := by
    intro a c h
    apply (IsFractionRing.injective k[X] (RatFunc k))
    apply C.fieldMap.injective
    rw [← C.map_poly,← C.map_poly,h]
  let _ : FaithfulSMul k[X] C.R := (faithfulSMul_iff_algebraMap_injective _ _).mpr hi
  infer_instance

/-- The local norm formula for the original field K and an arbitrary chart. -/
theorem chartLocalNorm (b : Bool) (P : HeightOneSpectrum k[X]) (x : K) (hx : x ≠ 0) :
    let R := (functionFieldChart k K b).R
    (residueDegree k k[X] P : ℤ) *
      intOrder (dedekindVal k[X] (RatFunc k) P)
        ((chartParameterEquiv k b).symm (Algebra.norm (RatFunc k) x)) =
      ∑ᶠ q : HeightOneSpectrum R,
        if underPlace k[X] R q = P then (residueDegree k R q : ℤ) *
          intOrder (dedekindVal R K q) x else 0 := by
  dsimp only
  let C := functionFieldChart k K b
  let R := C.R
  let _ : Ring.HasFiniteQuotients k[X] := polynomialHasFiniteQuotients k
  let _ : Ring.HasFiniteQuotients R := functionFieldChart_finiteQuotients k K b
  let eF := FractionRing.algEquiv (A := k[X]) (RatFunc k)
  let eK := FractionRing.algEquiv (A := R) K
  let e := eF.toRingEquiv.trans (chartParameterEquiv k b)
  have he : (algebraMap (RatFunc k) K).comp e.toRingHom =
      eK.toRingEquiv.toRingHom.comp (algebraMap (FractionRing k[X]) (FractionRing R)) := by
    apply IsFractionRing.ringHom_ext (A := k[X])
    intro a
    change algebraMap (RatFunc k) K (chartParameterEquiv k b (eF (algebraMap k[X] _ a))) =
      eK (algebraMap (FractionRing k[X]) (FractionRing R) (algebraMap k[X] _ a))
    rw [eF.commutes,← IsScalarTower.algebraMap_apply,
      IsScalarTower.algebraMap_apply k[X] R (FractionRing R),eK.commutes]
    exact (C.map_poly a).symm
  let _ : Algebra.IsSeparable (FractionRing k[X]) (FractionRing R) :=
    (Algebra.IsSeparable.iff_of_equiv_equiv e eK.toRingEquiv he).mpr inferInstance
  let _ : Module.Finite (FractionRing k[X]) (FractionRing R) :=
    Module.Finite.of_equiv_equiv e.symm eK.toRingEquiv.symm (by
      ext a
      apply eK.injective
      have hh := RingHom.congr_fun he (e.symm a)
      simpa [e,eK] using hh.symm)
  have hn := Algebra.norm_eq_of_equiv_equiv e eK.toRingEquiv he (eK.symm x)
  have h := weightedLocalFieldNorm k[X] R k P (eK.symm x) (by simpa using hx)
  rw [hn] at h
  simp only [AlgEquiv.coe_ringEquiv,AlgEquiv.apply_symm_apply] at h
  have hF : e.symm (Algebra.norm (RatFunc k) x) =
      eF.symm ((chartParameterEquiv k b).symm (Algebra.norm (RatFunc k) x)) := rfl
  rw [hF,← dedekindOrder_equiv k[X] (FractionRing k[X]) (RatFunc k) P eF,
    AlgEquiv.apply_symm_apply] at h
  -- Use the same fraction-field comparison at every prime upstairs.
  simpa only [← dedekindOrder_equiv R (FractionRing R) K _ eK,
    AlgEquiv.apply_symm_apply] using h

end ChartNorm
end FrobeniusSubspace
