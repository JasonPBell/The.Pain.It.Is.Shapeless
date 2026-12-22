module

public import FrobeniusInverseParameter
public import Mathlib.RingTheory.Ideal.Norm.AbsNorm
public import Mathlib.RingTheory.AdjoinRoot

@[expose] public section


/-! The two genuine integral closures associated to a finite separable
extension of the rational function field. The data use independent
algebra structures for the two affine coordinates. -/
noncomputable section
open scoped Polynomial RatFunc BigOperators WithZero Classical nonZeroDivisors
open Function Set IsDedekindDomain
namespace FrobeniusSubspace

universe u v
variable (k : Type u) (K : Type v) [Field k] [Field K]

/-- A polynomial chart and its embedding into the function field. -/
structure FunctionFieldChart where
  R : Type v
  [ring : CommRing R]
  [dedekind : IsDedekindDomain R]
  [polyAlg : Algebra k[X] R]
  [constAlg : Algebra k R]
  [constTower : IsScalarTower k k[X] R]
  [fieldAlg : Algebra R K]
  [fraction : IsFractionRing R K]
  [finiteModule : Module.Finite k[X] R]
  fieldMap : RatFunc k →+* K
  map_poly : ∀ f : k[X], algebraMap R K (algebraMap k[X] R f) =
    fieldMap (algebraMap k[X] (RatFunc k) f)

attribute [instance] FunctionFieldChart.ring FunctionFieldChart.dedekind
  FunctionFieldChart.polyAlg FunctionFieldChart.constAlg FunctionFieldChart.constTower
  FunctionFieldChart.fieldAlg FunctionFieldChart.fraction FunctionFieldChart.finiteModule

section Construct
variable [Algebra (RatFunc k) K] [FiniteDimensional (RatFunc k) K]
  [Algebra.IsSeparable (RatFunc k) K]

/-- Change the base embedding by a rational-function-field automorphism.
Both polynomial charts are finite, Dedekind, with fraction field K. -/
def functionFieldChartOfEquiv (σ : RatFunc k ≃+* RatFunc k) :
    FunctionFieldChart k K := by
  let F := RatFunc k
  let A₀ : Algebra F K := inferInstance
  let n := Module.finrank F K
  let B₀ : Module.Basis (Fin n) F K := Module.finBasis F K
  have hsep₀ : Algebra.IsSeparable F K := inferInstance
  let A₁ : Algebra F K := ((algebraMap F K).comp σ.toRingHom).toAlgebra
  let _ : Algebra F K := A₁
  have hsmul (a : F) (x : K) :
      @SMul.smul F K A₁.toSMul (σ.symm a) x = @SMul.smul F K A₀.toSMul a x := by
    calc
      _ = A₁.algebraMap (σ.symm a) * x := @Algebra.smul_def F K _ _ A₁ (σ.symm a) x
      _ = A₀.algebraMap a * x := by
        change A₀.algebraMap (σ (σ.symm a)) * x = _
        rw [σ.apply_symm_apply]
      _ = _ := (@Algebra.smul_def F K _ _ A₀ a x).symm
  let B₁ := @Module.Basis.mapCoeffs (Fin n) F K _ _ A₀.toModule B₀ F _ A₁.toModule σ.symm hsmul
  let _ : FiniteDimensional F K := Module.Finite.of_basis B₁
  have he : A₁.algebraMap.comp σ.symm.toRingHom =
      (RingEquiv.refl K).toRingHom.comp A₀.algebraMap := by
    ext a
    change A₀.algebraMap (σ (σ.symm a)) = A₀.algebraMap a
    rw [σ.apply_symm_apply]
  let _ : Algebra.IsSeparable F K :=
    @Algebra.IsSeparable.of_equiv_equiv F K F K _ _ _ _ A₀ A₁
      σ.symm (RingEquiv.refl K) he hsep₀
  let _ : Algebra k[X] K := ((algebraMap F K).comp (algebraMap k[X] F)).toAlgebra
  let _ : IsScalarTower k[X] F K := IsScalarTower.of_algebraMap_eq' rfl
  let R := integralClosure k[X] K
  let _ : IsDedekindDomain R := integralClosure.isDedekindDomain k[X] F K
  let _ : IsFractionRing R K := integralClosure.isFractionRing_of_finite_extension F K
  let _ : Module.Finite k[X] R := IsIntegralClosure.finite k[X] F K R
  let _ : Algebra k R := ((algebraMap k[X] R).comp (algebraMap k k[X])).toAlgebra
  let _ : IsScalarTower k k[X] R := IsScalarTower.of_algebraMap_eq' rfl
  exact ⟨R,algebraMap F K,fun _ => rfl⟩

def functionFieldChart (b : Bool) : FunctionFieldChart k K :=
  functionFieldChartOfEquiv k K (if b then ratFuncInvert k else RingEquiv.refl _)

@[simp] theorem functionFieldChart_map_X (b : Bool) :
    (functionFieldChart k K b).fieldMap (RatFunc.X : RatFunc k) =
      if b then (algebraMap (RatFunc k) K (RatFunc.X : RatFunc k))⁻¹
      else algebraMap (RatFunc k) K (RatFunc.X : RatFunc k) := by
  change (algebraMap (RatFunc k) K) ((if b then ratFuncInvert k else RingEquiv.refl _) (RatFunc.X : RatFunc k)) = _
  cases b <;> simp [ratFuncInvertHom_X]

/-- The finite places, and the primes above the zero of the reciprocal
parameter in the second chart (the places at infinity). -/
def FunctionFieldPlace :=
  HeightOneSpectrum (functionFieldChart k K false).R ⊕
    {v : HeightOneSpectrum (functionFieldChart k K true).R //
      algebraMap k[X] (functionFieldChart k K true).R Polynomial.X ∈ v.asIdeal}

def functionFieldPlaceVal : FunctionFieldPlace k K → AddValuation K (WithTop ℤ)
  | Sum.inl w => dedekindVal _ _ w
  | Sum.inr w => dedekindVal _ _ w.val

theorem functionFieldPlace_uniformizer (w : FunctionFieldPlace k K) :
    ∃ π : K, π ≠ 0 ∧ intOrder (functionFieldPlaceVal k K w) π = 1 := by
  cases w with
  | inl a => exact dedekindVal_uniformizer _ _ a
  | inr a => exact dedekindVal_uniformizer _ _ a.val

end Construct

section Charts
variable [Finite k] [Algebra (RatFunc k) K] [FiniteDimensional (RatFunc k) K]
  [Algebra.IsSeparable (RatFunc k) K] {p : ℕ} [ExpChar K p]

theorem functionFieldModels (hp : 1 < p) :
    ∃ (r : Bool → ℕ) (s : ∀ b, Fin (r b) → K),
      ∀ w : FunctionFieldPlace k K, ∃ b,
        ModelAt (intrinsicChart (p := p) (s b)) (functionFieldPlaceVal k K w) := by
  have h (b : Bool) : ∃ D : ℕ, ∃ s : Fin D → K, ∀ v : HeightOneSpectrum (functionFieldChart k K b).R,
      ModelAt (intrinsicChart (p := p) s) (dedekindVal _ K v) := by
    let R := (functionFieldChart k K b).R
    let _ : Algebra.FiniteType k R := Algebra.FiniteType.trans
      (inferInstance : Algebra.FiniteType k k[X]) (inferInstance : Algebra.FiniteType k[X] R)
    exact dedekindIntrinsicChart k R K hp
  choose r s hs using h
  refine ⟨r,s,?_⟩
  intro w
  cases w with
  | inl a => exact ⟨false,hs false a⟩
  | inr a => exact ⟨true,hs true a.val⟩

end Charts
end FrobeniusSubspace

#print axioms FrobeniusSubspace.functionFieldModels
#print axioms FrobeniusSubspace.functionFieldPlace_uniformizer
