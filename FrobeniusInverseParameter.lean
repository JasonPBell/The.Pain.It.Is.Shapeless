module

public import FrobeniusDedekindCharts

@[expose] public section


/-! The change of affine parameter t ↔ 1/t on the rational function field. -/
noncomputable section
open scoped Polynomial RatFunc Classical nonZeroDivisors
open Function Set Polynomial
namespace FrobeniusSubspace
variable (k : Type*) [Field k]

theorem ratFunc_inv_transcendental : Transcendental k ((RatFunc.X : RatFunc k)⁻¹) := by
  intro h
  exact RatFunc.transcendental_X (IsAlgebraic.inv_iff.mp h)

def ratFuncInvertHom : RatFunc k →+* RatFunc k :=
  RatFunc.liftRingHom (Polynomial.aeval ((RatFunc.X : RatFunc k)⁻¹)).toRingHom
    (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _
      (transcendental_iff_injective.mp (ratFunc_inv_transcendental k)))

@[simp] theorem ratFuncInvertHom_poly (f : k[X]) :
    ratFuncInvertHom k (algebraMap k[X] (RatFunc k) f) =
      Polynomial.aeval ((RatFunc.X : RatFunc k)⁻¹) f :=
  RatFunc.liftRingHom_algebraMap _ _ f

@[simp] theorem ratFuncInvertHom_X :
    ratFuncInvertHom k (RatFunc.X : RatFunc k) = (RatFunc.X : RatFunc k)⁻¹ := by
  rw [← RatFunc.algebraMap_X,ratFuncInvertHom_poly,Polynomial.aeval_X]
  rw [RatFunc.algebraMap_X]

@[simp] theorem ratFuncInvertHom_C (a : k) :
    ratFuncInvertHom k (RatFunc.C a) = RatFunc.C a := by
  rw [← RatFunc.algebraMap_C,ratFuncInvertHom_poly,Polynomial.aeval_C]
  rfl

theorem ratFuncInvertHom_involutive : Involutive (ratFuncInvertHom k) := by
  have hpoly (f : k[X]) :
      ratFuncInvertHom k (ratFuncInvertHom k (algebraMap k[X] (RatFunc k) f)) =
        algebraMap k[X] (RatFunc k) f := by
    induction f using Polynomial.induction_on' with
    | add a b ha hb => simp only [map_add,ha,hb]
    | monomial n a =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial,map_mul,map_pow,RatFunc.algebraMap_C,
        RatFunc.algebraMap_X]
      simp [map_mul,map_pow,map_inv₀]
  intro x
  have h := congrArg (fun z => ratFuncInvertHom k (ratFuncInvertHom k z)) (RatFunc.num_div_denom x)
  simp only [map_div₀,hpoly] at h
  exact h.symm.trans (RatFunc.num_div_denom x)

def ratFuncInvert : RatFunc k ≃+* RatFunc k :=
  { ratFuncInvertHom k with
    invFun := ratFuncInvertHom k
    left_inv := ratFuncInvertHom_involutive k
    right_inv := ratFuncInvertHom_involutive k }

@[simp] theorem ratFuncInvert_apply (x : RatFunc k) : ratFuncInvert k x = ratFuncInvertHom k x := rfl

end FrobeniusSubspace

#print axioms FrobeniusSubspace.ratFuncInvert
