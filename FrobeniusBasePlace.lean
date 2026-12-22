module

public import FrobeniusNormTransport

@[expose] public section


/-! The finite base primes, and the reciprocal chart at infinity. -/
noncomputable section
open scoped Polynomial RatFunc BigOperators Classical nonZeroDivisors
open Function Set IsDedekindDomain Polynomial UniqueFactorizationMonoid
namespace FrobeniusSubspace

variable (k : Type*) [Field k]

def rationalPrimeEquiv : RationalPrime k ≃ HeightOneSpectrum k[X] := by
  apply Equiv.ofBijective (rationalPrimeIdeal k)
  constructor
  · intro P Q h
    apply Subtype.ext
    have he : Ideal.span {(P : k[X])} = Ideal.span {(Q : k[X])} :=
      congrArg HeightOneSpectrum.asIdeal h
    exact Polynomial.eq_of_monic_of_associated P.property.1 Q.property.1
      (Ideal.span_singleton_eq_span_singleton.mp he)
  · intro P
    let a := Submodule.IsPrincipal.generator P.asIdeal
    have ha : a ≠ 0 := by
      intro h
      apply P.ne_bot
      rw [← Ideal.span_singleton_generator P.asIdeal]
      change Ideal.span {a} = _
      simp [h]
    have hi : Irreducible a :=
      ((Ideal.span_singleton_prime ha).mp (by
        change (Ideal.span {a} : Ideal k[X]).IsPrime
        rw [Ideal.span_singleton_generator]
        exact P.isPrime)).irreducible
    let Q : RationalPrime k := ⟨normalize a,Polynomial.monic_normalize ha,
      (associated_normalize a).irreducible_iff.mp hi⟩
    refine ⟨Q,HeightOneSpectrum.ext ?_⟩
    change Ideal.span {normalize a} = P.asIdeal
    rw [← Ideal.span_singleton_generator P.asIdeal]
    exact Ideal.span_singleton_eq_span_singleton.mpr (associated_normalize a).symm

@[simp] theorem rationalPrimeEquiv_apply (P : RationalPrime k) :
    rationalPrimeEquiv k P = rationalPrimeIdeal k P := rfl

theorem rationalPrimeDegree (P : RationalPrime k) [Finite k] :
    residueDegree k k[X] (rationalPrimeEquiv k P) = (P : k[X]).natDegree := by
  change Module.finrank k (k[X] ⧸ Ideal.span {(P : k[X])}) = _
  exact finrank_quotient_span_eq_natDegree

def rationalZeroPrime : RationalPrime k := ⟨Polynomial.X,monic_X,irreducible_X⟩

@[simp] theorem rationalZeroDegree : ((rationalZeroPrime k : RationalPrime k) : k[X]).natDegree = 1 :=
  natDegree_X

theorem underPlace_eq_zeroPrime (R : Type*) [CommRing R] [IsDedekindDomain R]
    [Algebra k[X] R] [Module.Finite k[X] R] [Module.IsTorsionFree k[X] R]
    (q : HeightOneSpectrum R) :
    underPlace k[X] R q = rationalPrimeEquiv k (rationalZeroPrime k) ↔
      algebraMap k[X] R Polynomial.X ∈ q.asIdeal := by
  constructor
  · intro h
    change Polynomial.X ∈ (underPlace k[X] R q).asIdeal
    rw [h]
    exact Ideal.subset_span (by simp [rationalPrimeEquiv,rationalPrimeIdeal,rationalZeroPrime])
  · intro h
    have hle : (rationalPrimeEquiv k (rationalZeroPrime k)).asIdeal ≤
        (underPlace k[X] R q).asIdeal := by
      apply Ideal.span_le.mpr
      intro a ha
      have hea : a = Polynomial.X := ha
      subst a
      exact h
    exact HeightOneSpectrum.ext
      ((rationalPrimeEquiv k (rationalZeroPrime k)).isMaximal.eq_of_le
        (underPlace k[X] R q).isPrime.ne_top hle).symm

theorem rationalZeroOrder_X :
    rationalFiniteVal k (rationalZeroPrime k) (RatFunc.X : RatFunc k) = 1 := by
  rw [← RatFunc.algebraMap_X]
  exact rationalFiniteVal_poly_self k (rationalZeroPrime k)

theorem rationalZeroOrder_C (a : k) (ha : a ≠ 0) :
    rationalFiniteVal k (rationalZeroPrime k) (RatFunc.C a) = 0 := by
  rw [← RatFunc.algebraMap_C]
  apply rationalFiniteVal_poly_unit
  intro h
  exact irreducible_X.not_isUnit (isUnit_of_dvd_unit h (Polynomial.isUnit_C.mpr
    (isUnit_iff_ne_zero.mpr ha)))

/-- The order at zero of f(1/t) is minus the degree of a nonzero polynomial. -/
theorem rationalZeroOrder_invert_poly (f : k[X]) (hf : f ≠ 0) :
    rationalFiniteVal k (rationalZeroPrime k)
      (ratFuncInvert k (algebraMap k[X] (RatFunc k) f)) =
        ((-(f.natDegree : ℤ)) : WithTop ℤ) := by
  let v := rationalFiniteVal k (rationalZeroPrime k)
  have hm (n : ℕ) (a : k) (ha : a ≠ 0) :
      v (ratFuncInvert k (algebraMap k[X] (RatFunc k) (C a * X^n))) =
        ((-(n : ℤ)) : WithTop ℤ) := by
    change v (ratFuncInvertHom k (algebraMap k[X] (RatFunc k) (C a * X^n))) = _
    rw [map_mul,map_pow,RatFunc.algebraMap_C,RatFunc.algebraMap_X,
      map_mul,map_pow,ratFuncInvertHom_C,ratFuncInvertHom_X]
    rw [v.map_mul,v.map_pow,rationalZeroOrder_C k a ha]
    have hi : intOrder v ((RatFunc.X : RatFunc k)⁻¹) = -1 := by
      rw [intOrder_inv _ RatFunc.X_ne_zero]
      simp [intOrder,v,rationalZeroOrder_X]
    rw [← intOrder_coe v (inv_ne_zero RatFunc.X_ne_zero),hi,zero_add]
    norm_num
  change v _ = _
  induction hdeg0 : f.natDegree using Nat.strong_induction_on generalizing f with
  | _ n ih =>
    have hlead := hm f.natDegree f.leadingCoeff (leadingCoeff_ne_zero.mpr hf)
    have hsplit := congrArg (fun a : k[X] => ratFuncInvert k (algebraMap k[X] (RatFunc k) a))
      f.eraseLead_add_C_mul_X_pow
    simp only [map_add] at hsplit
    rw [← hsplit]
    by_cases hz : f.eraseLead = 0
    · rw [hz,map_zero,map_zero,zero_add,hlead,hdeg0]
    · have hdeg := f.eraseLead_natDegree_lt_or_eraseLead_eq_zero.resolve_right hz
      have hsmall := ih f.eraseLead.natDegree (hdeg.trans_le (le_of_eq hdeg0)) f.eraseLead hz rfl
      have hlt : v (ratFuncInvert k (algebraMap k[X] (RatFunc k) (C f.leadingCoeff * X ^ f.natDegree))) <
          v (ratFuncInvert k (algebraMap k[X] (RatFunc k) f.eraseLead)) := by
        rw [hlead,hsmall]
        norm_cast
        omega
      rw [v.map_add_eq_of_lt_right hlt,hlead,hdeg0]

theorem rationalZeroOrder_invert (x : RatFunc k) (hx : x ≠ 0) :
    intOrder (rationalFiniteVal k (rationalZeroPrime k)) ((ratFuncInvert k).symm x) =
      -x.intDegree := by
  have hsym : (ratFuncInvert k).symm x = ratFuncInvert k x := rfl
  rw [hsym]
  conv_lhs => rw [← RatFunc.num_div_denom x]
  rw [map_div₀,intOrder_div _
    (by exact (ratFuncInvert k).map_ne_zero_iff.mpr (RatFunc.algebraMap_ne_zero (RatFunc.num_ne_zero hx)))
    (by exact (ratFuncInvert k).map_ne_zero_iff.mpr (RatFunc.algebraMap_ne_zero x.denom_ne_zero))]
  have hnum := rationalZeroOrder_invert_poly k x.num (RatFunc.num_ne_zero hx)
  have hden := rationalZeroOrder_invert_poly k x.denom x.denom_ne_zero
  simp only [intOrder,hnum,hden]
  change -(x.num.natDegree : ℤ) - (-(x.denom.natDegree : ℤ)) = _
  unfold RatFunc.intDegree
  ring

end FrobeniusSubspace
