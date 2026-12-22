module

public import FrobeniusIntrinsicCover
public import Mathlib.NumberTheory.FunctionField
public import Mathlib.RingTheory.DedekindDomain.AdicValuation
public import Mathlib.RingTheory.Polynomial.Basic

@[expose] public section


/-! # The actual places of the rational function field

Use Mathlib's adic valuations for the principal prime ideals and its
valuation at infinity, converted to the additive integer convention.
-/
noncomputable section
open scoped BigOperators Polynomial RatFunc WithZero Classical
open Function Set Polynomial IsDedekindDomain UniqueFactorizationMonoid
namespace FrobeniusSubspace

section Conversion
variable {K : Type*} [Field K]

/-- Convert multiplicative valuations in WithZero (Multiplicative Z)
to additive valuations in WithTop Z, using the negative logarithm. -/
def additiveIntValuation (v : Valuation K ℤᵐ⁰) : AddValuation K (WithTop ℤ) :=
  AddValuation.of (fun x => if v x = 0 then ⊤ else ((-WithZero.log (v x) : ℤ) : WithTop ℤ))
    (by simp) (by simp)
    (by
      intro x y
      by_cases hx : v x = 0
      · have hx' : x = 0 := (v.zero_iff).mp hx
        subst x
        simp [zero_add]
      by_cases hy : v y = 0
      · have hy' : y = 0 := (v.zero_iff).mp hy
        subst y
        simp [add_zero]
      by_cases hxy : v (x+y) = 0
      · simp [hxy]
      have hv := v.map_add x y
      simp only [ite_eq_right hx, ite_eq_right hy, ite_eq_right hxy]
      rcases le_total (v x) (v y) with h | h
      · rw [max_eq_right h] at hv
        apply min_le_of_right_le
        exact_mod_cast neg_le_neg ((WithZero.log_le_log hxy hy).mpr hv)
      · rw [max_eq_left h] at hv
        apply min_le_of_left_le
        exact_mod_cast neg_le_neg ((WithZero.log_le_log hxy hx).mpr hv))
    (by
      intro x y
      rw [v.map_mul]
      by_cases hx : v x = 0
      · simp [hx]
      by_cases hy : v y = 0
      · simp [hy]
      rw [ite_eq_right (mul_ne_zero hx hy),ite_eq_right hx,ite_eq_right hy,WithZero.log_mul hx hy,← WithTop.coe_add,neg_add])

@[simp] theorem intOrder_additiveIntValuation (v : Valuation K ℤᵐ⁰) (x : K) :
    intOrder (additiveIntValuation v) x = -WithZero.log (v x) := by
  unfold intOrder additiveIntValuation
  simp only [AddValuation.of_apply]
  by_cases hx : v x = 0
  · simp [hx]
  · rw [ite_eq_right hx]
    rfl

theorem additiveIntValuation_exp (v : Valuation K ℤᵐ⁰) (x : K) (z : ℤ)
    (h : v x = WithZero.exp z) : additiveIntValuation v x = ((-z : ℤ) : WithTop ℤ) := by
  change (if v x = 0 then ⊤ else ((-WithZero.log (v x) : ℤ) : WithTop ℤ)) = _
  rw [h,ite_eq_right WithZero.exp_ne_zero,WithZero.log_exp]

theorem additiveIntValuation_nonneg_iff (v : Valuation K ℤᵐ⁰) (x : K) :
    0 ≤ additiveIntValuation v x ↔ v x ≤ 1 := by
  by_cases hx : v x=0
  · have hx0 := v.zero_iff.mp hx
    subst x
    simp [additiveIntValuation]
  · simp only [additiveIntValuation,AddValuation.of_apply,ite_eq_right hx,← WithTop.coe_zero,WithTop.coe_le_coe]
    rw [neg_nonneg,WithZero.log_le_iff_le_exp hx,WithZero.exp_zero]

end Conversion

section Rational
variable (k : Type*) [Field k]

/-- Monic irreducible polynomials, one for each finite place. -/
abbrev RationalPrime := {P : k[X] // P.Monic ∧ Irreducible P}

abbrev RationalPlace := Option (RationalPrime k)


theorem rationalPrime_ne_zero (P : RationalPrime k) : (P : k[X]) ≠ 0 := P.property.2.ne_zero

def rationalPrimeIdeal (P : RationalPrime k) : HeightOneSpectrum k[X] where
  asIdeal := Ideal.span {(P : k[X])}
  isPrime := (Ideal.span_singleton_prime (rationalPrime_ne_zero k P)).mpr P.property.2.prime
  ne_bot := fun h => rationalPrime_ne_zero k P (Ideal.span_singleton_eq_bot.mp h)

def rationalFiniteVal (P : RationalPrime k) : AddValuation (RatFunc k) (WithTop ℤ) :=
  additiveIntValuation ((rationalPrimeIdeal k P).valuation (RatFunc k))

def rationalInftyVal : AddValuation (RatFunc k) (WithTop ℤ) :=
  additiveIntValuation (RatFunc.inftyValuation k)

def rationalVal : RationalPlace k → AddValuation (RatFunc k) (WithTop ℤ)
  | none => rationalInftyVal k
  | some P => rationalFiniteVal k P

def rationalDegree : RationalPlace k → ℤ
  | none => 1
  | some P => (P : k[X]).natDegree

@[simp] theorem rationalInftyOrder (x : RatFunc k) :
    intOrder (rationalInftyVal k) x = -x.intDegree := by
  by_cases hx : x = 0
  · simp [hx]
  · simp [rationalInftyVal,RatFunc.inftyValuation_apply,RatFunc.inftyValuation_of_nonzero k hx]

theorem rationalFiniteVal_poly_self (P : RationalPrime k) :
    rationalFiniteVal k P (algebraMap k[X] (RatFunc k) P) = 1 := by
  apply additiveIntValuation_exp _ _ (-1)
  rw [HeightOneSpectrum.valuation_of_algebraMap]
  exact (rationalPrimeIdeal k P).intValuation_singleton (rationalPrime_ne_zero k P) rfl

theorem rationalFiniteVal_poly_unit (P : RationalPrime k) (f : k[X]) (hf : ¬ (P : k[X]) ∣ f) :
    rationalFiniteVal k P (algebraMap k[X] (RatFunc k) f) = 0 := by
  have hv : (rationalPrimeIdeal k P).valuation (RatFunc k) (algebraMap k[X] (RatFunc k) f) = 1 :=
    (HeightOneSpectrum.valuation_eq_one_iff_notMem _).mpr (by simpa [rationalPrimeIdeal,Ideal.mem_span_singleton] using hf)
  have h := additiveIntValuation_exp ((rationalPrimeIdeal k P).valuation (RatFunc k))
    (algebraMap k[X] (RatFunc k) f) 0 (hv.trans WithZero.exp_zero.symm)
  simpa [rationalFiniteVal] using h

/-- At a prime P, a monic irreducible Q has order 1 if Q=P and 0 otherwise. -/
theorem rationalFiniteOrder_prime (P : RationalPrime k) (Q : k[X])
    (hQ : Q.Monic ∧ Irreducible Q) :
    intOrder (rationalFiniteVal k P) (algebraMap k[X] (RatFunc k) Q) =
      if Q = (P : k[X]) then 1 else 0 := by
  by_cases he : Q = (P : k[X])
  · rw [he,ite_eq_left rfl]
    simp [intOrder,rationalFiniteVal_poly_self]
  · rw [ite_eq_right he]
    have hn : ¬ (P : k[X]) ∣ Q := by
      intro hd
      have ha := P.property.2.associated_of_dvd hQ.2 hd
      exact he (Polynomial.eq_of_monic_of_associated hQ.1 P.property.1 ha.symm)
    simp [intOrder,rationalFiniteVal_poly_unit k P Q hn]

/-- The order of a nonzero polynomial is its normalized factor multiplicity. -/
theorem rationalFiniteOrder_poly (P : RationalPrime k) (f : k[X]) (hf : f ≠ 0) :
    intOrder (rationalFiniteVal k P) (algebraMap k[X] (RatFunc k) f) =
      (normalizedFactors f).count (P : k[X]) := by
  classical
  have hC : ¬ (P : k[X]) ∣ Polynomial.C f.leadingCoeff := by
    intro h
    have hu : IsUnit (Polynomial.C f.leadingCoeff) :=
      Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr (Polynomial.leadingCoeff_ne_zero.mpr hf))
    exact P.property.2.not_isUnit (isUnit_of_dvd_unit h hu)
  have hprod : ∀ s : Multiset k[X],
      (∀ g ∈ s, g.Monic ∧ Irreducible g) →
      intOrder (rationalFiniteVal k P) (algebraMap k[X] (RatFunc k) s.prod) =
      s.count (P : k[X]) := by
    intro s
    induction s using Multiset.induction_on with
    | empty => simp
    | cons a s ih =>
      intro hs
      have ha := hs a (Multiset.mem_cons_self _ _)
      have hS := fun g hg => hs g (Multiset.mem_cons_of_mem hg)
      have hsne : s.prod ≠ 0 := Multiset.prod_ne_zero (fun hg => (hS 0 hg).2.ne_zero rfl)
      rw [Multiset.prod_cons,map_mul,intOrder_mul _ (RatFunc.algebraMap_ne_zero ha.2.ne_zero)
        (RatFunc.algebraMap_ne_zero hsne), rationalFiniteOrder_prime k P a ha, ih hS]
      by_cases he : a = (P : k[X])
      · simp [he,add_comm]
      · simp [he,Ne.symm he]
  have hs : ∀ g ∈ normalizedFactors f, g.Monic ∧ Irreducible g := by
    intro g hg
    obtain ⟨hi,hm,_⟩ := (Polynomial.mem_normalizedFactors_iff hf).mp hg
    exact ⟨hm,hi⟩
  have hz : (normalizedFactors f).prod ≠ 0 := Multiset.prod_ne_zero (fun hg => (hs 0 hg).2.ne_zero rfl)
  have he := Polynomial.leadingCoeff_mul_prod_normalizedFactors f
  conv_lhs => rw [← he]
  rw [map_mul,intOrder_mul _ (RatFunc.algebraMap_ne_zero (Polynomial.C_ne_zero.mpr
    (Polynomial.leadingCoeff_ne_zero.mpr hf))) (RatFunc.algebraMap_ne_zero hz)]
  rw [show intOrder (rationalFiniteVal k P) (algebraMap k[X] (RatFunc k)
    (Polynomial.C f.leadingCoeff)) = 0 by rw [intOrder,rationalFiniteVal_poly_unit k P _ hC]; rfl,
    zero_add,hprod _ hs]

theorem rationalFiniteOrder_fraction (P : RationalPrime k) (x : RatFunc k) (hx : x ≠ 0) :
    intOrder (rationalFiniteVal k P) x =
      ((normalizedFactors x.num).count (P : k[X]) : ℤ) -
      ((normalizedFactors x.denom).count (P : k[X]) : ℤ) := by
  conv_lhs => rw [← RatFunc.num_div_denom x]
  rw [intOrder_div _ (RatFunc.algebraMap_ne_zero (RatFunc.num_ne_zero hx))
    (RatFunc.algebraMap_ne_zero x.denom_ne_zero),rationalFiniteOrder_poly k P _ (RatFunc.num_ne_zero hx),
    rationalFiniteOrder_poly k P _ x.denom_ne_zero]

end Rational
end FrobeniusSubspace

#print axioms FrobeniusSubspace.rationalFiniteOrder_fraction
