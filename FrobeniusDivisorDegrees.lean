module

public import FrobeniusFunctionFieldCharts
public import Mathlib.LinearAlgebra.FreeModule.Norm
public import Mathlib.RingTheory.Ideal.Norm.RelNorm

@[expose] public section


/-! Finite residue fields, divisor degrees and bounded sets of places. -/
noncomputable section
open scoped Polynomial RatFunc BigOperators Classical nonZeroDivisors
open Function Set IsDedekindDomain
namespace FrobeniusSubspace

variable (k : Type*) [Field k] [Finite k]

theorem polynomialHasFiniteQuotients : Ring.HasFiniteQuotients k[X] where
  finiteQuotient {I} hI := by
    obtain ⟨f,hf,hf0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI
    let _ : Module.Finite k (AdjoinRoot f) := (AdjoinRoot.powerBasis hf0).finite
    let _ : Finite (k[X] ⧸ Ideal.span {f}) :=
      show Finite (AdjoinRoot f) from Module.finite_of_finite k
    have hle : Ideal.span {f} ≤ I := (Ideal.span_singleton_le_iff_mem I).mpr hf
    exact Finite.of_surjective (Ideal.Quotient.factor hle) (Ideal.Quotient.factor_surjective hle)

section Degree
variable (R : Type*) [CommRing R] [IsDedekindDomain R] [Algebra k R]
  [Ring.HasFiniteQuotients R]

/-- The residue degree over the finite ground field. -/
def residueDegree (v : HeightOneSpectrum R) : ℕ := Module.finrank k (R ⧸ v.asIdeal)

omit [Finite k] in
theorem residueDegree_pos (v : HeightOneSpectrum R) : 0 < residueDegree k R v := by
  let _ : Finite (R ⧸ v.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient v.ne_bot
  let _ : Module.Finite k (R ⧸ v.asIdeal) := Module.Finite.of_finite
  have : v.asIdeal.IsMaximal := v.isMaximal
  exact Module.finrank_pos

omit [Finite k] [IsDedekindDomain R] in
theorem residueCard_eq (v : HeightOneSpectrum R) :
    v.asIdeal.cardQuot = Nat.card k ^ residueDegree k R v := by
  let _ : Finite (R ⧸ v.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient v.ne_bot
  let _ : Module.Finite k (R ⧸ v.asIdeal) := Module.Finite.of_finite
  change Nat.card (R ⧸ v.asIdeal) = _
  exact Module.natCard_eq_pow_finrank

theorem boundedResidueDegree_finite (B : ℕ) :
    Set.Finite {v : HeightOneSpectrum R | residueDegree k R v ≤ B} := by
  apply (Ring.HasFiniteQuotients.finite_cardQuot_heightOneSpectrum_le
    (S := R) (Nat.card k ^ B)).subset
  intro v hv
  change v.asIdeal.cardQuot ≤ Nat.card k ^ B
  rw [residueCard_eq k R v]
  exact Nat.pow_le_pow_right Nat.card_pos hv

end Degree

section Global
variable (K : Type*) [Field K] [Algebra (RatFunc k) K]
  [FiniteDimensional (RatFunc k) K] [Algebra.IsSeparable (RatFunc k) K]

theorem functionFieldChart_finiteQuotients (b : Bool) :
    Ring.HasFiniteQuotients (functionFieldChart k K b).R := by
  let _ : Ring.HasFiniteQuotients k[X] := polynomialHasFiniteQuotients k
  exact Ring.HasFiniteQuotients.of_module_finite k[X] _

def functionFieldDegree : FunctionFieldPlace k K → ℤ
  | Sum.inl w => residueDegree k _ w
  | Sum.inr w => residueDegree k _ w.val

theorem functionFieldDegree_pos (w : FunctionFieldPlace k K) :
    0 < functionFieldDegree k K w := by
  cases w with
  | inl a =>
    let _ : Ring.HasFiniteQuotients (functionFieldChart k K false).R :=
      functionFieldChart_finiteQuotients k K false
    change 0 < (residueDegree k _ a : ℤ)
    exact_mod_cast residueDegree_pos k _ a
  | inr a =>
    let _ : Ring.HasFiniteQuotients (functionFieldChart k K true).R :=
      functionFieldChart_finiteQuotients k K true
    change 0 < (residueDegree k _ a.val : ℤ)
    exact_mod_cast residueDegree_pos k _ a.val

omit [Finite k] in
theorem functionFieldOrder_finite (x : K) :
    HasFiniteSupport (fun w => intOrder (functionFieldPlaceVal k K w) x) := by
  let A := (functionFieldChart k K false).R
  let B := (functionFieldChart k K true).R
  have hA := dedekindOrder_finite A K x
  have hB := dedekindOrder_finite B K x
  have hsub : Finite (Function.support (fun (w : {v : HeightOneSpectrum B //
      algebraMap k[X] B Polynomial.X ∈ v.asIdeal}) =>
      intOrder (dedekindVal B K w.val) x)) := by
    apply (Set.Finite.preimage_embedding ⟨Subtype.val,Subtype.val_injective⟩ hB)
  let SA := Function.support (fun w : HeightOneSpectrum A => intOrder (dedekindVal A K w) x)
  let SB := Function.support (fun (w : {v : HeightOneSpectrum B //
      algebraMap k[X] B Polynomial.X ∈ v.asIdeal}) => intOrder (dedekindVal B K w.val) x)
  apply ((hA.image (Sum.inl : _ → FunctionFieldPlace k K)).union
    ((Set.toFinite SB).image (Sum.inr : _ → FunctionFieldPlace k K))).subset
  intro w hw
  cases w with
  | inl a => exact Or.inl ⟨a,hw,rfl⟩
  | inr a => exact Or.inr ⟨a,hw,rfl⟩

theorem functionFieldBoundedPlaces (D : ℤ) :
    Set.Finite {w : FunctionFieldPlace k K | functionFieldDegree k K w ≤ D} := by
  let A := (functionFieldChart k K false).R
  let B := (functionFieldChart k K true).R
  let _ : Ring.HasFiniteQuotients A := functionFieldChart_finiteQuotients k K false
  let _ : Ring.HasFiniteQuotients B := functionFieldChart_finiteQuotients k K true
  have hA := boundedResidueDegree_finite k A D.toNat
  have hB := boundedResidueDegree_finite k B D.toNat
  have hB' := Set.Finite.preimage_embedding
    (⟨Subtype.val,Subtype.val_injective⟩ : {v : HeightOneSpectrum B //
      algebraMap k[X] B Polynomial.X ∈ v.asIdeal} ↪ HeightOneSpectrum B) hB
  apply ((hA.image (Sum.inl : _ → FunctionFieldPlace k K)).union
    (hB'.image (Sum.inr : _ → FunctionFieldPlace k K))).subset
  intro w hw
  cases w with
  | inl a =>
    refine Or.inl ⟨a,?_,rfl⟩
    change (residueDegree k A a : ℤ) ≤ D at hw
    change residueDegree k A a ≤ D.toNat
    omega
  | inr a =>
    refine Or.inr ⟨a,?_,rfl⟩
    change (residueDegree k B a.val : ℤ) ≤ D at hw
    change residueDegree k B a.val ≤ D.toNat
    omega

end Global

section AffineDegree
variable (R : Type*) [CommRing R] [IsDedekindDomain R] [Infinite R]
  [Algebra k R] [Ring.HasFiniteQuotients R]

/-- The degree of a principal effective affine divisor equals the
dimension of the quotient by its defining element. -/
theorem affineDivisorDegree (a : R) (ha : a ≠ 0) :
    (∑ᶠ v : HeightOneSpectrum R, residueDegree k R v *
      (Associates.mk v.asIdeal).count (Associates.mk (Ideal.span {a} : Ideal R)).factors) =
      Module.finrank k (R ⧸ Ideal.span {a}) := by
  let I : Ideal R := Ideal.span {a}
  have hI : I ≠ 0 := Ideal.span_singleton_eq_bot.not.mpr ha
  let _ : Finite (R ⧸ I) := Ring.HasFiniteQuotients.finiteQuotient hI
  let _ : Module.Finite k (R ⧸ I) := Module.Finite.of_finite
  let count := fun v : HeightOneSpectrum R =>
    (Associates.mk v.asIdeal).count (Associates.mk I).factors
  have hc : HasFiniteSupport count := by
    apply (Ideal.finite_factors hI).subset
    intro v hv
    exact (Associates.count_ne_zero_iff_dvd hI v.irreducible).mp hv
  let s := hc.toFinset
  have hsf : ∀ v ∉ s, count v = 0 := by
    intro v hv
    by_contra h
    exact hv (hc.mem_toFinset.mpr h)
  have hprod : ∏ v ∈ s, v.asIdeal ^ count v = I := by
    rw [← Ideal.finprod_heightOneSpectrum_factorization hI]
    symm
    apply finprod_eq_prod_of_mulSupport_subset
    intro v hv
    by_contra h
    apply hv
    change v.asIdeal ^ count v = 1
    rw [hsf v h,pow_zero]
  have hn := congrArg (Ideal.absNorm : Ideal R →*₀ ℕ) hprod
  simp only [map_prod,map_pow,Ideal.absNorm_apply,residueCard_eq k R,← pow_mul,Finset.prod_pow_eq_pow_sum] at hn
  change (Nat.card k ^ (∑ v ∈ s, residueDegree k R v * count v)) = Nat.card (R ⧸ I) at hn
  rw [Module.natCard_eq_pow_finrank (K := k) (V := R ⧸ I)] at hn
  have hq : 2 ≤ Nat.card k := by
    let _ := Fintype.ofFinite k
    rw [Nat.card_eq_fintype_card]
    exact Fintype.one_lt_card
  have he := Nat.pow_right_injective hq hn
  change (∑ᶠ v : HeightOneSpectrum R, residueDegree k R v * count v) = _
  rw [finsum_eq_sum_of_support_subset _ (s := s)]
  · exact he
  · intro v hv
    by_contra hn'
    apply hv
    change residueDegree k R v * count v = 0
    rw [hsf v hn',mul_zero]

/-- For a finite free polynomial algebra the degree just computed is
the degree of the algebra norm. -/
theorem affineNormDegree [Algebra k[X] R] [IsScalarTower k k[X] R]
    [Module.Free k[X] R] [Module.Finite k[X] R] (a : R) (ha : a ≠ 0) :
    (∑ᶠ v : HeightOneSpectrum R, residueDegree k R v *
      (Associates.mk v.asIdeal).count (Associates.mk (Ideal.span {a} : Ideal R)).factors) =
      (Algebra.norm k[X] a).natDegree := by
  rw [affineDivisorDegree k R a ha]
  exact finrank_quotient_span_eq_natDegree_norm (Module.Free.chooseBasis k[X] R) ha

end AffineDegree
end FrobeniusSubspace

#print axioms FrobeniusSubspace.functionFieldBoundedPlaces
#print axioms FrobeniusSubspace.affineNormDegree
