module

public import FrobeniusRationalHeight

@[expose] public section


noncomputable section
open scoped BigOperators Polynomial RatFunc WithZero Classical
open Function Set Polynomial
namespace FrobeniusSubspace

variable (k : Type*) [Field k] [Finite k] {p : ℕ} [ExpChar (RatFunc k) p]

def rationalChartGenerator (b : Bool) : Fin 1 → RatFunc k :=
  fun _ => if b then RatFunc.X⁻¹ else RatFunc.X

theorem rationalConstant_mem (hp : 1 < p) (a : k) :
    RatFunc.C a ∈ intrinsicConstants (RatFunc k) p := by
  apply (mem_intrinsicConstants_iff_height_zero (rationalHeightSystem k) hp (rationalNorthcott k) _).mpr
  simp [rationalHeight_eq_max,RatFunc.num_C,RatFunc.denom_C]

theorem rationalConstant_iff (hp : 1 < p) (x : RatFunc k) :
    x ∈ intrinsicConstants (RatFunc k) p ↔ ∃ a : k, RatFunc.C a = x := by
  constructor
  · intro hx
    have h := (mem_intrinsicConstants_iff_height_zero (rationalHeightSystem k) hp (rationalNorthcott k) x).mp hx
    rw [rationalHeight_eq_max] at h
    have hn : x.num.natDegree = 0 := by
      have := le_trans (le_max_left (x.num.natDegree : ℤ) (x.denom.natDegree : ℤ)) (le_of_eq h)
      omega
    have hd : x.denom.natDegree = 0 := by
      have := le_trans (le_max_right (x.num.natDegree : ℤ) (x.denom.natDegree : ℤ)) (le_of_eq h)
      omega
    refine ⟨x.num.coeff 0 / x.denom.coeff 0,?_⟩
    rw [map_div₀]
    conv_rhs => rw [← RatFunc.num_div_denom x]
    rw [Polynomial.eq_C_of_natDegree_eq_zero hn,Polynomial.eq_C_of_natDegree_eq_zero hd,
      RatFunc.algebraMap_C,RatFunc.algebraMap_C]
    simp
  · rintro ⟨a,rfl⟩
    exact rationalConstant_mem k hp a

omit [Finite k] in
theorem rationalChartGenerator_mem (b : Bool) (i : Fin 1) :
    rationalChartGenerator k b i ∈ intrinsicChart (p := p) (rationalChartGenerator k b) :=
  Subring.subset_closure (Or.inr ⟨i,rfl⟩)

theorem rationalChartConstant_mem (hp : 1 < p) (b : Bool) (a : k) :
    RatFunc.C a ∈ intrinsicChart (p := p) (rationalChartGenerator k b) :=
  Subring.subset_closure (Or.inl (rationalConstant_mem k hp a))

theorem rationalPolynomial_mem (hp : 1 < p) (f : k[X]) :
    algebraMap k[X] (RatFunc k) f ∈ intrinsicChart (p := p) (rationalChartGenerator k false) := by
  induction f using Polynomial.induction_on' with
  | add a b ha hb => rw [map_add]; exact Subring.add_mem _ ha hb
  | monomial n a =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial,map_mul,map_pow,RatFunc.algebraMap_C,RatFunc.algebraMap_X]
    exact Subring.mul_mem _ (rationalChartConstant_mem k hp false a)
      (Subring.pow_mem _ (rationalChartGenerator_mem (p := p) k false 0) n)

omit [Finite k] in
theorem rationalFinite_poly_nonneg (P : RationalPrime k) (f : k[X]) :
    0 ≤ rationalFiniteVal k P (algebraMap k[X] (RatFunc k) f) := by
  by_cases hf : f = 0
  · simp [hf]
  rw [← intOrder_coe _ (RatFunc.algebraMap_ne_zero hf),← WithTop.coe_zero,WithTop.coe_le_coe,
    rationalFiniteOrder_poly k P f hf]
  positivity

/-- The ring of integral elements of any additive integer valuation. -/
def additiveIntegerRing {K : Type*} [Field K] (v : AddValuation K (WithTop ℤ)) : Subring K where
  carrier := {x | 0 ≤ v x}
  zero_mem' := by simp
  one_mem' := by simp
  add_mem' := by intro a b ha hb; exact le_trans (le_min ha hb) (v.map_add a b)
  neg_mem' := by intro a ha; simpa using ha
  mul_mem' := by intro a b ha hb; change 0 ≤ v (a*b); rw [v.map_mul]; exact add_nonneg ha hb

theorem rationalChart_integral (hp : 1 < p) (v : AddValuation (RatFunc k) (WithTop ℤ)) (b : Bool)
    (hg : 0 ≤ v (rationalChartGenerator k b 0)) :
    ∀ x ∈ intrinsicChart (p := p) (rationalChartGenerator k b), 0 ≤ v x := by
  have h : intrinsicChart (p := p) (rationalChartGenerator k b) ≤ additiveIntegerRing v := by
    unfold intrinsicChart
    rw [Subring.closure_le]
    rintro x (hx | ⟨i,rfl⟩)
    · let _ : Finite (intrinsicConstants (RatFunc k) p) :=
        intrinsicConstants_finite (rationalHeightSystem k) hp (rationalNorthcott k)
      change 0 ≤ v x
      by_cases hz : x = 0
      · simp [hz]
      · rw [finite_subfield_val_zero (intrinsicConstants (RatFunc k) p) v ⟨x,hx⟩
          (fun h => hz (congrArg Subtype.val h))]
    · have hi : i = 0 := Subsingleton.elim _ _
      subst i
      exact hg
  exact fun x hx => h hx

theorem rationalFiniteModel (hp : 1 < p) (P : RationalPrime k) :
    ModelAt (intrinsicChart (p := p) (rationalChartGenerator k false)) (rationalFiniteVal k P) := by
  constructor
  · apply rationalChart_integral k hp
    simpa [rationalChartGenerator,RatFunc.algebraMap_X] using rationalFinite_poly_nonneg k P (Polynomial.X : k[X])
  · intro x hx
    refine ⟨_,_,rationalPolynomial_mem k hp x.num,rationalPolynomial_mem k hp x.denom,?_,(RatFunc.num_div_denom x).symm⟩
    by_cases hz : x = 0
    · simp [hz]
    have ho : 0 ≤ intOrder (rationalFiniteVal k P) x := by
      rw [← WithTop.coe_zero,← intOrder_coe _ hz,WithTop.coe_le_coe] at hx
      exact hx
    have hcount : polyCount k x.denom P = 0 := by
      rw [← rationalFinitePole_eq k P x hz,poleOrder]
      omega
    rw [← intOrder_coe _ (RatFunc.algebraMap_ne_zero x.denom_ne_zero),
      rationalFiniteOrder_poly k P _ x.denom_ne_zero]
    change ((polyCount k x.denom P : ℤ) : WithTop ℤ) = 0
    rw [hcount]
    rfl

omit [Finite k] in
theorem rationalInftyGeneratorOrder :
    intOrder (rationalInftyVal k) ((RatFunc.X : RatFunc k)⁻¹) = 1 := by
  simp [RatFunc.intDegree_inv,RatFunc.intDegree_X]

/-- A polynomial divided by a sufficiently high power of X lies in the
chart generated by X inverse. -/
theorem rationalReversedPolynomial_mem (hp : 1 < p) (f : k[X]) (D : ℕ)
    (hf : f.natDegree ≤ D) :
    algebraMap k[X] (RatFunc k) f * (RatFunc.X : RatFunc k)⁻¹ ^ D ∈
      intrinsicChart (p := p) (rationalChartGenerator k true) := by
  conv in algebraMap k[X] (RatFunc k) f => rw [f.as_sum_range_C_mul_X_pow]
  rw [map_sum,Finset.sum_mul]
  apply Subring.sum_mem
  intro i hi
  have hiD : i ≤ D := le_trans (Nat.le_of_lt_succ (Finset.mem_range.mp hi)) hf
  rw [map_mul,map_pow,RatFunc.algebraMap_C,RatFunc.algebraMap_X,mul_assoc]
  have he : (RatFunc.X : RatFunc k)^i * ((RatFunc.X : RatFunc k)⁻¹)^D =
      ((RatFunc.X : RatFunc k)⁻¹)^(D-i) := by
    conv_lhs => rw [← Nat.add_sub_of_le hiD,pow_add,← mul_assoc,← mul_pow,mul_inv_cancel₀ RatFunc.X_ne_zero,one_pow,one_mul]
  rw [he]
  exact Subring.mul_mem _ (rationalChartConstant_mem k hp true _)
    (Subring.pow_mem _ (rationalChartGenerator_mem (p := p) k true 0) _)

theorem rationalInftyModel (hp : 1 < p) :
    ModelAt (intrinsicChart (p := p) (rationalChartGenerator k true)) (rationalInftyVal k) := by
  constructor
  · apply rationalChart_integral k hp
    change 0 ≤ rationalInftyVal k ((RatFunc.X : RatFunc k)⁻¹)
    rw [← intOrder_coe _ (inv_ne_zero RatFunc.X_ne_zero),rationalInftyGeneratorOrder]
    exact WithTop.coe_le_coe.mpr (by omega : (0 : ℤ) ≤ 1)
  · intro x hx
    let D := x.denom.natDegree
    let z : RatFunc k := (RatFunc.X : RatFunc k)⁻¹ ^ D
    have hz : z ≠ 0 := pow_ne_zero _ (inv_ne_zero RatFunc.X_ne_zero)
    have hn : x.num.natDegree ≤ D := by
      by_cases he : x = 0
      · simp [he,D]
      have hh : 0 ≤ intOrder (rationalInftyVal k) x := by
        rw [← intOrder_coe _ he,← WithTop.coe_zero,WithTop.coe_le_coe] at hx
        exact hx
      rw [rationalInftyOrder] at hh
      unfold RatFunc.intDegree at hh
      exact_mod_cast (show (x.num.natDegree : ℤ) ≤ (x.denom.natDegree : ℤ) by omega)
    refine ⟨algebraMap k[X] (RatFunc k) x.num * z,algebraMap k[X] (RatFunc k) x.denom * z,
      rationalReversedPolynomial_mem k hp _ _ hn,rationalReversedPolynomial_mem k hp _ _ le_rfl,?_,?_⟩
    · rw [← intOrder_coe _ (mul_ne_zero (RatFunc.algebraMap_ne_zero x.denom_ne_zero) hz),
        intOrder_mul _ (RatFunc.algebraMap_ne_zero x.denom_ne_zero) hz,rationalInftyOrder,
        RatFunc.intDegree_polynomial]
      unfold z
      rw [intOrder_pow,rationalInftyGeneratorOrder]
      simp [D]
    · rw [mul_div_mul_right _ _ hz, RatFunc.num_div_denom]

theorem rationalModels (hp : 1 < p) (v : RationalPlace k) :
    ∃ b : Bool, ModelAt (intrinsicChart (p := p) (rationalChartGenerator k b)) (rationalVal k v) := by
  cases v with
  | none => exact ⟨true,rationalInftyModel k hp⟩
  | some P => exact ⟨false,rationalFiniteModel k hp P⟩

omit [Finite k] in
theorem rationalUniformizers (v : RationalPlace k) :
    ∃ π : RatFunc k, π ≠ 0 ∧ intOrder (rationalVal k v) π = 1 := by
  cases v with
  | none => exact ⟨_,inv_ne_zero RatFunc.X_ne_zero,rationalInftyGeneratorOrder k⟩
  | some P =>
    refine ⟨_,RatFunc.algebraMap_ne_zero (rationalPrime_ne_zero k P),?_⟩
    change intOrder (rationalFiniteVal k P) (algebraMap k[X] (RatFunc k) P) = 1
    rw [intOrder,rationalFiniteVal_poly_self]
    rfl

end FrobeniusSubspace

#print axioms FrobeniusSubspace.rationalModels
#print axioms FrobeniusSubspace.rationalUniformizers
