module

public import FrobeniusMultivariatePBasis

@[expose] public section


/-! Two affine charts for the multivariate total-degree height. -/
noncomputable section
open scoped BigOperators Classical WithZero nonZeroDivisors FrobeniusSubspace
open Function Set MvPolynomial UniqueFactorizationMonoid
namespace FrobeniusSubspace
variable (k : Type*) [Field k] (d : ℕ) {p : ℕ}
variable [ExpChar k p] [ExpChar (MultiRat k d) p]

theorem multiMap_ne_zero {f : MultiPoly k d} (hf : f ≠ 0) :
    algebraMap (MultiPoly k d) (MultiRat k d) f ≠ 0 :=
  fun h => hf ((IsFractionRing.injective _ _) (h.trans (map_zero _).symm))

theorem multiParameter_ne_zero (i : Fin d) : multiParameter k d i ≠ 0 :=
  multiMap_ne_zero k d (X_ne_zero i)

theorem multiFinite_poly_nonneg (P : MultiPrime k d) (f : MultiPoly k d) :
    0 ≤ multiFiniteVal k d P (algebraMap _ (MultiRat k d) f) := by
  by_cases hf : f = 0
  · simp [hf]
  rw [← intOrder_coe _ (multiMap_ne_zero k d hf),← WithTop.coe_zero,WithTop.coe_le_coe,
    multiFiniteOrder_poly k d P f hf]
  exact Int.natCast_nonneg _

theorem intrinsicChart_integral_of_generators {F : Type*} [Field F] [ExpChar F p]
    {n : ℕ} (s : Fin n → F) (hp : 1 < p) (v : AddValuation F (WithTop ℤ))
    (h : ∀ i, 0 ≤ v (s i)) : ∀ x ∈ intrinsicChart (p := p) s, 0 ≤ v x := by
  have hle : intrinsicChart (p := p) s ≤ additiveIntegerRing v := by
    rw [intrinsicChart,Subring.closure_le]
    rintro x (hx | ⟨i,rfl⟩)
    · change 0 ≤ v x
      by_cases hz : x = 0
      · simp [hz]
      · rw [intrinsicConstant_val_zero hp _ _ hx hz]
    · exact h i
  exact fun x hx => hle hx

theorem multiFiniteModel [Finite k] (hp : 1 < p) (P : MultiPrime k d) :
    ModelAt (intrinsicChart (p := p) (multiParameter k d)) (multiFiniteVal k d P) := by
  constructor
  · apply intrinsicChart_integral_of_generators _ hp
    intro i
    exact multiFinite_poly_nonneg k d P (X i)
  · intro x hx
    by_cases hz : x = 0
    · subst x
      exact ⟨0,1,Subring.zero_mem _,Subring.one_mem _,by simp,by simp⟩
    refine ⟨_,_,multiPolynomial_mem k d hp (multiNum k d x),multiPolynomial_mem k d hp (multiDen k d x),
      ?_,(IsFractionRing.mk'_num_den' _ x).symm⟩
    have ho : 0 ≤ intOrder (multiFiniteVal k d P) x := by
      rw [← WithTop.coe_zero,← intOrder_coe _ hz,WithTop.coe_le_coe] at hx
      exact hx
    have hcount : multiCount k d P (multiDen k d x) = 0 := by
      rw [← multiFinitePole_eq k d P x hz,poleOrder]
      omega
    rw [← intOrder_coe _ (multiMap_ne_zero k d (multiDen_ne_zero k d x)),
      multiFiniteOrder_poly k d P _ (multiDen_ne_zero k d x),hcount]
    rfl

theorem multiFinite_uniformizer (P : MultiPrime k d) :
    ∃ π : MultiRat k d, π ≠ 0 ∧ intOrder (multiFiniteVal k d P) π = 1 := by
  refine ⟨algebraMap _ _ P.val,multiMap_ne_zero k d P.property.2.ne_zero,?_⟩
  rw [multiFiniteOrder_poly k d P _ P.property.2.ne_zero]
  simp [multiCount,normalizedFactors_irreducible P.property.2,P.property.1]

def multiInftyGenerator (i₀ : Fin d) : Fin (d+1) → MultiRat k d :=
  Fin.cases (multiParameter k d i₀)⁻¹ (fun i => multiParameter k d i * (multiParameter k d i₀)⁻¹)

theorem multiParameter_inftyOrder (i : Fin d) :
    intOrder (multiInftyVal k d) (multiParameter k d i) = -1 := by
  change intOrder (multiInftyVal k d) (algebraMap _ _ (X i : MultiPoly k d)) = -1
  rw [multiInftyOrder_poly k d _ (X_ne_zero i),totalDegree_X]
  norm_num

theorem multiInfty_uniformizer (i₀ : Fin d) :
    ∃ π : MultiRat k d, π ≠ 0 ∧ intOrder (multiInftyVal k d) π = 1 := by
  refine ⟨(multiParameter k d i₀)⁻¹,inv_ne_zero (multiParameter_ne_zero k d i₀),?_⟩
  rw [intOrder_inv _ (multiParameter_ne_zero k d i₀),multiParameter_inftyOrder]
  norm_num

theorem multiInftyGenerator_nonneg (i₀ : Fin d) (i : Fin (d+1)) :
    0 ≤ multiInftyVal k d (multiInftyGenerator k d i₀ i) := by
  have h0 := multiParameter_ne_zero k d i₀
  cases i using Fin.cases with
  | zero =>
    change 0 ≤ multiInftyVal k d ((multiParameter k d i₀)⁻¹)
    rw [← intOrder_coe _ (inv_ne_zero h0),intOrder_inv _ h0,multiParameter_inftyOrder]
    norm_num
  | succ i =>
    change 0 ≤ multiInftyVal k d (multiParameter k d i * (multiParameter k d i₀)⁻¹)
    rw [← intOrder_coe _ (mul_ne_zero (multiParameter_ne_zero k d i) (inv_ne_zero h0)),
      intOrder_mul _ (multiParameter_ne_zero k d i) (inv_ne_zero h0),
      intOrder_inv _ h0,multiParameter_inftyOrder,multiParameter_inftyOrder]
    norm_num

theorem multiInftyPolynomial_mem [Finite k] (i₀ : Fin d)
    (f : MultiPoly k d) (D : ℕ) (hf : f.totalDegree ≤ D) :
    algebraMap _ (MultiRat k d) f * (multiParameter k d i₀)⁻¹ ^ D ∈
      intrinsicChart (p := p) (multiInftyGenerator k d i₀) := by
  let z := (multiParameter k d i₀)⁻¹
  let R := intrinsicChart (p := p) (multiInftyGenerator k d i₀)
  have hz : z ∈ R := Subring.subset_closure (Or.inr ⟨0,rfl⟩)
  have hti (i : Fin d) : multiParameter k d i * z ∈ R :=
    Subring.subset_closure (Or.inr ⟨i.succ,rfl⟩)
  conv in algebraMap _ (MultiRat k d) f => rw [f.as_sum]
  rw [map_sum,Finset.sum_mul]
  apply Subring.sum_mem
  intro m hm
  have hdeg : ∑ i ∈ m.support, m i ≤ D := (le_totalDegree hm).trans hf
  rw [monomial_eq,map_mul]
  change algebraMap (MultiPoly k d) (MultiRat k d) (C (f.coeff m)) *
    algebraMap (MultiPoly k d) (MultiRat k d) (∏ i ∈ m.support, X i ^ m i) * z ^ D ∈ R
  rw [map_prod]
  simp_rw [map_pow]
  change algebraMap (MultiPoly k d) (MultiRat k d) (C (f.coeff m)) *
    (∏ i ∈ m.support, multiParameter k d i ^ m i) * z ^ D ∈ R
  have he : (∏ i ∈ m.support, multiParameter k d i ^ m i) * z ^ D =
      (∏ i ∈ m.support, (multiParameter k d i * z) ^ m i) * z ^ (D - ∑ i ∈ m.support, m i) := by
    simp_rw [mul_pow,Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum]
    rw [mul_assoc,← pow_add,Nat.add_sub_of_le hdeg]
  rw [mul_assoc,he]
  apply R.mul_mem
  · exact Subring.subset_closure (Or.inl
      (finiteFieldImage_intrinsic k (MultiPoly k d) (MultiRat k d) (f.coeff m)))
  · exact R.mul_mem (R.prod_mem (fun i _ => R.pow_mem (hti i) _)) (R.pow_mem hz _)

theorem multiInftyModel [Finite k] (hp : 1 < p) (i₀ : Fin d) :
    ModelAt (intrinsicChart (p := p) (multiInftyGenerator k d i₀)) (multiInftyVal k d) := by
  constructor
  · exact intrinsicChart_integral_of_generators _ hp _ (multiInftyGenerator_nonneg k d i₀)
  · intro x hx
    by_cases hx0 : x = 0
    · subst x
      exact ⟨0,1,Subring.zero_mem _,Subring.one_mem _,by simp,by simp⟩
    let D := (multiDen k d x).totalDegree
    let z := ((multiParameter k d i₀)⁻¹)^D
    have hz : z ≠ 0 := pow_ne_zero _ (inv_ne_zero (multiParameter_ne_zero k d i₀))
    have hn : (multiNum k d x).totalDegree ≤ D := by
      rw [← WithTop.coe_zero,← intOrder_coe _ hx0,WithTop.coe_le_coe] at hx
      change 0 ≤ intOrder (multiVal k d none) x at hx
      rw [multiOrder_fraction k d x hx0] at hx
      change 0 ≤ ((multiDen k d x).totalDegree : ℤ) - (multiNum k d x).totalDegree at hx
      dsimp [D]
      omega
    refine ⟨algebraMap _ _ (multiNum k d x) * z, algebraMap _ _ (multiDen k d x) * z,
      multiInftyPolynomial_mem k d i₀ _ D hn,multiInftyPolynomial_mem k d i₀ _ D le_rfl,?_,?_⟩
    · rw [← intOrder_coe _ (mul_ne_zero (multiMap_ne_zero k d (multiDen_ne_zero k d x)) hz),
        intOrder_mul _ (multiMap_ne_zero k d (multiDen_ne_zero k d x)) hz,
        multiInftyOrder_poly k d _ (multiDen_ne_zero k d x)]
      unfold z
      rw [intOrder_pow,intOrder_inv _ (multiParameter_ne_zero k d i₀),multiParameter_inftyOrder]
      simp [D]
    · rw [mul_div_mul_right _ _ hz,IsFractionRing.mk'_num_den']

theorem multiModels [Finite k] (hp : 1 < p) (i₀ : Fin d) :
    ∃ (r : Bool → ℕ) (s : ∀ b, Fin (r b) → MultiRat k d),
      ∀ v, ∃ b, ModelAt (intrinsicChart (p := p) (s b)) (multiVal k d v) := by
  let r : Bool → ℕ := fun b => if b then d+1 else d
  let s : ∀ b, Fin (r b) → MultiRat k d := fun b =>
    match b with
    | false => multiParameter k d
    | true => multiInftyGenerator k d i₀
  refine ⟨r,s,?_⟩
  intro v
  cases v with
  | none => exact ⟨true,multiInftyModel k d hp i₀⟩
  | some P => exact ⟨false,multiFiniteModel k d hp P⟩

end FrobeniusSubspace

#print axioms FrobeniusSubspace.multiModels
