module

public import FrobeniusMultivariateExtensionSST

@[expose] public section


/-! The scaled SST for abstract finitely generated fields, without a
specified transcendence basis. Positive transcendence degree is handled
by choosing a separating presentation; degree zero is finite. -/
noncomputable section
open scoped Classical BigOperators Matrix
open Function Set Cardinal
namespace FrobeniusSubspace
variable (k K : Type*) [Field k] [Field K] [Algebra k K]

def separatingMultivariatePresentation [Finite k] [Algebra.EssFiniteType k K] :
    SeparatingMultivariatePresentation k K :=
  Classical.choice (exists_separatingMultivariatePresentation k K)

theorem separatingMultivariatePresentation_pos [Finite k] [Algebra.EssFiniteType k K]
    (htrdeg : Algebra.trdeg k K ≠ 0) : 0 < (separatingMultivariatePresentation k K).d := by
  by_contra h
  have hz : (separatingMultivariatePresentation k K).d = 0 := by omega
  exact htrdeg (by rw [(separatingMultivariatePresentation k K).trdeg_eq,hz,Nat.cast_zero])

/-- The final scaled SST over any finitely generated extension of a finite
field of positive transcendence degree. Places, weights and heights are
constructed from a chosen separating presentation. -/
theorem finitelyGenerated_schmidt_subspace_theorem
    [Fintype k] [Algebra.EssFiniteType k K] (htrdeg : Algebra.trdeg k K ≠ 0)
    {I : Type*} [Fintype I] [DecidableEq I] :
    let P := separatingMultivariatePresentation k K
    letI := P.alg
    letI := P.finite
    letI := P.separable
    letI : Fact (0 < P.d) := ⟨separatingMultivariatePresentation_pos k K htrdeg⟩
    ∀ (S : Finset (MultivariateExtensionPlace k P.d K)) (L : MultivariateExtensionPlace k P.d K → I → I → K)
    (hL : ∀ v ∈ S, LinearIndependent (K) (L v))
    (hn : 2 ≤ Fintype.card I) (ε : ℝ) (hε : 0 < ε),
    ∃ (m : ℕ) (M : Matrix I (Fin m) (K))
      (U : Finset (Fin m → K)) (δ H0 : ℝ),
      0 < m ∧ 0 < δ ∧ 0 < H0 ∧
      ∀ x : I → K, (∃ i, x i ≠ 0) →
        H0 < (multivariateExtensionProjectiveHeight k P.d K x : ℝ) →
        ((∃ v ∈ S, ∃ i, formValue (L v) x i = 0) ∨
          ((Fintype.card I : ℝ) + ε)*(multivariateExtensionProjectiveHeight k P.d K x : ℝ) <
            (multivariateExtensionProximity k P.d K S L x : ℝ)) →
        ∃ (e : ℕ) (u : Fin m → K), u ∈ U ∧
          ((Fintype.card k ^ e : ℕ) : ℝ) ≤ δ * (multivariateExtensionProjectiveHeight k P.d K x : ℝ) ∧
          δ * (multivariateExtensionProjectiveHeight k P.d K x : ℝ) < ((Fintype.card k ^ (e+1) : ℕ) : ℝ) ∧
          (∃ i, (M.mulVec fun j => u j^(Fintype.card k ^ e)) i ≠ 0) ∧
          (∑ i, x i * (M.mulVec fun j => u j^(Fintype.card k ^ e)) i) = 0 := by
  let P := separatingMultivariatePresentation k K
  letI := P.alg
  letI := P.finite
  letI := P.separable
  letI : Fact (0 < P.d) := ⟨separatingMultivariatePresentation_pos k K htrdeg⟩
  exact multivariateExtension_schmidt_subspace_theorem k P.d K (I := I)

theorem finite_of_fg_trdeg_zero [Finite k] [Algebra.EssFiniteType k K]
    (htrdeg : Algebra.trdeg k K = 0) : Finite K := by
  let _ : Algebra.IsAlgebraic k K := trdeg_eq_zero_iff.mp htrdeg
  let _ : FiniteDimensional k K := Algebra.finite_of_essFiniteType_of_isAlgebraic
  exact Finite.of_injective (Finsupp.equivFunOnFinite ∘ (Module.finBasis k K).repr)
    (Finsupp.equivFunOnFinite.injective.comp (Module.finBasis k K).repr.injective)

/-- The product-formula height for a finite field has no places. -/
def finiteTrdegZeroHeight : HeightSystem K Empty where
  val := Empty.elim
  degree := Empty.elim
  degree_nonneg v := v.elim
  finite_order _ := Set.toFinite _
  product_formula _ _ := finsum_eq_zero_of_forall_eq_zero (fun v => v.elim)

theorem finiteTrdegZeroHeight_tuple_zero {I : Type*} [Fintype I] (x : I → K) :
    (finiteTrdegZeroHeight K).tupleHeight x = 0 := by
  unfold HeightSystem.tupleHeight
  rw [neg_eq_zero]
  exact finsum_eq_zero_of_forall_eq_zero (fun (v : Empty) => v.elim)

/-- There are no large-height solutions in transcendence degree zero. -/
theorem finiteTrdegZero_no_large_height {I : Type*} [Fintype I]
    (H0 : ℝ) (hH0 : 0 < H0) (x : I → K) :
    ¬ H0 < ((finiteTrdegZeroHeight K).tupleHeight x : ℝ) := by
  rw [finiteTrdegZeroHeight_tuple_zero,Int.cast_zero]
  exact not_lt_of_ge hH0.le

end FrobeniusSubspace

#print axioms FrobeniusSubspace.finitelyGenerated_schmidt_subspace_theorem
#print axioms FrobeniusSubspace.finite_of_fg_trdeg_zero
#print axioms FrobeniusSubspace.finiteTrdegZeroHeight_tuple_zero

#print axioms FrobeniusSubspace.finiteTrdegZero_no_large_height
