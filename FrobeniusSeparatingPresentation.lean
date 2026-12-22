module

public import FrobeniusFunctionFieldSST
public import Mathlib.FieldTheory.SeparablyGenerated

@[expose] public section


/-! Remove the need to supply a separating parameter by hand when the
extension is essentially of finite type and has transcendence degree one. -/
noncomputable section
open scoped Polynomial RatFunc Classical BigOperators Matrix
open Function Set Cardinal
namespace FrobeniusSubspace

variable (k K : Type*) [Field k] [Field K] [Algebra k K]

/-- A finite separable rational-function presentation compatible with the
given ground field. -/
structure SeparatingFunctionFieldPresentation where
  alg : Algebra (RatFunc k) K
  finite : letI := alg; FiniteDimensional (RatFunc k) K
  separable : letI := alg; Algebra.IsSeparable (RatFunc k) K
  compatible : letI := alg; ∀ c : k,
    algebraMap (RatFunc k) K (RatFunc.C c) = algebraMap k K c

theorem exists_separatingFunctionFieldPresentation [Finite k] [Algebra.EssFiniteType k K]
    (htrdeg : Algebra.trdeg k K = 1) :
    Nonempty (SeparatingFunctionFieldPresentation k K) := by
  obtain ⟨s,hs,hsep⟩ := exists_isTranscendenceBasis_and_isSeparable_of_perfectField k K
  have hcard : s.card = 1 := by
    have h := hs.cardinalMk_eq_trdeg
    rw [htrdeg,Cardinal.mk_fintype,Fintype.card_coe] at h
    exact_mod_cast h
  obtain ⟨t,rfl⟩ := Finset.card_eq_one.mp hcard
  have ht : Transcendental k t := hs.1.transcendental ⟨t,by simp⟩
  let L := IntermediateField.adjoin k ({t} : Set K)
  let e : RatFunc k ≃ₐ[k] L := RatFunc.algEquivOfTranscendental t ht
  let _ : Algebra.IsSeparable L K := by
    rw [Finset.coe_singleton] at hsep
    exact hsep
  let _ : Algebra.EssFiniteType L K := Algebra.EssFiniteType.of_comp k L K
  let _ : FiniteDimensional L K := Algebra.finite_of_essFiniteType_of_isAlgebraic
  let A : Algebra (RatFunc k) K := ((algebraMap L K).comp e.toRingEquiv.toRingHom).toAlgebra
  let _ : Algebra (RatFunc k) K := A
  have he : (algebraMap (RatFunc k) K).comp e.symm.toRingEquiv.toRingHom =
    (RingEquiv.refl K).toRingHom.comp (algebraMap L K) := by
    ext x
    change algebraMap L K (e (e.symm x)) = algebraMap L K x
    rw [e.apply_symm_apply]
  have hfin : FiniteDimensional (RatFunc k) K :=
    Module.Finite.of_equiv_equiv e.symm.toRingEquiv (RingEquiv.refl K) he
  have hs' : Algebra.IsSeparable (RatFunc k) K :=
    Algebra.IsSeparable.of_equiv_equiv e.symm.toRingEquiv (RingEquiv.refl K) he
  refine ⟨⟨A,hfin,hs',?_⟩⟩
  intro c
  change algebraMap L K (e (RatFunc.C c)) = algebraMap k K c
  rw [← RatFunc.algebraMap_C]
  -- RatFunc.C is the constant field embedding, and e is a k-algebra map.
  change algebraMap L K (e (algebraMap k (RatFunc k) c)) = _
  rw [e.commutes,← IsScalarTower.algebraMap_apply]

/-- Choose a presentation for a finitely generated transcendence-degree-one
extension of a finite field, using the theorem above. -/
def separatingFunctionFieldPresentation [Finite k] [Algebra.EssFiniteType k K]
    (htrdeg : Algebra.trdeg k K = 1) : SeparatingFunctionFieldPresentation k K :=
  Classical.choice (exists_separatingFunctionFieldPresentation k K htrdeg)

/-- The scaled SST for an abstract finitely generated extension of a finite
field of transcendence degree one. Its places and heights are those of
the chosen separating presentation. -/
theorem functionField_schmidt_subspace_theorem_of_trdeg_one
    [Fintype k] [Algebra.EssFiniteType k K] (htrdeg : Algebra.trdeg k K = 1)
    {I : Type*} [Fintype I] [DecidableEq I] :
    let P := separatingFunctionFieldPresentation k K htrdeg
    letI := P.alg
    letI := P.finite
    letI := P.separable
    ∀ (S : Finset (FunctionFieldPlace k K)) (L : FunctionFieldPlace k K → I → I → K)
    (hL : ∀ v ∈ S, LinearIndependent (K) (L v))
    (hn : 2 ≤ Fintype.card I) (ε : ℝ) (hε : 0 < ε),
    ∃ (m : ℕ) (M : Matrix I (Fin m) (K))
      (U : Finset (Fin m → K)) (δ H0 : ℝ),
      0 < m ∧ 0 < δ ∧ 0 < H0 ∧
      ∀ x : I → K, (∃ i, x i ≠ 0) →
        H0 < (functionFieldProjectiveHeight k K x : ℝ) →
        ((∃ v ∈ S, ∃ i, formValue (L v) x i = 0) ∨
          ((Fintype.card I : ℝ) + ε)*(functionFieldProjectiveHeight k K x : ℝ) <
            (functionFieldProximity k K S L x : ℝ)) →
        ∃ (e : ℕ) (u : Fin m → K), u ∈ U ∧
          ((Fintype.card k ^ e : ℕ) : ℝ) ≤ δ * (functionFieldProjectiveHeight k K x : ℝ) ∧
          δ * (functionFieldProjectiveHeight k K x : ℝ) < ((Fintype.card k ^ (e+1) : ℕ) : ℝ) ∧
          (∃ i, (M.mulVec fun j => u j^(Fintype.card k ^ e)) i ≠ 0) ∧
          (∑ i, x i * (M.mulVec fun j => u j^(Fintype.card k ^ e)) i) = 0 := by
  let P := separatingFunctionFieldPresentation k K htrdeg
  letI := P.alg
  letI := P.finite
  letI := P.separable
  exact functionField_schmidt_subspace_theorem k K (I := I)

end FrobeniusSubspace

#print axioms FrobeniusSubspace.exists_separatingFunctionFieldPresentation

#print axioms FrobeniusSubspace.functionField_schmidt_subspace_theorem_of_trdeg_one
