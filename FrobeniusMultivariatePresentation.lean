module

public import FrobeniusMultivariateValuations
public import FrobeniusSeparatingPresentation
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra

@[expose] public section


/-! Separating rational-function presentations in arbitrary finite transcendence degree. -/
noncomputable section
open scoped Classical BigOperators IntermediateField.algebraAdjoinAdjoin
open Function Set Cardinal
namespace FrobeniusSubspace
variable (k K : Type*) [Field k] [Field K] [Algebra k K]

structure SeparatingMultivariatePresentation where
  d : ℕ
  trdeg_eq : Algebra.trdeg k K = (d : Cardinal)
  alg : Algebra (MultiRat k d) K
  finite : letI := alg; FiniteDimensional (MultiRat k d) K
  separable : letI := alg; Algebra.IsSeparable (MultiRat k d) K
  compatible : letI := alg; ∀ c : k,
    algebraMap (MultiRat k d) K (algebraMap k (MultiRat k d) c) = algebraMap k K c

theorem exists_separatingMultivariatePresentation [Finite k] [Algebra.EssFiniteType k K] :
    Nonempty (SeparatingMultivariatePresentation k K) := by
  obtain ⟨s,hs,hsep⟩ := exists_isTranscendenceBasis_and_isSeparable_of_perfectField k K
  let d := Fintype.card s
  let e : Fin d ≃ s := (Fintype.equivFin s).symm
  let t : Fin d → K := fun i => (e i : K)
  have ht : AlgebraicIndependent k t := hs.1.comp e e.injective
  have hts : Set.range t = (s : Set K) := by
    ext x
    constructor
    · rintro ⟨i,rfl⟩
      exact (e i).property
    · intro hx
      exact ⟨e.symm ⟨x,hx⟩,by simp [t]⟩
  let L := IntermediateField.adjoin k (Set.range t)
  let f : MultiPoly k d ≃ₐ[k] Algebra.adjoin k (Set.range t) := ht.aevalEquiv
  let E : MultiRat k d ≃ₐ[k] L := IsFractionRing.algEquivOfAlgEquiv f
  let _ : Algebra.IsSeparable L K := by
    change Algebra.IsSeparable (IntermediateField.adjoin k (Set.range t)) K
    rw [hts]
    exact hsep
  let _ : Algebra.EssFiniteType L K := Algebra.EssFiniteType.of_comp k L K
  let _ : FiniteDimensional L K := Algebra.finite_of_essFiniteType_of_isAlgebraic
  let A : Algebra (MultiRat k d) K := ((algebraMap L K).comp E.toRingEquiv.toRingHom).toAlgebra
  let _ : Algebra (MultiRat k d) K := A
  have he : (algebraMap (MultiRat k d) K).comp E.symm.toRingEquiv.toRingHom =
    (RingEquiv.refl K).toRingHom.comp (algebraMap L K) := by
    ext x
    change algebraMap L K (E (E.symm x)) = algebraMap L K x
    rw [E.apply_symm_apply]
  have hfin : FiniteDimensional (MultiRat k d) K :=
    Module.Finite.of_equiv_equiv E.symm.toRingEquiv (RingEquiv.refl K) he
  have hs' : Algebra.IsSeparable (MultiRat k d) K :=
    Algebra.IsSeparable.of_equiv_equiv E.symm.toRingEquiv (RingEquiv.refl K) he
  have hd : Algebra.trdeg k K = (d : Cardinal) := by
    have h := hs.cardinalMk_eq_trdeg
    rw [Cardinal.mk_fintype] at h
    exact h.symm
  refine ⟨⟨d,hd,A,hfin,hs',?_⟩⟩
  intro c
  change algebraMap L K (E (algebraMap k (MultiRat k d) c)) = _
  rw [E.commutes,← IsScalarTower.algebraMap_apply]

end FrobeniusSubspace

#print axioms FrobeniusSubspace.exists_separatingMultivariatePresentation
