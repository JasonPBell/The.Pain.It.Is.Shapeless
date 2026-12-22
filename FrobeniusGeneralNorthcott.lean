module

public import FrobeniusFunctionFieldNorthcott

@[expose] public section


/-! Dimension-independent transfer of product formulas and Northcott finiteness. -/
noncomputable section
open scoped BigOperators Classical Polynomial
open Function Set
namespace FrobeniusSubspace

section Norm
variable {F K V W : Type*} [Field F] [Field K] [Algebra F K] [FiniteDimensional F K]
variable (A : HeightSystem F V)
variable (H : HeightSystem K W) (f : W → V)
variable (hl : ∀ v x, A.degree v * intOrder (A.val v) (Algebra.norm F x) =
      ∑ᶠ w : W, if f w = v then H.degree w * intOrder (H.val w) x else 0)

include hl in
theorem norm_height_le_of_local (x : K) :
    A.height (Algebra.norm F x) ≤ H.height x := by
  let g (w : W) := H.degree w * poleOrder (H.val w) x
  have hg : HasFiniteSupport g := H.finite_weighted_pole x
  unfold HeightSystem.height
  change (∑ᶠ v, A.degree v * poleOrder (A.val v) (Algebra.norm F x)) ≤ ∑ᶠ w, g w
  rw [← finsum_by_fiber f g hg]
  apply finsum_le_finsum (A.finite_weighted_pole _) 
  · let s := hg.toFinset
    apply (s.finite_toSet.image f).subset
    intro v hv
    by_contra hn
    apply hv
    apply finsum_eq_zero_of_forall_eq_zero
    intro w
    by_cases he : f w = v
    · have hz : g w = 0 := by
        by_contra hh
        exact hn ⟨w,hg.mem_toFinset.mpr hh,he⟩
      simp [he,hz]
    · simp [he]
  · intro v
    have hlocal := hl v x
    have hge : 0 ≤ (∑ᶠ w, if f w = v then g w else 0) :=
      finsum_nonneg (fun w => by
        split
        · exact mul_nonneg (H.degree_nonneg w) (le_max_left _ _)
        · exact le_rfl)
    change A.degree v * max 0 (-intOrder (A.val v) _) ≤ _
    rw [mul_max_of_nonneg _ _ (show 0 ≤ A.degree v from A.degree_nonneg v),mul_zero,max_le_iff]
    refine ⟨hge,?_⟩
    rw [mul_neg,hlocal,← finsum_neg_distrib]
    have ho := H.finite_weighted_order x
    apply finsum_le_finsum ((finite_fiber_support f _ ho v).neg) (finite_fiber_support f g hg v)
    intro w
    change -(if f w = v then H.degree w * intOrder (H.val w) x else 0) ≤
      (if f w = v then g w else 0)
    by_cases he : f w = v
    · simp only [he,ite_true,g]
      rw [← mul_neg]
      exact mul_le_mul_of_nonneg_left (le_max_right _ _) (H.degree_nonneg w)
    · simp [he]


end Norm

section Northcott
variable {F K V W : Type*} [Field F] [Field K] [Algebra F K] [FiniteDimensional F K]
variable (A : HeightSystem F V) (H : HeightSystem K W)
theorem northcott_of_norm_bound [Infinite F]
    (hNorthcott : ∀ D : ℤ, Set.Finite {x : F | A.height x ≤ D})
    (hnorm : ∀ x : K, A.height (Algebra.norm F x) ≤ H.height x) (D : ℤ) :
    Set.Finite {x : K | H.height x ≤ D} := by
  let T := {x : K | H.height x ≤ D}
  let n := Module.finrank F K
  let P := multiplicationCharpoly F K
  let a : Fin (n+1) → F := fun i => Infinite.natEmbedding F i.val
  have ha : Injective a := fun i j hij => Fin.ext ((Infinite.natEmbedding F).injective hij)
  let E : F[X] → Fin (n+1) → F := fun Q i => Q.eval (a i)
  let B (i : Fin (n+1)) := {y : F | A.height y ≤ H.height (algebraMap F K (a i)) + D}
  have hB (i : Fin (n+1)) : (B i).Finite := hNorthcott _
  have hfinite : (P '' T).Finite := by
    apply Set.Finite.of_injOn (f := E) (t := Set.univ.pi B)
    · rintro Q ⟨x,hx,rfl⟩
      intro i _
      change A.height ((P x).eval (a i)) ≤ H.height (algebraMap F K (a i)) + D
      rw [multiplicationCharpoly_eval]
      refine le_trans (hnorm _) ?_
      rw [sub_eq_add_neg]
      refine le_trans (height_add_le H _ _) ?_
      rw [H.height_neg]
      change H.height x ≤ D at hx
      exact add_le_add_right hx _
    · rintro Q ⟨x,_,rfl⟩ R ⟨y,_,rfl⟩ he
      apply Polynomial.eq_of_natDegree_lt_card_of_eval_eq _ _ ha (fun i => congrFun he i)
      rw [multiplicationCharpoly_degree,multiplicationCharpoly_degree]
      simp [n]
    · exact Set.Finite.pi hB
  apply Set.Finite.of_finite_fibers P hfinite
  intro Q _
  exact (multiplicationCharpoly_finite_fiber F K Q).subset (fun x hx => hx.2)


end Northcott
end FrobeniusSubspace

#print axioms FrobeniusSubspace.norm_height_le_of_local
#print axioms FrobeniusSubspace.northcott_of_norm_bound
