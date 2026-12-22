module

public import FrobeniusGlobalHeight
public import Mathlib.LinearAlgebra.Charpoly.Basic
public import Mathlib.Algebra.Polynomial.Roots

@[expose] public section


/-! Northcott by interpolation of the characteristic polynomial.
This does not require comparing the valuations on the chart overlap. -/
noncomputable section
open scoped Polynomial RatFunc BigOperators Classical
open Function Set Polynomial
namespace FrobeniusSubspace

theorem poleOrder_add_le {K : Type*} [Field K] (v : AddValuation K (WithTop ℤ))
    (x y : K) : poleOrder v (x+y) ≤ poleOrder v x + poleOrder v y := by
  by_cases hx : x = 0
  · simp [hx]
  by_cases hy : y = 0
  · simp [hy]
  by_cases hxy : x+y = 0
  · simp only [hxy,poleOrder_zero]
    exact add_nonneg (le_max_left _ _) (le_max_left _ _)
  have h := v.map_add x y
  rw [← intOrder_coe v hx,← intOrder_coe v hy,← intOrder_coe v hxy] at h
  have ho : min (intOrder v x) (intOrder v y) ≤ intOrder v (x+y) := by exact_mod_cast h
  unfold poleOrder
  omega

theorem height_add_le {K V : Type*} [Field K] (H : HeightSystem K V) (x y : K) :
    H.height (x+y) ≤ H.height x + H.height y := by
  unfold HeightSystem.height
  rw [← finsum_add_distrib (H.finite_weighted_pole x) (H.finite_weighted_pole y)]
  apply finsum_le_finsum (H.finite_weighted_pole (x+y))
    ((H.finite_weighted_pole x).add (H.finite_weighted_pole y))
  intro v
  change H.degree v * poleOrder (H.val v) (x+y) ≤
    H.degree v * poleOrder (H.val v) x + H.degree v * poleOrder (H.val v) y
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (poleOrder_add_le _ _ _) (H.degree_nonneg v)

section Charpoly
variable (F K : Type*) [Field F] [Field K] [Algebra F K] [FiniteDimensional F K]

/-- Characteristic polynomial of multiplication by x. -/
def multiplicationCharpoly (x : K) : F[X] := (Algebra.lmul F K x).charpoly

theorem multiplicationCharpoly_eval (x : K) (a : F) :
    (multiplicationCharpoly F K x).eval a = Algebra.norm F (algebraMap F K a - x) := by
  rw [multiplicationCharpoly,LinearMap.eval_charpoly,Algebra.norm_apply]
  congr 1
  rw [map_sub,(Algebra.lmul F K).commutes]

theorem multiplicationCharpoly_degree (x : K) :
    (multiplicationCharpoly F K x).natDegree = Module.finrank F K :=
  LinearMap.charpoly_natDegree _

theorem multiplicationCharpoly_finite_fiber (P : F[X]) :
    Set.Finite {x : K | multiplicationCharpoly F K x = P} := by
  by_cases h : P.Monic
  · have hp : P.map (algebraMap F K) ≠ 0 := (h.map _).ne_zero
    apply (Polynomial.finite_setOfPred_isRoot hp).subset
    intro x hx
    change multiplicationCharpoly F K x = P at hx
    have he := Algebra.aeval_self_charpoly_lmul (R := F) x
    change Polynomial.aeval x (multiplicationCharpoly F K x) = 0 at he
    rw [hx] at he
    simpa [Polynomial.IsRoot,Polynomial.eval_map,Polynomial.aeval_def] using he
  · apply Set.finite_empty.subset
    intro x hx
    exact (h (hx ▸ LinearMap.charpoly_monic (Algebra.lmul F K x))).elim

end Charpoly

section Northcott
variable (k K : Type*) [Field k] [Fintype k] [Field K]
  [Algebra (RatFunc k) K] [FiniteDimensional (RatFunc k) K]
  [Algebra.IsSeparable (RatFunc k) K]

theorem functionFieldNorthcott (D : ℤ) :
    Set.Finite {x : K | (functionFieldHeightSystem k K).height x ≤ D} := by
  let F := RatFunc k
  let H := functionFieldHeightSystem k K
  let A := rationalHeightSystem k
  let T := {x : K | H.height x ≤ D}
  let n := Module.finrank F K
  let P := multiplicationCharpoly F K
  have hinf : Infinite F := Infinite.of_injective (algebraMap k[X] F)
    (IsFractionRing.injective k[X] F)
  let a : Fin (n+1) → F := fun i => Infinite.natEmbedding F i.val
  have ha : Injective a := fun i j hij => Fin.ext ((Infinite.natEmbedding F).injective hij)
  let E : F[X] → Fin (n+1) → F := fun Q i => Q.eval (a i)
  let B (i : Fin (n+1)) := {y : F | A.height y ≤ H.height (algebraMap F K (a i)) + D}
  have hB (i : Fin (n+1)) : (B i).Finite := rationalNorthcott k _
  have hfinite : (P '' T).Finite := by
    apply Set.Finite.of_injOn (f := E) (t := Set.univ.pi B)
    · rintro Q ⟨x,hx,rfl⟩
      intro i _
      change A.height ((P x).eval (a i)) ≤ H.height (algebraMap F K (a i)) + D
      rw [multiplicationCharpoly_eval]
      refine le_trans (norm_height_le k K _) ?_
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

#print axioms FrobeniusSubspace.functionFieldNorthcott
