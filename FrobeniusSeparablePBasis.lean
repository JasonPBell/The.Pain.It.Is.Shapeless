module

public import FrobeniusRationalSST
public import Mathlib.FieldTheory.PurelyInseparable.PerfectClosure

@[expose] public section


/-! A monomial p-basis passes from a field to a finite separable extension.
The proof uses the basis obtained by taking p-th powers of a basis of the
extension. -/
noncomputable section
open scoped BigOperators Polynomial RatFunc Classical
open Function Set
namespace FrobeniusSubspace

section Transfer
variable {F K : Type*} [Field F] [Field K] [Algebra F K]
  [FiniteDimensional F K] [Algebra.IsSeparable F K]
  {p d : ℕ} [ExpChar F p] [ExpChar K p]

/-- Transfer the first-level root sum property to a finite separable extension. -/
theorem separableLowRootSum (t : Fin d → F)
    (hex : ∀ x : F, ∃ y : Box d p → F, lowRootSum t y = x)
    (hind : ∀ y : Box d p → F, lowRootSum t y = 0 → ∀ b, y b = 0) :
    (∀ x : K, ∃ y : Box d p → K, lowRootSum (algebraMap F K ∘ t) y = x) ∧
    (∀ y : Box d p → K, lowRootSum (algebraMap F K ∘ t) y = 0 → ∀ b, y b = 0) := by
  let B := Module.finBasis F K
  let P := B.mapPowExpCharPowOfIsSeparable p 1
  have hP (j) : P j = B j ^ p := by
    simp [P,Module.Basis.mapPowExpCharPowOfIsSeparable,Module.Basis.mk_apply]
  have hmon (a : Box d p) : powerMonomial (algebraMap F K ∘ t) a =
      algebraMap F K (powerMonomial t a) := by
    simp [powerMonomial,map_prod,map_pow]
  have hsum (u : Box d p → Fin (Module.finrank F K) → F) :
      lowRootSum (algebraMap F K ∘ t)
        (fun a => ∑ j, algebraMap F K (u a j) * B j) =
        ∑ j, algebraMap F K (lowRootSum t (fun a => u a j)) * P j := by
    unfold lowRootSum
    simp only [frobenius_sum_pow, mul_pow, ← map_pow, hmon, Finset.sum_mul, ← hP]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    rw [map_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro a _
    rw [map_mul]
    ring
  constructor
  · intro x
    choose y hy using fun j => hex (P.repr x j)
    refine ⟨fun a => ∑ j, algebraMap F K (y j a) * B j, ?_⟩
    rw [hsum]
    simp_rw [hy]
    simpa only [Algebra.smul_def] using P.sum_repr x
  · intro y hy b
    let u : Box d p → Fin (Module.finrank F K) → F := fun a j => B.repr (y a) j
    have he (a : Box d p) : (∑ j, algebraMap F K (u a j) * B j) = y a :=
      by simpa only [Algebra.smul_def] using B.sum_repr (y a)
    have hzero : ∑ j, algebraMap F K (lowRootSum t (fun a => u a j)) * P j = 0 := by
      rw [← hsum]
      simpa only [he] using hy
    have hz := Fintype.linearIndependent_iff.mp P.linearIndependent (fun j => lowRootSum t (fun a => u a j)) (by simpa only [Algebra.smul_def] using hzero)
    rw [← he]
    apply Finset.sum_eq_zero
    intro j _
    rw [hind (fun a => u a j) (hz j) b,map_zero,zero_mul]

/-- The entire monomial p-basis, not merely a dimension assertion. -/
theorem separablePBasis (t : Fin d → F)
    (B : Module.Basis (Box d p) (powerField F p 1) F)
    (hB : ∀ a, B a = powerMonomial t a) :
    ∃ C : Module.Basis (Box d p) (powerField K p 1) K,
      ∀ a, C a = powerMonomial (algebraMap F K ∘ t) a := by
  classical
  obtain ⟨hex,hind⟩ := first_rootSum_properties t B hB
  obtain ⟨hex',hind'⟩ := separableLowRootSum (K := K) t hex hind
  let z := algebraMap F K ∘ t
  have hli : LinearIndependent (powerField K p 1) (powerMonomial (Q := p) z) := by
    apply Fintype.linearIndependent_iff.mpr
    intro u hu a
    choose y hy using fun j => mem_powerField.mp (u j).property
    simp only [pow_one] at hy
    have he : lowRootSum z y = 0 := by
      unfold lowRootSum
      simp_rw [hy]
      exact hu
    apply Subtype.ext
    change (u a : K) = 0
    rw [← hy,hind' y he a,zero_pow (expChar_pos K p).ne']
  have hsp : ⊤ ≤ Submodule.span (powerField K p 1) (Set.range (powerMonomial (Q := p) z)) := by
    intro x _
    obtain ⟨y,hy⟩ := hex' x
    rw [← hy]
    unfold lowRootSum
    apply Submodule.sum_mem
    intro a _
    let u : powerField K p 1 := ⟨y a^p,mem_powerField.mpr ⟨y a,by simp⟩⟩
    exact Submodule.smul_mem _ u (Submodule.subset_span ⟨a,rfl⟩)
  exact ⟨Module.Basis.mk hli hsp,Module.Basis.mk_apply hli hsp⟩

end Transfer

/-- Any finite separable extension of k(t) has the desired p-basis t. -/
theorem functionFieldPBasis (k K : Type*) [Field k] [Finite k] [Field K]
    [Algebra (RatFunc k) K] [FiniteDimensional (RatFunc k) K]
    [Algebra.IsSeparable (RatFunc k) K] {p : ℕ}
    [ExpChar (RatFunc k) p] [ExpChar K p] (hp : 1 < p) :
    ∃ B : Module.Basis (Box 1 p) (powerField K p 1) K,
      ∀ a, B a = ∏ i, (algebraMap (RatFunc k) K (RatFunc.X : RatFunc k)) ^ (a i).val := by
  obtain ⟨B,hB⟩ := rationalPBasis k (p := p) hp
  obtain ⟨C,hC⟩ := separablePBasis (K := K) (rationalParameter k) B hB
  exact ⟨C,by simpa [powerMonomial,rationalParameter,Function.comp_def] using hC⟩

end FrobeniusSubspace

#print axioms FrobeniusSubspace.functionFieldPBasis
