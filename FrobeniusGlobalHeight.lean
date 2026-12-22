module

public import FrobeniusBasePlace

@[expose] public section


/-! Product formula and height comparison via the local norm formulas. -/
noncomputable section
open scoped Polynomial RatFunc BigOperators Classical
open Function Set IsDedekindDomain Polynomial
namespace FrobeniusSubspace

section FiniteSums
variable {A B : Type*}

/-- Sum along an injective parametrization containing the support. -/
theorem finsum_along_injective (f : B → ℤ) (e : A → B) (he : Injective e)
    (hf : ∀ b ∉ Set.range e, f b = 0) :
    (∑ᶠ b, f b) = ∑ᶠ a, f (e a) := by
  rw [← finsum_mem_range (f := f) he, finsum_mem_def]
  apply finsum_congr
  intro b
  by_cases hb : b ∈ Set.range e <;> simp [hb,hf]

/-- Group a finite-support sum by the fibers of any map. -/
theorem finsum_by_fiber [DecidableEq B] (f : A → B) (g : A → ℤ) (hg : HasFiniteSupport g) :
    (∑ᶠ b : B, ∑ᶠ a : A, if f a = b then g a else 0) = ∑ᶠ a, g a := by
  let s := hg.toFinset
  have hsum (b : B) : (∑ᶠ a : A, if f a = b then g a else 0) =
      ∑ a ∈ s with f a = b, g a := by
    rw [Finset.sum_filter]
    apply finsum_eq_sum_of_support_subset
    intro a ha
    by_contra hn
    have hz : g a = 0 := by
      by_contra h
      exact hn (hg.mem_toFinset.mpr h)
    exact ha (by simp [hz])
  simp_rw [hsum]
  exact (finsum_sum_filter f s g).trans (finsum_eq_sum_of_support_subset g (fun a ha => hg.mem_toFinset.mpr ha)).symm

theorem finite_fiber_support [DecidableEq B] (f : A → B) (g : A → ℤ) (hg : HasFiniteSupport g) (b : B) :
    HasFiniteSupport (fun a => if f a = b then g a else 0) := by
  apply hg.subset
  intro a ha
  by_contra hn
  exact ha (by simp [show g a = 0 from not_not.mp hn])

end FiniteSums

section Global
variable (k K : Type*) [Field k] [Finite k] [Field K]
  [Algebra (RatFunc k) K] [FiniteDimensional (RatFunc k) K]
  [Algebra.IsSeparable (RatFunc k) K]

def functionFieldPlaceBelow : FunctionFieldPlace k K → RationalPlace k
  | Sum.inl q => some ((rationalPrimeEquiv k).symm (underPlace k[X] _ q))
  | Sum.inr _ => none

/-- Local norm formula at a base place, with the global place type upstairs. -/
theorem functionFieldLocalNorm (v : RationalPlace k) (x : K) :
    rationalDegree k v * intOrder (rationalVal k v) (Algebra.norm (RatFunc k) x) =
      ∑ᶠ w : FunctionFieldPlace k K, if functionFieldPlaceBelow k K w = v then
        functionFieldDegree k K w * intOrder (functionFieldPlaceVal k K w) x else 0 := by
  by_cases hx : x = 0
  · subst x
    simp
  let g (w : FunctionFieldPlace k K) : ℤ :=
    if functionFieldPlaceBelow k K w = v then
      functionFieldDegree k K w * intOrder (functionFieldPlaceVal k K w) x else 0
  change _ = ∑ᶠ w, g w
  cases v with
  | some P =>
    have h := chartLocalNorm k K false (rationalPrimeEquiv k P) x hx
    change (residueDegree k k[X] (rationalPrimeEquiv k P) : ℤ) *
      intOrder (rationalFiniteVal k P) (Algebra.norm (RatFunc k) x) = _ at h
    rw [rationalPrimeDegree] at h
    change (↑(P : k[X]).natDegree : ℤ) * intOrder (rationalFiniteVal k P) _ = _
    rw [h]
    rw [finsum_along_injective g (Sum.inl : HeightOneSpectrum
      (functionFieldChart k K false).R → FunctionFieldPlace k K) Sum.inl_injective]
    · apply finsum_congr
      intro q
      simp only [g,functionFieldPlaceBelow,functionFieldDegree,functionFieldPlaceVal,
        Option.some.injEq,Equiv.symm_apply_eq]
    · intro w hw
      cases w with
      | inl q => exact (hw ⟨q,rfl⟩).elim
      | inr q => simp [g,functionFieldPlaceBelow]
  | none =>
    have h := chartLocalNorm k K true (rationalPrimeEquiv k (rationalZeroPrime k)) x hx
    change (residueDegree k k[X] (rationalPrimeEquiv k (rationalZeroPrime k)) : ℤ) *
      intOrder (rationalFiniteVal k (rationalZeroPrime k))
        ((ratFuncInvert k).symm (Algebra.norm (RatFunc k) x)) = _ at h
    rw [rationalPrimeDegree,rationalZeroDegree,rationalZeroOrder_invert k _
      (Algebra.norm_ne_zero_iff.mpr hx)] at h
    change 1 * intOrder (rationalInftyVal k) (Algebra.norm (RatFunc k) x) = _
    norm_num only [Nat.cast_one] at h
    rw [rationalInftyOrder,h]
    rw [finsum_along_injective g (Sum.inr : _ → FunctionFieldPlace k K) Sum.inr_injective]
    · let R := (functionFieldChart k K true).R
      let f (q : HeightOneSpectrum R) : ℤ :=
        if underPlace k[X] R q = rationalPrimeEquiv k (rationalZeroPrime k) then
          (residueDegree k R q : ℤ) * intOrder (dedekindVal R K q) x else 0
      change (∑ᶠ q, f q) = _
      rw [finsum_along_injective f
        (Subtype.val : {q : HeightOneSpectrum R // algebraMap k[X] R X ∈ q.asIdeal} →
          HeightOneSpectrum R) Subtype.val_injective]
      · apply finsum_congr
        intro q
        simp [f,g,functionFieldPlaceBelow,functionFieldDegree,functionFieldPlaceVal,
          (underPlace_eq_zeroPrime k R q.val).mpr q.property]
        rfl
      · intro q hq
        have hn : ¬ algebraMap k[X] R X ∈ q.asIdeal := fun hq' => hq ⟨⟨q,hq'⟩,rfl⟩
        exact if_neg ((not_congr (underPlace_eq_zeroPrime k R q)).mpr hn)
    · intro w hw
      cases w with
      | inl q => simp [g,functionFieldPlaceBelow]
      | inr q => exact (hw ⟨q,rfl⟩).elim

theorem functionFieldProductFormula (x : K) (hx : x ≠ 0) :
    ∑ᶠ w : FunctionFieldPlace k K, functionFieldDegree k K w *
      intOrder (functionFieldPlaceVal k K w) x = 0 := by
  have h := rationalProductFormula k (Algebra.norm (RatFunc k) x)
    (Algebra.norm_ne_zero_iff.mpr hx)
  simp_rw [functionFieldLocalNorm k K] at h
  have he := finsum_by_fiber (functionFieldPlaceBelow k K)
    (fun w => functionFieldDegree k K w * intOrder (functionFieldPlaceVal k K w) x)
    (HasFiniteSupport.mul_right _ (functionFieldOrder_finite k K x))
  exact he.symm.trans h

def functionFieldHeightSystem : HeightSystem K (FunctionFieldPlace k K) where
  val := functionFieldPlaceVal k K
  degree := functionFieldDegree k K
  degree_nonneg := fun w => (functionFieldDegree_pos k K w).le
  finite_order := functionFieldOrder_finite k K
  product_formula := functionFieldProductFormula k K

/-- Norm never increases the absolute logarithmic pole height (with
residue-degree weights and no extension-degree normalization). -/
theorem norm_height_le (x : K) :
    (rationalHeightSystem k).height (Algebra.norm (RatFunc k) x) ≤
      (functionFieldHeightSystem k K).height x := by
  let H := functionFieldHeightSystem k K
  let A := rationalHeightSystem k
  let g (w : FunctionFieldPlace k K) := H.degree w * poleOrder (H.val w) x
  let f := functionFieldPlaceBelow k K
  have hg : HasFiniteSupport g := H.finite_weighted_pole x
  unfold HeightSystem.height
  change (∑ᶠ v, A.degree v * poleOrder (A.val v) (Algebra.norm (RatFunc k) x)) ≤ ∑ᶠ w, g w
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
    have hlocal := functionFieldLocalNorm k K v x
    have hge : 0 ≤ (∑ᶠ w, if f w = v then g w else 0) :=
      finsum_nonneg (fun w => by
        split
        · exact mul_nonneg (H.degree_nonneg w) (le_max_left _ _)
        · exact le_rfl)
    change rationalDegree k v * max 0 (-intOrder (rationalVal k v) _) ≤ _
    rw [mul_max_of_nonneg _ _ (show 0 ≤ rationalDegree k v from A.degree_nonneg v),mul_zero,max_le_iff]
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

end Global
end FrobeniusSubspace

#print axioms FrobeniusSubspace.functionFieldLocalNorm
#print axioms FrobeniusSubspace.functionFieldProductFormula
#print axioms FrobeniusSubspace.norm_height_le
