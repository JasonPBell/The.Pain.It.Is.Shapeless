module

public import FrobeniusLocalExtension
public import Mathlib.Algebra.Polynomial.Lifts

@[expose] public section


/-! Extend a height system using the normalized local DVR extensions and
inertia-degree weights. Finite support is proved using the coefficients of
the minimum polynomials of x and x⁻¹. -/
noncomputable section
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 150000
open scoped Classical BigOperators Polynomial
open Function Set IsDedekindDomain Polynomial
namespace FrobeniusSubspace
variable {F K : Type*} [Field F] [Field K] [Algebra F K]
  [FiniteDimensional F K] [Algebra.IsSeparable F K]

section Local
variable (v : AddValuation F (WithTop ℤ)) [Fact (∃ π : F, π ≠ 0 ∧ intOrder v π = 1)]
local notation "R" => Subtype (fun x : F => x ∈ orderDVR v)
local notation "S" => integralClosure R K

theorem localExtensionPlace_finite : Finite (LocalExtensionPlace (K := K) v) := by
  let P := orderDVRPrime v
  let _ : Fintype (P.asIdeal.primesOver S) := inferInstance
  let f (q : LocalExtensionPlace (K := K) v) : P.asIdeal.primesOver S :=
    ⟨q.asIdeal,⟨q.isPrime,⟨by
      have h := congrArg HeightOneSpectrum.asIdeal (orderDVRPrime_unique v (underPlace R S q))
      exact h.symm⟩⟩⟩
  exact Finite.of_injective f (fun q q' h => HeightOneSpectrum.ext (congrArg Subtype.val h))

theorem isIntegral_of_minpoly_nonneg (x : K)
    (h : ∀ c ∈ (minpoly F x).coeffs, 0 ≤ v c) : IsIntegral R x := by
  have hl : minpoly F x ∈ Polynomial.lifts (algebraMap R F) := by
    apply (Polynomial.lifts_iff_coeffs_subset_range _).mpr
    intro c hc
    exact ⟨⟨c,(orderDVR_mem v c).mpr (h c hc)⟩,rfl⟩
  obtain ⟨Q,hQ⟩ := (Polynomial.mem_lifts _).mp hl
  refine ⟨Q,Polynomial.monic_of_injective (IsFractionRing.injective R F) (hQ.symm ▸ minpoly.monic (Algebra.IsIntegral.isIntegral x)),?_⟩
  change aeval x Q = 0
  rw [← aeval_map_algebraMap F x Q,hQ]
  exact minpoly.aeval F x

theorem localExtensionOrder_zero (q : LocalExtensionPlace (K := K) v) (x : K) (hx : x ≠ 0)
    (h : ∀ c ∈ (minpoly F x).coeffs, 0 ≤ v c)
    (h' : ∀ c ∈ (minpoly F x⁻¹).coeffs, 0 ≤ v c) :
    intOrder (localExtensionVal v q) x = 0 := by
  let w := localExtensionVal v q
  have ha : 0 ≤ w x := dedekindVal_nonneg S K q ⟨x,isIntegral_of_minpoly_nonneg v x h⟩
  have hb : 0 ≤ w x⁻¹ := dedekindVal_nonneg S K q ⟨x⁻¹,isIntegral_of_minpoly_nonneg v x⁻¹ h'⟩
  rw [← WithTop.coe_zero,← intOrder_coe w hx,WithTop.coe_le_coe] at ha
  rw [← WithTop.coe_zero,← intOrder_coe w (inv_ne_zero hx),WithTop.coe_le_coe,intOrder_inv _ hx] at hb
  change intOrder w x = _
  omega
end Local

section Global
variable {V : Type*} (A : HeightSystem F V)
variable [∀ v : V, Fact (∃ π : F, π ≠ 0 ∧ intOrder (A.val v) π = 1)]

abbrev ExtensionPlace := Σ v : V, LocalExtensionPlace (K := K) (A.val v)

def extensionVal (w : ExtensionPlace (K := K) A) : AddValuation K (WithTop ℤ) :=
  localExtensionVal (A.val w.1) w.2

def extensionDegree (w : ExtensionPlace (K := K) A) : ℤ :=
  A.degree w.1 * localExtensionDegree (A.val w.1) w.2

theorem extensionDegree_nonneg (w : ExtensionPlace (K := K) A) : 0 ≤ extensionDegree A w :=
  mul_nonneg (A.degree_nonneg _) (Int.natCast_nonneg _)

theorem extensionOrder_finite (x : K) : HasFiniteSupport (fun w => intOrder (extensionVal A w) x) := by
  by_cases hx : x = 0
  · subst x
    simp [HasFiniteSupport,Function.support]
  let C := (↑(minpoly F x).coeffs : Set F) ∪ (↑(minpoly F x⁻¹).coeffs : Set F)
  let T := ⋃ c ∈ C, Function.support (fun v => intOrder (A.val v) c)
  have hC : C.Finite := (Finset.finite_toSet _).union (Finset.finite_toSet _)
  have hT : T.Finite := hC.biUnion (fun c _ => A.finite_order c)
  have hW : (⋃ v ∈ T, Set.range (fun q : LocalExtensionPlace (K := K) (A.val v) => (⟨v,q⟩ : ExtensionPlace (K := K) A))).Finite := by
    apply hT.biUnion
    intro v _
    let _ := localExtensionPlace_finite (K := K) (A.val v)
    exact Set.finite_range _
  apply hW.subset
  intro w hw
  by_cases hv : w.1 ∈ T
  · exact Set.mem_iUnion₂.mpr ⟨w.1,hv,w.2,by cases w; rfl⟩
  · exfalso
    apply hw
    have hnonneg (c : F) (hc : c ∈ C) : 0 ≤ A.val w.1 c := by
      by_cases hc0 : c = 0
      · simp [hc0]
      have hc' : intOrder (A.val w.1) c = 0 := by
        by_contra hh
        exact hv (Set.mem_iUnion₂.mpr ⟨c,hc,hh⟩)
      rw [← intOrder_coe _ hc0,hc']
      rfl
    exact localExtensionOrder_zero _ w.2 x hx
      (fun c hc => hnonneg c (Or.inl hc)) (fun c hc => hnonneg c (Or.inr hc))

theorem extensionLocalNorm (v : V) (x : K) :
    A.degree v * intOrder (A.val v) (Algebra.norm F x) =
      ∑ᶠ w : ExtensionPlace (K := K) A, if w.1 = v then
        extensionDegree A w * intOrder (extensionVal A w) x else 0 := by
  rw [localExtensionNorm (A.val v) x,mul_finsum]
  let g (w : ExtensionPlace (K := K) A) : ℤ :=
    if w.1 = v then extensionDegree A w * intOrder (extensionVal A w) x else 0
  change _ = ∑ᶠ w, g w
  rw [finsum_along_injective g (fun q : LocalExtensionPlace (K := K) (A.val v) =>
    (⟨v,q⟩ : ExtensionPlace (K := K) A)) (fun a b h => by cases h; rfl)]
  · apply finsum_congr
    intro q
    simp [g,extensionDegree,extensionVal,mul_assoc]
  · intro w hw
    have he : w.1 ≠ v := by
      intro h
      apply hw
      cases w with
      | mk u q => cases h; exact ⟨q,rfl⟩
    simp [g,he]

theorem extensionProductFormula (x : K) (hx : x ≠ 0) :
    ∑ᶠ w : ExtensionPlace (K := K) A, extensionDegree A w * intOrder (extensionVal A w) x = 0 := by
  have h := A.product_formula (Algebra.norm F x) (Algebra.norm_ne_zero_iff.mpr hx)
  simp_rw [extensionLocalNorm A] at h
  exact (finsum_by_fiber (fun w : ExtensionPlace (K := K) A => w.1)
    (fun w => extensionDegree A w * intOrder (extensionVal A w) x)
    (HasFiniteSupport.mul_right _ (extensionOrder_finite A x))).symm.trans h

def extensionHeightSystem : HeightSystem K (ExtensionPlace (K := K) A) where
  val := extensionVal A
  degree := extensionDegree A
  degree_nonneg := extensionDegree_nonneg A
  finite_order := extensionOrder_finite A
  product_formula := extensionProductFormula A

theorem extensionNorthcott [Infinite F]
    (hNorthcott : ∀ D : ℤ, Set.Finite {x : F | A.height x ≤ D}) (D : ℤ) :
    Set.Finite {x : K | (extensionHeightSystem A).height x ≤ D} :=
  northcott_of_norm_bound A (extensionHeightSystem A) hNorthcott
    (norm_height_le_of_local A (extensionHeightSystem A) Sigma.fst (extensionLocalNorm A)) D

end Global
end FrobeniusSubspace

#print axioms FrobeniusSubspace.extensionProductFormula
#print axioms FrobeniusSubspace.extensionNorthcott
