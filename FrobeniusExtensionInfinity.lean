module

public import FrobeniusExtensionModels

@[expose] public section


/-! The finite affine model above the total-degree place at infinity. -/
noncomputable section
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 150000
open scoped Classical BigOperators FrobeniusSubspace
open Function Set IsDedekindDomain
namespace FrobeniusSubspace
section Transfer
variable {F K : Type*} [Field F] [Field K] [Algebra F K]
variable {p : ℕ} [ExpChar F p] [ExpChar K p]

theorem map_intrinsicConstants {x : F} (hx : x ∈ intrinsicConstants F p) :
    algebraMap F K x ∈ intrinsicConstants K p := by
  apply (mem_intrinsicConstants _).mpr
  intro n
  obtain ⟨y,hy⟩ := mem_powerField.mp ((mem_intrinsicConstants x).mp hx n)
  exact mem_powerField.mpr ⟨algebraMap F K y,by rw [← map_pow,hy]⟩

theorem map_intrinsicChart {n m : ℕ} (s : Fin n → F) (t : Fin m → K)
    (hs : ∀ i, algebraMap F K (s i) ∈ intrinsicChart (p := p) t)
    (x : F) (hx : x ∈ intrinsicChart (p := p) s) :
    algebraMap F K x ∈ intrinsicChart (p := p) t := by
  have hle : intrinsicChart (p := p) s ≤ (intrinsicChart (p := p) t).comap (algebraMap F K) := by
    rw [intrinsicChart,Subring.closure_le]
    rintro x (hx | ⟨i,rfl⟩)
    · exact Subring.subset_closure (Or.inl (map_intrinsicConstants (K := K) hx))
    · exact hs i
  exact hle hx

end Transfer

section LocalModel
variable {F K : Type*} [Field F] [Field K] [Algebra F K]
  [FiniteDimensional F K] [Algebra.IsSeparable F K]
variable {p : ℕ} [ExpChar F p] [ExpChar K p]
variable (v : AddValuation F (WithTop ℤ)) [Fact (∃ π : F, π ≠ 0 ∧ intOrder v π = 1)]
local notation "O" => Subtype (fun x : F => x ∈ orderDVR v)
local notation "S" => integralClosure O K

theorem localExtension_base_nonneg (q : LocalExtensionPlace (K := K) v) {x : F} (hx : 0 ≤ v x) :
    0 ≤ localExtensionVal v q (algebraMap F K x) := by
  let a : O := ⟨x,(orderDVR_mem v x).mpr hx⟩
  exact localExtension_integral_nonneg v q (isIntegral_algebraMap (R := O) (A := K) (x := a))

theorem localExtension_base_zero (q : LocalExtensionPlace (K := K) v) {x : F} (hx : v x = 0) :
    localExtensionVal v q (algebraMap F K x) = 0 := by
  let a : O := ⟨x,(orderDVR_mem v x).mpr (le_of_eq hx.symm)⟩
  have hz : x ≠ 0 := val_unit_ne_zero v hx
  let b : O := ⟨x⁻¹,(orderDVR_mem v _).mpr (by
    rw [← intOrder_coe _ (inv_ne_zero hz),intOrder_inv _ hz]
    have h := congrArg (fun z : WithTop ℤ => z.untopD 0) hx
    change intOrder v x = 0 at h
    simp [h])⟩
  have hunit : IsUnit a := isUnit_iff_exists_inv.mpr ⟨b,Subtype.ext (mul_inv_cancel₀ hz)⟩
  exact localExtension_unit_zero v q a hunit

/-- For a single base DVR model, enlarge its generators by finitely many
generators of the integral closure over the DVR. -/
theorem extension_singlePlaceModel {n : ℕ} (s : Fin n → F) (hp : 1 < p)
    (hmodel : ModelAt (intrinsicChart (p := p) s) v) :
    ∃ m : ℕ, ∃ t : Fin m → K, ∀ q : LocalExtensionPlace (K := K) v,
      ModelAt (intrinsicChart (p := p) t) (localExtensionVal v q) := by
  obtain ⟨g,hg⟩ := (Algebra.FiniteType.out (R := O) (A := S))
  let e := g.equivFin
  let t : Fin (n+g.card) → K := Fin.addCases (fun i => algebraMap F K (s i))
    (fun i => (e.symm i).val.val)
  let A := intrinsicChart (p := p) t
  have hgen (i : Fin n) : algebraMap F K (s i) ∈ A := by
    apply Subring.subset_closure
    right
    exact ⟨Fin.castAdd g.card i,by simp [t]⟩
  have hgen' (a : S) (ha : a ∈ g) : (a : K) ∈ A := by
    apply Subring.subset_closure
    right
    exact ⟨Fin.natAdd n (e ⟨a,ha⟩),by simp [t]⟩
  refine ⟨n+g.card,t,?_⟩
  intro q
  let w := localExtensionVal v q
  let U := unitFractionRing A w
  have hO (a : O) : algebraMap O K a ∈ U := by
    obtain ⟨b,c,hb,hc,hcv,he⟩ := hmodel.2 a.val ((orderDVR_mem v _).mp a.property)
    have hbe : algebraMap F K b ∈ A := map_intrinsicChart s t hgen b hb
    have hce : algebraMap F K c ∈ A := map_intrinsicChart s t hgen c hc
    refine ⟨_,_,hbe,hce,localExtension_base_zero v q hcv,?_⟩
    change algebraMap F K a.val = _
    rw [he,map_div₀]
  have hS (a : S) : (a : K) ∈ U := by
    have ha : a ∈ Algebra.adjoin O (g : Set S) := by rw [hg]; trivial
    have hle : (Algebra.adjoin O (g : Set S)).toSubring ≤ U.comap (algebraMap S K) := by
      rw [Algebra.adjoin_eq_ring_closure,Subring.closure_le]
      rintro x (⟨c,rfl⟩ | hx)
      · change algebraMap S K (algebraMap O S c) ∈ U
        rw [← IsScalarTower.algebraMap_apply]
        exact hO c
      · exact le_unitFractionRing A w (hgen' x hx)
    exact hle ha
  apply modelAt_of_localClosure v q A
  · apply intrinsicChart_integral_of_generators _ hp
    intro i
    cases i using Fin.addCases with
    | left j =>
      simp only [t,Fin.addCases_left]
      exact localExtension_base_nonneg v q (hmodel.1 _ (Subring.subset_closure (Or.inr ⟨j,rfl⟩)))
    | right j =>
      simp only [t,Fin.addCases_right]
      exact localExtension_integral_nonneg v q (e.symm j).val.property
  · exact hS

end LocalModel

section Infinity
variable (k : Type*) [Field k] [Finite k] (d : ℕ)
variable (K : Type*) [Field K] [Algebra (MultiRat k d) K] [FiniteDimensional (MultiRat k d) K]
  [Algebra.IsSeparable (MultiRat k d) K]
variable {p : ℕ} [ExpChar k p] [ExpChar (MultiRat k d) p] [ExpChar K p]
variable [hd : Fact (0 < d)]
instance multiInftyFact : Fact (∃ π : MultiRat k d, π ≠ 0 ∧ intOrder (multiInftyVal k d) π = 1) :=
  ⟨multiInfty_uniformizer k d ⟨0,hd.out⟩⟩

theorem extensionInfinityModels (hp : 1 < p) :
    ∃ n : ℕ, ∃ s : Fin n → K, ∀ q : LocalExtensionPlace (K := K) (multiInftyVal k d),
      ModelAt (intrinsicChart (p := p) s) (localExtensionVal (multiInftyVal k d) q) :=
  extension_singlePlaceModel (multiInftyVal k d) (multiInftyGenerator k d ⟨0,hd.out⟩) hp (multiInftyModel k d hp ⟨0,hd.out⟩)

end Infinity
end FrobeniusSubspace

#print axioms FrobeniusSubspace.extensionInfinityModels
