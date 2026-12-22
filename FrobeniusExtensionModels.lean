module

public import FrobeniusExtensionHeight
public import Mathlib.RingTheory.Localization.Integral

@[expose] public section


/-! Affine models upstairs: localization at valuation units, plus finite
integral closures over the finite chart and the infinity DVR. -/
noncomputable section
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 150000
open scoped Classical BigOperators nonZeroDivisors FrobeniusSubspace
open Function Set IsDedekindDomain IsLocalization
namespace FrobeniusSubspace
section Fractions
variable {K : Type*} [Field K] (A : Subring K) (v : AddValuation K (WithTop ℤ))

theorem val_unit_ne_zero {b : K} (hb : v b = 0) : b ≠ 0 := by
  intro h
  simp [h] at hb

def unitFractionRing : Subring K where
  carrier := {x | ∃ a b : K, a ∈ A ∧ b ∈ A ∧ v b = 0 ∧ x = a/b}
  zero_mem' := ⟨0,1,A.zero_mem,A.one_mem,by simp,by simp⟩
  one_mem' := ⟨1,1,A.one_mem,A.one_mem,by simp,by simp⟩
  add_mem' := by
    rintro _ _ ⟨a,b,ha,hb,hbv,rfl⟩ ⟨c,d,hc,hd,hdv,rfl⟩
    exact ⟨a*d+c*b,b*d,A.add_mem (A.mul_mem ha hd) (A.mul_mem hc hb),
      A.mul_mem hb hd,by rw [v.map_mul,hbv,hdv]; simp,
      by simpa [mul_comm b c] using div_add_div a c (val_unit_ne_zero v hbv) (val_unit_ne_zero v hdv)⟩
  mul_mem' := by
    rintro _ _ ⟨a,b,ha,hb,hbv,rfl⟩ ⟨c,d,hc,hd,hdv,rfl⟩
    exact ⟨a*c,b*d,A.mul_mem ha hc,A.mul_mem hb hd,by rw [v.map_mul,hbv,hdv]; simp,
      div_mul_div_comm ..⟩
  neg_mem' := by
    rintro _ ⟨a,b,ha,hb,hbv,rfl⟩
    exact ⟨-a,b,A.neg_mem ha,hb,hbv,(neg_div _ _).symm⟩

theorem le_unitFractionRing : A ≤ unitFractionRing A v := by
  intro x hx
  exact ⟨x,1,hx,A.one_mem,by simp,by simp⟩

theorem unitFractionRing_inv {x : K} (hx : x ∈ unitFractionRing A v) (hv : v x = 0) :
    x⁻¹ ∈ unitFractionRing A v := by
  obtain ⟨a,b,ha,hb,hbv,rfl⟩ := hx
  have h := congrArg v (div_mul_cancel₀ a (val_unit_ne_zero v hbv))
  rw [v.map_mul,hv,hbv,zero_add] at h
  exact ⟨b,a,hb,ha,h.symm,by simp⟩

theorem unitFractionRing_div {x y : K} (hx : x ∈ unitFractionRing A v)
    (hy : y ∈ unitFractionRing A v) (hv : v y = 0) : x / y ∈ unitFractionRing A v := by
  rw [div_eq_mul_inv]
  exact (unitFractionRing A v).mul_mem hx (unitFractionRing_inv A v hy hv)

end Fractions

section FiniteTypeChart
variable (k G K : Type*) [Field k] [Finite k] [CommRing G] [Algebra k G] [Algebra.FiniteType k G]
  [Field K] [Algebra G K] {p : ℕ} [ExpChar K p]

include k in
theorem finiteTypeIntrinsicChart :
    ∃ (n : ℕ) (s : Fin n → K), (∀ i, s i ∈ Set.range (algebraMap G K)) ∧
      ∀ a : G, algebraMap G K a ∈ intrinsicChart (p := p) s := by
  obtain ⟨g,hg⟩ := (Algebra.FiniteType.out (R := k) (A := G))
  let e := g.equivFin
  let s : Fin g.card → K := fun i => algebraMap G K (e.symm i).val
  let A := intrinsicChart (p := p) s
  refine ⟨g.card,s,fun i => ⟨(e.symm i).val,rfl⟩,?_⟩
  intro a
  have ha : a ∈ Algebra.adjoin k (g : Set G) := by rw [hg]; trivial
  have hle : (Algebra.adjoin k (g : Set G)).toSubring ≤ A.comap (algebraMap G K) := by
    rw [Algebra.adjoin_eq_ring_closure,Subring.closure_le]
    rintro x (⟨c,rfl⟩ | hx)
    · exact Subring.subset_closure (Or.inl (finiteFieldImage_intrinsic k G K c))
    · exact Subring.subset_closure (Or.inr ⟨e ⟨x,hx⟩,by simp [s]⟩)
  exact hle ha

end FiniteTypeChart

section Normalization
variable {F K : Type*} [Field F] [Field K] [Algebra F K]
  [FiniteDimensional F K] [Algebra.IsSeparable F K]
variable (v : AddValuation F (WithTop ℤ)) [Fact (∃ π : F, π ≠ 0 ∧ intOrder v π = 1)]
local notation "O" => Subtype (fun x : F => x ∈ orderDVR v)
local notation "S" => integralClosure O K

theorem localExtension_integral_nonneg (q : LocalExtensionPlace (K := K) v) {x : K}
    (hx : IsIntegral O x) : 0 ≤ localExtensionVal v q x :=
  dedekindVal_nonneg S K q ⟨x,hx⟩

theorem localExtension_unit_zero (q : LocalExtensionPlace (K := K) v) (a : O) (ha : IsUnit a) :
    localExtensionVal v q (algebraMap O K a) = 0 := by
  obtain ⟨u,rfl⟩ := ha
  let w := localExtensionVal v q
  have h₁ := localExtension_integral_nonneg v q (isIntegral_algebraMap (R := O) (A := K) (x := (u : O)))
  have h₂ := localExtension_integral_nonneg v q (isIntegral_algebraMap (R := O) (A := K) (x := (↑u⁻¹ : O)))
  change 0 ≤ w (algebraMap O K ↑u) at h₁
  change 0 ≤ w (algebraMap O K ↑u⁻¹) at h₂
  have he : w (algebraMap O K ↑u) + w (algebraMap O K ↑u⁻¹) = 0 := by
    rw [← w.map_mul,← map_mul,Units.mul_inv,map_one,w.map_one]
  exact le_antisymm (by calc
    _ ≤ w (algebraMap O K ↑u) + w (algebraMap O K ↑u⁻¹) := le_add_of_nonneg_right h₂
    _ = 0 := he) h₁

theorem modelAt_of_localClosure (q : LocalExtensionPlace (K := K) v) (A : Subring K)
    (hA : ∀ x ∈ A, 0 ≤ localExtensionVal v q x)
    (hS : ∀ a : S, (a : K) ∈ unitFractionRing A (localExtensionVal v q)) :
    ModelAt A (localExtensionVal v q) := by
  refine ⟨hA,?_⟩
  intro x hx
  obtain ⟨a,b,hb,he⟩ := dedekindVal_fraction S K q x hx
  exact he ▸ unitFractionRing_div A (localExtensionVal v q) (hS a) (hS b) hb

end Normalization

section FiniteChart
variable (k : Type*) [Field k] [Finite k] (d : ℕ)
variable (K : Type*) [Field K] [Algebra (MultiRat k d) K] [FiniteDimensional (MultiRat k d) K]
  [Algebra.IsSeparable (MultiRat k d) K]
variable {p : ℕ} [ExpChar K p]
local notation "R" => MultiPoly k d
local notation "F" => MultiRat k d
local notation "G" => integralClosure R K

variable [Algebra (MultiPoly k d) K] [IsScalarTower (MultiPoly k d) (MultiRat k d) K]

variable (P : MultiPrime k d)
local notation "v" => multiFiniteVal k d P
local notation "O" => Subtype (fun x : F => x ∈ orderDVR v)
local notation "S" => integralClosure O K

local instance : Fact (∃ π : F, π ≠ 0 ∧ intOrder v π = 1) := ⟨multiFinite_uniformizer k d P⟩

def finiteDVRMap : R →+* O where
  toFun a := ⟨algebraMap R F a,(orderDVR_mem v _).mpr (multiFinite_poly_nonneg k d P a)⟩
  map_zero' := Subtype.ext (map_zero _)
  map_one' := Subtype.ext (map_one _)
  map_add' _ _ := Subtype.ext (map_add _ _ _)
  map_mul' _ _ := Subtype.ext (map_mul _ _ _)

local instance : Algebra R O := (finiteDVRMap k d P).toAlgebra
local instance : IsScalarTower R O F := by
  constructor
  intro a b c
  simp only [Algebra.smul_def,map_mul]
  change (algebraMap R F a * b.val) * c = algebraMap R F a * (b.val * c)
  ring
local instance : IsScalarTower R O K := by
  apply IsScalarTower.of_algebraMap_eq
  intro a
  rw [IsScalarTower.algebraMap_apply R F K]
  rfl

def finiteDVRUnits : Submonoid R where
  carrier := {a | v (algebraMap R F a) = 0}
  one_mem' := by simp
  mul_mem' := by intro a b ha hb; change v (algebraMap R F (a*b)) = 0; rw [map_mul,AddValuation.map_mul,ha,hb]; simp

theorem finiteDVRMap_unit (a : finiteDVRUnits k d P) :
    IsUnit (algebraMap R O a) := by
  have h := a.property
  have hz : algebraMap R F a ≠ 0 := val_unit_ne_zero v h
  let b : O := ⟨(algebraMap R F a)⁻¹,(orderDVR_mem v _).mpr (by
    rw [← intOrder_coe _ (inv_ne_zero hz),intOrder_inv _ hz]
    have he := congrArg (fun z : WithTop ℤ => z.untopD 0) h
    change intOrder v (algebraMap R F a) = 0 at he
    simp [he])⟩
  refine isUnit_iff_exists_inv.mpr ⟨b,?_⟩
  apply Subtype.ext
  exact mul_inv_cancel₀ hz

theorem finiteDVR_localization : IsLocalization (finiteDVRUnits k d P) O := by
  apply (isLocalization_iff _ _).mpr
  refine ⟨finiteDVRMap_unit k d P,?_,?_⟩
  · intro z
    let x : F := z.val
    have hx : 0 ≤ v x := (orderDVR_mem v x).mp z.property
    by_cases hz : x = 0
    · refine ⟨(0,1),Subtype.ext ?_⟩
      change x * algebraMap R F (1 : R) = algebraMap R F 0
      simp [hz]
    have hcount : multiCount k d P (multiDen k d x) = 0 := by
      rw [← WithTop.coe_zero,← intOrder_coe _ hz,WithTop.coe_le_coe] at hx
      rw [← multiFinitePole_eq k d P x hz,poleOrder]
      omega
    have hb : v (algebraMap R F (multiDen k d x)) = 0 := by
      rw [← intOrder_coe _ (multiMap_ne_zero k d (multiDen_ne_zero k d x)),
        multiFiniteOrder_poly k d P _ (multiDen_ne_zero k d x),hcount]
      rfl
    refine ⟨(multiNum k d x,⟨multiDen k d x,hb⟩),Subtype.ext ?_⟩
    change x * algebraMap R F (multiDen k d x) = algebraMap R F (multiNum k d x)
    exact (eq_div_iff (multiMap_ne_zero k d (multiDen_ne_zero k d x))).mp
      (IsFractionRing.mk'_num_den' R x).symm
  · intro a b h
    refine ⟨1,?_⟩
    simp only [OneMemClass.coe_one,one_mul]
    exact (IsFractionRing.injective R F) (congrArg Subtype.val h)

theorem finiteChart_integral_nonneg (q : LocalExtensionPlace (K := K) v) (a : G) :
    0 ≤ localExtensionVal v q (a : K) := by
  apply localExtension_integral_nonneg
  exact IsIntegral.tower_top (A := O) a.property

theorem finiteChart_localClosure_in_fractions
    (q : LocalExtensionPlace (K := K) v) (A : Subring K)
    (hG : ∀ a : G, (a : K) ∈ A) (a : S) :
    (a : K) ∈ unitFractionRing A (localExtensionVal v q) := by
  let _ := finiteDVR_localization k d P
  obtain ⟨m,hm⟩ := IsIntegral.exists_multiple_integral_of_isLocalization (finiteDVRUnits k d P) (a : K) a.property
  have hmG : algebraMap R K (m : R) ∈ A := hG ⟨_,isIntegral_algebraMap⟩
  have hz : algebraMap R K (m : R) ≠ 0 := by
    intro h
    rw [IsScalarTower.algebraMap_apply R F K] at h
    exact val_unit_ne_zero v m.property ((algebraMap F K).injective (h.trans (map_zero _).symm))
  refine ⟨(m : R) • (a : K),algebraMap R K (m : R),hG ⟨_,hm⟩,hmG,?_,?_⟩
  · rw [IsScalarTower.algebraMap_apply R O K]
    exact localExtension_unit_zero v q (algebraMap R O m) (finiteDVRMap_unit k d P m)
  · rw [Algebra.smul_def,mul_comm,mul_div_cancel_right₀ _ hz]

theorem extensionFiniteModels (hp : 1 < p) :
    ∃ n : ℕ, ∃ s : Fin n → K, ∀ (P : MultiPrime k d)
      (q : LocalExtensionPlace (K := K) (multiFiniteVal k d P)),
      ModelAt (intrinsicChart (p := p) s) (localExtensionVal (multiFiniteVal k d P) q) := by
  let _ : Algebra k K := ((algebraMap F K).comp (algebraMap k F)).toAlgebra
  let _ : Algebra k G := ((algebraMap R G).comp (algebraMap k R)).toAlgebra
  let _ : IsScalarTower k R G := IsScalarTower.of_algebraMap_eq' rfl
  let _ : Module.Finite R G := IsIntegralClosure.finite R F K G
  let _ : Algebra.FiniteType k G := Algebra.FiniteType.trans (show Algebra.FiniteType k R from inferInstance) (show Algebra.FiniteType R G from inferInstance)
  obtain ⟨n,s,hs,hG⟩ := finiteTypeIntrinsicChart k G K (p := p)
  refine ⟨n,s,?_⟩
  intro Q q
  apply modelAt_of_localClosure (multiFiniteVal k d Q) q
  · apply intrinsicChart_integral_of_generators _ hp
    intro i
    obtain ⟨a,ha⟩ := hs i
    rw [← ha]
    exact finiteChart_integral_nonneg k d K Q q a
  · exact finiteChart_localClosure_in_fractions k d K Q q _ hG

end FiniteChart
end FrobeniusSubspace

#print axioms FrobeniusSubspace.extensionFiniteModels
