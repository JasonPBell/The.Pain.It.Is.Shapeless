module

public import FrobeniusMultivariateCharts
public import Mathlib.RingTheory.Valuation.Discrete.Basic

@[expose] public section


/-! Recover the normalized DVR at any integer valuation with a uniformizer. -/
noncomputable section
open scoped Classical WithZero BigOperators nonZeroDivisors
open Function Set IsDedekindDomain
namespace FrobeniusSubspace
variable {F : Type*} [Field F] (v : AddValuation F (WithTop ℤ))

def multiplicativeOrderVal : Valuation F ℤᵐ⁰ :=
  orderValuation (intOrder v) (by simp) (fun _ _ hx hy => intOrder_mul v hx hy) (by
    intro x y hx hy hxy
    have h := v.map_add x y
    rw [← intOrder_coe v hx,← intOrder_coe v hy,← intOrder_coe v hxy] at h
    exact_mod_cast h)

theorem multiplicativeOrderVal_nontrivial (hπ : ∃ π : F, π ≠ 0 ∧ intOrder v π = 1) :
    (multiplicativeOrderVal v).IsNontrivial := by
  obtain ⟨π,hz,ho⟩ := hπ
  apply (Valuation.isNontrivial_iff_exists_lt_one _).mpr
  refine ⟨π,hz,?_⟩
  change (if π = 0 then 0 else WithZero.exp (-intOrder v π)) < 1
  simp [hz,ho]

def orderDVR := (multiplicativeOrderVal v).valuationSubring

theorem orderDVR_mem (x : F) : x ∈ orderDVR v ↔ 0 ≤ v x := by
  change (multiplicativeOrderVal v) x ≤ 1 ↔ 0 ≤ v x
  by_cases hx : x = 0
  · simp [hx]
  rw [← intOrder_coe v hx,← WithTop.coe_zero,WithTop.coe_le_coe]
  change (if x = 0 then 0 else WithZero.exp (-intOrder v x)) ≤ 1 ↔ _
  simp [hx]

section DVR
variable [hπ : Fact (∃ π : F, π ≠ 0 ∧ intOrder v π = 1)]

local notation "R" => Subtype (fun x : F => x ∈ orderDVR v)

instance orderDVR_isDVR : IsDiscreteValuationRing R := by
  letI := multiplicativeOrderVal_nontrivial v hπ.out
  change IsDiscreteValuationRing ↥(multiplicativeOrderVal v).valuationSubring
  infer_instance


def orderDVRPrime : HeightOneSpectrum R where
  asIdeal := IsLocalRing.maximalIdeal R
  isPrime := inferInstance
  ne_bot := Ring.ne_bot_of_isMaximal_of_not_isField (IsLocalRing.maximalIdeal.isMaximal R)
    (IsDiscreteValuationRing.not_isField R)

theorem orderDVRPrime_unique (P : HeightOneSpectrum R) : P = orderDVRPrime v := by
  apply HeightOneSpectrum.ext
  exact IsLocalRing.eq_maximalIdeal P.isMaximal

theorem normalizedOrder_on_DVR :
    ∀ x : F, intOrder (dedekindVal R F (orderDVRPrime v)) x = intOrder v x := by
  let w := dedekindVal R F (orderDVRPrime v)
  have hnonneg (x : F) (hx : 0 ≤ v x) : 0 ≤ w x :=
    dedekindVal_nonneg R F _ ⟨x,(orderDVR_mem v x).mpr hx⟩
  have hzero (x : F) (hx : x ≠ 0) (ho : intOrder v x = 0) : intOrder w x = 0 := by
    have ha := hnonneg x (by rw [← intOrder_coe v hx,ho]; rfl)
    have hb := hnonneg x⁻¹ (by rw [← intOrder_coe v (inv_ne_zero hx),intOrder_inv _ hx,ho]; simp)
    rw [← intOrder_coe w hx,← WithTop.coe_zero,WithTop.coe_le_coe] at ha
    rw [← intOrder_coe w (inv_ne_zero hx),← WithTop.coe_zero,WithTop.coe_le_coe,intOrder_inv _ hx] at hb
    omega
  obtain ⟨π,hz,ho⟩ := hπ.out
  have hmult (x : F) (hx : x ≠ 0) : intOrder w x = intOrder v x * intOrder w π := by
    let n := intOrder v x
    have hzn : π^n ≠ 0 := zpow_ne_zero _ hz
    have h := hzero (x / π^n) (div_ne_zero hx hzn) (by
      rw [intOrder_div _ hx hzn,intOrder_zpow _ π hz,ho,mul_one]
      simp [n])
    rw [intOrder_div _ hx hzn,intOrder_zpow _ π hz] at h
    dsimp [n] at h
    omega
  obtain ⟨σ,hσ,hs⟩ := dedekindVal_uniformizer R F (orderDVRPrime v)
  change intOrder w σ = 1 at hs
  have h := hmult σ hσ
  rw [hs] at h
  have hπnonneg : 0 ≤ intOrder w π := by
    have hh := hnonneg π (by rw [← intOrder_coe v hz,ho]; norm_num)
    rwa [← intOrder_coe w hz,← WithTop.coe_zero,WithTop.coe_le_coe] at hh
  have hwπ : intOrder w π = 1 := by
    have he := Int.mul_eq_one_iff_eq_one_or_neg_one.mp h.symm
    omega
  intro x
  by_cases hx : x = 0
  · simp [hx]
  · rw [hmult x hx,hwπ,mul_one]

end DVR
end FrobeniusSubspace

#print axioms FrobeniusSubspace.normalizedOrder_on_DVR
