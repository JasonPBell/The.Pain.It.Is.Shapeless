module

public import FrobeniusPowerBases
public import Mathlib.FieldTheory.Finite.Basic

@[expose] public section


/-!
# Intrinsic finite constant field from a Northcott height

The intersection of all Frobenius power subfields is exactly the set
of height-zero elements. This is a finite subfield under Northcott.
Finiteness also gives triviality of every additive valuation on its
nonzero elements and perfection.
-/
noncomputable section
open scoped BigOperators
open Function Set
namespace FrobeniusSubspace

section Constants
variable {K V : Type*} [Field K] {p : ℕ} [ExpChar K p]

def intrinsicConstants (K : Type*) [Field K] (p : ℕ) [ExpChar K p] : Subfield K :=
  ⨅ n : ℕ, powerField K p n

theorem mem_intrinsicConstants (x : K) :
    x ∈ intrinsicConstants K p ↔ ∀ n, x ∈ powerField K p n := by
  simp [intrinsicConstants, Subfield.mem_iInf]

theorem intrinsicConstants_le_powerField (n : ℕ) :
    intrinsicConstants K p ≤ powerField K p n := by
  exact iInf_le _ n

variable (H : HeightSystem K V)

/-- Zero-height elements have all their Frobenius roots inside the finite
zero-height set. This uses finiteness and injectivity, not a prior
description of the constant field. -/
theorem height_zero_mem_powerField
    (hNorthcott : ∀ D : ℤ, Set.Finite {x : K | H.height x ≤ D})
    (x : K) (hx : H.height x = 0) (n : ℕ) : x ∈ powerField K p n := by
  let Z : Set K := {x | H.height x = 0}
  have hZ : Z.Finite := (hNorthcott 0).subset (fun x hx => le_of_eq hx)
  let _ : Finite Z := hZ
  let F : Z → Z := fun z => ⟨(z : K)^(p^n), by
    change H.height ((z : K)^(p^n)) = 0
    rw [H.height_pow, z.property, mul_zero]⟩
  have hi : Injective F := by
    intro a b h
    apply Subtype.ext
    apply (iterateFrobenius K p n).injective
    exact congrArg Subtype.val h
  obtain ⟨y,hy⟩ := Finite.surjective_of_injective hi ⟨x,hx⟩
  exact mem_powerField.mpr ⟨y.val, congrArg Subtype.val hy⟩

/-- Heights grow by the Frobenius exponent, so membership in every
Frobenius subfield forces height zero. -/
theorem intrinsicConstants_height_zero (hp : 1 < p) (x : K)
    (hx : x ∈ intrinsicConstants K p) : H.height x = 0 := by
  by_contra hn
  have hpos : 0 < H.height x := lt_of_le_of_ne (H.height_nonneg x) (Ne.symm hn)
  let m := (H.height x).toNat
  have hm : (m : ℤ) = H.height x := Int.toNat_of_nonneg hpos.le
  obtain ⟨y,hy⟩ := mem_powerField.mp ((mem_intrinsicConstants x).mp hx m)
  have he : H.height x = ((p^m : ℕ) : ℤ)*H.height y := by
    rw [← hy, H.height_pow]
  have hypos : 0 < H.height y := by
    by_contra h
    have h0 : H.height y = 0 := le_antisymm (le_of_not_gt h) (H.height_nonneg y)
    simp [h0] at he
    exact hn he
  have hpow : (m : ℤ) < ((p^m : ℕ) : ℤ) := by exact_mod_cast Nat.lt_pow_self hp
  have hpow0 : 0 ≤ ((p^m : ℕ) : ℤ) := Int.natCast_nonneg _
  have hh := mul_le_mul_of_nonneg_left (show (1 : ℤ) ≤ H.height y by omega) hpow0
  rw [mul_one] at hh
  omega

theorem mem_intrinsicConstants_iff_height_zero (hp : 1 < p)
    (hNorthcott : ∀ D : ℤ, Set.Finite {x : K | H.height x ≤ D}) (x : K) :
    x ∈ intrinsicConstants K p ↔ H.height x = 0 := by
  constructor
  · exact intrinsicConstants_height_zero H hp x
  · intro hx
    exact (mem_intrinsicConstants x).mpr (height_zero_mem_powerField H hNorthcott x hx)

theorem intrinsicConstants_finite (hp : 1 < p)
    (hNorthcott : ∀ D : ℤ, Set.Finite {x : K | H.height x ≤ D}) :
    Finite (intrinsicConstants K p) := by
  have hf : ((intrinsicConstants K p : Subfield K) : Set K).Finite :=
    (hNorthcott 0).subset (fun x hx => le_of_eq (intrinsicConstants_height_zero H hp x hx))
  exact hf

/-- Every finite subfield is perfect in the present characteristic. -/
theorem finite_subfield_exists_p_root (E : Subfield K) [Finite E] (a : E) :
    ∃ u : E, u^p = a := by
  have hi : Injective (fun u : E => u^p) := by
    intro x y he
    apply Subtype.ext
    apply (frobenius K p).injective
    exact congrArg Subtype.val he
  exact Finite.surjective_of_injective hi a

/-- A valuation, even at a weight-zero place, is trivial on a finite
subfield's nonzero elements. -/
theorem finite_subfield_val_zero (E : Subfield K) [Finite E]
    (v : AddValuation K (WithTop ℤ)) (a : E) (ha : a ≠ 0) :
    v (a : K) = 0 := by
  classical
  let _ : Fintype E := Fintype.ofFinite E
  have he : (a : K)^(Fintype.card E) = (a : K) := by
    exact_mod_cast FiniteField.pow_card a
  have heo := congrArg (intOrder v) he
  rw [intOrder_pow] at heo
  have hn : 1 < Fintype.card E := Fintype.one_lt_card
  have hnz : (1 : ℤ) < (Fintype.card E : ℤ) := by exact_mod_cast hn
  have ho : intOrder v (a : K) = 0 := by nlinarith
  rw [← intOrder_coe v (by exact_mod_cast ha), ho, WithTop.coe_zero]

end Constants
end FrobeniusSubspace

#print axioms FrobeniusSubspace.mem_intrinsicConstants_iff_height_zero
#print axioms FrobeniusSubspace.intrinsicConstants_finite
#print axioms FrobeniusSubspace.finite_subfield_exists_p_root
#print axioms FrobeniusSubspace.finite_subfield_val_zero
