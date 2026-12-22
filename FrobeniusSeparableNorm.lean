module

/-
Copyright (c) 2025 Xavier Roblot. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xavier Roblot
-/
public import Mathlib.RingTheory.Ideal.Norm.RelNorm
public import Mathlib.FieldTheory.SeparableClosure

@[expose] public section


/-! Adapted from Mathlib.RingTheory.NormalClosure: only separability
of the fraction field extension, rather than perfection of its base,
is needed. -/

namespace FrobeniusSubspace

noncomputable section NormalClosure

variable (R S : Type*) [CommRing R] [CommRing S] [IsDomain R] [IsDomain S]
  [Algebra R S] [Module.IsTorsionFree R S]

/--
We register this specific instance as a local instance rather than making
`FractionRing.liftAlgebra` a local instance because the latter causes timeouts since
it is too general.
-/
local instance : Algebra (FractionRing R) (FractionRing S) := FractionRing.liftAlgebra _ _

local notation3 "K" => FractionRing R
local notation3 "L" => FractionRing S
local notation3 "E" => IntermediateField.normalClosure (FractionRing R) (FractionRing S)
    (AlgebraicClosure (FractionRing S))


/--
This is a local instance since it is only used in this file to construct `Ring.NormalClosure`.
-/
local instance : Algebra S E := ((algebraMap L E).comp (algebraMap S L)).toAlgebra

local instance : IsScalarTower S L E := IsScalarTower.of_algebraMap_eq' rfl

/--
The normal closure of an extension of domains `R ⊆ S`. It is defined as a domain `T` such that
`R ⊆ S ⊆ T` and `Frac T / Frac R` is Galois. -/
def SeparableNormalClosure : Type _ := integralClosure S E

local notation3 "T" => SeparableNormalClosure R S

instance : CommRing T := inferInstanceAs (CommRing (integralClosure S E))

instance : IsDomain T := inferInstanceAs (IsDomain (integralClosure S E))

instance : Nontrivial T := inferInstanceAs (Nontrivial (integralClosure S E))

instance : Algebra S T := inferInstanceAs (Algebra S (integralClosure S E))

/--
This is a local instance since it is only used in this file to construct `Ring.NormalClosure`.
-/
local instance : Algebra T E := inferInstanceAs (Algebra (integralClosure S E) E)

instance : Algebra R T := ((algebraMap S T).comp (algebraMap R S)).toAlgebra

local instance : IsScalarTower S T E :=
  inferInstanceAs (IsScalarTower S (integralClosure S E) E)

local instance : IsIntegralClosure T S E := integralClosure.isIntegralClosure S E

instance : IsScalarTower R S T := IsScalarTower.of_algebraMap_eq' rfl

local instance : IsScalarTower R L E := IsScalarTower.to₁₃₄ R K L E

local instance : IsScalarTower R S E := IsScalarTower.to₁₂₄ R S L E

local instance : IsScalarTower R T E := IsScalarTower.to₁₃₄ R S T E

local instance : FaithfulSMul S E := (faithfulSMul_iff_algebraMap_injective S E).mpr <|
      (FaithfulSMul.algebraMap_injective L E).comp (FaithfulSMul.algebraMap_injective S L)

instance : Module.IsTorsionFree S T := Subalgebra.instIsTorsionFree (integralClosure S E)

instance : FaithfulSMul R T :=
  (faithfulSMul_iff_algebraMap_injective R T).mpr <|
      (FaithfulSMul.algebraMap_injective S T).comp (FaithfulSMul.algebraMap_injective R S)

variable [Module.Finite R S]

local instance : FiniteDimensional L E := Module.Finite.right K L E

local instance : IsFractionRing T E :=
  integralClosure.isFractionRing_of_finite_extension L E

instance : IsIntegrallyClosed T :=
  integralClosure.isIntegrallyClosedOfFiniteExtension L

variable [Algebra.IsSeparable (FractionRing R) (FractionRing S)]

local instance : Algebra.IsSeparable K E := by
  apply (le_separableClosure_iff K (AlgebraicClosure L) E).mp
  apply (normalClosure_le_iff).mpr
  intro f
  let _ : Algebra.IsSeparable K f.fieldRange :=
    AlgEquiv.Algebra.isSeparable (AlgEquiv.ofInjectiveField f)
  exact le_separableClosure K (AlgebraicClosure L) _

local instance : IsGalois K E := ⟨⟩

local instance : Algebra.IsSeparable L E :=
  Algebra.isSeparable_tower_top_of_isSeparable K L E

instance : IsGalois K (FractionRing T) := by
  refine IsGalois.of_equiv_equiv (F := K) («E» := E)
    (f := (FractionRing.algEquiv R K).symm.toRingEquiv)
    (g := (FractionRing.algEquiv T E).symm.toRingEquiv) ?_
  ext
  simpa using! IsFractionRing.algEquiv_commutes (FractionRing.algEquiv R K).symm
    (FractionRing.algEquiv T E).symm _

variable [IsDedekindDomain S]

set_option linter.overlappingInstances false

instance : Module.Finite S T :=
  IsIntegralClosure.finite S L E T

instance : Module.Finite R T :=
  Module.Finite.trans S T

instance : IsDedekindDomain T :=
  integralClosure.isDedekindDomain S L E

end NormalClosure

open scoped nonZeroDivisors
open Ideal

section RelNorm
variable {R S : Type*} [CommRing R] [CommRing S] [IsDedekindDomain R]
  [IsDedekindDomain S] [Algebra R S] [Module.Finite R S] [Module.IsTorsionFree R S]

attribute [local instance] FractionRing.liftAlgebra

/-- Relative ideal norm of a prime for a finite separable extension,
without requiring the base fraction field to be perfect. -/
theorem relNorm_eq_pow_of_separable
    [Algebra.IsSeparable (FractionRing R) (FractionRing S)]
    (P : Ideal S) (p : Ideal R) [P.IsMaximal] [p.IsMaximal] [P.LiesOver p] :
    Ideal.relNorm R P = p ^ P.inertiaDeg R := by
  let T := SeparableNormalClosure R S
  obtain ⟨Q, hQ₁, hQ₂⟩ : ∃ Q : Ideal T, Q.IsMaximal ∧ Q.LiesOver P :=
    exists_maximal_ideal_liesOver_of_isIntegral P
  have : Q.LiesOver p := LiesOver.trans Q P p
  have h := Ideal.relNorm_eq_pow_of_isPrime_isGalois Q p
  have : IsGalois (FractionRing S) (FractionRing T) :=
    IsGalois.tower_top_of_isGalois (FractionRing R) (FractionRing S) (FractionRing T)
  rwa [← relNorm_relNorm R S, relNorm_eq_pow_of_isPrime_isGalois Q P, map_pow,
    inertiaDeg_tower (R := R) P Q, pow_mul, pow_left_inj (inertiaDeg_pos Q S).ne'] at h

end RelNorm
end FrobeniusSubspace

#print axioms FrobeniusSubspace.relNorm_eq_pow_of_separable
