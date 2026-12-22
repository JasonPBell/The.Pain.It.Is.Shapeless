module

public import Mathlib.Algebra.CharP.Frobenius
public import Mathlib.Algebra.Field.Subfield.Basic
public import Mathlib.Algebra.FiniteSupport.Basic
public import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
public import Mathlib.Algebra.Polynomial.Coeff
public import Mathlib.Algebra.Polynomial.Expand
public import Mathlib.Algebra.Polynomial.Lifts
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
public import Mathlib.FieldTheory.PurelyInseparable.PerfectClosure
public import Mathlib.FieldTheory.SeparableClosure
public import Mathlib.FieldTheory.SeparablyGenerated
public import Mathlib.LinearAlgebra.Basis.Bilinear
public import Mathlib.LinearAlgebra.Charpoly.Basic
public import Mathlib.LinearAlgebra.FreeModule.Norm
public import Mathlib.LinearAlgebra.LinearIndependent.BaseChange
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.NumberTheory.FunctionField
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.RingTheory.DedekindDomain.AdicValuation
public import Mathlib.RingTheory.DedekindDomain.Factorization
public import Mathlib.RingTheory.FiniteType
public import Mathlib.RingTheory.Ideal.Norm.AbsNorm
public import Mathlib.RingTheory.Ideal.Norm.RelNorm
public import Mathlib.RingTheory.Localization.Integral
public import Mathlib.RingTheory.Localization.NumDen
public import Mathlib.RingTheory.MvPolynomial.Basic
public import Mathlib.RingTheory.MvPolynomial.Expand
public import Mathlib.RingTheory.Polynomial.Basic
public import Mathlib.RingTheory.Polynomial.UniqueFactorization
public import Mathlib.RingTheory.UniqueFactorizationDomain.Multiplicity
public import Mathlib.RingTheory.Valuation.AlgebraInstances
public import Mathlib.RingTheory.Valuation.Basic
public import Mathlib.RingTheory.Valuation.Discrete.Basic
public import Mathlib.RingTheory.Valuation.ExtendToLocalization
public import Mathlib.Tactic

import FrobeniusFinitelyGeneratedSST

/-!
# Scaled Frobenius subspace theorem over finitely generated fields

Let k be finite, q = |k|, and K/k finitely generated. For a separating
presentation as a finite separable extension of k(t_1,...,t_d), the places
are the irreducible polynomial places and the total-degree infinity place,
extended by the height-one primes of the integral closures of their DVRs.
A place above v has weight deg(v) times its residue-field degree over v.
For a nonzero tuple the logarithmic projective height is the negative of
the weighted sum of its minimum coordinate orders. The proximity sum uses
the sum of the orders of the linear forms minus the tuple and form minima.

For each finite family of bases of linear forms, and each positive real
epsilon, sufficiently large-height exceptional tuples (including zeros of
forms) lie on hyperplanes whose nonzero normals are M u^(q^e), with u in a
finite set and q^e comparable to the height as specified in the statement.
No additional height, finiteness, or local model assumptions are made.
Here the terms involving forms vanishing are handled by a separate disjunct.
When transcendence degree is zero, the field itself is finite.

The definitions below construct the specified height directly. Auxiliary
proofs in this file concern the well-definedness of the constructions.
-/
@[expose] public section
noncomputable section
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000
open scoped BigOperators Classical WithZero nonZeroDivisors Matrix
open Function Set UniqueFactorizationMonoid MvPolynomial IsDedekindDomain Cardinal

namespace PalomarFrobenius

section AdditiveOrder
variable {K : Type*} [Field K]
/-- The integer order; the value on zero is conventionally zero. -/
def intOrder (v : AddValuation K (WithTop ℤ)) (x : K) : ℤ :=
  (v x).untopD 0


theorem intOrder_coe (v : AddValuation K (WithTop ℤ)) {x : K} (hx : x ≠ 0) :
    ((intOrder v x : ℤ) : WithTop ℤ) = v x := by
  obtain ⟨a, ha⟩ := WithTop.ne_top_iff_exists.mp (v.ne_top_iff.mpr hx)
  simp [intOrder, ← ha]


@[simp] theorem intOrder_zero (v : AddValuation K (WithTop ℤ)) :
    intOrder v 0 = 0 := by simp [intOrder]


@[simp] theorem intOrder_one (v : AddValuation K (WithTop ℤ)) :
    intOrder v 1 = 0 := by simp [intOrder]


theorem intOrder_mul (v : AddValuation K (WithTop ℤ)) {x y : K}
    (hx : x ≠ 0) (hy : y ≠ 0) :
    intOrder v (x*y) = intOrder v x + intOrder v y := by
  apply WithTop.coe_injective
  rw [WithTop.coe_add, intOrder_coe v (mul_ne_zero hx hy),
    intOrder_coe v hx, intOrder_coe v hy, v.map_mul]


theorem intOrder_inv (v : AddValuation K (WithTop ℤ)) {x : K} (hx : x ≠ 0) :
    intOrder v x⁻¹ = -intOrder v x := by
  have h := intOrder_mul v hx (inv_ne_zero hx)
  rw [mul_inv_cancel₀ hx, intOrder_one] at h
  exact eq_neg_of_add_eq_zero_right h.symm

/-- Additive order obtained by taking the negative logarithm of a valuation. -/
def additiveIntValuation (v : Valuation K ℤᵐ⁰) : AddValuation K (WithTop ℤ) :=
  AddValuation.of (fun x => if v x = 0 then ⊤ else ((-WithZero.log (v x) : ℤ) : WithTop ℤ))
    (by simp) (by simp)
    (by
      intro x y
      by_cases hx : v x = 0
      · have hx' : x = 0 := (v.zero_iff).mp hx
        subst x
        simp [zero_add]
      by_cases hy : v y = 0
      · have hy' : y = 0 := (v.zero_iff).mp hy
        subst y
        simp [add_zero]
      by_cases hxy : v (x+y) = 0
      · simp [hxy]
      have hv := v.map_add x y
      simp only [ite_eq_right hx, ite_eq_right hy, ite_eq_right hxy]
      rcases le_total (v x) (v y) with h | h
      · rw [max_eq_right h] at hv
        apply min_le_of_right_le
        exact_mod_cast neg_le_neg ((WithZero.log_le_log hxy hy).mpr hv)
      · rw [max_eq_left h] at hv
        apply min_le_of_left_le
        exact_mod_cast neg_le_neg ((WithZero.log_le_log hxy hx).mpr hv))
    (by
      intro x y
      rw [v.map_mul]
      by_cases hx : v x = 0
      · simp [hx]
      by_cases hy : v y = 0
      · simp [hy]
      rw [ite_eq_right (mul_ne_zero hx hy),ite_eq_right hx,ite_eq_right hy,WithZero.log_mul hx hy,← WithTop.coe_add,neg_add])


@[simp] theorem intOrder_additiveIntValuation (v : Valuation K ℤᵐ⁰) (x : K) :
    intOrder (additiveIntValuation v) x = -WithZero.log (v x) := by
  unfold intOrder additiveIntValuation
  simp only [AddValuation.of_apply]
  by_cases hx : v x = 0
  · simp [hx]
  · rw [ite_eq_right hx]
    rfl

/-- Minimum extended order of the coordinates of a tuple. -/
def tupleVal {J : Type*} [Fintype J] (v : AddValuation K (WithTop ℤ)) (y : J → K) :
    WithTop ℤ :=
  Finset.univ.inf (fun j => v (y j))


/-- The integer minimum coordinate order, using zero when the extended minimum is top. -/
def tupleOrder {J : Type*} [Fintype J] (v : AddValuation K (WithTop ℤ)) (y : J → K) :
    ℤ := (tupleVal v y).untopD 0

end AdditiveOrder

section Order
variable {R : Type*} [CommRing R] [IsDomain R]
/-- The multiplicative valuation associated with a nonzero-element integer order satisfying the valuation laws. -/
def orderValuation (o : R → ℤ) (h1 : o 1 = 0)
    (hm : ∀ x y : R, x ≠ 0 → y ≠ 0 → o (x*y) = o x + o y)
    (ha : ∀ x y : R, x ≠ 0 → y ≠ 0 → x+y ≠ 0 → min (o x) (o y) ≤ o (x+y)) :
    Valuation R ℤᵐ⁰ where
  toFun x := if x = 0 then 0 else WithZero.exp (-o x)
  map_zero' := by simp
  map_one' := by simp [h1]
  map_mul' x y := by
    by_cases hx : x = 0
    · simp [hx]
    by_cases hy : y = 0
    · simp [hy]
    simp [hx,hy,mul_ne_zero hx hy,hm x y hx hy,mul_comm]
  map_add_le_max' x y := by
    by_cases hx : x = 0
    · simp [hx]
    by_cases hy : y = 0
    · simp [hy]
    by_cases hz : x+y = 0
    · simp [hx,hy,hz]
    simp only [hx,hy,hz,if_false]
    rcases le_total (o x) (o y) with h | h
    · apply le_trans _ (le_max_left _ _)
      have hh := ha x y hx hy hz
      rw [min_eq_left h] at hh
      exact WithZero.exp_le_exp.mpr (neg_le_neg hh)
    · apply le_trans _ (le_max_right _ _)
      have hh := ha x y hx hy hz
      rw [min_eq_right h] at hh
      exact WithZero.exp_le_exp.mpr (neg_le_neg hh)


/-- The extension of that order to the fraction field, expressed as an additive valuation. -/
def orderFractionValuation (o : R → ℤ) (h1 : o 1 = 0)
    (hm : ∀ x y : R, x ≠ 0 → y ≠ 0 → o (x*y) = o x + o y)
    (ha : ∀ x y : R, x ≠ 0 → y ≠ 0 → x+y ≠ 0 → min (o x) (o y) ≤ o (x+y)) :
    AddValuation (FractionRing R) (WithTop ℤ) :=
  additiveIntValuation ((orderValuation o h1 hm ha).extendToLocalization
    (S := R⁰) (by
      intro x hx
      change orderValuation o h1 hm ha x ≠ 0
      change (if x = 0 then 0 else WithZero.exp (-o x)) ≠ 0
      simp [nonZeroDivisors.ne_zero hx]) (FractionRing R))


theorem orderFractionValuation_order (o : R → ℤ) (h1 : o 1 = 0)
    (hm : ∀ x y : R, x ≠ 0 → y ≠ 0 → o (x*y) = o x + o y)
    (ha : ∀ x y : R, x ≠ 0 → y ≠ 0 → x+y ≠ 0 → min (o x) (o y) ≤ o (x+y))
    (x : R) (hx : x ≠ 0) :
    intOrder (orderFractionValuation o h1 hm ha) (algebraMap R (FractionRing R) x) = o x := by
  simp [orderFractionValuation,orderValuation,hx]

end Order

/-- The polynomial ring in d variables over k. -/
abbrev MultiPoly (k : Type*) (d : ℕ) [Field k] := MvPolynomial (Fin d) k


/-- The rational function field in d variables over k. -/
abbrev MultiRat (k : Type*) (d : ℕ) [Field k] := FractionRing (MultiPoly k d)

section BasePlaces
variable (k : Type*) [Field k] (d : ℕ)
/-- A fixed normalization of the polynomial UFD, to choose one representative of every irreducible associate class. -/
noncomputable scoped instance multiPolyNormalization : NormalizationMonoid (MultiPoly k d) :=
  (UniqueFactorizationMonoid.strongNormalizationMonoid : StrongNormalizationMonoid (MultiPoly k d)).toNormalizationMonoid

/-- Normalized irreducible polynomials, indexing the finite places. -/
abbrev MultiPrime := {P : MultiPoly k d // normalize P = P ∧ Irreducible P}


/-- The base-place index: none denotes total-degree infinity, and some P denotes the place of P. -/
abbrev MultiPlace := Option (MultiPrime k d)


/-- The multiplicity of the normalized irreducible P among the normalized factors of a polynomial. -/
def multiCount (P : MultiPrime k d) (f : MultiPoly k d) : ℤ :=
  (normalizedFactors f).count P.val


theorem multiCount_mul (P : MultiPrime k d) (f g : MultiPoly k d)
    (hf : f ≠ 0) (hg : g ≠ 0) :
    multiCount k d P (f*g) = multiCount k d P f + multiCount k d P g := by
  simp [multiCount,normalizedFactors_mul hf hg]


theorem multiCount_add (P : MultiPrime k d) (f g : MultiPoly k d)
    (hf : f ≠ 0) (hg : g ≠ 0) (hfg : f+g ≠ 0) :
    min (multiCount k d P f) (multiCount k d P g) ≤ multiCount k d P (f+g) := by
  have h := min_le_emultiplicity_add (p := P.val) (a := f) (b := g)
  simp only [emultiplicity_eq_count_normalizedFactors P.property.2 hf,
    emultiplicity_eq_count_normalizedFactors P.property.2 hg,
    emultiplicity_eq_count_normalizedFactors P.property.2 hfg,P.property.1] at h
  unfold multiCount
  let a := (normalizedFactors f).count P.val
  let b := (normalizedFactors g).count P.val
  let c := (normalizedFactors (f+g)).count P.val
  change min (a : ℕ∞) (b : ℕ∞) ≤ (c : ℕ∞) at h
  change min (a : ℤ) (b : ℤ) ≤ (c : ℤ)
  rcases le_total a b with hab | hba
  · rw [min_eq_left (ENat.natCast_le_natCast.mpr hab)] at h
    rw [min_eq_left (by exact_mod_cast hab : (a : ℤ) ≤ b)]
    exact_mod_cast ENat.natCast_le_natCast.mp h
  · rw [min_eq_right (ENat.natCast_le_natCast.mpr hba)] at h
    rw [min_eq_right (by exact_mod_cast hba : (b : ℤ) ≤ a)]
    exact_mod_cast ENat.natCast_le_natCast.mp h


/-- The additive valuation of the irreducible polynomial P, extended to rational functions. -/
def multiFiniteVal (P : MultiPrime k d) : AddValuation (MultiRat k d) (WithTop ℤ) :=
  orderFractionValuation (multiCount k d P) (by simp [multiCount])
    (multiCount_mul k d P) (multiCount_add k d P)


/-- The additive valuation at total-degree infinity: on nonzero polynomials it is minus total degree. -/
def multiInftyVal : AddValuation (MultiRat k d) (WithTop ℤ) :=
  orderFractionValuation (fun f : MultiPoly k d => -(f.totalDegree : ℤ))
    (by simp) (by
      intro f g hf hg
      simp [totalDegree_mul_of_isDomain hf hg,add_comm])
    (by
      intro f g _ _ _
      have h := totalDegree_add f g
      rcases le_total f.totalDegree g.totalDegree with hh | hh
      · rw [max_eq_right hh] at h
        rw [min_eq_right (by exact_mod_cast neg_le_neg (show (f.totalDegree : ℤ) ≤ g.totalDegree by exact_mod_cast hh))]
        exact_mod_cast neg_le_neg (show ((f+g).totalDegree : ℤ) ≤ g.totalDegree by exact_mod_cast h)
      · rw [max_eq_left hh] at h
        rw [min_eq_left (by exact_mod_cast neg_le_neg (show (g.totalDegree : ℤ) ≤ f.totalDegree by exact_mod_cast hh))]
        exact_mod_cast neg_le_neg (show ((f+g).totalDegree : ℤ) ≤ f.totalDegree by exact_mod_cast h))


/-- The base valuation selected by the finite-place/infinity index. -/
def multiVal : MultiPlace k d → AddValuation (MultiRat k d) (WithTop ℤ)
  | none => multiInftyVal k d
  | some P => multiFiniteVal k d P


/-- The weight of a base place, equal to total degree for an irreducible polynomial and one at infinity. -/
def multiDegree : MultiPlace k d → ℤ
  | none => 1
  | some P => P.val.totalDegree


theorem multiFiniteOrder_poly (P : MultiPrime k d) (x : MultiPoly k d) (hx : x ≠ 0) :
    intOrder (multiFiniteVal k d P) (algebraMap _ (MultiRat k d) x) = multiCount k d P x :=
  orderFractionValuation_order _ _ _ _ x hx


theorem multiInftyOrder_poly (x : MultiPoly k d) (hx : x ≠ 0) :
    intOrder (multiInftyVal k d) (algebraMap _ (MultiRat k d) x) = -(x.totalDegree : ℤ) :=
  orderFractionValuation_order _ _ _ _ x hx

theorem multiMap_ne_zero {f : MultiPoly k d} (hf : f ≠ 0) :
    algebraMap (MultiPoly k d) (MultiRat k d) f ≠ 0 :=
  fun h => hf ((IsFractionRing.injective _ _) (h.trans (map_zero _).symm))

theorem multiFinite_uniformizer (P : MultiPrime k d) :
    ∃ π : MultiRat k d, π ≠ 0 ∧ intOrder (multiFiniteVal k d P) π = 1 := by
  refine ⟨algebraMap _ _ P.val,multiMap_ne_zero k d P.property.2.ne_zero,?_⟩
  rw [multiFiniteOrder_poly k d P _ P.property.2.ne_zero]
  simp [multiCount,normalizedFactors_irreducible P.property.2,P.property.1]

/-- At infinity the reciprocal of any variable has order one. -/
theorem multiInfty_uniformizer (i : Fin d) :
    ∃ π : MultiRat k d, π ≠ 0 ∧ intOrder (multiInftyVal k d) π = 1 := by
  let t := algebraMap (MultiPoly k d) (MultiRat k d) (X i)
  have ht : t ≠ 0 := multiMap_ne_zero k d (X_ne_zero i)
  refine ⟨t⁻¹, inv_ne_zero ht, ?_⟩
  rw [intOrder_inv _ ht]
  have h := multiInftyOrder_poly k d (X i) (X_ne_zero i)
  change intOrder (multiInftyVal k d) t = _ at h
  rw [totalDegree_X] at h
  simp only [h, Nat.cast_one, neg_neg]

/-- All base places have a uniformizer when d is positive. -/
instance baseUniformizer [Fact (0 < d)] (v : MultiPlace k d) :
    Fact (∃ π : MultiRat k d, π ≠ 0 ∧ intOrder (multiVal k d v) π = 1) :=
  ⟨by cases v with
      | none => exact multiInfty_uniformizer k d ⟨0, Fact.out⟩
      | some P => exact multiFinite_uniformizer k d P⟩
end BasePlaces

section DVR
variable {F : Type*} [Field F] (v : AddValuation F (WithTop ℤ))
/-- Recover the multiplicative valuation from the given additive integer valuation. -/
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


/-- The valuation subring of the field for the given order. -/
def orderDVR := (multiplicativeOrderVal v).valuationSubring

variable [hπ : Fact (∃ π : F, π ≠ 0 ∧ intOrder v π = 1)]
local notation "R" => Subtype (fun x : F => x ∈ orderDVR v)
/-- A surjective integer valuation with a uniformizer has a discrete valuation ring. -/
instance orderDVR_isDVR : IsDiscreteValuationRing R := by
  letI := multiplicativeOrderVal_nontrivial v hπ.out
  change IsDiscreteValuationRing ↥(multiplicativeOrderVal v).valuationSubring
  infer_instance

end DVR

section Dedekind
variable (R K : Type*) [CommRing R] [IsDedekindDomain R] [Field K]
  [Algebra R K] [IsFractionRing R K]
/-- Normalized valuation associated to a height-one prime. -/
def dedekindVal (v : HeightOneSpectrum R) : AddValuation K (WithTop ℤ) :=
  additiveIntValuation (v.valuation K)

end Dedekind

section LocalExtension
variable {F K : Type*} [Field F] [Field K] [Algebra F K]
  [FiniteDimensional F K] [Algebra.IsSeparable F K]
variable (v : AddValuation F (WithTop ℤ)) [Fact (∃ π : F, π ≠ 0 ∧ intOrder v π = 1)]
local notation "R" => Subtype (fun x : F => x ∈ orderDVR v)
local notation "S" => integralClosure R K
/-- The integral closure of the base DVR in the finite separable extension is Dedekind. -/
instance localExtension_isDedekind : IsDedekindDomain S :=
  IsIntegralClosure.isDedekindDomain R F K S


/-- The integral closure is finite as a module over the base DVR. -/
instance localExtension_finite : Module.Finite R S := IsIntegralClosure.finite R F K S


/-- The fraction field of that integral closure is the extension field. -/
instance localExtension_isFractionRing : IsFractionRing S K :=
  integralClosure.isFractionRing_of_finite_extension F K

/-- Places of K above a single base valuation are height-one primes of its
DVR's integral closure in K. -/
abbrev LocalExtensionPlace := HeightOneSpectrum S


/-- The normalized adic additive valuation at the indicated prime of the integral closure. -/
def localExtensionVal (q : LocalExtensionPlace (K := K) v) : AddValuation K (WithTop ℤ) :=
  dedekindVal S K q


/-- The inertia degree of that prime over the base DVR (an integer weight). -/
def localExtensionDegree (q : LocalExtensionPlace (K := K) v) : ℤ := q.asIdeal.inertiaDeg R

end LocalExtension

section Heights
variable (k : Type*) [Field k] (d : ℕ) [Fact (0 < d)]
variable (K : Type*) [Field K] [Algebra (MultiRat k d) K]
  [FiniteDimensional (MultiRat k d) K] [Algebra.IsSeparable (MultiRat k d) K]

/-- All places used in the extension height, indexed by the base place and
the height-one prime above it. -/
abbrev Place := Σ v : MultiPlace k d, LocalExtensionPlace (K := K) (multiVal k d v)

/-- Normalized additive order on K. -/
def placeVal (w : Place k d K) : AddValuation K (WithTop ℤ) :=
  localExtensionVal (multiVal k d w.1) w.2

/-- Total-degree weight of the base place multiplied by its inertia degree. -/
def placeDegree (w : Place k d K) : ℤ :=
  multiDegree k d w.1 * localExtensionDegree (multiVal k d w.1) w.2

variable {I : Type*} [Fintype I] [DecidableEq I]
/-- Weighted projective logarithmic height. -/
def projectiveHeight (x : I → K) : ℤ :=
  -(∑ᶠ w, placeDegree k d K w * tupleOrder (placeVal k d K w) x)

end Heights

section Forms
variable {K : Type*} [Field K] {I : Type*} [Fintype I]
/-- Evaluation of a linear form. -/
def formValue (L : I → I → K) (x : I → K) (i : I) : K :=
  ∑ k, L i k * x k

/-- Integer local proximity, with the harmless convention at a vanished
form (handled by a separate disjunct in the theorem). -/
def localProximity (v : AddValuation K (WithTop ℤ)) (L : I → I → K) (x : I → K) : ℤ :=
  ∑ i, (intOrder v (formValue L x i) - tupleOrder v x - tupleOrder v (L i))

end Forms

section Proximity
variable (k : Type*) [Field k] (d : ℕ) [Fact (0 < d)]
variable (K : Type*) [Field K] [Algebra (MultiRat k d) K]
  [FiniteDimensional (MultiRat k d) K] [Algebra.IsSeparable (MultiRat k d) K]
variable {I : Type*} [Fintype I] [DecidableEq I]
/-- Weighted sum of local proximities over S. -/
def proximity (S : Finset (Place k d K))
    (L : Place k d K → I → I → K) (x : I → K) : ℤ :=
  ∑ w ∈ S, placeDegree k d K w * localProximity (placeVal k d K w) (L w) x

end Proximity


variable (k K : Type*) [Field k] [Field K] [Algebra k K]
/-- A separating rational function field presentation compatible with the
ground field embedding. -/
structure SeparatingMultivariatePresentation where
  d : ℕ
  trdeg_eq : Algebra.trdeg k K = (d : Cardinal)
  alg : Algebra (MultiRat k d) K
  finite : letI := alg; FiniteDimensional (MultiRat k d) K
  separable : letI := alg; Algebra.IsSeparable (MultiRat k d) K
  compatible : letI := alg; ∀ c : k,
    algebraMap (MultiRat k d) K (algebraMap k (MultiRat k d) c) = algebraMap k K c


/-- The scaled Frobenius cover over every finitely generated extension of
a finite field of positive transcendence degree. A single compatible
separating presentation exists, and the conclusion holds for all S and L
with respect to the height coming from that presentation. -/
theorem finitelyGenerated_schmidt_subspace_theorem
    [Fintype k] [Algebra.EssFiniteType k K] (htrdeg : Algebra.trdeg k K ≠ 0)
    {I : Type*} [Fintype I] [DecidableEq I] :
    ∃ P : SeparatingMultivariatePresentation k K, ∃ hd : 0 < P.d,
    letI := P.alg
    letI := P.finite
    letI := P.separable
    letI : Fact (0 < P.d) := ⟨hd⟩
    ∀ (S : Finset (Place k P.d K)) (L : Place k P.d K → I → I → K)
    (hL : ∀ v ∈ S, LinearIndependent K (L v))
    (hn : 2 ≤ Fintype.card I) (ε : ℝ) (hε : 0 < ε),
    ∃ (m : ℕ) (M : Matrix I (Fin m) K)
      (U : Finset (Fin m → K)) (δ H0 : ℝ),
      0 < m ∧ 0 < δ ∧ 0 < H0 ∧
      ∀ x : I → K, (∃ i, x i ≠ 0) →
        H0 < (projectiveHeight k P.d K x : ℝ) →
        ((∃ v ∈ S, ∃ i, formValue (L v) x i = 0) ∨
          ((Fintype.card I : ℝ) + ε)*(projectiveHeight k P.d K x : ℝ) <
            (proximity k P.d K S L x : ℝ)) →
        ∃ (e : ℕ) (u : Fin m → K), u ∈ U ∧
          ((Fintype.card k ^ e : ℕ) : ℝ) ≤ δ * (projectiveHeight k P.d K x : ℝ) ∧
          δ * (projectiveHeight k P.d K x : ℝ) < ((Fintype.card k ^ (e+1) : ℕ) : ℝ) ∧
          (∃ i, (M.mulVec fun j => u j^(Fintype.card k ^ e)) i ≠ 0) ∧
          (∑ i, x i * (M.mulVec fun j => u j^(Fintype.card k ^ e)) i) = 0 := by

  let Q := FrobeniusSubspace.separatingMultivariatePresentation k K
  let P : SeparatingMultivariatePresentation k K :=
    ⟨Q.d, Q.trdeg_eq, Q.alg, Q.finite, Q.separable, Q.compatible⟩
  have hd : 0 < P.d := FrobeniusSubspace.separatingMultivariatePresentation_pos k K htrdeg
  refine ⟨P, hd, ?_⟩
  letI := P.alg
  letI := P.finite
  letI := P.separable
  letI : Fact (0 < P.d) := ⟨hd⟩
  exact FrobeniusSubspace.multivariateExtension_schmidt_subspace_theorem k P.d K (I := I)

/-- The transcendence-degree-zero case: the field is finite. -/
theorem finite_of_fg_trdeg_zero [Finite k] [Algebra.EssFiniteType k K]
    (htrdeg : Algebra.trdeg k K = 0) : Finite K := by
  exact FrobeniusSubspace.finite_of_fg_trdeg_zero k K htrdeg

end PalomarFrobenius

#print axioms PalomarFrobenius.finitelyGenerated_schmidt_subspace_theorem
#print axioms PalomarFrobenius.finite_of_fg_trdeg_zero
