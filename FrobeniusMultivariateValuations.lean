module

public import FrobeniusGeneralNorthcott
public import Mathlib.RingTheory.Polynomial.UniqueFactorization
public import Mathlib.RingTheory.Localization.NumDen
public import Mathlib.RingTheory.Valuation.ExtendToLocalization
public import Mathlib.RingTheory.UniqueFactorizationDomain.Multiplicity

@[expose] public section


/-! Orders at normalized irreducibles and the total-degree place at infinity. -/
noncomputable section
open scoped BigOperators Classical WithZero nonZeroDivisors
open Function Set UniqueFactorizationMonoid MvPolynomial
namespace FrobeniusSubspace

section Order
variable {R : Type*} [CommRing R] [IsDomain R]

/-- Extend an integer order on nonzero elements of a domain to its fraction field. -/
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

abbrev MultiPoly (k : Type*) (d : ℕ) [Field k] := MvPolynomial (Fin d) k
abbrev MultiRat (k : Type*) (d : ℕ) [Field k] := FractionRing (MultiPoly k d)

variable (k : Type*) [Field k] (d : ℕ)

-- Normalize using the UFD structure, not a choice of variable ordering.
noncomputable scoped instance multiPolyNormalization : NormalizationMonoid (MultiPoly k d) :=
  (UniqueFactorizationMonoid.strongNormalizationMonoid : StrongNormalizationMonoid (MultiPoly k d)).toNormalizationMonoid

abbrev MultiPrime := {P : MultiPoly k d // normalize P = P ∧ Irreducible P}
abbrev MultiPlace := Option (MultiPrime k d)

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

def multiFiniteVal (P : MultiPrime k d) : AddValuation (MultiRat k d) (WithTop ℤ) :=
  orderFractionValuation (multiCount k d P) (by simp [multiCount])
    (multiCount_mul k d P) (multiCount_add k d P)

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

def multiVal : MultiPlace k d → AddValuation (MultiRat k d) (WithTop ℤ)
  | none => multiInftyVal k d
  | some P => multiFiniteVal k d P

def multiDegree : MultiPlace k d → ℤ
  | none => 1
  | some P => P.val.totalDegree

theorem multiFiniteOrder_poly (P : MultiPrime k d) (x : MultiPoly k d) (hx : x ≠ 0) :
    intOrder (multiFiniteVal k d P) (algebraMap _ (MultiRat k d) x) = multiCount k d P x :=
  orderFractionValuation_order _ _ _ _ x hx

theorem multiInftyOrder_poly (x : MultiPoly k d) (hx : x ≠ 0) :
    intOrder (multiInftyVal k d) (algebraMap _ (MultiRat k d) x) = -(x.totalDegree : ℤ) :=
  orderFractionValuation_order _ _ _ _ x hx

end FrobeniusSubspace
