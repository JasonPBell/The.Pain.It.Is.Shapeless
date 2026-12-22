module

public import FrobeniusSeparablePBasis
public import Mathlib.RingTheory.FiniteType
public import Mathlib.RingTheory.DedekindDomain.Factorization

@[expose] public section


/-! Generic affine models of discrete valuations attached to Dedekind domains.
Neither a height system nor Northcott is required for this construction. -/
noncomputable section
open scoped BigOperators Polynomial RatFunc WithZero Classical nonZeroDivisors
open Function Set IsDedekindDomain
namespace FrobeniusSubspace

section Constant
variable {K : Type*} [Field K] {p : ℕ} [ExpChar K p]

/-- Infinite Frobenius divisibility forces every discrete order to vanish. -/
theorem intrinsicConstant_val_zero (hp : 1 < p) (v : AddValuation K (WithTop ℤ))
    (x : K) (hx : x ∈ intrinsicConstants K p) (hx0 : x ≠ 0) : v x = 0 := by
  have ho : intOrder v x = 0 := by
    by_contra hn
    let n := (intOrder v x).natAbs
    have hpow : (n : ℤ) < ((p^n : ℕ) : ℤ) := by exact_mod_cast Nat.lt_pow_self hp
    obtain ⟨y,hy⟩ := mem_powerField.mp ((mem_intrinsicConstants x).mp hx n)
    have he := congrArg (intOrder v) hy
    rw [intOrder_pow] at he
    have habs := congrArg Int.natAbs he
    rw [Int.natAbs_mul,Int.natAbs_natCast] at habs
    change p^n * (intOrder v y).natAbs = n at habs
    have hy0 : (intOrder v y).natAbs ≠ 0 := by
      intro hh
      have h := Int.natAbs_eq_zero.mp hh
      rw [h,mul_zero] at he
      exact hn he.symm
    have hh := Nat.mul_le_mul_left (p^n) (Nat.one_le_iff_ne_zero.mpr hy0)
    rw [mul_one,habs] at hh
    exact (not_le_of_gt (Nat.lt_pow_self hp)) hh
  rw [← intOrder_coe v hx0,ho,WithTop.coe_zero]

end Constant

section Dedekind
variable (R K : Type*) [CommRing R] [IsDedekindDomain R] [Field K]
  [Algebra R K] [IsFractionRing R K]

def dedekindVal (v : HeightOneSpectrum R) : AddValuation K (WithTop ℤ) :=
  additiveIntValuation (v.valuation K)

theorem dedekindVal_nonneg (v : HeightOneSpectrum R) (a : R) :
    0 ≤ dedekindVal R K v (algebraMap R K a) :=
  (additiveIntValuation_nonneg_iff _ _).mpr (v.valuation_le_one a)

theorem dedekindVal_uniformizer (v : HeightOneSpectrum R) :
    ∃ π : K, π ≠ 0 ∧ intOrder (dedekindVal R K v) π = 1 := by
  obtain ⟨π,hπ⟩ := v.valuation_exists_uniformizer K
  have he := additiveIntValuation_exp (v.valuation K) π (-1) hπ
  have hz : π ≠ 0 := by
    intro h
    rw [h,Valuation.map_zero] at hπ
    exact WithZero.exp_ne_zero hπ.symm
  exact ⟨π,hz,by simp [intOrder,dedekindVal,he]⟩

theorem dedekindVal_fraction (v : HeightOneSpectrum R) (x : K)
    (hx : 0 ≤ dedekindVal R K v x) :
    ∃ a b : R, dedekindVal R K v (algebraMap R K b) = 0 ∧
      x = algebraMap R K a / algebraMap R K b := by
  have hv := (additiveIntValuation_nonneg_iff _ _).mp hx
  obtain ⟨a,b,he⟩ := v.exists_primeCompl_mul_eq_of_integer x hv
  have hb : (b : R) ∉ v.asIdeal := b.property
  have hval : v.valuation K (algebraMap R K b) = 1 :=
    (v.valuation_eq_one_iff_notMem).mpr hb
  refine ⟨a,b,?_,?_⟩
  · have h := additiveIntValuation_exp (v.valuation K) (algebraMap R K b) 0
      (hval.trans WithZero.exp_zero.symm)
    simpa [dedekindVal] using h
  · exact (eq_div_iff (by
      intro hz
      rw [hz,Valuation.map_zero] at hval
      exact zero_ne_one hval)).mpr he

/-- Exact factor multiplicities for nonzero integral elements. -/
theorem dedekindOrder_integer (v : HeightOneSpectrum R) (a : R) (ha : a ≠ 0) :
    intOrder (dedekindVal R K v) (algebraMap R K a) =
      ((Associates.mk v.asIdeal).count (Associates.mk (Ideal.span {a} : Ideal R)).factors : ℤ) := by
  have h := v.intValuation_if_neg ha
  simp only [dedekindVal,intOrder_additiveIntValuation,v.valuation_of_algebraMap,h,
    WithZero.log_exp,neg_neg]

theorem dedekindOrder_integer_finite (a : R) :
    Function.HasFiniteSupport (fun v : HeightOneSpectrum R =>
      intOrder (dedekindVal R K v) (algebraMap R K a)) := by
  by_cases ha : a = 0
  · subst a
    simp [HasFiniteSupport,Function.support]
  · simp_rw [dedekindOrder_integer R K _ a ha]
    exact Filter.eventually_cofinite.mp (Associates.finite_factors
      (R := R) (I := Ideal.span {a}) (Ideal.span_singleton_eq_bot.not.mpr ha))

theorem dedekindOrder_finite (x : K) :
    HasFiniteSupport (fun v : HeightOneSpectrum R => intOrder (dedekindVal R K v) x) := by
  by_cases hx : x = 0
  · subst x
    simp [HasFiniteSupport,Function.support]
  obtain ⟨a,b,hb,rfl⟩ := IsFractionRing.div_surjective R x
  have hbK : algebraMap R K b ≠ 0 := by intro h; exact nonZeroDivisors.ne_zero hb ((IsFractionRing.injective R K) (h.trans (map_zero _).symm))
  have haK : algebraMap R K a ≠ 0 := fun ha => hx (by simp [ha])
  simp_rw [intOrder_div _ haK hbK]
  exact (dedekindOrder_integer_finite R K a).sub (dedekindOrder_integer_finite R K b)

end Dedekind

section Models
variable (k R K : Type*) [Field k] [Finite k] [CommRing R] [IsDedekindDomain R] [Field K]
  [Algebra k R] [Algebra R K] [IsFractionRing R K] [Algebra.FiniteType k R]
  {p : ℕ} [ExpChar K p]

omit [IsDedekindDomain R] [IsFractionRing R K] [Algebra.FiniteType k R] in
theorem finiteFieldImage_intrinsic (a : k) :
    algebraMap R K (algebraMap k R a) ∈ intrinsicConstants K p := by
  apply (mem_intrinsicConstants _).mpr
  intro n
  let E := (algebraMap R K).comp (algebraMap k R)
  let F := E.fieldRange
  let _ : Finite F := Finite.of_surjective (fun x : k => E.rangeRestrict x)
    (by intro x; obtain ⟨y,hy⟩ := x.property; exact ⟨y,Subtype.ext hy⟩)
  let a' : F := ⟨E a,⟨a,rfl⟩⟩
  have hi : Injective (fun u : F => u^(p^n)) := by
    intro x y h
    apply Subtype.ext
    exact (iterateFrobenius K p n).injective (congrArg Subtype.val h)
  obtain ⟨u,hu⟩ := Finite.surjective_of_injective hi a' 
  exact mem_powerField.mpr ⟨u,congrArg Subtype.val hu⟩

include k in
/-- A finite type Dedekind domain over a finite field gives one affine
chart, valid simultaneously at every one of its height-one primes. -/
theorem dedekindIntrinsicChart (hp : 1 < p) :
    ∃ D : ℕ, ∃ s : Fin D → K, ∀ v : HeightOneSpectrum R,
      ModelAt (intrinsicChart (p := p) s) (dedekindVal R K v) := by
  obtain ⟨g,hg⟩ := (Algebra.FiniteType.out (R := k) (A := R))
  let e := g.equivFin
  let s : Fin g.card → K := fun i => algebraMap R K (e.symm i).val
  let A := intrinsicChart (p := p) s
  have hR : ∀ a : R, algebraMap R K a ∈ A := by
    intro a
    have ha : a ∈ Algebra.adjoin k (g : Set R) := by rw [hg]; trivial
    have hle : (Algebra.adjoin k (g : Set R)).toSubring ≤ A.comap (algebraMap R K) := by
      rw [Algebra.adjoin_eq_ring_closure,Subring.closure_le]
      rintro x (⟨c,rfl⟩ | hx)
      · exact Subring.subset_closure (Or.inl (finiteFieldImage_intrinsic k R K c))
      · exact Subring.subset_closure (Or.inr ⟨e ⟨x,hx⟩,by simp [s]⟩)
    exact hle ha
  refine ⟨g.card,s,?_⟩
  intro v
  constructor
  · have hle : A ≤ additiveIntegerRing (dedekindVal R K v) := by
      unfold A intrinsicChart
      rw [Subring.closure_le]
      rintro x (hx | ⟨i,rfl⟩)
      · change 0 ≤ dedekindVal R K v x
        by_cases hz : x = 0
        · simp [hz]
        · rw [intrinsicConstant_val_zero hp _ _ hx hz]
      · exact dedekindVal_nonneg R K v _
    exact fun x hx => hle hx
  · intro x hx
    obtain ⟨a,b,hb,he⟩ := dedekindVal_fraction R K v x hx
    exact ⟨_,_,hR a,hR b,hb,he⟩

end Models
end FrobeniusSubspace

#print axioms FrobeniusSubspace.dedekindOrder_finite
#print axioms FrobeniusSubspace.dedekindIntrinsicChart
