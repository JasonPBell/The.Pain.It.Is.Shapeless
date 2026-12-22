module

public import FrobeniusWronskian
public import Mathlib.RingTheory.Valuation.Basic
public import Mathlib.Algebra.FiniteSupport.Basic

@[expose] public section


/-!
# Local Wronskian estimates and height bounds

Use Mathlib's genuine additive valuations taking values in `WithTop ℤ`.
The local integral-jet estimate is an explicit hypothesis, not an axiom.
No choice of uniformizer is needed for the Wronskian estimate: divide
the tuple by one coordinate of minimum valuation.
-/

noncomputable section
open scoped BigOperators Matrix
open Function Set
namespace FrobeniusSubspace

section LocalValuation
variable {K : Type*} [Field K]

/-- Integer order, with the harmless convention ord(0) = 0.
Use the actual WithTop-valued valuation in inequalities involving zero. -/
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
  omega

theorem intOrder_div (v : AddValuation K (WithTop ℤ)) {x y : K}
    (hx : x ≠ 0) (hy : y ≠ 0) :
    intOrder v (x/y) = intOrder v x - intOrder v y := by
  rw [div_eq_mul_inv, intOrder_mul v hx (inv_ne_zero hy), intOrder_inv v hy, sub_eq_add_neg]

theorem intOrder_pow (v : AddValuation K (WithTop ℤ)) (x : K) (n : ℕ) :
    intOrder v (x^n) = (n : ℤ) * intOrder v x := by
  by_cases hx : x = 0
  · subst x
    cases n <;> simp
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, intOrder_mul v (pow_ne_zero _ hx) hx, ih]
    push_cast
    ring

/-- Pole order is zero for a zero element and for integral elements. -/
def poleOrder (v : AddValuation K (WithTop ℤ)) (x : K) : ℤ :=
  max 0 (-intOrder v x)

@[simp] theorem poleOrder_zero (v : AddValuation K (WithTop ℤ)) :
    poleOrder v 0 = 0 := by simp [poleOrder]

@[simp] theorem poleOrder_one (v : AddValuation K (WithTop ℤ)) :
    poleOrder v 1 = 0 := by simp [poleOrder]

theorem poleOrder_pow (v : AddValuation K (WithTop ℤ)) (x : K) (n : ℕ) :
    poleOrder v (x^n) = (n : ℤ) * poleOrder v x := by
  unfold poleOrder
  rw [intOrder_pow, mul_max_of_nonneg _ _ (Int.natCast_nonneg n), mul_zero, mul_neg]

/-- Additive valuation bound for a product with individual integer bounds. -/
theorem val_prod_bound {I : Type*} (v : AddValuation K (WithTop ℤ))
    (s : Finset I) (f : I → K) (l : I → ℤ)
    (hf : ∀ i ∈ s, (l i : WithTop ℤ) ≤ v (f i)) :
    ((∑ i ∈ s, l i : ℤ) : WithTop ℤ) ≤ v (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha, v.map_mul, WithTop.coe_add]
    exact add_le_add (hf a (Finset.mem_insert_self a s))
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)))

/-- All terms in the determinant expansion have total order at least the
sum of the row bounds. This handles zero entries and singular matrices. -/
theorem val_det_row_bound {I : Type*} [Fintype I] [DecidableEq I]
    (v : AddValuation K (WithTop ℤ)) (A : Matrix I I K) (l : I → ℤ)
    (h : ∀ i j, (l i : WithTop ℤ) ≤ v (A i j)) :
    ((∑ i, l i : ℤ) : WithTop ℤ) ≤ v A.det := by
  classical
  rw [Matrix.det_apply]
  apply v.map_le_sum
  intro σ _
  have hp := val_prod_bound v Finset.univ (fun i => A (σ i) i)
    (fun i => l (σ i)) (fun i _ => h (σ i) i)
  rw [Equiv.sum_comp σ l] at hp
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs
  · simpa [hs] using hp
  · simpa [hs] using hp

/-- Minimum order of a finite tuple, represented by the true extended order. -/
def tupleVal {J : Type*} [Fintype J] (v : AddValuation K (WithTop ℤ)) (y : J → K) :
    WithTop ℤ :=
  Finset.univ.inf (fun j => v (y j))

def tupleOrder {J : Type*} [Fintype J] (v : AddValuation K (WithTop ℤ)) (y : J → K) :
    ℤ := (tupleVal v y).untopD 0

theorem tupleVal_le {J : Type*} [Fintype J] (v : AddValuation K (WithTop ℤ))
    (y : J → K) (j : J) : tupleVal v y ≤ v (y j) :=
  Finset.inf_le (Finset.mem_univ j)

theorem exists_tuple_min {J : Type*} [Fintype J] (v : AddValuation K (WithTop ℤ))
    (y : J → K) (hy : ∃ j, y j ≠ 0) :
    ∃ j, y j ≠ 0 ∧ tupleVal v y = v (y j) := by
  classical
  obtain ⟨j0, hj0⟩ := hy
  obtain ⟨j, _, hj⟩ := Finset.exists_min_image Finset.univ (fun j => v (y j))
    ⟨j0, Finset.mem_univ j0⟩
  have hval : tupleVal v y = v (y j) := le_antisymm (tupleVal_le v y j)
    (Finset.le_inf (fun i hi => hj i hi))
  have hn : y j ≠ 0 := by
    intro hzero
    have h := hj j0 (Finset.mem_univ j0)
    rw [hzero, v.map_zero, top_le_iff] at h
    exact hj0 (v.top_iff.mp h)
  exact ⟨j, hn, hval⟩

theorem tupleOrder_coe {J : Type*} [Fintype J] (v : AddValuation K (WithTop ℤ))
    (y : J → K) (hy : ∃ j, y j ≠ 0) :
    ((tupleOrder v y : ℤ) : WithTop ℤ) = tupleVal v y := by
  obtain ⟨j, hj, he⟩ := exists_tuple_min v y hy
  unfold tupleOrder
  rw [he]
  exact intOrder_coe v hj

end LocalValuation
section Jets
variable {K : Type*} [Field K] {p n d : ℕ} [ExpChar K p]
variable (B : Module.Basis (Box d (p^n)) (powerField K p n) K)
variable (t : Fin d → K)
variable {J : Type*} [Fintype J]
variable [o : LinearOrder (Box d (p^n))]

/-- The exact local input required from geometry: for integral x, the
order of a jet decreases by at most c times its total degree. -/
def IntegralJetBound (v : AddValuation K (WithTop ℤ)) (c : ℤ) : Prop :=
  ∀ x : K, 0 ≤ v x → ∀ a : Box d (p^n),
    ((-c * (weight a : ℤ) : ℤ) : WithTop ℤ) ≤ v (jet (powerField K p n) B t x a)

/-- Local Wronskian estimate, including singular minors. Normalize by a
minimum-order tuple coordinate instead of choosing a uniformizer. -/
theorem wronskian_local_bound
    (horder : ∀ i j, @LT.lt _ o.toLT i j → weight i ≤ weight j)
    (hB : ∀ b, B b = ∏ i, t i ^ (b i).val)
    (v : AddValuation K (WithTop ℤ)) (c : ℤ) (hlocal : IntegralJetBound B t v c)
    (y : J → K) (hy : ∃ j, y j ≠ 0) (f : wronskianRows B t y → J) :
    ((((wronskianRows B t y).card : ℤ) * tupleOrder v y -
      c * (wronskianWeight B t y : ℤ) : ℤ) : WithTop ℤ) ≤ v (wronskian B t y f) := by
  obtain ⟨j, hj, hmin⟩ := exists_tuple_min v y hy
  let x := (y j)⁻¹
  have hx : x ≠ 0 := inv_ne_zero hj
  have hm : intOrder v (y j) = tupleOrder v y := by simp [tupleOrder, intOrder, hmin]
  have hxord : intOrder v x = -tupleOrder v y := by rw [show x = (y j)⁻¹ from rfl, intOrder_inv v hj, hm]
  have hint (k : J) : 0 ≤ v (x * y k) := by
    rw [v.map_mul, ← intOrder_coe v hx, hxord]
    have hk := tupleVal_le v y k
    rw [← tupleOrder_coe v y hy] at hk
    calc
      (0 : WithTop ℤ) = ((-(tupleOrder v y) : ℤ) : WithTop ℤ) +
          ((tupleOrder v y : ℤ) : WithTop ℤ) := by rw [← WithTop.coe_add]; simp
      _ ≤ _ := add_le_add (le_refl _) hk
  let A : Matrix (wronskianRows B t y) (wronskianRows B t y) K :=
    (jetMatrix (powerField K p n) B t (fun j => x*y j)).submatrix Subtype.val f
  have hA := val_det_row_bound v A (fun i => -c * (weight (i : Box d (p^n)) : ℤ))
    (fun i k => hlocal _ (hint (f k)) i)
  have hsum : (∑ i : wronskianRows B t y, -c * (weight (i : Box d (p^n)) : ℤ)) =
      -c * (wronskianWeight B t y : ℤ) := by
    rw [← Finset.mul_sum]
    congr 1
    rw [wronskianWeight, Nat.cast_sum]
    exact Finset.sum_coe_sort (wronskianRows B t y) (fun a => (weight a : ℤ))
  rw [hsum] at hA
  have hscale : A.det = x ^ (wronskianRows B t y).card * wronskian B t y f :=
    wronskian_scale B t horder hB x y f
  by_cases hW : wronskian B t y f = 0
  · rw [hW, v.map_zero]
    exact le_top
  have hscaled : A.det ≠ 0 := by rw [hscale]; exact mul_ne_zero (pow_ne_zero _ hx) hW
  rw [← intOrder_coe v hscaled, WithTop.coe_le_coe, hscale,
    intOrder_mul v (pow_ne_zero _ hx) hW, intOrder_pow, hxord] at hA
  rw [← intOrder_coe v hW, WithTop.coe_le_coe]
  linarith

/-- An integer version when the minor is nonzero, used for heights. -/
theorem wronskian_local_bound_int
    (horder : ∀ i j, @LT.lt _ o.toLT i j → weight i ≤ weight j)
    (hB : ∀ b, B b = ∏ i, t i ^ (b i).val)
    (v : AddValuation K (WithTop ℤ)) (c : ℤ) (hlocal : IntegralJetBound B t v c)
    (y : J → K) (hy : ∃ j, y j ≠ 0) (f : wronskianRows B t y → J)
    (hf : wronskian B t y f ≠ 0) :
    ((wronskianRows B t y).card : ℤ) * tupleOrder v y -
      c * (wronskianWeight B t y : ℤ) ≤ intOrder v (wronskian B t y f) := by
  have h := wronskian_local_bound B t horder hB v c hlocal y hy f
  rwa [← intOrder_coe v hf, WithTop.coe_le_coe] at h

end Jets
section GlobalHeight
variable {K : Type*} [Field K] {V : Type*}

/-- An arbitrary (possibly infinite) set of places equipped with integral
additive valuations and weights, finite support and the product formula.
These are exactly the global inputs needed for the height argument. -/
structure HeightSystem (K V : Type*) [Field K] where
  val : V → AddValuation K (WithTop ℤ)
  degree : V → ℤ
  degree_nonneg : ∀ v, 0 ≤ degree v
  finite_order : ∀ x : K, Function.HasFiniteSupport (fun v => intOrder (val v) x)
  product_formula : ∀ x : K, x ≠ 0 → ∑ᶠ v, degree v * intOrder (val v) x = 0

namespace HeightSystem
variable (H : HeightSystem K V)

def height (x : K) : ℤ :=
  ∑ᶠ v, H.degree v * poleOrder (H.val v) x

def tupleHeight {J : Type*} [Fintype J] (y : J → K) : ℤ :=
  -(∑ᶠ v, H.degree v * tupleOrder (H.val v) y)

def defect (c : V → ℤ) : ℤ := ∑ᶠ v, H.degree v * c v

theorem finite_weighted_order (x : K) :
    Function.HasFiniteSupport (fun v => H.degree v * intOrder (H.val v) x) :=
  Function.HasFiniteSupport.mul_right H.degree (H.finite_order x)

theorem finite_weighted_pole (x : K) :
    Function.HasFiniteSupport (fun v => H.degree v * poleOrder (H.val v) x) := by
  apply (H.finite_order x).subset
  intro v hv
  simp only [Function.mem_support] at hv ⊢
  intro hz
  apply hv
  simp [poleOrder, hz]

theorem finite_tupleOrder {J : Type*} [Fintype J] (y : J → K) (hy : ∃ j, y j ≠ 0) :
    Function.HasFiniteSupport (fun v => tupleOrder (H.val v) y) := by
  classical
  apply (Set.finite_univ.biUnion (fun j (_ : j ∈ (Set.univ : Set J)) =>
    H.finite_order (y j))).subset
  intro v hv
  obtain ⟨j, hj, he⟩ := exists_tuple_min (H.val v) y hy
  apply Set.mem_iUnion₂.mpr
  refine ⟨j, Set.mem_univ j, ?_⟩
  simpa [tupleOrder, he, intOrder] using hv

theorem finite_weighted_tuple {J : Type*} [Fintype J] (y : J → K) (hy : ∃ j, y j ≠ 0) :
    Function.HasFiniteSupport (fun v => H.degree v * tupleOrder (H.val v) y) :=
  Function.HasFiniteSupport.mul_right H.degree (H.finite_tupleOrder y hy)

@[simp] theorem height_zero : H.height 0 = 0 := by simp [height]
@[simp] theorem height_one : H.height 1 = 0 := by simp [height]

theorem height_nonneg (x : K) : 0 ≤ H.height x :=
  finsum_nonneg (fun v => mul_nonneg (H.degree_nonneg v) (le_max_left _ _))

theorem defect_nonneg (c : V → ℤ) (hc : ∀ v, 0 ≤ c v) : 0 ≤ H.defect c :=
  finsum_nonneg (fun v => mul_nonneg (H.degree_nonneg v) (hc v))

theorem tupleHeight_nonneg {J : Type*} [Fintype J] (y : J → K) (hy : ∃ j, y j ≠ 0) :
    0 ≤ H.tupleHeight y := by
  obtain ⟨j, hj⟩ := hy
  have h := finsum_le_finsum (H.finite_weighted_tuple y ⟨j, hj⟩)
    (H.finite_weighted_order (y j)) (fun v => by
      have hv := tupleVal_le (H.val v) y j
      rw [← tupleOrder_coe _ _ ⟨j, hj⟩, ← intOrder_coe _ hj, WithTop.coe_le_coe] at hv
      exact mul_le_mul_of_nonneg_left hv (H.degree_nonneg v))
  rw [H.product_formula _ hj] at h
  exact neg_nonneg.mpr h

theorem height_neg (x : K) : H.height (-x) = H.height x := by
  apply finsum_congr
  intro v
  simp [poleOrder, intOrder]

theorem height_pow (x : K) (n : ℕ) : H.height (x^n) = (n : ℤ) * H.height x := by
  unfold height
  rw [mul_finsum]
  apply finsum_congr
  intro v
  rw [poleOrder_pow]
  ring

/-- Global pole bound for a ratio. We use genuine valuations and sum over
all places, not just a fixed finite list. The product formula is applied
to the nonzero denominator. The numerator may vanish. -/
theorem height_ratio_le {J : Type*} [Fintype J]
    (y : J → K) (hy : ∃ j, y j ≠ 0)
    (c : V → ℤ) (hc : ∀ v, 0 ≤ c v) (hcfin : Function.HasFiniteSupport c)
    (r s : ℕ) (a b : K) (hb : b ≠ 0)
    (haord : ∀ v, a ≠ 0 → (r : ℤ) * tupleOrder (H.val v) y - (s : ℤ) * c v ≤ intOrder (H.val v) a)
    (hbord : ∀ v, (r : ℤ) * tupleOrder (H.val v) y - (s : ℤ) * c v ≤ intOrder (H.val v) b) :
    H.height (a/b) ≤ (r : ℤ) * H.tupleHeight y + (s : ℤ) * H.defect c := by
  by_cases ha : a = 0
  · subst a
    simp only [zero_div, height_zero]
    exact add_nonneg (mul_nonneg (Int.natCast_nonneg r) (H.tupleHeight_nonneg y hy))
      (mul_nonneg (Int.natCast_nonneg s) (H.defect_nonneg c hc))
  let A : V → ℤ := fun v => H.degree v * intOrder (H.val v) b
  let M : V → ℤ := fun v => H.degree v * tupleOrder (H.val v) y
  let C : V → ℤ := fun v => H.degree v * c v
  have hA : Function.HasFiniteSupport A := H.finite_weighted_order b
  have hM : Function.HasFiniteSupport M := H.finite_weighted_tuple y hy
  have hC : Function.HasFiniteSupport C := Function.HasFiniteSupport.mul_right H.degree hcfin
  have hM' : Function.HasFiniteSupport (fun v => (r : ℤ) * M v) :=
    Function.HasFiniteSupport.mul_right (fun _ => (r : ℤ)) hM
  have hC' : Function.HasFiniteSupport (fun v => (s : ℤ) * C v) :=
    Function.HasFiniteSupport.mul_right (fun _ => (s : ℤ)) hC
  have hfin : Function.HasFiniteSupport (fun v => A v - (r : ℤ) * M v + (s : ℤ) * C v) :=
    (hA.sub hM').add hC'
  have hp : H.height (a/b) ≤ ∑ᶠ v, (A v - (r : ℤ) * M v + (s : ℤ) * C v) := by
    apply finsum_le_finsum (H.finite_weighted_pole (a/b)) hfin
    intro v
    have hbound : poleOrder (H.val v) (a/b) ≤ intOrder (H.val v) b -
        ((r : ℤ) * tupleOrder (H.val v) y - (s : ℤ) * c v) := by
      unfold poleOrder
      rw [intOrder_div _ ha hb]
      apply max_le
      · linarith [hbord v]
      · linarith [haord v ha]
    have hh := mul_le_mul_of_nonneg_left hbound (H.degree_nonneg v)
    dsimp [A, M, C]
    nlinarith only [hh]
  rw [finsum_add_distrib (f := fun v => A v - (r : ℤ) * M v) (g := fun v => (s : ℤ)*C v) (hA.sub hM') hC',
    finsum_sub_distrib hA hM', ← mul_finsum M, ← mul_finsum C] at hp
  have hprod : (∑ᶠ v, A v) = 0 := H.product_formula b hb
  rw [hprod] at hp
  unfold tupleHeight defect
  change H.height (a/b) ≤ (r : ℤ) * -(∑ᶠ v, M v) + (s : ℤ) * ∑ᶠ v, C v
  linarith

end HeightSystem
end GlobalHeight
end FrobeniusSubspace

#print axioms FrobeniusSubspace.HeightSystem.height_ratio_le
#print axioms FrobeniusSubspace.HeightSystem.height_pow
#print axioms FrobeniusSubspace.wronskian_local_bound
#print axioms FrobeniusSubspace.wronskian_local_bound_int
#print axioms FrobeniusSubspace.val_det_row_bound
#print axioms FrobeniusSubspace.exists_tuple_min
