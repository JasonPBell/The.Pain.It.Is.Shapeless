module

public import FrobeniusRectangles

@[expose] public section


/-! # Height estimates for bivariate polynomial ratios

The coefficient losses depend only on the polynomial, not on the
specialization point. The degree in each variable enters separately.
-/
noncomputable section
open scoped BigOperators
open Function Set MvPolynomial
namespace FrobeniusSubspace

section PolynomialHeights
variable {K V : Type*} [Field K]

def polynomialLoss (P : MvPolynomial (Fin 2) K) (v : AddValuation K (WithTop ℤ)) : ℤ :=
  ∑ d ∈ P.support, poleOrder v (P.coeff d)

theorem poleOrder_nonneg' (v : AddValuation K (WithTop ℤ)) (x : K) :
    0 ≤ poleOrder v x := le_max_left _ _

theorem neg_poleOrder_le_intOrder (v : AddValuation K (WithTop ℤ)) (x : K) :
    -poleOrder v x ≤ intOrder v x := by
  unfold poleOrder
  linarith [le_max_right (0 : ℤ) (-intOrder v x)]

theorem polynomialLoss_nonneg (P : MvPolynomial (Fin 2) K) (v : AddValuation K (WithTop ℤ)) :
    0 ≤ polynomialLoss P v :=
  Finset.sum_nonneg fun _d _ => poleOrder_nonneg' v _

theorem polynomialLoss_single_le (P : MvPolynomial (Fin 2) K) (v : AddValuation K (WithTop ℤ))
    {d : Fin 2 →₀ ℕ} (hd : d ∈ P.support) :
    poleOrder v (P.coeff d) ≤ polynomialLoss P v :=
  Finset.single_le_sum (fun _d _ => poleOrder_nonneg' v _) hd

theorem mvEval_pair (P : MvPolynomial (Fin 2) K) (x y : K) :
    eval ![x,y] P = ∑ d ∈ P.support, P.coeff d * (x^(d 0) * y^(d 1)) := by
  conv_lhs => rw [P.as_sum]
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro d _
  rw [eval_monomial, Finsupp.prod_fintype _ _ (by intro i; simp), Fin.prod_univ_two]
  simp

theorem val_eval_bivariate_bound (v : AddValuation K (WithTop ℤ))
    (P : MvPolynomial (Fin 2) K) (x y : K) (m n : ℕ)
    (hm : P.degreeOf 0 ≤ m) (hn : P.degreeOf 1 ≤ n) :
    ((-(m : ℤ)*poleOrder v x - (n : ℤ)*poleOrder v y - polynomialLoss P v : ℤ) : WithTop ℤ) ≤
      v (eval ![x,y] P) := by
  rw [mvEval_pair]
  apply v.map_le_sum
  intro d hd
  by_cases ht : P.coeff d * (x^(d 0)*y^(d 1)) = 0
  · rw [ht,v.map_zero]
    exact le_top
  have ha : P.coeff d ≠ 0 := left_ne_zero_of_mul ht
  have hb : x^(d 0)*y^(d 1) ≠ 0 := right_ne_zero_of_mul ht
  have hx : x^(d 0) ≠ 0 := left_ne_zero_of_mul hb
  have hy : y^(d 1) ≠ 0 := right_ne_zero_of_mul hb
  rw [← intOrder_coe v ht, WithTop.coe_le_coe, intOrder_mul v ha hb,
    intOrder_mul v hx hy, intOrder_pow, intOrder_pow]
  have h0 : (d 0 : ℤ) ≤ m := by exact_mod_cast (monomial_le_degreeOf 0 hd).trans hm
  have h1 : (d 1 : ℤ) ≤ n := by exact_mod_cast (monomial_le_degreeOf 1 hd).trans hn
  have h2 := mul_le_mul_of_nonneg_right h0 (poleOrder_nonneg' v x)
  have h3 := mul_le_mul_of_nonneg_right h1 (poleOrder_nonneg' v y)
  have h4 := mul_le_mul_of_nonneg_left (neg_poleOrder_le_intOrder v x) (show 0 ≤ (d 0 : ℤ) by positivity)
  have h5 := mul_le_mul_of_nonneg_left (neg_poleOrder_le_intOrder v y) (show 0 ≤ (d 1 : ℤ) by positivity)
  linarith [polynomialLoss_single_le P v hd,neg_poleOrder_le_intOrder v (P.coeff d)]

namespace HeightSystem
variable (H : HeightSystem K V)

theorem finite_pole (x : K) : Function.HasFiniteSupport (fun v => poleOrder (H.val v) x) := by
  apply (H.finite_order x).subset
  intro v hv
  simp only [Function.mem_support] at hv ⊢
  intro hz
  apply hv
  simp [poleOrder,hz]

theorem finite_polynomialLoss (P : MvPolynomial (Fin 2) K) :
    Function.HasFiniteSupport (fun v => polynomialLoss P (H.val v)) :=
  Function.HasFiniteSupport.sum (fun d => H.finite_pole (P.coeff d)) P.support

/-- Additive height cost of polynomial coefficients. -/
def polynomialCost (A B : MvPolynomial (Fin 2) K) : ℤ :=
  H.defect (fun v => polynomialLoss A (H.val v) + polynomialLoss B (H.val v))

/-- A ratio of two polynomials of the same rectangular degree bound
has height at most the two input heights, weighted by the side lengths,
plus a fixed coefficient cost. -/
theorem height_bivariate_ratio_le (A B : MvPolynomial (Fin 2) K)
    (m n : ℕ) (hA : A ∈ rectPoly K m n) (hB : B ∈ rectPoly K m n)
    (x y : K) (hne : eval ![x,y] B ≠ 0) :
    H.height (eval ![x,y] A / eval ![x,y] B) ≤
      (m : ℤ)*H.height x + (n : ℤ)*H.height y + H.polynomialCost A B := by
  let a := eval ![x,y] A
  let b := eval ![x,y] B
  let c₁ : V → ℤ := fun v => (m : ℤ)*poleOrder (H.val v) x
  let c₂ : V → ℤ := fun v => (n : ℤ)*poleOrder (H.val v) y
  let c₃ : V → ℤ := fun v => polynomialLoss A (H.val v) + polynomialLoss B (H.val v)
  let c : V → ℤ := fun v => c₁ v + c₂ v + c₃ v
  have hc₁ : Function.HasFiniteSupport c₁ :=
    Function.HasFiniteSupport.mul_right (fun _ => (m : ℤ)) (H.finite_pole x)
  have hc₂ : Function.HasFiniteSupport c₂ :=
    Function.HasFiniteSupport.mul_right (fun _ => (n : ℤ)) (H.finite_pole y)
  have hc₃ : Function.HasFiniteSupport c₃ :=
    (H.finite_polynomialLoss A).add (H.finite_polynomialLoss B)
  have hc : Function.HasFiniteSupport c := (hc₁.add hc₂).add hc₃
  have hcn : ∀ v, 0 ≤ c v := by
    intro v
    dsimp [c,c₁,c₂,c₃]
    exact add_nonneg (add_nonneg (mul_nonneg (by positivity) (poleOrder_nonneg' _ _))
      (mul_nonneg (by positivity) (poleOrder_nonneg' _ _)))
      (add_nonneg (polynomialLoss_nonneg A _) (polynomialLoss_nonneg B _))
  obtain ⟨hA0,hA1⟩ := (rectPoly_mem_iff K _ _ _).mp hA
  obtain ⟨hB0,hB1⟩ := (rectPoly_mem_iff K _ _ _).mp hB
  have haord : ∀ v, a ≠ 0 → -c v ≤ intOrder (H.val v) a := by
    intro v ha
    have h := val_eval_bivariate_bound (H.val v) A x y m n hA0 hA1
    change _ ≤ H.val v a at h
    rw [← intOrder_coe _ ha, WithTop.coe_le_coe] at h
    dsimp [c,c₁,c₂,c₃]
    linarith [polynomialLoss_nonneg B (H.val v)]
  have hbord : ∀ v, -c v ≤ intOrder (H.val v) b := by
    intro v
    have h := val_eval_bivariate_bound (H.val v) B x y m n hB0 hB1
    change _ ≤ H.val v b at h
    rw [← intOrder_coe _ hne, WithTop.coe_le_coe] at h
    dsimp [c,c₁,c₂,c₃]
    linarith [polynomialLoss_nonneg A (H.val v)]
  have hh := H.height_ratio_le (fun _ : Unit => (1 : K)) ⟨(),one_ne_zero⟩ c hcn hc 0 1 a b hne
    (by simpa using haord) (by simpa using hbord)
  simp only [Nat.cast_zero, Nat.cast_one, zero_mul, one_mul, zero_add] at hh
  have hg₁ := Function.HasFiniteSupport.mul_right H.degree hc₁
  have hg₂ := Function.HasFiniteSupport.mul_right H.degree hc₂
  have hg₃ := Function.HasFiniteSupport.mul_right H.degree hc₃
  have hdef : H.defect c = (m : ℤ)*H.height x + (n : ℤ)*H.height y + H.polynomialCost A B := by
    have hh₀ : (fun v => H.degree v * c v) =
        (H.degree*c₁ + H.degree*c₂) + H.degree*c₃ := by
      funext v
      simp [c,mul_add]
    unfold polynomialCost HeightSystem.defect HeightSystem.height
    rw [hh₀]
    calc
      _ = ((∑ᶠ v, H.degree v * c₁ v) + (∑ᶠ v, H.degree v * c₂ v)) +
          (∑ᶠ v, H.degree v * c₃ v) := by
        calc
          _ = (∑ᶠ v, (H.degree*c₁ + H.degree*c₂) v) + (∑ᶠ v, H.degree v*c₃ v) :=
            finsum_add_distrib (hg₁.add hg₂) hg₃
          _ = _ := by
            congr 1
            exact finsum_add_distrib hg₁ hg₂
      _ = _ := by
        rw [mul_finsum, mul_finsum]
        congr 2 <;> apply finsum_congr <;> intro v <;> simp [c₁,c₂] <;> ring
  exact hh.trans_eq hdef

end HeightSystem
end PolynomialHeights
end FrobeniusSubspace

#print axioms FrobeniusSubspace.HeightSystem.height_bivariate_ratio_le
