module

public import FrobeniusDescent
public import Mathlib.RingTheory.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.NoZeroDivisors

@[expose] public section


/-! # Rectangular polynomial spaces and a low-strip identity

The elementary height comparison uses only a bivariate relation P of
bidegree (s,r). The space of low and high strips of a large rectangle
meets the subspace of multiples of P as soon as r(m+1)>s*n.
-/
noncomputable section
open scoped BigOperators
open Function Set MvPolynomial
namespace FrobeniusSubspace

section Rectangles
variable (K : Type*) [Field K]

/-- Exponent of the two-variable monomial X^i Y^j. -/
def pairExponent (i j : ℕ) : Fin 2 →₀ ℕ :=
  Finsupp.single 0 i + Finsupp.single 1 j

@[simp] theorem pairExponent_zero (i j : ℕ) : pairExponent i j 0 = i := by
  simp [pairExponent]

@[simp] theorem pairExponent_one (i j : ℕ) : pairExponent i j 1 = j := by
  simp [pairExponent]

theorem pairExponent_eq (d : Fin 2 →₀ ℕ) : pairExponent (d 0) (d 1) = d := by
  ext i
  fin_cases i <;> simp

def rectMonomial (i j : ℕ) : MvPolynomial (Fin 2) K :=
  monomial (pairExponent i j) 1

def rectPoly (m n : ℕ) : Submodule K (MvPolynomial (Fin 2) K) :=
  Submodule.span K (Set.range fun ij : Fin (m+1) × Fin (n+1) =>
    rectMonomial K ij.1.val ij.2.val)

instance rectPoly_finite (m n : ℕ) : Module.Finite K (rectPoly K m n) :=
  Module.Finite.span_of_finite K (Set.finite_range _)

theorem rectMonomial_independent {I : Type*} (i j : I → ℕ)
    (hinj : Injective fun k => (i k,j k)) :
    LinearIndependent K (fun k => rectMonomial K (i k) (j k)) := by
  have he : Injective (fun k => pairExponent (i k) (j k)) := by
    intro a b h
    apply hinj
    exact Prod.ext (by simpa using congrArg (fun d : Fin 2 →₀ ℕ => d 0) h)
      (by simpa using congrArg (fun d : Fin 2 →₀ ℕ => d 1) h)
  exact (MvPolynomial.basisMonomials (Fin 2) K).linearIndependent.comp _ he

theorem rectPoly_finrank (m n : ℕ) :
    Module.finrank K (rectPoly K m n) = (m+1)*(n+1) := by
  unfold rectPoly
  rw [finrank_span_eq_card (rectMonomial_independent K (fun ij : Fin (m+1) × Fin (n+1) => ij.1.val)
    (fun ij => ij.2.val) (by
      intro a b h
      exact Prod.ext (Fin.ext (congrArg Prod.fst h)) (Fin.ext (congrArg Prod.snd h))))]
  simp

theorem rectPoly_mem_iff (m n : ℕ) (P : MvPolynomial (Fin 2) K) :
    P ∈ rectPoly K m n ↔ P.degreeOf 0 ≤ m ∧ P.degreeOf 1 ≤ n := by
  classical
  constructor
  · intro h
    unfold rectPoly at h
    induction h using Submodule.span_induction with
    | mem P h =>
      obtain ⟨⟨i,j⟩,rfl⟩ := h
      simp only [rectMonomial, MvPolynomial.degreeOf_monomial_eq _ _ one_ne_zero,
        pairExponent_zero, pairExponent_one]
      exact ⟨by omega,by omega⟩
    | zero => simp
    | add P Q _ _ hP hQ =>
      exact ⟨(MvPolynomial.degreeOf_add_le _ _ _).trans (max_le hP.1 hQ.1),
        (MvPolynomial.degreeOf_add_le _ _ _).trans (max_le hP.2 hQ.2)⟩
    | smul a P _ hP =>
      rw [Algebra.smul_def, MvPolynomial.algebraMap_eq]
      exact ⟨(degreeOf_C_mul_le P 0 a).trans hP.1,
        (degreeOf_C_mul_le P 1 a).trans hP.2⟩
  · rintro ⟨hm,hn⟩
    rw [P.as_sum]
    apply Submodule.sum_mem
    intro d hd
    have h0 := (monomial_le_degreeOf 0 hd).trans hm
    have h1 := (monomial_le_degreeOf 1 hd).trans hn
    have hmem : rectMonomial K (d 0) (d 1) ∈ rectPoly K m n :=
      Submodule.subset_span ⟨(⟨d 0,by omega⟩,⟨d 1,by omega⟩),rfl⟩
    have hs := (rectPoly K m n).smul_mem (P.coeff d) hmem
    simpa [rectMonomial, pairExponent_eq, MvPolynomial.smul_monomial] using hs

/-- The bottom and top r rows of a rectangle, separated by n. -/
def stripMonomial (m r n : ℕ) (ij : (Fin (m+1) × Fin r) × Bool) :
    MvPolynomial (Fin 2) K :=
  rectMonomial K ij.1.1.val (ij.1.2.val + if ij.2 then n else 0)

def stripPoly (m r n : ℕ) : Submodule K (MvPolynomial (Fin 2) K) :=
  Submodule.span K (Set.range (stripMonomial K m r n))

instance stripPoly_finite (m r n : ℕ) : Module.Finite K (stripPoly K m r n) :=
  Module.Finite.span_of_finite K (Set.finite_range _)

theorem stripPoly_finrank (m r n : ℕ) (h : r ≤ n) :
    Module.finrank K (stripPoly K m r n) = 2*(m+1)*r := by
  unfold stripPoly stripMonomial
  rw [finrank_span_eq_card (rectMonomial_independent K
    (fun ij : (Fin (m+1) × Fin r) × Bool => ij.1.1.val)
    (fun ij => ij.1.2.val + if ij.2 then n else 0) (by
      rintro ⟨⟨i,j⟩,a⟩ ⟨⟨k,l⟩,b⟩ he
      have hi : i = k := Fin.ext (congrArg Prod.fst he)
      have hj := congrArg Prod.snd he
      have hjlt := j.isLt
      have hllt := l.isLt
      subst k
      cases a <;> cases b <;> simp at hj ⊢ <;> omega))]
  simp
  ring

theorem rectMonomial_shift (i j n : ℕ) :
    rectMonomial K i (j+n) = X (1 : Fin 2)^n * rectMonomial K i j := by
  rw [rectMonomial, rectMonomial, X_pow_eq_monomial, monomial_mul_monomial, one_mul]
  apply congrArg (fun d => monomial d (1 : K))
  ext k
  fin_cases k
  · simp
  · simp [Nat.add_comm]

theorem stripPoly_le_rect (m r n : ℕ) :
    stripPoly K m r n ≤ rectPoly K m (n+r-1) := by
  apply Submodule.span_le.mpr
  rintro P ⟨⟨⟨i,j⟩,b⟩,rfl⟩
  apply (rectPoly_mem_iff K _ _ _).mpr
  simp only [stripMonomial, rectMonomial, degreeOf_monomial_eq _ _ one_ne_zero,
    pairExponent_zero, pairExponent_one]
  have hi := i.isLt
  have hj := j.isLt
  cases b <;> simp <;> omega

theorem stripPoly_le_split (m r n : ℕ) :
    stripPoly K m r n ≤ rectPoly K m (r-1) ⊔
      (rectPoly K m (r-1)).map (LinearMap.mulLeft K (X (1 : Fin 2)^n)) := by
  apply Submodule.span_le.mpr
  rintro P ⟨⟨⟨i,j⟩,b⟩,rfl⟩
  have hmem : rectMonomial K i.val j.val ∈ rectPoly K m (r-1) := by
    apply (rectPoly_mem_iff K _ _ _).mpr
    simp only [rectMonomial, degreeOf_monomial_eq _ _ one_ne_zero,
      pairExponent_zero, pairExponent_one]
    exact ⟨by omega,by omega⟩
  cases b
  · apply (le_sup_left : rectPoly K m (r-1) ≤ _)
    simpa [stripMonomial] using hmem
  · apply (le_sup_right : (rectPoly K m (r-1)).map (LinearMap.mulLeft K (X (1 : Fin 2)^n)) ≤ _)
    refine Submodule.mem_map.mpr ⟨_,hmem,?_⟩
    simp only [LinearMap.mulLeft_apply, stripMonomial, ite_true]
    exact (rectMonomial_shift K _ _ _).symm

/-- Multiplication by a nonzero polynomial preserves the dimension. -/
theorem rectPoly_mul_finrank (m n : ℕ) (P : MvPolynomial (Fin 2) K) (hP : P ≠ 0) :
    Module.finrank K ((rectPoly K m n).map (LinearMap.mulLeft K P)) = (m+1)*(n+1) := by
  let f : rectPoly K m n →ₗ[K] MvPolynomial (Fin 2) K :=
    (LinearMap.mulLeft K P).comp (rectPoly K m n).subtype
  have hf : Injective f := by
    intro a b h
    apply Subtype.ext
    exact mul_left_cancel₀ hP h
  have he : LinearMap.range f = (rectPoly K m n).map (LinearMap.mulLeft K P) := by
    simp [f, LinearMap.range_comp]
  rw [← he, LinearMap.finrank_range_of_inj hf, rectPoly_finrank]

/-- The dimension-count identity. Both A and B have y-degree below r
and x-degree at most m. Their combination A+Y^n B is divisible by P,
and B is a nonzero polynomial. This is the only auxiliary identity
needed to bound heights with the optimal ratio of partial degrees. -/
theorem exists_low_strip_identity (P : MvPolynomial (Fin 2) K) (hP : P ≠ 0)
    (s r m n : ℕ) (hr : 0 < r) (hs : P.degreeOf 0 ≤ s) (hdeg : P.degreeOf 1 = r)
    (hm : s ≤ m) (hn : r ≤ n) (hgap : s*n < (m+1)*r) :
    ∃ A B C : MvPolynomial (Fin 2) K,
      A ∈ rectPoly K m (r-1) ∧ B ∈ rectPoly K m (r-1) ∧ B ≠ 0 ∧
        A + X (1 : Fin 2)^n * B = P*C := by
  let U := stripPoly K m r n
  let W := (rectPoly K (m-s) (n-1)).map (LinearMap.mulLeft K P)
  let R := rectPoly K m (n+r-1)
  have hUR : U ≤ R := stripPoly_le_rect K m r n
  have hWR : W ≤ R := by
    intro z hz
    obtain ⟨C,hC,rfl⟩ := Submodule.mem_map.mp hz
    obtain ⟨hC0,hC1⟩ := (rectPoly_mem_iff K _ _ _).mp hC
    apply (rectPoly_mem_iff K _ _ _).mpr
    change (P*C).degreeOf 0 ≤ m ∧ (P*C).degreeOf 1 ≤ n+r-1
    exact ⟨(degreeOf_mul_le _ _ _).trans (by omega),
      (degreeOf_mul_le _ _ _).trans (by omega)⟩
  have hdimU : Module.finrank K U = 2*(m+1)*r := stripPoly_finrank K m r n hn
  have hdimW : Module.finrank K W = (m-s+1)*n := by
    have he := rectPoly_mul_finrank K (m-s) (n-1) P hP
    have hnn : n-1+1=n := by omega
    simpa [W,hnn] using he
  have hdimR : Module.finrank K R = (m+1)*(n+r) := by
    have he := rectPoly_finrank K m (n+r-1)
    have hh : n+r-1+1=n+r := by omega
    simpa [R,hh] using he
  have hsup := Submodule.finrank_mono (sup_le hUR hWR)
  have hdim := Submodule.finrank_sup_add_finrank_inf_eq U W
  have hpos : 0 < Module.finrank K ↥(U ⊓ W) := by
    have hmn : m-s+1+s=m+1 := by omega
    have hh := congrArg (fun k : ℕ => k*n) hmn
    simp only [Nat.add_mul] at hh
    rw [hdimU,hdimW] at hdim
    rw [hdimR] at hsup
    nlinarith
  have hne : U ⊓ W ≠ ⊥ := by
    intro he
    rw [he,finrank_bot] at hpos
    omega
  obtain ⟨z,hz,hzne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  obtain ⟨A,hA,D,hD,hAD⟩ := Submodule.mem_sup.mp (stripPoly_le_split K m r n hz.1)
  obtain ⟨B,hB,hBD⟩ := Submodule.mem_map.mp hD
  obtain ⟨C,hC,hCz⟩ := Submodule.mem_map.mp hz.2
  have he : A + X (1 : Fin 2)^n * B = P*C := by
    change X (1 : Fin 2)^n * B = D at hBD
    change P*C=z at hCz
    rw [hBD,hAD,hCz]
  refine ⟨A,B,C,hA,hB,?_,he⟩
  intro hzero
  have hCne : C ≠ 0 := by
    intro hc
    apply hzne
    rw [← hCz,hc]
    simp
  have hdegA := ((rectPoly_mem_iff K _ _ _).mp hA).2
  rw [hzero,mul_zero,add_zero] at he
  rw [he, degreeOf_mul_eq hP hCne,hdeg] at hdegA
  omega

end Rectangles
end FrobeniusSubspace

#print axioms FrobeniusSubspace.exists_low_strip_identity
