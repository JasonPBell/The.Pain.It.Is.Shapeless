module

public import FrobeniusCore
public import Mathlib.RingTheory.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Coeff
public import Mathlib.LinearAlgebra.Basis.Bilinear

@[expose] public section


/-!
# Truncated Taylor product rule

We work on the finite multi-index box. Products of basis monomials can
wrap across an exponent Q, but the resulting Q-th powers lie in the
coefficient field. The identity (X+t)^Q = X^Q+t^Q shows that this reduction
preserves all Taylor coefficients of order less than Q.
-/
noncomputable section
open scoped BigOperators Matrix
open Function Set
namespace FrobeniusSubspace

section Taylor
variable {K : Type*} [Field K]

/-- The ordinary polynomial Taylor coefficient of a power of X+t. -/
def uniJet (t : K) (b a : ℕ) : K :=
  ((Polynomial.X + Polynomial.C t)^b).coeff a

theorem uniJet_formula (t : K) (b a : ℕ) :
    uniJet t b a = (b.choose a : K) * t^(b-a) := by
  rw [uniJet, Polynomial.coeff_X_add_C_pow, mul_comm]

theorem monomialJets_eq_uniJet {d Q : ℕ} (t : Fin d → K) (a b : Box d Q) :
    monomialJets t a b = ∏ i, uniJet (t i) (b i).val (a i).val := by
  simp [monomialJets, uniJet_formula]

/-- A coefficient of degree less than Q sees only the constant part of
the Frobenius power (X+t)^Q. -/
theorem uniJet_add_power {p n : ℕ} [ExpChar K p] (t : K) (b a : ℕ)
    (ha : a < p^n) :
    uniJet t (p^n+b) a = t^(p^n) * uniJet t b a := by
  unfold uniJet
  rw [pow_add, add_pow_expChar_pow (Polynomial.X : Polynomial K) (Polynomial.C t) p n]
  rw [← Polynomial.C_pow, add_mul, Polynomial.coeff_add, Polynomial.coeff_X_pow_mul',
    ite_eq_right (not_le_of_gt ha), Polynomial.coeff_C_mul, zero_add]

/-- The sum index is reduced modulo Q in each coordinate. Since both
summands are in the box, there can be at most one carry. -/
def boxAddReduced {d Q : ℕ} (b c : Box d Q) : Box d Q :=
  fun i => ⟨if Q ≤ (b i).val + (c i).val then
      (b i).val + (c i).val - Q else (b i).val + (c i).val, by
    have hb := (b i).isLt
    have hc := (c i).isLt
    split <;> omega⟩

def boxSub {d Q : ℕ} (a b : Box d Q) : Box d Q :=
  fun i => ⟨(a i).val - (b i).val, (Nat.sub_le ..).trans_lt (a i).isLt⟩

def componentLE {d Q : ℕ} (b a : Box d Q) : Prop :=
  ∀ i, (b i).val ≤ (a i).val

instance {d Q : ℕ} (b a : Box d Q) : Decidable (componentLE b a) :=
  Fintype.decidableForallFintype

/-- The carry factor in the product of two monomials. -/
def carryFactor {d Q : ℕ} (t : Fin d → K) (b c : Box d Q) : K :=
  ∏ i, if Q ≤ (b i).val+(c i).val then t i ^ Q else 1

theorem carryFactor_mem {p n d : ℕ} [ExpChar K p] (t : Fin d → K)
    (b c : Box d (p^n)) : carryFactor t b c ∈ powerField K p n := by
  apply (powerField K p n).prod_mem
  intro i _
  split
  · exact mem_powerField.mpr ⟨t i, rfl⟩
  · exact (powerField K p n).one_mem

theorem carry_monomial {d Q : ℕ} (t : Fin d → K) (b c : Box d Q) :
    (∏ i, t i ^ (b i).val) * (∏ i, t i ^ (c i).val) =
      carryFactor t b c * ∏ i, t i ^ ((boxAddReduced b c) i).val := by
  rw [carryFactor, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  rw [← pow_add]
  by_cases h : Q ≤ (b i).val+(c i).val
  · simp only [boxAddReduced, h, ite_eq_left, ← pow_add]
    congr 1
    omega
  · simp [boxAddReduced, h]

theorem carry_coeff {p n d : ℕ} [ExpChar K p] (t : Fin d → K)
    (a b c : Box d (p^n)) :
    (∏ i, uniJet (t i) ((b i).val+(c i).val) (a i).val) =
      carryFactor t b c * monomialJets t a (boxAddReduced b c) := by
  rw [monomialJets_eq_uniJet, carryFactor, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  by_cases h : p^n ≤ (b i).val+(c i).val
  · simp only [boxAddReduced, h, ite_eq_left]
    have hsum : (b i).val + (c i).val = p^n + ((b i).val+(c i).val-p^n) := by omega
    rw [hsum, uniJet_add_power _ _ _ (a i).isLt]
    congr 2
    omega
  · simp [boxAddReduced, h]

variable {p n d : ℕ} [ExpChar K p]
variable (B : Module.Basis (Box d (p^n)) (powerField K p n) K)
variable (t : Fin d → K)

/-- Product evaluation on two basis monomials, even when an exponent carries. -/
theorem jet_basis_mul (hB : ∀ b, B b = ∏ i, t i ^ (b i).val) (a b c : Box d (p^n)) :
    jet (powerField K p n) B t (B b * B c) a =
      ∏ i, uniJet (t i) ((b i).val+(c i).val) (a i).val := by
  let u : powerField K p n := ⟨carryFactor t b c, carryFactor_mem t b c⟩
  have heq : B b * B c = u • B (boxAddReduced b c) := by
    change B b * B c = carryFactor t b c * B (boxAddReduced b c)
    rw [hB, hB, hB, carry_monomial]
  rw [heq, ← jetLinearMap_apply (powerField K p n) B t, map_smul,
    jetLinearMap_apply, Pi.smul_apply, jet_basis]
  change carryFactor t b c * monomialJets t a (boxAddReduced b c) = _
  exact (carry_coeff t a b c).symm

/-- The one-dimensional truncated convolution formula, indexed by Fin Q. -/
theorem uniJet_convolution (t : K) (b c : ℕ) {Q : ℕ} (a : Fin Q) :
    uniJet t (b+c) a.val =
      ∑ k : Fin Q, if k.val ≤ a.val then
        uniJet t b (a.val-k.val) * uniJet t c k.val else 0 := by
  classical
  calc
    uniJet t (b+c) a.val =
        ∑ k ∈ Finset.range (a.val+1),
          uniJet t c k * uniJet t b (a.val-k) := by
      rw [uniJet, add_comm b c, pow_add, Polynomial.coeff_mul]
      exact Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun i j => uniJet t c i * uniJet t b j) a.val
    _ = ∑ k ∈ Finset.range (a.val+1),
          if k ≤ a.val then uniJet t b (a.val-k) * uniJet t c k else 0 := by
      apply Finset.sum_congr rfl
      intro i hi
      have hle : i ≤ a.val := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      simp [hle, mul_comm]
    _ = ∑ k ∈ Finset.range Q,
          if k ≤ a.val then uniJet t b (a.val-k) * uniJet t c k else 0 := by
      apply Finset.sum_subset (Finset.range_mono (Nat.succ_le_of_lt a.isLt))
      intro i _ hnot
      have hn : ¬ i ≤ a.val := by
        intro h
        exact hnot (Finset.mem_range.mpr (Nat.lt_succ_iff.mpr h))
      simp [hn]
    _ = _ := (Fin.sum_univ_eq_sum_range (fun k =>
      if k ≤ a.val then uniJet t b (a.val-k) * uniJet t c k else 0) Q).symm

/-- Multivariate convolution for products of the chosen basis monomials. -/
theorem jet_basis_product_rule (hB : ∀ b, B b = ∏ i, t i ^ (b i).val) (a b c : Box d (p^n)) :
    jet (powerField K p n) B t (B b * B c) a =
      ∑ j : Box d (p^n), if componentLE j a then
        jet (powerField K p n) B t (B b) (boxSub a j) *
          jet (powerField K p n) B t (B c) j else 0 := by
  classical
  rw [jet_basis_mul B t hB]
  simp_rw [uniJet_convolution]
  rw [Fintype.prod_sum]
  apply Finset.sum_congr rfl
  intro j _
  by_cases hj : componentLE j a
  · rw [ite_eq_left hj, jet_basis, jet_basis, monomialJets_eq_uniJet,
      monomialJets_eq_uniJet, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i _
    simp [componentLE] at hj
    simp [boxSub, hj i]
  · rw [ite_eq_right hj]
    unfold componentLE at hj
    push Not at hj
    obtain ⟨i, hi⟩ := hj
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    have hn : ¬ j i ≤ a i := fun h => (not_le_of_gt hi) h
    simp [hn]

/-- A single jet coordinate considered as a linear map over the Frobenius subfield. -/
def jetCoeff (a : Box d (p^n)) :
    K →ₗ[powerField K p n] K :=
  (LinearMap.proj a).comp (jetLinearMap (powerField K p n) B t)

@[simp] theorem jetCoeff_apply (a : Box d (p^n)) (x : K) :
    jetCoeff B t a x = jet (powerField K p n) B t x a := rfl

/-- The product followed by a jet coordinate is bilinear over K^Q. -/
def jetProductBilin (a : Box d (p^n)) :
    K →ₗ[powerField K p n] K →ₗ[powerField K p n] K :=
  (LinearMap.mul (powerField K p n) K).compr₂ (jetCoeff B t a)

/-- The truncated convolution is also a bilinear map. -/
def jetConvolutionBilin (a : Box d (p^n)) :
    K →ₗ[powerField K p n] K →ₗ[powerField K p n] K :=
  ∑ j : Box d (p^n), if componentLE j a then
    (LinearMap.mul (powerField K p n) K).compl₁₂
      (jetCoeff B t (boxSub a j)) (jetCoeff B t j) else 0

@[simp] theorem jetProductBilin_apply (a : Box d (p^n)) (x y : K) :
    jetProductBilin B t a x y = jet (powerField K p n) B t (x*y) a := rfl

@[simp] theorem jetConvolutionBilin_apply (a : Box d (p^n)) (x y : K) :
    jetConvolutionBilin B t a x y =
      ∑ j : Box d (p^n), if componentLE j a then
        jet (powerField K p n) B t x (boxSub a j) *
          jet (powerField K p n) B t y j else 0 := by
  unfold jetConvolutionBilin
  simp only [LinearMap.sum_apply]
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : componentLE j a <;> simp [h]

/-- The truncated multivariate Hasse product rule for arbitrary field elements.
The monomial-basis identity, not a Taylor-map axiom, is the only extra
hypothesis. -/
theorem jet_product_rule (hB : ∀ b, B b = ∏ i, t i ^ (b i).val)
    (a : Box d (p^n)) (x y : K) :
    jet (powerField K p n) B t (x*y) a =
      ∑ j : Box d (p^n), if componentLE j a then
        jet (powerField K p n) B t x (boxSub a j) *
          jet (powerField K p n) B t y j else 0 := by
  have h : jetProductBilin B t a = jetConvolutionBilin B t a := by
    apply LinearMap.ext_basis B B
    intro b c
    simpa only [jetProductBilin_apply, jetConvolutionBilin_apply] using
      jet_basis_product_rule B t hB a b c
  simpa only [jetProductBilin_apply, jetConvolutionBilin_apply] using
    congrArg (fun L : K →ₗ[powerField K p n] K →ₗ[powerField K p n] K => L x y) h

/-- The coefficient at multi-index zero is the element itself. -/
theorem jet_zero_order (hB : ∀ b, B b = ∏ i, t i ^ (b i).val)
    (a : Box d (p^n)) (ha : ∀ i, (a i).val = 0) (x : K) :
    jet (powerField K p n) B t x a = x := by
  have hb := B.sum_repr x
  change (∑ b, (B.repr x b : K) * B b) = x at hb
  -- It is enough to identify the row of the monomial jet matrix of order zero.
  have hrow (b : Box d (p^n)) : monomialJets t a b = B b := by
    rw [hB]
    simp [monomialJets, ha]
  change (∑ b, monomialJets t a b * (B.repr x b : K)) = x
  simpa only [hrow, mul_comm] using hb

/-- Matrix of multiplication by the truncated Taylor array of x.
Its rows and columns are indexed by the same box as the jet matrix. -/
def taylorMatrix (x : K) : Matrix (Box d (p^n)) (Box d (p^n)) K :=
  fun a b => if componentLE b a then
    jet (powerField K p n) B t x (boxSub a b) else 0

theorem taylorMatrix_diag (hB : ∀ b, B b = ∏ i, t i ^ (b i).val)
    (x : K) (a : Box d (p^n)) : taylorMatrix B t x a a = x := by
  have h : componentLE a a := fun _ => le_rfl
  simp only [taylorMatrix, h, ite_true]
  apply jet_zero_order B t hB
  intro i
  simp [boxSub]

theorem taylorMatrix_strict_weight (x : K) (a b : Box d (p^n))
    (hab : a ≠ b) (hw : weight a ≤ weight b) :
    taylorMatrix B t x a b = 0 := by
  have hn : ¬ componentLE b a := fun h =>
    (not_lt_of_ge hw) (weight_lt_of_componentwise h hab.symm)
  simp [taylorMatrix, hn]

/-- Actual row operation induced by multiplication of all inputs by x. -/
theorem taylorMatrix_mul_jetMatrix (hB : ∀ b, B b = ∏ i, t i ^ (b i).val)
    {ι : Type*} (x : K) (y : ι → K) :
    taylorMatrix B t x * jetMatrix (powerField K p n) B t y =
      jetMatrix (powerField K p n) B t (fun j => x*y j) := by
  ext a j
  change (∑ b, (if componentLE b a then
    jet (powerField K p n) B t x (boxSub a b) else 0) *
    jet (powerField K p n) B t (y j) b) = _
  rw [jetMatrix, jet_product_rule B t hB]
  apply Finset.sum_congr rfl
  intro b _
  by_cases h : componentLE b a <;> simp [h]

theorem jetMatrix_basis_eq :
    jetMatrix (powerField K p n) B t B = monomialJets (Q := p^n) t := by
  ext a b
  exact jet_basis (powerField K p n) B t a b

theorem jetMatrix_basis_isUnit :
    IsUnit (jetMatrix (powerField K p n) B t B) := by
  rw [jetMatrix_basis_eq]
  exact Matrix.mulVec_injective_iff_isUnit.mp (monomialJets_injective (Q := p^n) t)

theorem taylorMatrix_one (hB : ∀ b, B b = ∏ i, t i ^ (b i).val) :
    taylorMatrix B t (1 : K) = 1 := by
  apply (jetMatrix_basis_isUnit B t).mul_left_inj.mp
  rw [taylorMatrix_mul_jetMatrix B t hB, one_mul]
  simp

theorem taylorMatrix_mul (hB : ∀ b, B b = ∏ i, t i ^ (b i).val) (x y : K) :
    taylorMatrix B t (x*y) = taylorMatrix B t x * taylorMatrix B t y := by
  apply (jetMatrix_basis_isUnit B t).mul_left_inj.mp
  rw [Matrix.mul_assoc, taylorMatrix_mul_jetMatrix B t hB,
    taylorMatrix_mul_jetMatrix B t hB, taylorMatrix_mul_jetMatrix B t hB]
  simp [mul_assoc]

theorem taylorMatrix_zero : taylorMatrix B t (0 : K) = 0 := by
  ext a b
  unfold taylorMatrix
  by_cases h : componentLE b a
  · simp only [h, ite_true, ← jetLinearMap_apply, map_zero, Pi.zero_apply, Matrix.zero_apply]
  · simp [h]

theorem taylorMatrix_add (x y : K) :
    taylorMatrix B t (x+y) = taylorMatrix B t x + taylorMatrix B t y := by
  ext a b
  change (if componentLE b a then
      jet (powerField K p n) B t (x+y) (boxSub a b) else 0) =
    (if componentLE b a then jet (powerField K p n) B t x (boxSub a b) else 0) +
    (if componentLE b a then jet (powerField K p n) B t y (boxSub a b) else 0)
  by_cases h : componentLE b a
  · simp only [h, ite_true, ← jetLinearMap_apply, map_add, Pi.add_apply]
  · simp [h]

/-- A ring-homomorphic realization of the truncated Taylor algebra in matrices.
The product rule and the monomial basis are used to prove multiplicativity. -/
def taylorRingHom (hB : ∀ b, B b = ∏ i, t i ^ (b i).val) :
    K →+* Matrix (Box d (p^n)) (Box d (p^n)) K where
  toFun := taylorMatrix B t
  map_zero' := taylorMatrix_zero B t
  map_one' := taylorMatrix_one B t hB
  map_add' := taylorMatrix_add B t
  map_mul' := taylorMatrix_mul B t hB

end Taylor
end FrobeniusSubspace

#print axioms FrobeniusSubspace.jet_basis_product_rule

#print axioms FrobeniusSubspace.jet_product_rule

#print axioms FrobeniusSubspace.taylorRingHom
#print axioms FrobeniusSubspace.taylorMatrix_mul_jetMatrix
#print axioms FrobeniusSubspace.taylorMatrix_diag
