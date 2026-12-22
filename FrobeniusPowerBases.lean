module

public import FrobeniusAuxiliarySpaces

@[expose] public section


/-!
# From a p-basis to bases at all Frobenius levels

The digit decomposition of bounded monomials turns the single first-level
p-basis hypothesis into the family of p^n-bases used by the jet argument.
-/
noncomputable section
open scoped BigOperators
open Function Set
namespace FrobeniusSubspace

section DigitEquiv
variable {p d n : ℕ}

theorem lowDigit_join (hp : 0 < p) (b : Box d p) (c : Box d (p^n)) :
    lowDigit hp (joinDigits b c) = b := by
  ext i
  simp [lowDigit, joinDigits, Nat.add_mod, Nat.mod_eq_of_lt (b i).isLt]

theorem highDigit_join (hp : 0 < p) (b : Box d p) (c : Box d (p^n)) :
    highDigit hp (joinDigits b c) = c := by
  ext i
  simp only [highDigit,joinDigits]
  rw [Nat.mul_add_div hp, Nat.div_eq_of_lt (b i).isLt, add_zero]

/-- Splitting off the bottom digit is a bijection on the boxes. -/
def joinDigitsEquiv (hp : 0 < p) : (Box d p × Box d (p^n)) ≃ Box d (p^(n+1)) where
  toFun a := joinDigits a.1 a.2
  invFun a := (lowDigit hp a,highDigit hp a)
  left_inv a := Prod.ext (lowDigit_join hp a.1 a.2) (highDigit_join hp a.1 a.2)
  right_inv := joinDigits_low_high hp

end DigitEquiv

section RootSums
variable {K : Type*} [Field K] {p d : ℕ} [ExpChar K p]
variable (t : Fin d → K)

/-- Monomial with each exponent strictly below Q. -/
def powerMonomial {Q : ℕ} (b : Box d Q) : K :=
  ∏ i, t i ^ (b i).val

def rootSum (n : ℕ) (y : Box d (p^n) → K) : K :=
  ∑ b, y b ^ (p^n) * powerMonomial t b

def lowRootSum (y : Box d p → K) : K :=
  ∑ b, y b^p * powerMonomial t b

/-- The actual p^(n+1)-root sum is an iterated low-root sum. -/
theorem rootSum_succ (n : ℕ) (y : Box d (p^(n+1)) → K) :
    rootSum t (n+1) y = lowRootSum t (fun b => rootSum t n (fun c => y (joinDigits b c))) := by
  let e := joinDigitsEquiv (d := d) (n := n) (expChar_pos K p)
  unfold rootSum lowRootSum
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro b _
  rw [frobenius_sum_pow, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro c _
  change y (joinDigits b c)^(p^(n+1)) * powerMonomial t (joinDigits b c) =
    (y (joinDigits b c)^(p^n) * powerMonomial t c)^p * powerMonomial t b
  have he : y (joinDigits b c)^(p^(n+1)) = (y (joinDigits b c)^(p^n))^p := by
    conv_lhs => rw [pow_succ,pow_mul]
  rw [he, mul_pow, mul_assoc]
  congr 1
  exact (digit_monomial_factor t b c).symm

omit [ExpChar K p] in
/-- The exponent-zero box contains only the all-zero index. -/
theorem rootSum_zero (y : Box d (p^0) → K) (b : Box d (p^0)) :
    rootSum t 0 y = y b := by
  classical
  have hz (a : Box d (p^0)) (i : Fin d) : (a i).val = 0 :=
    Nat.lt_one_iff.mp (by simpa only [pow_zero] using (a i).isLt)
  have he (a c : Box d (p^0)) : a = c := by
    ext i
    rw [hz a i, hz c i]
  unfold rootSum
  rw [Finset.sum_eq_single b]
  · simp [powerMonomial, hz]
  · intro a _ ha
    exact (ha (he a b)).elim
  · intro h
    exact (h (Finset.mem_univ b)).elim

/-- A first-level basis supplies existence and uniqueness of p-root sums. -/
theorem first_rootSum_properties
    (B : Module.Basis (Box d p) (powerField K p 1) K)
    (hB : ∀ b, B b = powerMonomial t b) :
    (∀ x : K, ∃ y : Box d p → K, lowRootSum t y = x) ∧
    (∀ y : Box d p → K, lowRootSum t y = 0 → ∀ b, y b = 0) := by
  constructor
  · intro x
    have hs : ∀ b, ∃ r : K, r^p = (B.repr x b : K) := by
      intro b
      obtain ⟨r,hr⟩ := mem_powerField.mp (B.repr x b).property
      exact ⟨r,by simpa only [pow_one] using hr⟩
    choose y hy using hs
    refine ⟨y,?_⟩
    unfold lowRootSum
    simp_rw [hy, ← hB]
    exact B.sum_repr x
  · intro y hy b
    let u : Box d p → powerField K p 1 := fun j => ⟨y j^p,
      mem_powerField.mpr ⟨y j, by simp⟩⟩
    have he : ∑ j, u j • B j = 0 := by
      simp_rw [hB]
      exact hy
    have hz := Fintype.linearIndependent_iff.mp B.linearIndependent u he b
    have hh : y b^p = 0 := congrArg Subtype.val hz
    by_contra hn
    exact pow_ne_zero p hn hh

/-- Repeated digit splitting gives root-sum existence and independence
for every Frobenius power, using only the first-level properties. -/
theorem all_rootSum_properties
    (hex : ∀ x : K, ∃ y : Box d p → K, lowRootSum t y = x)
    (hind : ∀ y : Box d p → K, lowRootSum t y = 0 → ∀ b, y b = 0) :
    ∀ n, (∀ x : K, ∃ y : Box d (p^n) → K, rootSum t n y = x) ∧
    (∀ y : Box d (p^n) → K, rootSum t n y = 0 → ∀ b, y b = 0) := by
  intro n
  induction n with
  | zero =>
    constructor
    · intro x
      refine ⟨fun _ => x, ?_⟩
      exact rootSum_zero t _ (fun _ => ⟨0, by simp⟩)
    · intro y hy b
      rw [rootSum_zero t y b] at hy
      exact hy
  | succ n ih =>
    let hp := expChar_pos K p
    constructor
    · intro x
      obtain ⟨y,hy⟩ := hex x
      choose w hw using fun b => ih.1 (y b)
      let z : Box d (p^(n+1)) → K := fun a => w (lowDigit hp a) (highDigit hp a)
      refine ⟨z, ?_⟩
      rw [rootSum_succ]
      have he : (fun b => rootSum t n (fun c => z (joinDigits b c))) = y := by
        funext b
        simpa only [z, lowDigit_join, highDigit_join] using hw b
      rwa [he]
    · intro y hy b
      rw [rootSum_succ] at hy
      have h := hind _ hy (lowDigit hp b)
      have hh := ih.2 _ h (highDigit hp b)
      simpa only [joinDigits_low_high] using hh

theorem monomial_basis_of_rootSum (n : ℕ)
    (hex : ∀ x : K, ∃ y : Box d (p^n) → K, rootSum t n y = x)
    (hind : ∀ y : Box d (p^n) → K, rootSum t n y = 0 → ∀ b, y b = 0) :
    ∃ B : Module.Basis (Box d (p^n)) (powerField K p n) K,
      ∀ b, B b = powerMonomial t b := by
  classical
  have hli : LinearIndependent (powerField K p n) (powerMonomial (Q := p^n) t) := by
    apply Fintype.linearIndependent_iff.mpr
    intro u hu b
    choose y hy using fun j => mem_powerField.mp (u j).property
    have he : rootSum t n y = 0 := by
      unfold rootSum
      simp_rw [hy]
      exact hu
    apply Subtype.ext
    change (u b : K) = 0
    rw [← hy, hind y he b, zero_pow (expChar_pow_pos K p n).ne']
  have hsp : ⊤ ≤ Submodule.span (powerField K p n) (Set.range (powerMonomial (Q := p^n) t)) := by
    intro x _
    obtain ⟨y,hy⟩ := hex x
    rw [← hy]
    unfold rootSum
    apply Submodule.sum_mem
    intro b _
    let u : powerField K p n := ⟨y b^(p^n), mem_powerField.mpr ⟨y b,rfl⟩⟩
    exact Submodule.smul_mem _ u (Submodule.subset_span ⟨b,rfl⟩)
  exact ⟨Module.Basis.mk hli hsp, Module.Basis.mk_apply hli hsp⟩

/-- A single monomial p-basis suffices for all exponent boxes. -/
theorem exists_power_monomial_bases
    (B : Module.Basis (Box d p) (powerField K p 1) K)
    (hB : ∀ b, B b = ∏ i, t i ^ (b i).val) :
    ∀ n, ∃ C : Module.Basis (Box d (p^n)) (powerField K p n) K,
      ∀ b, C b = ∏ i, t i ^ (b i).val := by
  obtain ⟨hex,hind⟩ := first_rootSum_properties t B hB
  intro n
  obtain ⟨he,hi⟩ := all_rootSum_properties t hex hind n
  exact monomial_basis_of_rootSum t n he hi

end RootSums
end FrobeniusSubspace

#print axioms FrobeniusSubspace.rootSum_succ
#print axioms FrobeniusSubspace.exists_power_monomial_bases
