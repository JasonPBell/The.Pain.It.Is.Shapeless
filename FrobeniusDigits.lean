module

public import FrobeniusTaylor
public import Mathlib.Algebra.Polynomial.Expand

@[expose] public section


/-!
# Frobenius-digit formula for truncated Hasse derivatives

Split off the least significant base-p digit. The formula is proved
directly in the polynomial Taylor expansion, not assumed for jets.
-/
noncomputable section
open scoped BigOperators Matrix
open Function Set
namespace FrobeniusSubspace

section Digits
variable {K : Type*} [Field K] {p : ℕ} [ExpChar K p]

theorem uniJet_mul_p (t : K) (m a : ℕ) :
    uniJet t (p*m) a =
      if p ∣ a then uniJet t m (a/p)^p else 0 := by
  have hp := expChar_pos K p
  unfold uniJet
  rw [mul_comm p m, pow_mul, ← Polynomial.map_frobenius_expand p,
    Polynomial.coeff_map, Polynomial.coeff_expand hp]
  split <;> simp_all [frobenius_def, zero_pow hp.ne']

theorem uniJet_digit (t : K) (b c i j : ℕ) (hb : b < p) (hi : i < p) :
    uniJet t (p*c+b) (p*j+i) = (uniJet t c j)^p * uniJet t b i := by
  have hp : 0 < p := expChar_pos K p
  let a := p*j+i
  have ha : i ≤ a := by dsimp [a]; omega
  let A : Fin (a+1) := ⟨a, Nat.lt_succ_self _⟩
  change uniJet t (p*c+b) a = _
  rw [show a = A.val from rfl, uniJet_convolution t (p*c) b A]
  rw [Finset.sum_eq_single (⟨i, Nat.lt_succ_of_le ha⟩ : Fin (a+1))]
  · simp only [A, ha, ite_true]
    have hsub : a-i = p*j := by dsimp [a]; omega
    rw [hsub, uniJet_mul_p, ite_eq_left (dvd_mul_right p j), Nat.mul_div_cancel_left _ hp]
  · intro k _ hk
    have hki : k.val ≠ i := fun h => hk (Fin.ext h)
    by_cases hka : k.val ≤ a
    · simp only [A, hka, ite_true]
      by_cases hkb : k.val ≤ b
      · have hkp : k.val < p := lt_of_le_of_lt hkb hb
        have hnd : ¬ p ∣ a-k.val := by
          intro hd
          obtain ⟨m, hm⟩ := hd
          have hEq : p*j+i = p*m+k.val := by dsimp [a] at *; omega
          have hmod := congrArg (fun n : ℕ => n % p) hEq
          simp [Nat.add_mod, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hkp] at hmod
          exact hki hmod.symm
        rw [uniJet_mul_p, ite_eq_right hnd, zero_mul]
      · rw [uniJet_formula t b k.val, Nat.choose_eq_zero_of_lt (lt_of_not_ge hkb)]
        simp
    · simp [A, hka]
  · simp

/-- Low digit and truncated high digits, taken coordinatewise. -/
def lowDigit {d n : ℕ} (hp : 0 < p) (a : Box d (p^(n+1))) : Box d p :=
  fun i => ⟨(a i).val % p, Nat.mod_lt _ hp⟩

def highDigit {d n : ℕ} (hp : 0 < p) (a : Box d (p^(n+1))) : Box d (p^n) :=
  fun i => ⟨(a i).val / p, (Nat.div_lt_iff_lt_mul hp).mpr (by
    rw [← pow_succ]; exact (a i).isLt)⟩

def joinDigits {d n : ℕ} (b : Box d p) (c : Box d (p^n)) : Box d (p^(n+1)) :=
  fun i => ⟨p*(c i).val+(b i).val, by
    have hb := (b i).isLt
    have hc := (c i).isLt
    rw [pow_succ, mul_comm (p^n) p]
    calc
      p*(c i).val+(b i).val < p*(c i).val+p := Nat.add_lt_add_left hb _
      _ = p*((c i).val+1) := by ring
      _ ≤ p*p^n := Nat.mul_le_mul_left _ (Nat.succ_le_of_lt hc)⟩

theorem joinDigits_weight {d n : ℕ} (b : Box d p) (c : Box d (p^n)) :
    weight (joinDigits b c) = p*weight c + weight b := by
  simp [weight, joinDigits, Finset.sum_add_distrib, Finset.mul_sum]

theorem joinDigits_low_high {d n : ℕ} (hp : 0 < p) (a : Box d (p^(n+1))) :
    joinDigits (lowDigit hp a) (highDigit hp a) = a := by
  ext i
  simp only [joinDigits, lowDigit, highDigit]
  simpa [add_comm] using Nat.mod_add_div (a i).val p

theorem monomialJets_digit {d n : ℕ}
    (t : Fin d → K) (b i : Box d p) (c j : Box d (p^n)) :
    monomialJets t (joinDigits i j) (joinDigits b c) =
      (monomialJets t j c)^p * monomialJets t i b := by
  simp only [monomialJets_eq_uniJet, joinDigits]
  rw [← Finset.prod_pow, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro k _
  exact uniJet_digit (t k) _ _ _ _ (b k).isLt (i k).isLt

/-- Raising a coefficient from K^(p^n) to the p-th power puts it in K^(p^(n+1)). -/
def raiseCoeff {n : ℕ} (u : powerField K p n) : powerField K p (n+1) :=
  ⟨(u : K)^p, by
    obtain ⟨y, hy⟩ := mem_powerField.mp u.property
    apply mem_powerField.mpr
    exact ⟨y, by rw [pow_succ, pow_mul, hy]⟩⟩

@[simp] theorem raiseCoeff_val {n : ℕ} (u : powerField K p n) :
    (raiseCoeff u : K) = (u : K)^p := rfl

theorem frobenius_sum_pow {ι : Type*} (s : Finset ι) (f : ι → K) :
    (∑ i ∈ s, f i)^p = ∑ i ∈ s, (f i)^p := by
  exact map_sum (frobenius K p) f s

section Basis
variable {d n : ℕ} (t : Fin d → K)
variable (B : Module.Basis (Box d (p^n)) (powerField K p n) K)
variable (C : Module.Basis (Box d (p^(n+1))) (powerField K p (n+1)) K)

omit [ExpChar K p] in
theorem digit_monomial_factor (b : Box d p) (c : Box d (p^n)) :
    (∏ i, t i ^ (c i).val)^p * (∏ i, t i ^ (b i).val) =
      ∏ i, t i ^ ((joinDigits b c) i).val := by
  rw [← Finset.prod_pow, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  rw [← pow_mul, ← pow_add]
  simp [joinDigits, Nat.mul_comm]

/-- A p-th power times a low monomial has the digit-separated Hasse derivative. -/
theorem jet_pow_mul_digit
    (hB : ∀ b, B b = ∏ k, t k ^ (b k).val)
    (hC : ∀ b, C b = ∏ k, t k ^ (b k).val)
    (y : K) (b i : Box d p) (j : Box d (p^n)) :
    jet (powerField K p (n+1)) C t (y^p * ∏ k, t k ^ (b k).val) (joinDigits i j) =
      (jet (powerField K p n) B t y j)^p * monomialJets t i b := by
  classical
  have hy : y = ∑ c, (B.repr y c : K) * B c := by
    exact (B.sum_repr y).symm
  have he : y^p * (∏ k, t k ^ (b k).val) =
      ∑ c, raiseCoeff (B.repr y c) • C (joinDigits b c) := by
    conv_lhs => rw [hy]
    rw [frobenius_sum_pow, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro c _
    change ((B.repr y c : K) * B c)^p * (∏ k, t k ^ (b k).val) =
      ((B.repr y c : K)^p) * C (joinDigits b c)
    rw [mul_pow, mul_assoc, hB, hC, digit_monomial_factor]
  rw [he, ← jetLinearMap_apply, map_sum]
  simp only [map_smul, Finset.sum_apply, Pi.smul_apply, jetLinearMap_apply, jet_basis,
    monomialJets_digit]
  change (∑ c, (B.repr y c : K)^p *
      ((monomialJets t j c)^p * monomialJets t i b)) = _
  change _ = (∑ c, monomialJets t j c * (B.repr y c : K))^p * monomialJets t i b
  rw [frobenius_sum_pow, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro c _
  rw [mul_pow]
  ring

/-- Any expansion into p-th powers supplies the recursive jet formula. -/
theorem jet_digit_of_expansion
    (hB : ∀ b, B b = ∏ k, t k ^ (b k).val)
    (hC : ∀ b, C b = ∏ k, t k ^ (b k).val)
    (x : K) (y : Box d p → K)
    (hx : x = ∑ b, y b ^ p * ∏ k, t k ^ (b k).val)
    (i : Box d p) (j : Box d (p^n)) :
    jet (powerField K p (n+1)) C t x (joinDigits i j) =
      ∑ b, (jet (powerField K p n) B t (y b) j)^p * monomialJets t i b := by
  rw [hx, ← jetLinearMap_apply, map_sum]
  simp only [Finset.sum_apply, jetLinearMap_apply, jet_pow_mul_digit t B C hB hC]

end Basis

end Digits
end FrobeniusSubspace

#print axioms FrobeniusSubspace.uniJet_digit
#print axioms FrobeniusSubspace.monomialJets_digit

#print axioms FrobeniusSubspace.jet_digit_of_expansion
