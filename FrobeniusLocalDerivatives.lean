module

public import FrobeniusDigits
public import FrobeniusFullRank

@[expose] public section


/-!
# Local Hasse derivative estimates from first-level coordinate bounds

The low-digit recurrence gives an exponent-independent linear loss bound.
Only the first Frobenius decomposition of field elements is needed.
-/
noncomputable section
open scoped BigOperators Matrix
open Function Set
namespace FrobeniusSubspace

section Valuation
variable {K : Type*} [Field K]

theorem val_natCast_nonneg (v : AddValuation K (WithTop ℤ)) (n : ℕ) :
    0 ≤ v (n : K) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ]
    exact v.map_le_add ih (by simp)

theorem val_pow_bound (v : AddValuation K (WithTop ℤ)) (x : K) (l : ℤ)
    (hx : (l : WithTop ℤ) ≤ v x) (n : ℕ) :
    (((n : ℤ) * l : ℤ) : WithTop ℤ) ≤ v (x^n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, v.map_mul, Nat.cast_succ, add_mul, one_mul, WithTop.coe_add]
    exact add_le_add ih hx

theorem val_mul_bound (v : AddValuation K (WithTop ℤ)) (x y : K) (a b : ℤ)
    (hx : (a : WithTop ℤ) ≤ v x) (hy : (b : WithTop ℤ) ≤ v y) :
    ((a+b : ℤ) : WithTop ℤ) ≤ v (x*y) := by
  rw [WithTop.coe_add, v.map_mul]
  exact add_le_add hx hy

theorem intOrder_ge_of_val_ge (v : AddValuation K (WithTop ℤ)) {x : K} (hx : x ≠ 0)
    {a : ℤ} (h : (a : WithTop ℤ) ≤ v x) : a ≤ intOrder v x := by
  rwa [← intOrder_coe v hx, WithTop.coe_le_coe] at h

theorem val_monomialJets_nonneg {d Q : ℕ} (v : AddValuation K (WithTop ℤ))
    (t : Fin d → K) (ht : ∀ i, 0 ≤ v (t i)) (a b : Box d Q) :
    0 ≤ v (monomialJets t a b) := by
  have h := val_prod_bound v Finset.univ
    (fun i : Fin d => ((Nat.choose (b i).val (a i).val : ℕ) : K) *
      t i ^ ((b i).val-(a i).val)) (fun _ => 0)
    (fun i _ => by
      rw [v.map_mul]
      apply add_nonneg (val_natCast_nonneg v _)
      simpa using val_pow_bound v (t i) 0 (by simpa using ht i) _)
  simpa [monomialJets] using h

theorem weight_eq_zero_coord {d Q : ℕ} {a : Box d Q} (h : weight a = 0) :
    ∀ i, (a i).val = 0 := by
  intro i
  have hh : (a i).val ≤ weight a :=
    Finset.single_le_sum (f := fun k : Fin d => (a k).val) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ i)
  omega

end Valuation

section Bounds
variable {K : Type*} [Field K] {p d : ℕ} [ExpChar K p]
variable (t : Fin d → K)
variable (B : ∀ n : ℕ, Module.Basis (Box d (p^n)) (powerField K p n) K)
variable (hB : ∀ n b, B n b = ∏ k, t k ^ (b k).val)
variable (v : AddValuation K (WithTop ℤ))

/-- A p-th-power decomposition, not a hypothesis about higher Hasse derivatives. -/
def DigitExpansion (x : K) (y : Box d p → K) : Prop :=
  x = ∑ b, y b ^ p * ∏ k, t k ^ (b k).val

def IntegralDigitBound : Prop :=
  ∀ x : K, 0 ≤ v x → ∃ y : Box d p → K,
    DigitExpansion t x y ∧ ∀ b, 0 ≤ v (y b)

def RelativeDigitBound (A : ℤ) : Prop :=
  ∀ x : K, x ≠ 0 → ∃ y : Box d p → K,
    DigitExpansion t x y ∧ ∀ b, ((intOrder v x - A : ℤ) : WithTop ℤ) ≤ v (y b ^ p)

include hB

/-- Integral coordinates and integral first-level Frobenius projections
give integral jets at every level. -/
theorem integralJetBound_of_digits (ht : ∀ i, 0 ≤ v (t i))
    (h : IntegralDigitBound (p := p) t v) (n : ℕ) : IntegralJetBound (B n) t v 0 := by
  intro x hx a
  simp only [zero_mul, Int.neg_zero, WithTop.coe_zero]
  induction n generalizing x with
  | zero =>
    rw [jet_zero_order (B 0) t (hB 0) a (fun i => Nat.lt_one_iff.mp (by simpa only [pow_zero] using (a i).isLt))]
    exact hx
  | succ n ih =>
    obtain ⟨y, hy, hval⟩ := h x hx
    let i := lowDigit (expChar_pos K p) a
    let j := highDigit (expChar_pos K p) a
    have ha : joinDigits i j = a := joinDigits_low_high (expChar_pos K p) a
    rw [← ha, jet_digit_of_expansion t (B n) (B (n+1)) (hB n) (hB (n+1)) x y hy]
    apply v.map_le_sum
    intro b _
    rw [v.map_mul]
    apply add_nonneg
    · simpa using val_pow_bound v _ 0 (by simpa using ih (y b) (hval b) j) p
    · exact val_monomialJets_nonneg v t ht i b

/-- Stronger induction bound for positive-weight derivatives. The spare
unit in (2|a|-1) absorbs one fixed loss per Frobenius digit. -/
theorem relativeJetBound_positive_of_digits (hp : 2 ≤ p) (A M : ℤ)
    (hA : 0 ≤ A) (hM : 0 ≤ M)
    (h : RelativeDigitBound (p := p) t v A)
    (hm : ∀ i b : Box d p, ((-M : ℤ) : WithTop ℤ) ≤ v (monomialJets t i b))
    (n : ℕ) (x : K) (hx : x ≠ 0) (a : Box d (p^n)) (ha : 0 < weight a) :
    ((intOrder v x - (A+M)*(2*(weight a : ℤ)-1) : ℤ) : WithTop ℤ) ≤
      v (jet (powerField K p n) (B n) t x a) := by
  induction n generalizing x with
  | zero =>
    have hzero : weight a = 0 := by
      unfold weight
      apply Finset.sum_eq_zero
      intro i _
      have hi : (a i).val < 1 := by simpa only [pow_zero] using (a i).isLt
      omega
    omega
  | succ n ih =>
    obtain ⟨y, hy, hval⟩ := h x hx
    let i := lowDigit (expChar_pos K p) a
    let j := highDigit (expChar_pos K p) a
    have he : joinDigits i j = a := joinDigits_low_high (expChar_pos K p) a
    have hw : weight a = p*weight j + weight i := by rw [← he, joinDigits_weight]
    rw [← he, jet_digit_of_expansion t (B n) (B (n+1)) (hB n) (hB (n+1)) x y hy]
    rw [he]
    apply v.map_le_sum
    intro b _
    by_cases hyb : y b = 0
    · simp [hyb, ← jetLinearMap_apply, zero_pow (expChar_pos K p).ne']
    have hyord := intOrder_ge_of_val_ge v (pow_ne_zero p hyb) (hval b)
    rw [intOrder_pow] at hyord
    by_cases hj : weight j = 0
    · rw [jet_zero_order (B n) t (hB n) j (weight_eq_zero_coord hj)]
      apply le_trans _ (val_mul_bound v _ _ _ _ (hval b) (hm i b))
      apply WithTop.coe_le_coe.mpr
      have haw : (1 : ℤ) ≤ (weight a : ℤ) := by exact_mod_cast ha
      nlinarith
    · have hjpos : 0 < weight j := Nat.pos_of_ne_zero hj
      have hv := ih (y b) hyb j hjpos
      have hvp := val_pow_bound v _ _ hv p
      apply le_trans _ (val_mul_bound v _ _ _ _ hvp (hm i b))
      apply WithTop.coe_le_coe.mpr
      have hpz : (2 : ℤ) ≤ (p : ℤ) := by exact_mod_cast hp
      have hiz : 0 ≤ (weight i : ℤ) := Int.natCast_nonneg _
      have hjz : (1 : ℤ) ≤ (weight j : ℤ) := by exact_mod_cast hjpos
      have hwz : (weight a : ℤ) = (p : ℤ)*(weight j : ℤ)+(weight i : ℤ) := by exact_mod_cast hw
      rw [hwz]
      nlinarith [mul_nonneg (show 0 ≤ A+M by omega) (show 0 ≤ (p : ℤ)-1 by omega),
        mul_nonneg (show 0 ≤ A+M by omega) hiz]

/-- Uniform bad-place estimate with loss coefficient 2(A+M). -/
theorem relativeJetBound_of_digits (hp : 2 ≤ p) (A M : ℤ)
    (hA : 0 ≤ A) (hM : 0 ≤ M)
    (h : RelativeDigitBound (p := p) t v A)
    (hm : ∀ i b : Box d p, ((-M : ℤ) : WithTop ℤ) ≤ v (monomialJets t i b))
    (n : ℕ) : RelativeJetBound (B n) t v (2*(A+M)) := by
  intro x hx a
  by_cases ha : weight a = 0
  · rw [jet_zero_order (B n) t (hB n) a (weight_eq_zero_coord ha),
      ha, Nat.cast_zero, mul_zero, sub_zero, intOrder_coe v hx]
  · apply le_trans _ (relativeJetBound_positive_of_digits t B hB v hp A M hA hM h hm
      n x hx a (Nat.pos_of_ne_zero ha))
    apply WithTop.coe_le_coe.mpr
    nlinarith

end Bounds
end FrobeniusSubspace

#print axioms FrobeniusSubspace.integralJetBound_of_digits
#print axioms FrobeniusSubspace.relativeJetBound_of_digits
