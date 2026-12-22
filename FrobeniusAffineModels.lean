module

public import FrobeniusLocalModels

@[expose] public section


/-!
# Frobenius finiteness for finitely generated affine models

Over a perfect constant field, the monomials with each exponent below p
generate the affine ring over its Frobenius image. Localization at a
valuation-ring prime preserves this property by clearing the denominator
to a p-th power. This supplies the local derivative estimates without
formal power series inversion or an étale lifting argument.
-/
noncomputable section
open scoped BigOperators
open Function Set
namespace FrobeniusSubspace

section Affine
variable {K : Type*} [Field K] {p d : ℕ} [ExpChar K p]
variable (R : Subring K) (t : Fin d → K)

/-- Products of bounded-exponent monomials. -/
def affineMonomial (b : Box d p) : K := ∏ i, t i ^ (b i).val

/-- An affine Frobenius expansion with its roots in R. -/
def AffineFrobSpan (x : K) : Prop :=
  ∃ y : Box d p → K, (∀ b, y b ∈ R) ∧ DigitExpansion t x y

theorem affineFrobSpan_zero : AffineFrobSpan (p := p) R t 0 := by
  refine ⟨fun _ => 0, fun _ => R.zero_mem, ?_⟩
  simp [DigitExpansion, zero_pow (expChar_pos K p).ne']

theorem affineFrobSpan_add {x y : K} (hx : AffineFrobSpan (p := p) R t x)
    (hy : AffineFrobSpan (p := p) R t y) : AffineFrobSpan (p := p) R t (x+y) := by
  obtain ⟨u,hu,hx⟩ := hx
  obtain ⟨w,hw,hy⟩ := hy
  refine ⟨fun b => u b+w b, fun b => R.add_mem (hu b) (hw b), ?_⟩
  unfold DigitExpansion at *
  simp_rw [add_pow_expChar, add_mul, Finset.sum_add_distrib, ← hx, ← hy]

theorem affineFrobSpan_neg {x : K} (hx : AffineFrobSpan (p := p) R t x) :
    AffineFrobSpan (p := p) R t (-x) := by
  obtain ⟨u,hu,he⟩ := hx
  refine ⟨fun b => -u b, fun b => R.neg_mem (hu b), ?_⟩
  unfold DigitExpansion at *
  have hneg (a : K) : (-a)^p = -(a^p) := map_neg (frobenius K p) a
  simp_rw [hneg, neg_mul, Finset.sum_neg_distrib, ← he]

/-- A single monomial with a p-th-power coefficient belongs to the span. -/
theorem affineFrobSpan_single (b : Box d p) (a : K) (ha : a ∈ R) :
    AffineFrobSpan (p := p) R t (a^p * affineMonomial t b) := by
  classical
  let y : Box d p → K := Function.update (fun _ => 0) b a
  refine ⟨y, ?_, ?_⟩
  · intro i
    by_cases hi : i=b
    · subst i; simpa [y] using ha
    · simp [y, Function.update_of_ne hi]
  · unfold DigitExpansion
    rw [Finset.sum_eq_single b]
    · simp [y, affineMonomial]
    · intro i _ hi
      simp [y, Function.update_of_ne hi, zero_pow (expChar_pos K p).ne']
    · simp

def zeroDigit (hp : 0 < p) : Box d p := fun _ => ⟨0,hp⟩

omit [ExpChar K p] in
@[simp] theorem affineMonomial_zeroDigit (hp : 0 < p) :
    affineMonomial t (zeroDigit (d := d) hp) = 1 := by
  simp [affineMonomial, zeroDigit]

theorem affineFrobSpan_power (a : K) (ha : a ∈ R) :
    AffineFrobSpan (p := p) R t (a^p) := by
  simpa using affineFrobSpan_single R t (zeroDigit (expChar_pos K p)) a ha

theorem affineFrobSpan_sum {I : Type*} (s : Finset I) (f : I → K)
    (hf : ∀ j ∈ s, AffineFrobSpan (p := p) R t (f j)) :
    AffineFrobSpan (p := p) R t (∑ j ∈ s, f j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using affineFrobSpan_zero (p := p) R t
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact affineFrobSpan_add R t (hf a (Finset.mem_insert_self ..))
      (ih (fun b hb => hf b (Finset.mem_insert_of_mem hb)))

/-- Taking the carry in the low digit product costs only a p-th power
of a product of the affine generators, still in R. -/
def carryRoot (b c : Box d p) : K :=
  ∏ i, if p ≤ (b i).val+(c i).val then t i else 1

omit [ExpChar K p] in
theorem carryRoot_mem (ht : ∀ i, t i ∈ R) (b c : Box d p) :
    carryRoot t b c ∈ R := by
  apply R.prod_mem
  intro i _
  split
  · exact ht i
  · exact R.one_mem

omit [ExpChar K p] in
theorem carryRoot_pow (b c : Box d p) : (carryRoot t b c)^p = carryFactor t b c := by
  unfold carryRoot carryFactor
  rw [← Finset.prod_pow]
  apply Finset.prod_congr rfl
  intro i _
  split <;> simp_all

theorem affineFrobSpan_mul_single (ht : ∀ i, t i ∈ R)
    (a u : K) (ha : a ∈ R) (hu : u ∈ R) (b c : Box d p) :
    AffineFrobSpan (p := p) R t
      ((a^p * affineMonomial t b) * (u^p * affineMonomial t c)) := by
  have hr := R.mul_mem (R.mul_mem ha hu) (carryRoot_mem R t ht b c)
  have he := affineFrobSpan_single R t (boxAddReduced b c) (a*u*carryRoot t b c) hr
  convert he using 1
  unfold affineMonomial
  rw [mul_pow, mul_pow, carryRoot_pow, mul_assoc (a^p * u^p), ← carry_monomial]
  ring

theorem affineFrobSpan_mul (ht : ∀ i, t i ∈ R) {x y : K}
    (hx : AffineFrobSpan (p := p) R t x) (hy : AffineFrobSpan (p := p) R t y) :
    AffineFrobSpan (p := p) R t (x*y) := by
  obtain ⟨u,hu,hx⟩ := hx
  obtain ⟨w,hw,hy⟩ := hy
  unfold DigitExpansion at *
  rw [hx,hy,Finset.sum_mul]
  apply affineFrobSpan_sum
  intro b _
  rw [Finset.mul_sum]
  apply affineFrobSpan_sum
  intro c _
  exact affineFrobSpan_mul_single R t ht _ _ (hu b) (hw c) b c

/-- The bounded monomials with R-valued Frobenius roots form a subring. -/
def affineFrobSubring (ht : ∀ i, t i ∈ R) : Subring K where
  carrier := {x | AffineFrobSpan (p := p) R t x}
  zero_mem' := affineFrobSpan_zero R t
  one_mem' := by simpa using affineFrobSpan_power R t (1 : K) R.one_mem
  add_mem' := affineFrobSpan_add R t
  neg_mem' := affineFrobSpan_neg R t
  mul_mem' := affineFrobSpan_mul R t ht

theorem affineFrobSpan_generator (hp : 2 ≤ p) (i : Fin d) :
    AffineFrobSpan (p := p) R t (t i) := by
  classical
  let b : Box d p := Function.update (zeroDigit (expChar_pos K p)) i ⟨1, by omega⟩
  have hb : affineMonomial t b = t i := by
    unfold affineMonomial
    rw [Finset.prod_eq_single i]
    · simp [b]
    · intro j _ hj
      simp [b, Function.update_of_ne hj, zeroDigit]
    · simp
  simpa [hb] using affineFrobSpan_single R t b (1 : K) R.one_mem

/-- Frobenius finiteness of an affine model generated by a finite tuple
over a subfield whose elements have p-th roots in the model. -/
theorem affine_frobenius_finite (hp : 2 ≤ p) (E : Subfield K)
    (ht : ∀ i, t i ∈ R)
    (hE : ∀ a : E, ∃ r : K, r ∈ R ∧ r^p = (a : K))
    (hR : R ≤ Subring.closure ((E : Set K) ∪ Set.range t))
    (x : K) (hx : x ∈ R) : AffineFrobSpan (p := p) R t x := by
  have hcl : Subring.closure ((E : Set K) ∪ Set.range t) ≤ affineFrobSubring (p := p) R t ht := by
    rw [Subring.closure_le]
    intro a ha
    rcases ha with ha | ⟨i,rfl⟩
    · obtain ⟨r,hr,he⟩ := hE ⟨a,ha⟩
      change AffineFrobSpan R t a
      change r^p = a at he
      rw [← he]
      exact affineFrobSpan_power R t r hr
    · exact affineFrobSpan_generator R t hp i
  exact hcl (hR hx)

/-- An affine model localizes to the valuation ring: every integral
element has a fraction with unit denominator in the model. -/
def ModelAt (v : AddValuation K (WithTop ℤ)) : Prop :=
  (∀ x ∈ R, 0 ≤ v x) ∧
  (∀ x : K, 0 ≤ v x → ∃ a b : K, a ∈ R ∧ b ∈ R ∧ v b = 0 ∧ x = a/b)

/-- Localizing an affine Frobenius expansion only requires clearing
the denominator to a p-th power. -/
theorem localize_affine_frobenius_finite (hp : 2 ≤ p) (E : Subfield K)
    (ht : ∀ i, t i ∈ R)
    (hE : ∀ a : E, ∃ r : K, r ∈ R ∧ r^p = (a : K))
    (hR : R ≤ Subring.closure ((E : Set K) ∪ Set.range t))
    (v : AddValuation K (WithTop ℤ)) (hmodel : ModelAt R v) :
    IntegralFrobeniusGenerators (p := p) (affineMonomial (p := p) t) v := by
  intro x hx
  obtain ⟨a,b,ha,hb,hbv,he⟩ := hmodel.2 x hx
  have hb0 : b ≠ 0 := by
    intro h
    simp [h] at hbv
  have hbpow : b^(p-1) ∈ R := R.pow_mem hb _
  obtain ⟨y,hy,hyexp⟩ := affine_frobenius_finite R t hp E ht hE hR
    (a*b^(p-1)) (R.mul_mem ha hbpow)
  refine ⟨fun j => y j / b, ?_, ?_⟩
  · unfold DigitExpansion at hyexp
    have hpow : b^(p-1)*b = b^p := by
      rw [← pow_succ]
      congr 1
      omega
    have hfrac : x = (a*b^(p-1)) / b^p := by
      rw [he, ← hpow]
      field_simp
    rw [hfrac,hyexp,Finset.sum_div]
    apply Finset.sum_congr rfl
    intro j _
    rw [div_pow, affineMonomial]
    ring
  · intro j
    by_cases hj : y j = 0
    · simp [hj]
    have hbord : intOrder v b = 0 := by simp [intOrder, hbv]
    have hyo : 0 ≤ intOrder v (y j) :=
      intOrder_ge_of_val_ge v hj (by simpa using hmodel.1 (y j) (hy j))
    rw [← intOrder_coe v (div_ne_zero hj hb0), intOrder_div v hj hb0, hbord]
    simpa using hyo


end Affine
section Charts
variable {K V : Type*} [Field K] {p d : ℕ} [ExpChar K p]
variable {C : Type*} [Fintype C]
variable (r : C → ℕ) (R : C → Subring K) (s : ∀ i, Fin (r i) → K)

/-- All bounded affine monomials in a finite collection of charts. -/
def chartMonomial (j : Σ i : C, Box (r i) p) : K := affineMonomial (s j.1) j.2

/-- A finite cover of local affine models gives ONE finite generator
family that works at every place. -/
theorem chart_integral_frobenius_generators (hp : 2 ≤ p) (E : Subfield K)
    (hs : ∀ i j, s i j ∈ R i)
    (hE : ∀ i (a : E), ∃ u : K, u ∈ R i ∧ u^p = (a : K))
    (hR : ∀ i, R i ≤ Subring.closure ((E : Set K) ∪ Set.range (s i)))
    (v : AddValuation K (WithTop ℤ)) (hcover : ∃ i, ModelAt (R i) v) :
    IntegralFrobeniusGenerators (p := p) (chartMonomial (p := p) r s) v := by
  classical
  obtain ⟨i,hi⟩ := hcover
  have hloc := localize_affine_frobenius_finite (R i) (s i) hp E (hs i) (hE i) (hR i) v hi
  intro x hx
  obtain ⟨u,hxu,hu⟩ := hloc x hx
  let w : (Σ i : C, Box (r i) p) → K :=
    fun j => if h : j.1 = i then u (h ▸ j.2) else 0
  refine ⟨w, ?_, ?_⟩
  · rw [Fintype.sum_sigma, Finset.sum_eq_single i]
    · simpa [w,chartMonomial] using hxu
    · intro j _ hj
      simp [w, hj, zero_pow (expChar_pos K p).ne']
    · simp
  · intro j
    dsimp [w]
    split
    · exact hu _
    · simp

/-- The local Hasse derivative lemma from finite affine charts, in the
exact format needed by the global subspace proof. -/
theorem exists_uniform_jet_bounds_of_affine_models (hp : 2 ≤ p)
    (E : Subfield K) (H : HeightSystem K V) (S : Finset V)
    (hs : ∀ i j, s i j ∈ R i)
    (hE : ∀ i (a : E), ∃ u : K, u ∈ R i ∧ u^p = (a : K))
    (hR : ∀ i, R i ≤ Subring.closure ((E : Set K) ∪ Set.range (s i)))
    (hcover : ∀ v, ∃ i, ModelAt (R i) (H.val v))
    (hπ : ∀ v, ∃ π : K, π ≠ 0 ∧ intOrder (H.val v) π = 1)
    (t : Fin d → K)
    (B : ∀ n, Module.Basis (Box d (p^n)) (powerField K p n) K)
    (hB : ∀ n b, B n b = ∏ k, t k ^ (b k).val) :
    ∃ c : V → ℤ, (∀ v, 0 ≤ c v) ∧ Function.HasFiniteSupport c ∧
      ∀ n, (∀ v, IntegralJetBound (B n) t (H.val v) (c v)) ∧
        (∀ v ∈ S, RelativeJetBound (B n) t (H.val v) (c v)) := by
  apply exists_uniform_jet_bounds_of_finite_generators (chartMonomial (p := p) r s) t H hp S B hB _ hπ
  intro v
  exact chart_integral_frobenius_generators r R s hp E hs hE hR (H.val v) (hcover v)

end Charts

end FrobeniusSubspace

#print axioms FrobeniusSubspace.affine_frobenius_finite

#print axioms FrobeniusSubspace.localize_affine_frobenius_finite
#print axioms FrobeniusSubspace.chart_integral_frobenius_generators
#print axioms FrobeniusSubspace.exists_uniform_jet_bounds_of_affine_models
