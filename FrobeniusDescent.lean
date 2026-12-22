module

public import FrobeniusIntrinsicCover
public import Mathlib.FieldTheory.Galois.Basic

@[expose] public section


/-!
# Algebraic descent of Frobenius-graph families

No intersection theory is needed for descent. A finite Frobenius sum
with coefficients over a common fixed constant field either vanishes
identically or is eventually nonzero. Cross multiplication then gives
descent of ratios under arbitrary field automorphisms.
-/
noncomputable section
open scoped BigOperators
open Function Set
namespace FrobeniusSubspace

section FrobeniusSums
variable {K : Type*} [Field K] {p : ℕ} [ExpChar K p]
variable (E : Subfield K) (f : ℕ)
variable {I J : Type*} [Fintype I] [Fintype J]

/-- A coordinate of a fixed family evaluated at the e-th q-power Frobenius. -/
def orbitSum (p f : ℕ) (b u : I → K) (e : ℕ) : K :=
  ∑ i, b i * u i ^ ((p^f)^e)

omit [ExpChar K p] in
theorem orbitSum_fixed_constant (hfix : ∀ a : E, (a : K)^(p^f) = (a : K))
    (a : E) (e : ℕ) : (a : K)^((p^f)^e) = (a : K) := by
  induction e with
  | zero => simp
  | succ e ih => rw [pow_succ, pow_mul, ih,hfix]

theorem orbitSum_sum_pow (g : I → K) (e : ℕ) :
    (∑ i, g i)^((p^f)^e) = ∑ i, (g i)^((p^f)^e) := by
  simp_rw [← pow_mul]
  exact map_sum (iterateFrobenius K p (f*e)) g Finset.univ

/-- Collapse an arbitrary finite coefficient tuple onto a constant-field
basis. Along powers fixing E, the new root tuple does not depend on e. -/
theorem orbitSum_reduce (hfix : ∀ a : E, (a : K)^(p^f) = (a : K))
    (b u : I → K) :
    ∃ (m : ℕ) (c w : Fin m → K), LinearIndependent E c ∧
      ∀ e, orbitSum p f b u e = orbitSum p f c w e := by
  classical
  let W := Submodule.span E (Set.range b)
  let _ : Module.Finite E W := Module.Finite.span_of_finite E (Set.finite_range b)
  let B := Module.finBasis E W
  let c : Fin (Module.finrank E W) → K := fun j => (B j : K)
  let z (i : I) : W := ⟨b i,Submodule.subset_span ⟨i,rfl⟩⟩
  let coeff (i : I) (j : Fin (Module.finrank E W)) : E := B.repr (z i) j
  let w (j : Fin (Module.finrank E W)) : K := ∑ i, (coeff i j : K) * u i
  have hc : LinearIndependent E c :=
    B.linearIndependent.map' W.subtype (LinearMap.ker_eq_bot.mpr Subtype.val_injective)
  have hb (i : I) : b i = ∑ j, (coeff i j : K) * c j := by
    have he := congrArg W.subtype (B.sum_repr (z i))
    symm
    simpa only [map_sum,map_smul,Submodule.subtype_apply,c,coeff,z,Subfield.smul_def,smul_eq_mul] using he
  refine ⟨Module.finrank E W,c,w,hc,?_⟩
  intro e
  unfold orbitSum
  simp_rw [hb,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [show w j = ∑ i, (coeff i j : K)*u i from rfl, orbitSum_sum_pow (p := p) f,
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_pow, orbitSum_fixed_constant E f hfix]
  ring

/-- Either the entire sequence is zero, or its zero set is finite. -/
theorem orbitSum_zero_dichotomy (hf : 0 < f)
    (hintersection : ∀ x : K, (∀ n, x ∈ powerField K p n) → x ∈ E)
    (hfix : ∀ a : E, (a : K)^(p^f) = (a : K)) (b u : I → K) :
    (∀ e, orbitSum p f b u e = 0) ∨ (∃ N, ∀ e ≥ N, orbitSum p f b u e ≠ 0) := by
  classical
  obtain ⟨m,c,w,hc,he⟩ := orbitSum_reduce E f hfix b u
  by_cases h : ∃ i, w i ≠ 0
  · right
    obtain ⟨N,hN⟩ := eventually_nonzero_power_sum p E hintersection c w hc h
    refine ⟨N,?_⟩
    intro e hle
    rw [he,orbitSum]
    simp_rw [← pow_mul]
    exact hN (f*e) (hle.trans (Nat.le_mul_of_pos_left e hf))
  · left
    push Not at h
    intro e
    rw [he,orbitSum]
    simp [h,zero_pow (pow_ne_zero _ (pow_ne_zero _ (expChar_pos K p).ne'))]

/-- Unbounded zero indices force an identity at every exponent. -/
theorem orbitSum_zero_of_unbounded_zeros (hf : 0 < f)
    (hintersection : ∀ x : K, (∀ n, x ∈ powerField K p n) → x ∈ E)
    (hfix : ∀ a : E, (a : K)^(p^f) = (a : K)) (b u : I → K)
    (hzero : ∀ n : ℕ, ∃ e ≥ n, orbitSum p f b u e = 0) :
    ∀ e, orbitSum p f b u e = 0 := by
  rcases orbitSum_zero_dichotomy E f hf hintersection hfix b u with h | ⟨N,hN⟩
  · exact h
  · obtain ⟨e,he,hz⟩ := hzero N
    exact (hN e he hz).elim

omit [ExpChar K p] in
theorem orbitSum_map (σ : K ≃+* K) (b u : I → K) (e : ℕ) :
    σ (orbitSum p f b u e) = orbitSum p f (fun i => σ (b i)) (fun i => σ (u i)) e := by
  simp [orbitSum,map_sum,map_mul,map_pow]

omit [ExpChar K p] in
theorem orbitSum_mul (b u : I → K) (c v : J → K) (e : ℕ) :
    orbitSum p f b u e * orbitSum p f c v e =
      orbitSum p f (fun ij : I × J => b ij.1*c ij.2)
        (fun ij : I × J => u ij.1*v ij.2) e := by
  unfold orbitSum
  rw [Finset.sum_mul,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [mul_pow]
  ring

omit [ExpChar K p] in
theorem orbitSum_sub (b u : I → K) (c v : J → K) (e : ℕ) :
    orbitSum p f b u e - orbitSum p f c v e =
      orbitSum p f (Sum.elim b (fun j => -c j)) (Sum.elim u v) e := by
  unfold orbitSum
  rw [Fintype.sum_sum_type]
  simp [sub_eq_add_neg,Finset.sum_neg_distrib]

end FrobeniusSums

section ConstantExponent
variable {K : Type*} [Field K] {p : ℕ} [CharP K p]

/-- Choose a prime-power Frobenius that fixes the entire finite
constant field, without assuming an externally given exponent. -/
theorem exists_constant_frobenius (E : Subfield K) [Finite E] :
    ∃ f : ℕ, 0 < f ∧ ∀ a : E, (a : K)^(p^f) = (a : K) := by
  classical
  let _ : Fintype E := Fintype.ofFinite E
  let _ : CharP E p := Subfield.charP E p
  obtain ⟨f,_,hf⟩ := FiniteField.card E p
  refine ⟨f, f.property, ?_⟩
  intro a
  rw [← hf]
  exact_mod_cast FiniteField.pow_card a

end ConstantExponent

section Descent
variable {K : Type*} [Field K] {p : ℕ} [ExpChar K p]
variable (E : Subfield K) (f : ℕ)
variable {I J : Type*} [Fintype I] [Fintype J]

omit [ExpChar K p] in
/-- Cross-multiplied difference between an automorphic image of a ratio
and the original ratio is itself a fixed Frobenius sum. -/
theorem ratio_cross_difference (σ : K ≃+* K) (b u : I → K) (c v : J → K) :
    ∃ (a w : (I × J) ⊕ (I × J) → K), ∀ e,
      σ (orbitSum p f b u e) * orbitSum p f c v e -
        orbitSum p f b u e * σ (orbitSum p f c v e) = orbitSum p f a w e := by
  refine ⟨Sum.elim (fun ij => σ (b ij.1)*c ij.2) (fun ij => -(b ij.1*σ (c ij.2))),
    Sum.elim (fun ij => σ (u ij.1)*v ij.2) (fun ij => u ij.1*σ (v ij.2)),?_⟩
  intro e
  rw [orbitSum_map f σ,orbitSum_map f σ,orbitSum_mul f,orbitSum_mul f,orbitSum_sub f]

/-- An automorphism fixing arbitrarily late defined terms of a ratio
fixes every defined term, provided q fixes the constant subfield. -/
theorem orbitRatio_fixed_of_unbounded_fixed (hf : 0 < f)
    (hintersection : ∀ x : K, (∀ n, x ∈ powerField K p n) → x ∈ E)
    (hfix : ∀ a : E, (a : K)^(p^f) = (a : K))
    (σ : K ≃+* K) (b u : I → K) (c v : J → K)
    (hhit : ∀ n : ℕ, ∃ e ≥ n, orbitSum p f c v e ≠ 0 ∧
      σ (orbitSum p f b u e / orbitSum p f c v e) =
        orbitSum p f b u e / orbitSum p f c v e) :
    ∀ e, orbitSum p f c v e ≠ 0 →
      σ (orbitSum p f b u e / orbitSum p f c v e) =
        orbitSum p f b u e / orbitSum p f c v e := by
  obtain ⟨a,w,hw⟩ := ratio_cross_difference (p := p) f σ b u c v
  have hz : ∀ n : ℕ, ∃ e ≥ n, orbitSum p f a w e = 0 := by
    intro n
    obtain ⟨e,he,hd,hfixed⟩ := hhit n
    refine ⟨e,he,?_⟩
    rw [← hw,sub_eq_zero]
    rw [map_div₀] at hfixed
    exact (div_eq_div_iff ((map_ne_zero σ).mpr hd) hd).mp hfixed
  have h := orbitSum_zero_of_unbounded_zeros E f hf hintersection hfix a w hz
  intro e hd
  rw [map_div₀]
  apply (div_eq_div_iff ((map_ne_zero σ).mpr hd) hd).mpr
  exact sub_eq_zero.mp ((hw e).trans (h e))

/-- Descent to a fixed subfield. The family of automorphisms can be
any index type; finiteness is not needed, as each identity holds at
every defined exponent, not merely on a tail. -/
theorem orbitRatio_mem_subfield_of_unbounded
    (hf : 0 < f) (hintersection : ∀ x : K, (∀ n, x ∈ powerField K p n) → x ∈ E)
    (hfix : ∀ a : E, (a : K)^(p^f) = (a : K))
    (K0 : Subfield K) {G : Type*} (σ : G → K ≃+* K)
    (hfixed : ∀ x : K, x ∈ K0 ↔ ∀ g, σ g x = x)
    (b u : I → K) (c v : J → K)
    (hhit : ∀ n : ℕ, ∃ e ≥ n, orbitSum p f c v e ≠ 0 ∧
      orbitSum p f b u e / orbitSum p f c v e ∈ K0) :
    ∀ e, orbitSum p f c v e ≠ 0 →
      orbitSum p f b u e / orbitSum p f c v e ∈ K0 := by
  intro e he
  apply (hfixed _).mpr
  intro g
  apply orbitRatio_fixed_of_unbounded_fixed E f hf hintersection hfix (σ g) b u c v _ e he
  intro n
  obtain ⟨i,hi,hd,hm⟩ := hhit n
  exact ⟨i,hi,hd,(hfixed _).mp hm g⟩

/-- The descent theorem for a finite Galois extension, with the subfield
of scalars identified automatically by the fundamental theorem of Galois theory. -/
theorem orbitRatio_galois_descent {K0 : Type*} [Field K0] [Algebra K0 K]
    [FiniteDimensional K0 K] [IsGalois K0 K]
    (hf : 0 < f)
    (hfix : ∀ a : intrinsicConstants K p, (a : K)^(p^f) = (a : K))
    (b u : I → K) (c v : J → K)
    (hhit : ∀ n : ℕ, ∃ e ≥ n, orbitSum p f c v e ≠ 0 ∧
      orbitSum p f b u e / orbitSum p f c v e ∈ Set.range (algebraMap K0 K)) :
    ∀ e, orbitSum p f c v e ≠ 0 →
      orbitSum p f b u e / orbitSum p f c v e ∈ Set.range (algebraMap K0 K) := by
  let E := intrinsicConstants K p
  let S := (algebraMap K0 K).fieldRange
  let σ : (K ≃ₐ[K0] K) → K ≃+* K := fun g => g.toRingEquiv
  have hfixed (x : K) : x ∈ S ↔ ∀ g, σ g x = x :=
    IsGalois.mem_range_algebraMap_iff_fixed (F := K0) (E := K) x
  exact orbitRatio_mem_subfield_of_unbounded E f hf
    (fun x hx => (mem_intrinsicConstants x).mpr hx) hfix S σ hfixed b u c v hhit

end Descent

section TwoCoordinates
variable {K : Type*} [Field K] {J : Type*} [Fintype J]

/-- A nonzero two-coordinate normal containing (a,1) yields a defined
ratio of two fixed Frobenius sums. -/
theorem blockNormal_two_ratio (p f e : ℕ) (b : J → K) (u : Fin 2 × J → K)
    (a : K) (hne : ∃ i, blockNormal ((p^f)^e) b u i ≠ 0)
    (hrel : ∑ i, (![a, 1] : Fin 2 → K) i * blockNormal ((p^f)^e) b u i = 0) :
    orbitSum p f b (fun j => u (0,j)) e ≠ 0 ∧
      a = orbitSum p f (fun j => -b j) (fun j => u (1,j)) e /
        orbitSum p f b (fun j => u (0,j)) e := by
  rw [Fin.sum_univ_two] at hrel
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, one_mul] at hrel
  have hn : blockNormal ((p^f)^e) b u 0 ≠ 0 := by
    intro h
    have h1 : blockNormal ((p^f)^e) b u 1 = 0 := by simpa [h] using hrel
    obtain ⟨i,hi⟩ := hne
    fin_cases i <;> contradiction
  refine ⟨hn, (eq_div_iff hn).mpr ?_⟩
  have he : a * blockNormal ((p^f)^e) b u 0 = -blockNormal ((p^f)^e) b u 1 :=
    eq_neg_of_add_eq_zero_left hrel
  simpa only [blockNormal, orbitSum, Finset.sum_neg_distrib, neg_mul] using he

end TwoCoordinates
end FrobeniusSubspace

#print axioms FrobeniusSubspace.orbitSum_zero_dichotomy
#print axioms FrobeniusSubspace.orbitRatio_mem_subfield_of_unbounded

#print axioms FrobeniusSubspace.orbitRatio_galois_descent
#print axioms FrobeniusSubspace.blockNormal_two_ratio

#print axioms FrobeniusSubspace.exists_constant_frobenius
