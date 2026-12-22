module

public import FrobeniusGeometricCover
public import Mathlib.Analysis.SpecificLimits.Normed

@[expose] public section


/-!
# Auxiliary spaces without Hilbert polynomials

For a finite family of coefficients, take spans of bounded monomials.
Their dimensions grow at most polynomially, so two consecutive spaces
must have dimension ratio arbitrarily close to one. This proves the
auxiliary-space existence needed for the subspace theorem in any field
extension, without geometric dimension theory.
-/
noncomputable section
open scoped BigOperators
open Function Set Filter
namespace FrobeniusSubspace

section Growth

/-- A positive polynomially bounded sequence cannot have a uniform
multiplicative growth factor strictly larger than one. All inequalities
in the conclusion are integer inequalities. -/
theorem exists_small_growth_step (F : ℕ → ℕ) (k P Q : ℕ)
    (hF : ∀ m, 0 < F m) (hbound : ∀ m, F m ≤ (m+1)^k)
    (hQ : 0 < Q) :
    ∃ m, P * F (m+1) < (P+Q) * F m := by
  by_cases hP : P = 0
  · exact ⟨0, by simp [hP, hQ, hF]⟩
  by_contra hn
  push Not at hn
  let r : ℝ := ((P : ℝ)+Q)/P
  have hP' : 0 < (P : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hP
  have hQ' : 0 < (Q : ℝ) := by exact_mod_cast hQ
  have hr : 1 < r := by dsimp [r]; rw [lt_div_iff₀ hP']; linarith
  have hr0 : 0 < r := by linarith
  have hg (m : ℕ) : r * (F m : ℝ) ≤ (F (m+1) : ℝ) := by
    have h : ((P : ℝ)+Q)*(F m : ℝ) ≤ (P : ℝ)*(F (m+1) : ℝ) := by
      exact_mod_cast hn m
    dsimp [r]
    rw [div_mul_eq_mul_div, div_le_iff₀ hP']
    linarith
  have hlow (m : ℕ) : r^m ≤ (F m : ℝ) := by
    induction m with
    | zero =>
      have hh := hF 0
      simpa using (show (1 : ℝ) ≤ (F 0 : ℝ) by exact_mod_cast hh)
    | succ m ih =>
      rw [pow_succ']
      exact (mul_le_mul_of_nonneg_left ih hr0.le).trans (hg m)
  have hpoly (m : ℕ) : r^m ≤ ((m : ℝ)+1)^k := (hlow m).trans (by exact_mod_cast hbound m)
  have hlim := tendsto_pow_const_div_const_pow_of_one_lt k hr
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hlim.eventually_lt_const (show 0 < 1/r by positivity))
  have h1 := hN (N+1) (by omega)
  have h2 := hpoly N
  have h3 : (1/r : ℝ) ≤ (((N+1 : ℕ) : ℝ)^k) / r^(N+1) := by
    rw [le_div_iff₀ (pow_pos hr0 _), pow_succ', ← mul_assoc, one_div,
      inv_mul_cancel₀ hr0.ne', one_mul]
    exact_mod_cast h2
  exact (not_lt_of_ge h3) h1

end Growth

section Spaces
variable {K : Type*} [Field K] (E : Subfield K)
variable {G : Type*} [Fintype G] (g : G → K)

/-- All exponents are between 0 and m (inclusive). -/
def auxMonomial (m : ℕ) (b : G → Fin (m+1)) : K :=
  ∏ i, g i ^ (b i).val

def auxSpace (m : ℕ) : Submodule E K :=
  Submodule.span E (Set.range (auxMonomial g m))

instance auxSpace_finite (m : ℕ) : Module.Finite E (auxSpace E g m) :=
  Module.Finite.span_of_finite E (Set.finite_range _)

theorem auxSpace_one (m : ℕ) : (1 : K) ∈ auxSpace E g m := by
  apply Submodule.subset_span
  refine ⟨fun _ => 0, ?_⟩
  simp [auxMonomial]

theorem auxSpace_finrank_pos (m : ℕ) : 0 < Module.finrank E (auxSpace E g m) := by
  apply Module.finrank_pos_iff_exists_ne_zero.mpr
  refine ⟨⟨1, auxSpace_one E g m⟩, ?_⟩
  intro h
  have hh : (1 : K) = 0 := congrArg Subtype.val h
  exact one_ne_zero hh

theorem auxSpace_finrank_le (m : ℕ) :
    Module.finrank E (auxSpace E g m) ≤ (m+1)^(Fintype.card G) := by
  classical
  have h := finrank_range_le_card (R := E) (auxMonomial g m)
  unfold auxSpace
  change Module.finrank E (Submodule.span E (Set.range (auxMonomial g m))) ≤ _
  refine h.trans ?_
  rw [Fintype.card_fun]
  simp

/-- Multiplication by a generator increases the exponent bound by one. -/
theorem auxMonomial_mul (m : ℕ) (j : G) (a : G → Fin (m+1)) :
    ∃ b : G → Fin (m+2), auxMonomial g (m+1) b = g j * auxMonomial g m a := by
  classical
  let b : G → Fin (m+2) := fun i =>
    ⟨(a i).val + (if i=j then 1 else 0), by
      have hh := (a i).isLt
      split <;> omega⟩
  refine ⟨b, ?_⟩
  unfold auxMonomial
  simp only [b, pow_add, Finset.prod_mul_distrib]
  have he : (∏ i : G, g i ^ (if i=j then 1 else 0)) = g j := by
    rw [Finset.prod_eq_single j]
    · simp
    · intro i _ hi
      simp [hi]
    · simp
  rw [he, mul_comm]

theorem auxSpace_mul_mem (m : ℕ) (j : G) (x : K) (hx : x ∈ auxSpace E g m) :
    g j*x ∈ auxSpace E g (m+1) := by
  unfold auxSpace at hx
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a,rfl⟩ := hx
    obtain ⟨b,hb⟩ := auxMonomial_mul g m j a
    exact Submodule.subset_span ⟨b,hb⟩
  | zero => simp
  | add x y hx hy h1 h2 =>
    rw [mul_add]
    exact Submodule.add_mem _ h1 h2
  | smul a x hx h =>
    have he : g j * (a • x) = a • (g j*x) := by
      change g j*((a : K)*x) = (a : K)*(g j*x)
      ring
    rw [he]
    exact Submodule.smul_mem _ _ h

/-- Existential auxiliary bases with a strict multiplicative dimension
gap. The conclusion gives all coefficient vectors in the larger basis. -/
theorem exists_auxiliary_bases (P Q : ℕ) (hQ : 0 < Q) :
    ∃ (M N : ℕ) (a : Fin M → K) (b : Fin N → K),
      0 < M ∧ 0 < N ∧ LinearIndependent E a ∧ LinearIndependent E b ∧
      (∃ i, a i ≠ 0) ∧ (∃ i, b i ≠ 0) ∧
      P*N < (P+Q)*M ∧
      ∀ j i, ∃ u : Fin N → E, (∑ l, u l • b l) = a i * g j := by
  classical
  let F : ℕ → ℕ := fun m => Module.finrank E (auxSpace E g m)
  obtain ⟨m, hm⟩ := exists_small_growth_step F (Fintype.card G) P Q
    (auxSpace_finrank_pos E g) (auxSpace_finrank_le E g) hQ
  let A := Module.finBasis E (auxSpace E g m)
  let B := Module.finBasis E (auxSpace E g (m+1))
  let a : Fin (F m) → K := fun i => (A i : K)
  let b : Fin (F (m+1)) → K := fun i => (B i : K)
  have ha : LinearIndependent E a := A.linearIndependent.map' (auxSpace E g m).subtype (LinearMap.ker_eq_bot.mpr Subtype.val_injective)
  have hb : LinearIndependent E b := B.linearIndependent.map' (auxSpace E g (m+1)).subtype (LinearMap.ker_eq_bot.mpr Subtype.val_injective)
  have hM : 0 < F m := auxSpace_finrank_pos E g m
  have hN : 0 < F (m+1) := auxSpace_finrank_pos E g (m+1)
  refine ⟨F m,F (m+1),a,b,hM,hN,ha,hb,⟨⟨0,hM⟩,ha.ne_zero _⟩,
    ⟨⟨0,hN⟩,hb.ne_zero _⟩,hm,?_⟩
  intro j i
  have hmem : a i * g j ∈ auxSpace E g (m+1) := by
    rw [mul_comm]
    exact auxSpace_mul_mem E g m j (a i) (A i).property
  let z : auxSpace E g (m+1) := ⟨a i*g j,hmem⟩
  refine ⟨fun l => B.repr z l, ?_⟩
  have h := B.sum_repr z
  have hh := congrArg (auxSpace E g (m+1)).subtype h
  simpa only [map_sum, map_smul, Submodule.subtype_apply, b, z] using hh

end Spaces
end FrobeniusSubspace

#print axioms FrobeniusSubspace.exists_small_growth_step
#print axioms FrobeniusSubspace.auxSpace_mul_mem
#print axioms FrobeniusSubspace.exists_auxiliary_bases
