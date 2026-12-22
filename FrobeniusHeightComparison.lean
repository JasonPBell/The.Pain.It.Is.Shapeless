module

public import FrobeniusPolynomialHeight
public import Mathlib.Analysis.SpecificLimits.Basic

@[expose] public section


/-! # Algebraic height comparison and the leading specialization height

The polynomial relation is allowed to be arbitrary, but it must have
minimal degree in the variable whose height is being bounded (in the
sense of the eventual nonvanishing hypothesis). No surface theory is
used. The two partial-degree bounds imply the leading asymptotic.
-/
noncomputable section
open scoped BigOperators
open Function Set Filter MvPolynomial
open Topology
namespace FrobeniusSubspace
section Comparison
variable {K V : Type*} [Field K]
variable (H : HeightSystem K V)

/-- With a fixed bidegree relation, the low-strip identity proves an
arbitrarily sharp upper height comparison. -/
theorem eventually_height_comparison
    (x y : ℕ → K) (P : MvPolynomial (Fin 2) K) (hP : P ≠ 0)
    (s r : ℕ) (hr : 0 < r) (hdeg₀ : P.degreeOf 0 ≤ s) (hdeg₁ : P.degreeOf 1 = r)
    (hrel : ∀ᶠ e in atTop, eval ![x e,y e] P = 0)
    (hregular : ∀ B : MvPolynomial (Fin 2) K, B ≠ 0 → B.degreeOf 1 < r →
      ∀ᶠ e in atTop, eval ![x e,y e] B ≠ 0)
    (N : ℕ) (hN : 0 < N) :
    ∃ C : ℤ, ∀ᶠ e in atTop,
      ((r*N : ℕ) - (r-1) : ℕ) * H.height (y e) ≤
        (s*N : ℕ) * H.height (x e) + C := by
  have hN' : 1 ≤ N := by omega
  have hm : s ≤ s*N := by simpa using Nat.mul_le_mul_left s hN'
  have hn : r ≤ r*N := by simpa using Nat.mul_le_mul_left r hN'
  have hgap : s*N*(r) < (s*N+1)*r := by
    rw [Nat.add_mul]
    omega
  obtain ⟨A,B,C,hA,hB,hBn,he⟩ := exists_low_strip_identity K P hP s r
    (s*N) (r*N) hr hdeg₀ hdeg₁ hm hn (by simpa [mul_assoc,mul_left_comm,mul_comm] using hgap)
  have hBdeg : B.degreeOf 1 < r := by
    have hh := ((rectPoly_mem_iff K _ _ _).mp hB).2
    omega
  refine ⟨H.polynomialCost A B,?_⟩
  filter_upwards [hrel,hregular B hBn hBdeg] with e hzero hb
  have hev := congrArg (MvPolynomial.eval ![x e,y e]) he
  simp only [map_add,map_mul,map_pow,eval_X,hzero,zero_mul] at hev
  have heq : eval ![x e,y e] A / eval ![x e,y e] B = -(y e)^(r*N) := by
    apply (div_eq_iff hb).mpr
    rw [neg_mul]
    have hh : eval ![x e,y e] A + (y e)^(r*N)*eval ![x e,y e] B = 0 := by
      simpa using hev
    exact eq_neg_of_add_eq_zero_left hh
  have hh := H.height_bivariate_ratio_le A B (s*N) (r-1) hA hB (x e) (y e) hb
  rw [heq,H.height_neg,H.height_pow] at hh
  have hd : (r*N-(r-1) : ℕ) + (r-1) = r*N := by omega
  have hd' := congrArg (fun z : ℕ => (z : ℤ)) hd
  push_cast at hd'
  push_cast at hh ⊢
  have hd'' := congrArg (fun z : ℤ => z * H.height (y e)) hd'
  nlinarith only [hh,hd'']

/-- Normalized heights converge from the two families of strip
inequalities. The input x has exact scale Q*a; the constants in each
inequality may depend on N but not on the specialization exponent. -/
theorem normalized_height_limit_of_comparisons
    (s r : ℕ) (hs : 0 < s) (hr : 0 < r)
    (Q z : ℕ → ℝ) (a : ℝ) (ha : 0 ≤ a)
    (hQ : Tendsto Q atTop atTop)
    (hupper : ∀ N : ℕ, 0 < N → ∃ C : ℝ, ∀ᶠ e in atTop,
      ((r : ℝ)*N-r+1)*z e ≤ (s : ℝ)*N*a*Q e+C)
    (hlower : ∀ N : ℕ, 0 < N → ∃ C : ℝ, ∀ᶠ e in atTop,
      ((s : ℝ)*N-s+1)*a*Q e ≤ (r : ℝ)*N*z e+C) :
    Tendsto (fun e => z e / Q e) atTop (𝓝 ((s : ℝ)*a/r)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  let d : ℝ := (s : ℝ)*a/r
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  have hs' : (0 : ℝ) < s := by exact_mod_cast hs
  have hd : 0 ≤ d := by dsimp [d]; positivity
  have hrd : (r : ℝ)*d = (s : ℝ)*a := by
    dsimp [d]
    field_simp
  let M : ℝ := max ((r-1 : ℝ)*(d+ε)) ((s-1 : ℝ)*a)
  obtain ⟨k,hk⟩ := exists_nat_gt (M / ((r : ℝ)*ε))
  let N := k+1
  have hN : 0 < N := by omega
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hkN : (k : ℝ) ≤ N := by exact_mod_cast (show k ≤ N by omega)
  have hNbig : M < (r : ℝ)*N*ε := by
    have h := (div_lt_iff₀ (mul_pos hr' hε)).mp (hk.trans_le hkN)
    linarith only [h]
  let U : ℝ := (r : ℝ)*N-r+1
  let L : ℝ := (r : ℝ)*N
  have hU : 0 < U := by
    have hNr' : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
    dsimp [U]
    nlinarith [mul_le_mul_of_nonneg_left hNr' hr'.le]
  have hL : 0 < L := mul_pos hr' hNr
  have hmarginU : (s : ℝ)*N*a < U*(d+ε) := by
    have h := (le_max_left _ _).trans_lt hNbig
    dsimp [U]
    have hrdN := congrArg (fun z : ℝ => z*N) hrd
    linarith only [h,hrdN]
  have hmarginL : L*(d-ε) < ((s : ℝ)*N-s+1)*a := by
    have h := (le_max_right _ _).trans_lt hNbig
    dsimp [L]
    have hrdN := congrArg (fun z : ℝ => z*N) hrd
    linarith only [h,hrdN]
  let δU := U*(d+ε)-(s : ℝ)*N*a
  let δL := ((s : ℝ)*N-s+1)*a-L*(d-ε)
  have hδU : 0 < δU := sub_pos.mpr hmarginU
  have hδL : 0 < δL := sub_pos.mpr hmarginL
  obtain ⟨C,hC⟩ := hupper N hN
  obtain ⟨C',hC'⟩ := hlower N hN
  have hlarge : ∀ᶠ e in atTop, max 1 (max (C/δU+1) (C'/δL+1)) ≤ Q e :=
    hQ.eventually_ge_atTop _
  have hfinish : ∀ᶠ e in atTop, dist (z e / Q e) d < ε := by
    filter_upwards [hC,hC',hlarge] with e hu hl hq
    have hqpos : 0 < Q e := lt_of_lt_of_le zero_lt_one ((le_max_left _ _).trans hq)
    have hqU : C/δU < Q e := by
      have hh := (le_max_left (C/δU+1) (C'/δL+1)).trans ((le_max_right _ _).trans hq)
      linarith
    have hqL : C'/δL < Q e := by
      have hh := (le_max_right (C/δU+1) (C'/δL+1)).trans ((le_max_right _ _).trans hq)
      linarith
    have huc := (div_lt_iff₀ hδU).mp hqU
    have hlc := (div_lt_iff₀ hδL).mp hqL
    have hu' : z e < (d+ε)*Q e := by
      apply (mul_lt_mul_iff_right₀ hU).mp
      dsimp [δU] at huc
      change U*z e ≤ _ at hu
      nlinarith only [hu,huc]
    have hl' : (d-ε)*Q e < z e := by
      apply (mul_lt_mul_iff_right₀ hL).mp
      dsimp [δL] at hlc
      change _ ≤ L*z e+C' at hl
      nlinarith only [hl,hlc]
    rw [Real.dist_eq,abs_lt]
    have h1 := (div_lt_iff₀ hqpos).mpr hu'
    have h2 := (lt_div_iff₀ hqpos).mpr hl'
    constructor <;> linarith
  exact eventually_atTop.mp hfinish

end Comparison
end FrobeniusSubspace

#print axioms FrobeniusSubspace.eventually_height_comparison
#print axioms FrobeniusSubspace.normalized_height_limit_of_comparisons
