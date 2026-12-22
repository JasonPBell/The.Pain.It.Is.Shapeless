module

public import FrobeniusOrbitRings

@[expose] public section


/-! # Frobenius-graph height specialization without the Hodge index theorem

Only the minimal bidegrees of a bivariate relation and its transpose
are needed. This result gives the leading asymptotic, not an explicit
square-root error. The geometric identification of the two degrees
with function-field extension degrees is kept separate.
-/
noncomputable section
open scoped BigOperators
open Function Set Filter MvPolynomial Topology
namespace FrobeniusSubspace

section Specialization
variable {K V : Type*} [Field K] {p : ℕ} [ExpChar K p]
variable (H : HeightSystem K V)

omit [ExpChar K p] in
theorem isOrbitSum_power (f : ℕ) (t : K) :
    IsOrbitSum p f (fun e => t^((p^f)^e)) := by
  refine ⟨1, fun _ => 1, fun _ => t, ?_⟩
  funext e
  simp [orbitSum]

/-- The actual leading height of Frobenius specializations once
the minimal bidegree relation and its transpose have been identified.
All nonvanishing needed for the auxiliary denominators is proved
internally using the algebraic orbit dichotomy. -/
theorem tendsto_frobenius_specialization_height
    (E : Subfield K) (f : ℕ) (hf : 0 < f) (hq : 1 < p^f)
    (hintersection : ∀ x : K, (∀ n, x ∈ powerField K p n) → x ∈ E)
    (hfix : ∀ a : E, (a : K)^(p^f) = (a : K)) (t : K)
    (y : ℕ → K) (hy : IsOrbitRatio p f y)
    (s r : ℕ) (hs : 0 < s) (hr : 0 < r)
    (P R : MvPolynomial (Fin 2) K) (hP : P ≠ 0) (hR : R ≠ 0)
    (hP0 : P.degreeOf 0 ≤ s) (hP1 : P.degreeOf 1 = r)
    (hR0 : R.degreeOf 0 ≤ r) (hR1 : R.degreeOf 1 = s)
    (hPrel : ∀ᶠ e in atTop, MvPolynomial.eval ![t^((p^f)^e), y e] P = 0)
    (hRrel : ∀ᶠ e in atTop, MvPolynomial.eval ![y e, t^((p^f)^e)] R = 0)
    (hPmin : ∀ B : MvPolynomial (Fin 2) K, B ≠ 0 →
      (∀ᶠ e in atTop, MvPolynomial.eval ![t^((p^f)^e), y e] B = 0) → r ≤ B.degreeOf 1)
    (hRmin : ∀ B : MvPolynomial (Fin 2) K, B ≠ 0 →
      (∀ᶠ e in atTop, MvPolynomial.eval ![y e, t^((p^f)^e)] B = 0) → s ≤ B.degreeOf 1) :
    Tendsto (fun e => (H.height (y e) : ℝ) / ((p^f : ℕ) : ℝ)^e) atTop
      (𝓝 ((s : ℝ)*(H.height t : ℝ)/r)) := by
  let x : ℕ → K := fun e => t^((p^f)^e)
  let Q : ℕ → ℝ := fun e => ((p^f : ℕ) : ℝ)^e
  have hx : IsOrbitRatio p f x := isOrbitRatio_of_sum p f (isOrbitSum_power f t)
  have hPregular := eventually_eval_ne_zero_of_minimal_relation p f E hf hintersection hfix x y hx hy r hPmin
  have hRregular := eventually_eval_ne_zero_of_minimal_relation p f E hf hintersection hfix y x hy hx s hRmin
  have hQ : Tendsto Q atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by exact_mod_cast hq)
  have hheight (e : ℕ) : (H.height (x e) : ℝ) = Q e * (H.height t : ℝ) := by
    dsimp [x,Q]
    rw [H.height_pow]
    push_cast
    rfl
  apply normalized_height_limit_of_comparisons (s := s) (r := r) hs hr Q
    (fun e => (H.height (y e) : ℝ)) (H.height t : ℝ) (by exact_mod_cast H.height_nonneg t) hQ
  · intro N hN
    obtain ⟨C,hC⟩ := eventually_height_comparison H x y P hP s r hr hP0 hP1 hPrel hPregular N hN
    refine ⟨(C : ℝ),?_⟩
    filter_upwards [hC] with e he
    have hN' : 1 ≤ N := by omega
    have hrN : r ≤ r*N := by simpa using Nat.mul_le_mul_left r hN'
    have hle : r-1 ≤ r*N := by omega
    have hr1 : 1 ≤ r := by omega
    have hcast := (show ((r*N-(r-1) : ℕ) : ℝ)*(H.height (y e) : ℝ) ≤
      ((s*N : ℕ) : ℝ)*(H.height (x e) : ℝ)+(C : ℝ) by exact_mod_cast he)
    rw [Nat.cast_sub hle,Nat.cast_sub hr1,Nat.cast_mul,Nat.cast_mul,hheight] at hcast
    norm_num at hcast
    linarith only [hcast]
  · intro N hN
    obtain ⟨C,hC⟩ := eventually_height_comparison H y x R hR r s hs hR0 hR1 hRrel hRregular N hN
    refine ⟨(C : ℝ),?_⟩
    filter_upwards [hC] with e he
    have hN' : 1 ≤ N := by omega
    have hsN : s ≤ s*N := by simpa using Nat.mul_le_mul_left s hN'
    have hle : s-1 ≤ s*N := by omega
    have hs1 : 1 ≤ s := by omega
    have hcast := (show ((s*N-(s-1) : ℕ) : ℝ)*(H.height (x e) : ℝ) ≤
      ((r*N : ℕ) : ℝ)*(H.height (y e) : ℝ)+(C : ℝ) by exact_mod_cast he)
    rw [Nat.cast_sub hle,Nat.cast_sub hs1,Nat.cast_mul,Nat.cast_mul,hheight] at hcast
    norm_num at hcast
    linarith only [hcast]

end Specialization
end FrobeniusSubspace

#print axioms FrobeniusSubspace.tendsto_frobenius_specialization_height
