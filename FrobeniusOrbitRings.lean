module

public import FrobeniusHeightComparison

@[expose] public section


/-! # The rings of Frobenius sums and eventual ratios

This makes the eventual-nonvanishing lemma usable for arbitrary
polynomial expressions in specialized Frobenius-graph ratios.
-/
noncomputable section
open scoped BigOperators
open Function Set Filter MvPolynomial
namespace FrobeniusSubspace

section OrbitRings
variable {K : Type*} [Field K] (p f : ℕ)

/-- A sequence represented by a fixed finite Frobenius sum. -/
def IsOrbitSum (a : ℕ → K) : Prop :=
  ∃ m : ℕ, ∃ b u : Fin m → K, a = orbitSum p f b u

theorem isOrbitSum_of_fintype {I : Type*} [Fintype I] (b u : I → K) :
    IsOrbitSum p f (orbitSum p f b u) := by
  classical
  let E := Fintype.equivFin I
  refine ⟨Fintype.card I, b ∘ E.symm, u ∘ E.symm, ?_⟩
  funext e
  unfold orbitSum
  exact (Equiv.sum_comp E.symm (fun i => b i*u i^((p^f)^e))).symm

theorem isOrbitSum_const (a : K) : IsOrbitSum p f (fun _ => a) := by
  refine ⟨1,fun _ => a,fun _ => 1,?_⟩
  funext e
  simp [orbitSum]

theorem isOrbitSum_neg {a : ℕ → K} (ha : IsOrbitSum p f a) :
    IsOrbitSum p f (-a) := by
  obtain ⟨m,b,u,rfl⟩ := ha
  refine ⟨m,fun i => -b i,u,?_⟩
  funext e
  simp [orbitSum,Finset.sum_neg_distrib]

theorem isOrbitSum_add {a b : ℕ → K} (ha : IsOrbitSum p f a) (hb : IsOrbitSum p f b) :
    IsOrbitSum p f (a+b) := by
  obtain ⟨m,c,u,rfl⟩ := ha
  obtain ⟨n,d,v,rfl⟩ := hb
  have he : orbitSum p f c u + orbitSum p f d v =
      orbitSum p f (Sum.elim c d) (Sum.elim u v) := by
    funext e
    simp [orbitSum,Fintype.sum_sum_type]
  rw [he]
  exact isOrbitSum_of_fintype p f _ _

theorem isOrbitSum_mul {a b : ℕ → K} (ha : IsOrbitSum p f a) (hb : IsOrbitSum p f b) :
    IsOrbitSum p f (a*b) := by
  obtain ⟨m,c,u,rfl⟩ := ha
  obtain ⟨n,d,v,rfl⟩ := hb
  have he : orbitSum p f c u * orbitSum p f d v =
      orbitSum p f (fun ij : Fin m × Fin n => c ij.1*d ij.2)
        (fun ij => u ij.1*v ij.2) := by
    funext e
    exact orbitSum_mul f c u d v e
  rw [he]
  exact isOrbitSum_of_fintype p f _ _

/-- A sequence which eventually agrees with a ratio of fixed Frobenius
sums, and whose denominator is eventually nonzero. -/
def IsOrbitRatio (a : ℕ → K) : Prop :=
  ∃ b c : ℕ → K, IsOrbitSum p f b ∧ IsOrbitSum p f c ∧
    ∀ᶠ e in atTop, c e ≠ 0 ∧ a e = b e / c e

theorem isOrbitRatio_of_sum {a : ℕ → K} (ha : IsOrbitSum p f a) :
    IsOrbitRatio p f a :=
  ⟨a,1,ha,isOrbitSum_const p f 1,Eventually.of_forall (by simp)⟩

theorem isOrbitRatio_neg {a : ℕ → K} (ha : IsOrbitRatio p f a) :
    IsOrbitRatio p f (-a) := by
  obtain ⟨b,c,hb,hc,he⟩ := ha
  refine ⟨-b,c,isOrbitSum_neg p f hb,hc,?_⟩
  filter_upwards [he] with e ⟨hne,ha⟩
  simp [hne,ha,neg_div]

theorem isOrbitRatio_add {a b : ℕ → K} (ha : IsOrbitRatio p f a) (hb : IsOrbitRatio p f b) :
    IsOrbitRatio p f (a+b) := by
  obtain ⟨c,d,hc,hd,he⟩ := ha
  obtain ⟨u,v,hu,hv,hf⟩ := hb
  refine ⟨c*v+u*d,d*v,isOrbitSum_add p f (isOrbitSum_mul p f hc hv) (isOrbitSum_mul p f hu hd),
    isOrbitSum_mul p f hd hv,?_⟩
  filter_upwards [he,hf] with e ⟨hdn,ha⟩ ⟨hvn,hb⟩
  refine ⟨mul_ne_zero hdn hvn,?_⟩
  simp only [Pi.add_apply,Pi.mul_apply,ha,hb]
  rw [div_add_div _ _ hdn hvn, mul_comm (d e) (u e)]

theorem isOrbitRatio_mul {a b : ℕ → K} (ha : IsOrbitRatio p f a) (hb : IsOrbitRatio p f b) :
    IsOrbitRatio p f (a*b) := by
  obtain ⟨c,d,hc,hd,he⟩ := ha
  obtain ⟨u,v,hu,hv,hf⟩ := hb
  refine ⟨c*u,d*v,isOrbitSum_mul p f hc hu,isOrbitSum_mul p f hd hv,?_⟩
  filter_upwards [he,hf] with e ⟨hdn,ha⟩ ⟨hvn,hb⟩
  refine ⟨mul_ne_zero hdn hvn,?_⟩
  simp [Pi.mul_apply,ha,hb,div_mul_div_comm]

/-- Polynomial expressions in orbit ratios are again orbit ratios. -/
theorem isOrbitRatio_eval (P : MvPolynomial (Fin 2) K) (x y : ℕ → K)
    (hx : IsOrbitRatio p f x) (hy : IsOrbitRatio p f y) :
    IsOrbitRatio p f (fun e => MvPolynomial.eval ![x e,y e] P) := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    simp only [MvPolynomial.eval_C]
    exact isOrbitRatio_of_sum p f (isOrbitSum_const p f a)
  | add P Q hP hQ =>
    simp only [map_add]
    exact isOrbitRatio_add p f hP hQ
  | mul_X P i hP =>
    simp only [map_mul,eval_X]
    fin_cases i
    · exact isOrbitRatio_mul p f hP hx
    · exact isOrbitRatio_mul p f hP hy

variable [ExpChar K p]

/-- An orbit ratio is either eventually zero or eventually nonzero. -/
theorem isOrbitRatio_dichotomy (E : Subfield K) (hf : 0 < f)
    (hintersection : ∀ x : K, (∀ n, x ∈ powerField K p n) → x ∈ E)
    (hfix : ∀ a : E, (a : K)^(p^f) = (a : K)) (a : ℕ → K)
    (ha : IsOrbitRatio p f a) :
    (∀ᶠ e in atTop, a e = 0) ∨ ∀ᶠ e in atTop, a e ≠ 0 := by
  obtain ⟨b,c,⟨m,d,u,rfl⟩,hc,he⟩ := ha
  rcases orbitSum_zero_dichotomy E f hf hintersection hfix d u with h | ⟨N,h⟩
  · left
    filter_upwards [he] with e ⟨_,ha⟩
    simp [ha,h]
  · right
    filter_upwards [he,eventually_ge_atTop N] with e ⟨hne,ha⟩ hN
    exact ha ▸ div_ne_zero (h e hN) hne

/-- If the partial degree of a relation is minimal among nonzero
polynomials vanishing eventually, every nonzero polynomial below
that degree in the second variable is eventually nonzero. -/
theorem eventually_eval_ne_zero_of_minimal_relation (E : Subfield K) (hf : 0 < f)
    (hintersection : ∀ x : K, (∀ n, x ∈ powerField K p n) → x ∈ E)
    (hfix : ∀ a : E, (a : K)^(p^f) = (a : K)) (x y : ℕ → K)
    (hx : IsOrbitRatio p f x) (hy : IsOrbitRatio p f y) (r : ℕ)
    (hminimal : ∀ B : MvPolynomial (Fin 2) K, B ≠ 0 →
      (∀ᶠ e in atTop, MvPolynomial.eval ![x e,y e] B = 0) → r ≤ B.degreeOf 1) :
    ∀ B : MvPolynomial (Fin 2) K, B ≠ 0 → B.degreeOf 1 < r →
      ∀ᶠ e in atTop, MvPolynomial.eval ![x e,y e] B ≠ 0 := by
  intro B hB hd
  rcases isOrbitRatio_dichotomy p f E hf hintersection hfix _ (isOrbitRatio_eval p f B x y hx hy) with h | h
  · exact (not_le_of_gt hd (hminimal B hB h)).elim
  · exact h

end OrbitRings
end FrobeniusSubspace

#print axioms FrobeniusSubspace.isOrbitRatio_eval
#print axioms FrobeniusSubspace.eventually_eval_ne_zero_of_minimal_relation
