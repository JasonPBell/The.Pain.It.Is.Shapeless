module

public import FrobeniusAmplification

@[expose] public section


/-! # Finite Frobenius hyperplane cover, conditional on the auxiliary data. -/

noncomputable section
open scoped BigOperators Matrix
open Function Set
namespace FrobeniusSubspace

section Normal
variable {K : Type*} [Field K] {p n : ℕ} [ExpChar K p]
variable {I J : Type*} [Fintype I] [Fintype J]

/-- The block-diagonal matrix M in the draft, applied to u^[Q].
Each row consists of the fixed auxiliary coefficients b_j. -/
def blockNormal (Q : ℕ) (b : J → K) (u : I × J → K) : I → K :=
  fun i => ∑ j, b j * u (i,j)^Q

theorem blockNormal_relation (Q : ℕ) (b : J → K) (u : I × J → K) (x : I → K) :
    (∑ ij : I × J, u ij^Q * (x ij.1 * b ij.2)) =
      ∑ i, x i * blockNormal Q b u i := by
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  rw [blockNormal, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

omit [Fintype I] in
/-- Stabilized Frobenius independence of b ensures a normalized relation
does not define the zero hyperplane normal. -/
theorem blockNormal_nonzero (b : J → K) (u : I × J → K)
    (hb : LinearIndependent (powerField K p n) b)
    (hu : ∃ ij, u ij = 1) :
    ∃ i, blockNormal (p^n) b u i ≠ 0 := by
  obtain ⟨⟨i,j⟩,hij⟩ := hu
  refine ⟨i, ?_⟩
  intro hzero
  let r : J → powerField K p n := fun k => ⟨u (i,k)^(p^n),
    mem_powerField.mpr ⟨u (i,k),rfl⟩⟩
  have hr : ∑ k, r k • b k = 0 := by
    change (∑ k, u (i,k)^(p^n) * b k) = 0
    simpa only [blockNormal, mul_comm] using hzero
  have h := congrArg (fun z : powerField K p n => (z : K))
    ((Fintype.linearIndependent_iff.mp hb) r hr j)
  change u (i,j)^(p^n) = 0 at h
  rw [hij, one_pow] at h
  exact one_ne_zero h

end Normal

section Vanishing
variable {K : Type*} [Field K] {p n d : ℕ} [ExpChar K p]
variable (E : Subfield K)
variable (B : Module.Basis (Box d (p^n)) (powerField K p n) K)
variable (t : Fin d → K)
variable {I A J : Type*} [Fintype I] [DecidableEq I] [Fintype A]
  [Fintype J] [DecidableEq J]
variable [o : LinearOrder (Box d (p^n))]

/-- Exact vanishing of a marked form also forces rank defect, without
assigning any finite integer to its infinite proximity. -/
theorem amplified_rank_defect_of_zero
    (hEF : E ≤ powerField K p n)
    (L : I → I → K) (a : A → K) (b : J → K)
    (hL : LinearIndependent K L) (ha : LinearIndependent E a)
    (R : (I × A) → (I × J) → E)
    (hR : ∀ ij k, (∑ l, R ij (k,l) • b l) = a ij.2 * L ij.1 k)
    (x : I → K) (hane : ∃ j, a j ≠ 0)
    (hzero : ∃ i, formValue L x i = 0) :
    (wronskianRows B t (fun kl : I × J => x kl.1 * b kl.2)).card < Fintype.card (I × J) := by
  classical
  let y : I × J → K := fun kl => x kl.1 * b kl.2
  obtain ⟨f,hf,_⟩ := exists_wronskian_ne_zero B t y
  have hle : (wronskianRows B t y).card ≤ Fintype.card (I × J) := by
    have h := Fintype.card_le_of_injective f hf
    rwa [Fintype.card_coe] at h
  by_contra hnot
  change ¬ (wronskianRows B t y).card < Fintype.card (I × J) at hnot
  have hr : (wronskianRows B t y).card = Fintype.card (I × J) := by omega
  obtain ⟨e,hW⟩ := exists_full_rank_minor B t y hr
  obtain ⟨C0,g,hCd,hg,hev⟩ := exists_amplified_matrix E L a b hL ha R hR
  let C := (Subfield.inclusion hEF).mapMatrix C0
  have hCn : C.det ≠ 0 := by
    change ((Subfield.inclusion hEF).mapMatrix C0).det ≠ 0
    rw [← RingHom.map_det]
    exact (map_ne_zero (Subfield.inclusion hEF)).2 hCd
  obtain ⟨i,hi⟩ := hzero
  obtain ⟨j,_⟩ := hane
  have he : changedTuple C y (g (i,j)) = a j * formValue L x i := hev x (i,j)
  apply full_change_nonzero B t y e hW C hCn (g (i,j))
  rw [he,hi,mul_zero]

end Vanishing

section Cover
variable {K : Type*} [Field K] {p d : ℕ} [ExpChar K p]
variable (E : Subfield K)
variable {I A J V : Type*} [Fintype I] [DecidableEq I] [Fintype A]
  [Fintype J] [DecidableEq J]
variable (H : HeightSystem K V)

/-- Conditional finite hyperplane cover for all sufficiently large
Frobenius exponents satisfying the size conditions. Its finite vector
family and exponent threshold are independent of x and n. -/
theorem exists_amplified_hyperplane_cover
    (hEF : ∀ n, E ≤ powerField K p n)
    (hintersection : ∀ x : K, (∀ n, x ∈ powerField K p n) → x ∈ E)
    (hNorthcott : ∀ D : ℤ, Set.Finite {x : K | H.height x ≤ D})
    (c : V → ℤ) (hc : ∀ v, 0 ≤ c v) (hcfin : Function.HasFiniteSupport c)
    (S : Finset V) (hE : ∀ v ∈ S, ∀ a : E, a ≠ 0 → H.val v (a : K) = 0)
    (L : V → I → I → K) (a : A → K) (b : J → K)
    (hL : ∀ v ∈ S, LinearIndependent K (L v))
    (ha : LinearIndependent E a) (hbLI : LinearIndependent E b)
    (hane : ∃ j, a j ≠ 0) (hb : ∃ j, b j ≠ 0)
    (hR : ∀ v ∈ S, ∃ R : (I × A) → (I × J) → E,
      ∀ ij k, (∑ l, R ij (k,l) • b l) = a ij.2 * L v ij.1 k)
    (D : ℤ) (hD : 0 ≤ D) :
    ∃ (U : Finset (I × J → K)) (n0 : ℕ),
      ∀ (n : ℕ) (B : Module.Basis (Box d (p^n)) (powerField K p n) K)
        (t : Fin d → K) [o : LinearOrder (Box d (p^n))],
        n0 ≤ n →
        (∀ i j, @LT.lt _ o.toLT i j → weight i ≤ weight j) →
        (∀ b, B b = ∏ i, t i ^ (b i).val) →
        (∀ v, IntegralJetBound B t (H.val v) (c v)) →
        (∀ v ∈ S, RelativeJetBound B t (H.val v) (c v)) →
        ∀ x : I → K, (∃ i, x i ≠ 0) →
          H.tupleHeight x + H.tupleHeight b ≤ D * (p^n : ℤ) →
          ((∃ v ∈ S, ∃ i, formValue (L v) x i = 0) ∨
            (Fintype.card (I × J) : ℤ) * (H.tupleHeight x + H.tupleHeight b) +
                (Fintype.card (I × J) : ℤ) * (d : ℤ) * (p^n : ℤ) * H.defect c <
              (Fintype.card A : ℤ) * proximitySum H S L x + offsetSum H S L a b) →
          ∃ u ∈ U, (∃ i, blockNormal (p^n) b u i ≠ 0) ∧
            (∑ i, x i * blockNormal (p^n) b u i) = 0 := by
  classical
  obtain ⟨U,hU⟩ := exists_finite_relation_family (p := p) (d := d)
    (J := I × J) H hNorthcott c hc hcfin D hD
  obtain ⟨n0,hn0⟩ := eventually_independent_over_powerField p E hintersection b hbLI
  refine ⟨U,n0,?_⟩
  intro n B t o hn horder hB hlocal hrel x hx hheight hbad
  let y : I × J → K := fun kl => x kl.1 * b kl.2
  have hy : ∃ kl, y kl ≠ 0 := by
    obtain ⟨i,hi⟩ := hx
    obtain ⟨j,hj⟩ := hb
    exact ⟨(i,j),mul_ne_zero hi hj⟩
  have hr : (wronskianRows B t y).card < Fintype.card (I × J) := by
    rcases hbad with hh | hh
    · obtain ⟨v,hv,hzero⟩ := hh
      obtain ⟨R,hR'⟩ := hR v hv
      exact amplified_rank_defect_of_zero E B t (hEF n) (L v) a b (hL v hv) ha R hR' x hane hzero
    · exact amplified_rank_defect E B t H (hEF n) horder hB c hc hcfin hlocal S hrel hE
        L a b hL ha hR x hx hb hane hh
  have hyt : H.tupleHeight y ≤ D * (p^n : ℤ) := by
    rw [show H.tupleHeight y = H.tupleHeight x + H.tupleHeight b from H.tupleHeight_tensor x b hx hb]
    exact hheight
  obtain ⟨u,hu,hu1,hrel'⟩ := hU n B t horder hB hlocal y hy hr hyt
  refine ⟨u,hu,blockNormal_nonzero b u (hn0 n hn) hu1,?_⟩
  rw [← blockNormal_relation]
  exact hrel'

end Cover
end FrobeniusSubspace

#print axioms FrobeniusSubspace.blockNormal_nonzero
#print axioms FrobeniusSubspace.amplified_rank_defect_of_zero
#print axioms FrobeniusSubspace.exists_amplified_hyperplane_cover
