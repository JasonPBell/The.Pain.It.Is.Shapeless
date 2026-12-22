module

public import FrobeniusRationalPBasis
public import FrobeniusSpecialization

@[expose] public section


/-! # The noneffective scaled subspace theorem over a rational function field

There are no abstract height, Northcott, model, constant-field or
p-basis hypotheses in this result. The places are the monic irreducible
polynomials and infinity, with their actual Mathlib valuations.
-/
noncomputable section
open scoped BigOperators Polynomial RatFunc Classical Matrix
open Function Set
namespace FrobeniusSubspace

variable (k : Type*) [Field k] [Fintype k]
variable {I : Type*} [Fintype I] [DecidableEq I]

abbrev rationalProjectiveHeight (x : I → RatFunc k) : ℤ :=
  (rationalHeightSystem k).tupleHeight x

abbrev rationalProximity (S : Finset (RationalPlace k))
    (L : RationalPlace k → I → I → RatFunc k) (x : I → RatFunc k) : ℤ :=
  proximitySum (rationalHeightSystem k) S L x

/-- The rational-margin version, for an arbitrary finite field of
prime characteristic. All hypotheses on the field are standard typeclasses. -/
theorem rational_sst_integer_margin {p : ℕ} [Fact p.Prime] [CharP k p]
    (S : Finset (RationalPlace k)) (L : RationalPlace k → I → I → RatFunc k)
    (hL : ∀ v ∈ S, LinearIndependent (RatFunc k) (L v))
    (num den : ℕ) (hnum : 0 < num) (hden : 0 < den) :
    ∃ (N : ℕ) (b : Fin N → RatFunc k), 0 < N ∧
      ∃ (D : ℕ) (H0 : ℤ) (U : Finset (I × Fin N → RatFunc k)), 0 < D ∧
      ∀ x : I → RatFunc k, (∃ i, x i ≠ 0) → H0 < rationalProjectiveHeight k x →
        ((∃ v ∈ S, ∃ i, formValue (L v) x i = 0) ∨
          ((Fintype.card I : ℤ)*den+num)*rationalProjectiveHeight k x <
            (den : ℤ)*rationalProximity k S L x) →
        ∃ (e : ℕ) (u : I × Fin N → RatFunc k), u ∈ U ∧
          (D : ℤ)*(Fintype.card k ^ e : ℕ) ≤ rationalProjectiveHeight k x ∧
          rationalProjectiveHeight k x < (D : ℤ)*(Fintype.card k ^ (e+1) : ℕ) ∧
          (∃ i, blockNormal (Fintype.card k ^ e) b u i ≠ 0) ∧
          (∑ i, x i * blockNormal (Fintype.card k ^ e) b u i) = 0 := by
  have hp : 1 < p := (Fact.out : p.Prime).one_lt
  obtain ⟨f,_,hq⟩ := FiniteField.card k p
  obtain ⟨B,hB⟩ := rationalPBasis k (p := p) hp
  obtain ⟨N,b,hN,_,D,H0,U,hD,hcover⟩ :=
    exists_scaled_cover_from_height_and_p_basis (p := p)
      (r := fun _ : Bool => 1) (s := rationalChartGenerator k)
      (rationalHeightSystem k) hp (f : ℕ) f.pos (rationalNorthcott k)
      S L hL num den hden hnum (rationalParameter k)
      (rationalModels k hp) (rationalUniformizers k) B hB
  refine ⟨N,b,hN,D,H0,U,hD,?_⟩
  intro x hx hh hineq
  rw [hq]
  exact hcover x hx hh hineq

/-- Theorem 1 (noneffective, rational function field) with real epsilon,
in its logarithmic/projective-height formulation. The matrix and finite
vectors are as in the paper. The scale is delta = 1/D. -/
theorem rational_schmidt_subspace_theorem
    (S : Finset (RationalPlace k)) (L : RationalPlace k → I → I → RatFunc k)
    (hL : ∀ v ∈ S, LinearIndependent (RatFunc k) (L v))
    (hn : 2 ≤ Fintype.card I) (ε : ℝ) (hε : 0 < ε) :
    ∃ (m : ℕ) (M : Matrix I (Fin m) (RatFunc k))
      (U : Finset (Fin m → RatFunc k)) (δ H0 : ℝ),
      0 < m ∧ 0 < δ ∧ 0 < H0 ∧
      ∀ x : I → RatFunc k, (∃ i, x i ≠ 0) →
        H0 < (rationalProjectiveHeight k x : ℝ) →
        ((∃ v ∈ S, ∃ i, formValue (L v) x i = 0) ∨
          ((Fintype.card I : ℝ) + ε)*(rationalProjectiveHeight k x : ℝ) <
            (rationalProximity k S L x : ℝ)) →
        ∃ (e : ℕ) (u : Fin m → RatFunc k), u ∈ U ∧
          ((Fintype.card k ^ e : ℕ) : ℝ) ≤ δ * (rationalProjectiveHeight k x : ℝ) ∧
          δ * (rationalProjectiveHeight k x : ℝ) < ((Fintype.card k ^ (e+1) : ℕ) : ℝ) ∧
          (∃ i, (M.mulVec fun j => u j^(Fintype.card k ^ e)) i ≠ 0) ∧
          (∑ i, x i * (M.mulVec fun j => u j^(Fintype.card k ^ e)) i) = 0 := by
  let _ : Fact (ringChar k).Prime := ⟨CharP.prime_ringChar k⟩
  obtain ⟨d,hd⟩ := exists_nat_one_div_lt hε
  have hden : 0 < d+1 := by omega
  have hd' : (1 : ℝ) / (d+1 : ℕ) < ε := by exact_mod_cast hd
  obtain ⟨N,b,hN,D,H,U,hD,hcover⟩ :=
    rational_sst_integer_margin k (p := ringChar k) S L hL 1 (d+1) (by omega) hden
  let m := Fintype.card (I × Fin N)
  let equiv : (I × Fin N) ≃ Fin m := Fintype.equivFin _
  let M : Matrix I (Fin m) (RatFunc k) := fun i j =>
    if (equiv.symm j).1 = i then b (equiv.symm j).2 else 0
  let U' : Finset (Fin m → RatFunc k) := U.image (fun u => u ∘ equiv.symm)
  let δ : ℝ := 1/(D : ℝ)
  let H0 : ℝ := max 1 (H : ℝ)
  have hm : 0 < m := by
    simp [m,Fintype.card_prod,Fintype.card_fin]
    omega
  have hDr : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD
  have hδ : 0 < δ := by dsimp [δ]; positivity
  refine ⟨m,M,U',δ,H0,hm,hδ,lt_of_lt_of_le zero_lt_one (le_max_left ..),?_⟩
  intro x hx hh hi
  have hH : H < rationalProjectiveHeight k x := by
    exact_mod_cast lt_of_le_of_lt (le_max_right (1 : ℝ) (H : ℝ)) hh
  have hheight : (0 : ℝ) ≤ (rationalProjectiveHeight k x : ℝ) :=
    by exact_mod_cast (rationalHeightSystem k).tupleHeight_nonneg x hx
  have hi' : (∃ v ∈ S, ∃ i, formValue (L v) x i = 0) ∨
      ((Fintype.card I : ℤ)*(d+1 : ℕ)+1)*rationalProjectiveHeight k x <
        ((d+1 : ℕ) : ℤ)*rationalProximity k S L x := by
    rcases hi with hz | hin
    · exact Or.inl hz
    · right
      have hle := mul_le_mul_of_nonneg_right (show (Fintype.card I : ℝ) + 1/(d+1 : ℕ) ≤
        (Fintype.card I : ℝ) + ε by linarith) hheight
      have ht := lt_of_le_of_lt hle hin
      have hdR : (0 : ℝ) < ((d+1 : ℕ) : ℝ) := by exact_mod_cast hden
      have hh' := mul_lt_mul_of_pos_left ht hdR
      have he : ((d+1 : ℕ) : ℝ) * ((Fintype.card I : ℝ) + 1/(d+1 : ℕ)) =
          (Fintype.card I : ℝ)*((d+1 : ℕ) : ℝ)+1 := by field_simp
      rw [← mul_assoc,he] at hh'
      exact_mod_cast hh'
  obtain ⟨e,u,hu,hlo,hup,hnorm,hzero⟩ := hcover x hx hH hi'
  refine ⟨e,u ∘ equiv.symm,Finset.mem_image.mpr ⟨u,hu,rfl⟩,?_,?_,?_,?_⟩
  · have hh' : (D : ℝ)*((Fintype.card k ^ e : ℕ) : ℝ) ≤
        (rationalProjectiveHeight k x : ℝ) := by exact_mod_cast hlo
    dsimp [δ]
    rw [one_div,mul_comm,← div_eq_mul_inv]
    exact (le_div_iff₀ hDr).mpr (by simpa [mul_comm] using hh')
  · have hh' : (rationalProjectiveHeight k x : ℝ) <
        (D : ℝ)*((Fintype.card k ^ (e+1) : ℕ) : ℝ) := by exact_mod_cast hup
    dsimp [δ]
    rw [one_div,mul_comm,← div_eq_mul_inv]
    exact (div_lt_iff₀ hDr).mpr (by simpa [mul_comm] using hh')
  · have heq (i : I) : (M.mulVec fun j => (u ∘ equiv.symm) j ^ (Fintype.card k ^ e)) i =
        blockNormal (Fintype.card k ^ e) b u i := by
      unfold Matrix.mulVec dotProduct
      rw [← Equiv.sum_comp equiv]
      simp only [M,Function.comp_apply,Equiv.symm_apply_apply,Fintype.sum_prod_type]
      rw [Finset.sum_eq_single i]
      · simp [blockNormal]
      · intro j _ hj
        simp [hj]
      · simp
    exact hnorm.imp (fun i h => by rwa [heq])
  · have heq (i : I) : (M.mulVec fun j => (u ∘ equiv.symm) j ^ (Fintype.card k ^ e)) i =
        blockNormal (Fintype.card k ^ e) b u i := by
      unfold Matrix.mulVec dotProduct
      rw [← Equiv.sum_comp equiv]
      simp only [M,Function.comp_apply,Equiv.symm_apply_apply,Fintype.sum_prod_type]
      rw [Finset.sum_eq_single i]
      · simp [blockNormal]
      · intro j _ hj
        simp [hj]
      · simp
    simpa only [heq] using hzero

end FrobeniusSubspace

#print axioms FrobeniusSubspace.rational_sst_integer_margin
#print axioms FrobeniusSubspace.rational_schmidt_subspace_theorem
