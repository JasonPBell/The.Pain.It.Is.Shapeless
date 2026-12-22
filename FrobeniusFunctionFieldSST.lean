module

public import FrobeniusFunctionFieldNorthcott
public import FrobeniusRationalSST

@[expose] public section


/-! # The noneffective scaled subspace theorem over global function fields

The only field-theoretic input is a finite separable presentation over
k(t) with k finite. All places, degrees, heights, the product formula,
Northcott finiteness, local models and the p-basis are constructed.
-/
noncomputable section
set_option maxHeartbeats 1500000
open scoped BigOperators Polynomial RatFunc Classical Matrix
open Function Set
namespace FrobeniusSubspace

variable (k K : Type*) [Field k] [Fintype k] [Field K]
  [Algebra (RatFunc k) K] [FiniteDimensional (RatFunc k) K]
  [Algebra.IsSeparable (RatFunc k) K]
variable {I : Type*} [Fintype I] [DecidableEq I]

abbrev functionFieldProjectiveHeight (x : I → K) : ℤ :=
  (functionFieldHeightSystem k K).tupleHeight x

abbrev functionFieldProximity (S : Finset (FunctionFieldPlace k K))
    (L : FunctionFieldPlace k K → I → I → K) (x : I → K) : ℤ :=
  proximitySum (functionFieldHeightSystem k K) S L x

/-- The rational-margin version, for an arbitrary finite field of
prime characteristic. All hypotheses on the field are standard typeclasses. -/
theorem functionField_sst_integer_margin {p : ℕ} [Fact p.Prime] [CharP k p]
    (S : Finset (FunctionFieldPlace k K)) (L : FunctionFieldPlace k K → I → I → K)
    (hL : ∀ v ∈ S, LinearIndependent (K) (L v))
    (num den : ℕ) (hnum : 0 < num) (hden : 0 < den) :
    ∃ (N : ℕ) (b : Fin N → K), 0 < N ∧
      ∃ (D : ℕ) (H0 : ℤ) (U : Finset (I × Fin N → K)), 0 < D ∧
      ∀ x : I → K, (∃ i, x i ≠ 0) → H0 < functionFieldProjectiveHeight k K x →
        ((∃ v ∈ S, ∃ i, formValue (L v) x i = 0) ∨
          ((Fintype.card I : ℤ)*den+num)*functionFieldProjectiveHeight k K x <
            (den : ℤ)*functionFieldProximity k K S L x) →
        ∃ (e : ℕ) (u : I × Fin N → K), u ∈ U ∧
          (D : ℤ)*(Fintype.card k ^ e : ℕ) ≤ functionFieldProjectiveHeight k K x ∧
          functionFieldProjectiveHeight k K x < (D : ℤ)*(Fintype.card k ^ (e+1) : ℕ) ∧
          (∃ i, blockNormal (Fintype.card k ^ e) b u i ≠ 0) ∧
          (∑ i, x i * blockNormal (Fintype.card k ^ e) b u i) = 0 := by
  have hp : 1 < p := (Fact.out : p.Prime).one_lt
  obtain ⟨f,_,hq⟩ := FiniteField.card k p
  let _ : CharP K p := charP_of_injective_algebraMap (algebraMap (RatFunc k) K).injective p
  obtain ⟨B,hB⟩ := functionFieldPBasis k K (p := p) hp
  obtain ⟨r,s,hs⟩ := functionFieldModels k K (p := p) hp
  obtain ⟨N,b,hN,_,D,H0,U,hD,hcover⟩ :=
    exists_scaled_cover_from_height_and_p_basis (p := p) (r := r) (s := s)
      (functionFieldHeightSystem k K) hp (f : ℕ) f.pos (functionFieldNorthcott k K)
      S L hL num den hden hnum (fun _ : Fin 1 => algebraMap (RatFunc k) K RatFunc.X)
      hs (functionFieldPlace_uniformizer k K) B hB
  refine ⟨N,b,hN,D,H0,U,hD,?_⟩
  intro x hx hh hineq
  rw [hq]
  exact hcover x hx hh hineq

/-- Theorem 1 (noneffective, global function field) with real epsilon,
in its logarithmic/projective-height formulation. The matrix and finite
vectors are as in the paper. The scale is delta = 1/D. -/
theorem functionField_schmidt_subspace_theorem
    (S : Finset (FunctionFieldPlace k K)) (L : FunctionFieldPlace k K → I → I → K)
    (hL : ∀ v ∈ S, LinearIndependent (K) (L v))
    (hn : 2 ≤ Fintype.card I) (ε : ℝ) (hε : 0 < ε) :
    ∃ (m : ℕ) (M : Matrix I (Fin m) (K))
      (U : Finset (Fin m → K)) (δ H0 : ℝ),
      0 < m ∧ 0 < δ ∧ 0 < H0 ∧
      ∀ x : I → K, (∃ i, x i ≠ 0) →
        H0 < (functionFieldProjectiveHeight k K x : ℝ) →
        ((∃ v ∈ S, ∃ i, formValue (L v) x i = 0) ∨
          ((Fintype.card I : ℝ) + ε)*(functionFieldProjectiveHeight k K x : ℝ) <
            (functionFieldProximity k K S L x : ℝ)) →
        ∃ (e : ℕ) (u : Fin m → K), u ∈ U ∧
          ((Fintype.card k ^ e : ℕ) : ℝ) ≤ δ * (functionFieldProjectiveHeight k K x : ℝ) ∧
          δ * (functionFieldProjectiveHeight k K x : ℝ) < ((Fintype.card k ^ (e+1) : ℕ) : ℝ) ∧
          (∃ i, (M.mulVec fun j => u j^(Fintype.card k ^ e)) i ≠ 0) ∧
          (∑ i, x i * (M.mulVec fun j => u j^(Fintype.card k ^ e)) i) = 0 := by
  let _ : Fact (ringChar k).Prime := ⟨CharP.prime_ringChar k⟩
  obtain ⟨d,hd⟩ := exists_nat_one_div_lt hε
  have hden : 0 < d+1 := by omega
  have hd' : (1 : ℝ) / (d+1 : ℕ) < ε := by exact_mod_cast hd
  obtain ⟨N,b,hN,D,H,U,hD,hcover⟩ :=
    functionField_sst_integer_margin k K (p := ringChar k) S L hL 1 (d+1) (by omega) hden
  let m := Fintype.card (I × Fin N)
  let equiv : (I × Fin N) ≃ Fin m := Fintype.equivFin _
  let M : Matrix I (Fin m) (K) := fun i j =>
    if (equiv.symm j).1 = i then b (equiv.symm j).2 else 0
  let U' : Finset (Fin m → K) := U.image (fun u => u ∘ equiv.symm)
  let δ : ℝ := 1/(D : ℝ)
  let H0 : ℝ := max 1 (H : ℝ)
  have hm : 0 < m := by
    simp [m,Fintype.card_prod,Fintype.card_fin]
    omega
  have hDr : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD
  have hδ : 0 < δ := by dsimp [δ]; positivity
  refine ⟨m,M,U',δ,H0,hm,hδ,lt_of_lt_of_le zero_lt_one (le_max_left ..),?_⟩
  intro x hx hh hi
  have hH : H < functionFieldProjectiveHeight k K x := by
    exact_mod_cast lt_of_le_of_lt (le_max_right (1 : ℝ) (H : ℝ)) hh
  have hheight : (0 : ℝ) ≤ (functionFieldProjectiveHeight k K x : ℝ) :=
    by exact_mod_cast (functionFieldHeightSystem k K).tupleHeight_nonneg x hx
  have hi' : (∃ v ∈ S, ∃ i, formValue (L v) x i = 0) ∨
      ((Fintype.card I : ℤ)*(d+1 : ℕ)+1)*functionFieldProjectiveHeight k K x <
        ((d+1 : ℕ) : ℤ)*functionFieldProximity k K S L x := by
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
        (functionFieldProjectiveHeight k K x : ℝ) := by exact_mod_cast hlo
    dsimp [δ]
    rw [one_div,mul_comm,← div_eq_mul_inv]
    exact (le_div_iff₀ hDr).mpr (by simpa [mul_comm] using hh')
  · have hh' : (functionFieldProjectiveHeight k K x : ℝ) <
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

#print axioms FrobeniusSubspace.functionField_sst_integer_margin
#print axioms FrobeniusSubspace.functionField_schmidt_subspace_theorem
