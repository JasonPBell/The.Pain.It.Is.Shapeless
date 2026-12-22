module

public import FrobeniusExtensionInfinity
public import FrobeniusMultivariateSST
public import FrobeniusMultivariatePresentation

@[expose] public section


/-! The noneffective scaled Schmidt subspace theorem for finite separable
extensions of multivariate rational function fields over finite fields. -/
noncomputable section
set_option maxHeartbeats 1500000
open scoped BigOperators Polynomial RatFunc Classical Matrix
open Function Set
namespace FrobeniusSubspace

variable (k : Type*) [Field k] [Fintype k] (r : ℕ) [Fact (0 < r)]
variable (K : Type*) [Field K] [Algebra (MultiRat k r) K] [FiniteDimensional (MultiRat k r) K]
  [Algebra.IsSeparable (MultiRat k r) K]
instance multiHeight_uniformizer_fact (v : MultiPlace k r) :
    Fact (∃ π : MultiRat k r, π ≠ 0 ∧ intOrder ((multiHeightSystem k r).val v) π = 1) :=
  ⟨by cases v with
      | none => exact multiInfty_uniformizer k r ⟨0,Fact.out⟩
      | some P => exact multiFinite_uniformizer k r P⟩

abbrev MultivariateExtensionPlace := ExtensionPlace (K := K) (multiHeightSystem k r)

abbrev multivariateExtensionHeightSystem : HeightSystem K (MultivariateExtensionPlace k r K) :=
  extensionHeightSystem (multiHeightSystem k r)
variable {I : Type*} [Fintype I] [DecidableEq I]

abbrev multivariateExtensionProjectiveHeight (x : I → K) : ℤ :=
  (multivariateExtensionHeightSystem k r K).tupleHeight x

abbrev multivariateExtensionProximity (S : Finset (MultivariateExtensionPlace k r K))
    (L : MultivariateExtensionPlace k r K → I → I → K) (x : I → K) : ℤ :=
  proximitySum (multivariateExtensionHeightSystem k r K) S L x

/-- The rational-margin version, for an arbitrary finite field of
prime characteristic. All hypotheses on the field are standard typeclasses. -/
theorem multivariateExtension_sst_integer_margin {p : ℕ} [Fact p.Prime] [CharP k p]
    (S : Finset (MultivariateExtensionPlace k r K)) (L : MultivariateExtensionPlace k r K → I → I → K)
    (hL : ∀ v ∈ S, LinearIndependent (K) (L v))
    (num den : ℕ) (hnum : 0 < num) (hden : 0 < den) :
    ∃ (N : ℕ) (b : Fin N → K), 0 < N ∧
      ∃ (D : ℕ) (H0 : ℤ) (U : Finset (I × Fin N → K)), 0 < D ∧
      ∀ x : I → K, (∃ i, x i ≠ 0) → H0 < multivariateExtensionProjectiveHeight k r K x →
        ((∃ v ∈ S, ∃ i, formValue (L v) x i = 0) ∨
          ((Fintype.card I : ℤ)*den+num)*multivariateExtensionProjectiveHeight k r K x <
            (den : ℤ)*multivariateExtensionProximity k r K S L x) →
        ∃ (e : ℕ) (u : I × Fin N → K), u ∈ U ∧
          (D : ℤ)*(Fintype.card k ^ e : ℕ) ≤ multivariateExtensionProjectiveHeight k r K x ∧
          multivariateExtensionProjectiveHeight k r K x < (D : ℤ)*(Fintype.card k ^ (e+1) : ℕ) ∧
          (∃ i, blockNormal (Fintype.card k ^ e) b u i ≠ 0) ∧
          (∑ i, x i * blockNormal (Fintype.card k ^ e) b u i) = 0 := by
  have hp : 1 < p := (Fact.out : p.Prime).one_lt
  obtain ⟨f,_,hq⟩ := FiniteField.card k p
  let F := MultiRat k r
  let R := MultiPoly k r
  let _ : CharP F p := charP_of_injective_algebraMap (algebraMap k F).injective p
  let _ : CharP K p := charP_of_injective_algebraMap (algebraMap F K).injective p
  let _ : Algebra R K := Algebra.compHom K (algebraMap R F)
  let _ : IsScalarTower R F K := IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
  let i₀ : Fin r := ⟨0,Fact.out⟩
  let _ : Nonempty (Fin r) := ⟨i₀⟩
  let _ : Infinite F := Infinite.of_injective (algebraMap R F) (IsFractionRing.injective R F)
  obtain ⟨B,hB⟩ := multiPBasis k r (p := p) hp
  obtain ⟨C,hC⟩ := separablePBasis (K := K) (multiParameter k r) B hB
  obtain ⟨a,s,hs⟩ := extensionFiniteModels k r K (p := p) hp
  obtain ⟨b,t,ht⟩ := extensionInfinityModels k r K (p := p) hp
  let c : Bool → ℕ := fun j => if j then b else a
  let z : ∀ j, Fin (c j) → K := fun j => match j with
    | false => s
    | true => t
  let A := multivariateExtensionHeightSystem k r K
  have hmodel : ∀ v, ∃ j, ModelAt (intrinsicChart (p := p) (z j)) (A.val v) := by
    rintro ⟨v,q⟩
    cases v with
    | none => exact ⟨true,ht q⟩
    | some P => exact ⟨false,hs P q⟩
  have hπ : ∀ v, ∃ π : K, π ≠ 0 ∧ intOrder (A.val v) π = 1 := by
    rintro ⟨v,q⟩
    exact dedekindVal_uniformizer _ K q
  have hNC : ∀ D : ℤ, Set.Finite {x : K | A.height x ≤ D} :=
    extensionNorthcott (multiHeightSystem k r) (multiNorthcott k r)
  obtain ⟨N,b,hN,_,D,H0,U,hD,hcover⟩ :=
    exists_scaled_cover_from_height_and_p_basis (p := p) (r := c) (s := z)
      A hp (f : ℕ) f.pos hNC S L hL num den hden hnum
      (algebraMap F K ∘ multiParameter k r) hmodel hπ C hC
  refine ⟨N,b,hN,D,H0,U,hD,?_⟩
  intro x hx hh hineq
  rw [hq]
  exact hcover x hx hh hineq

/-- Theorem 1 (noneffective, global function field) with real epsilon,
in its logarithmic/projective-height formulation. The matrix and finite
vectors are as in the paper. The scale is delta = 1/D. -/
theorem multivariateExtension_schmidt_subspace_theorem
    (S : Finset (MultivariateExtensionPlace k r K)) (L : MultivariateExtensionPlace k r K → I → I → K)
    (hL : ∀ v ∈ S, LinearIndependent (K) (L v))
    (hn : 2 ≤ Fintype.card I) (ε : ℝ) (hε : 0 < ε) :
    ∃ (m : ℕ) (M : Matrix I (Fin m) (K))
      (U : Finset (Fin m → K)) (δ H0 : ℝ),
      0 < m ∧ 0 < δ ∧ 0 < H0 ∧
      ∀ x : I → K, (∃ i, x i ≠ 0) →
        H0 < (multivariateExtensionProjectiveHeight k r K x : ℝ) →
        ((∃ v ∈ S, ∃ i, formValue (L v) x i = 0) ∨
          ((Fintype.card I : ℝ) + ε)*(multivariateExtensionProjectiveHeight k r K x : ℝ) <
            (multivariateExtensionProximity k r K S L x : ℝ)) →
        ∃ (e : ℕ) (u : Fin m → K), u ∈ U ∧
          ((Fintype.card k ^ e : ℕ) : ℝ) ≤ δ * (multivariateExtensionProjectiveHeight k r K x : ℝ) ∧
          δ * (multivariateExtensionProjectiveHeight k r K x : ℝ) < ((Fintype.card k ^ (e+1) : ℕ) : ℝ) ∧
          (∃ i, (M.mulVec fun j => u j^(Fintype.card k ^ e)) i ≠ 0) ∧
          (∑ i, x i * (M.mulVec fun j => u j^(Fintype.card k ^ e)) i) = 0 := by
  let _ : Fact (ringChar k).Prime := ⟨CharP.prime_ringChar k⟩
  obtain ⟨d,hd⟩ := exists_nat_one_div_lt hε
  have hden : 0 < d+1 := by omega
  have hd' : (1 : ℝ) / (d+1 : ℕ) < ε := by exact_mod_cast hd
  obtain ⟨N,b,hN,D,H,U,hD,hcover⟩ :=
    multivariateExtension_sst_integer_margin k r K (p := ringChar k) S L hL 1 (d+1) (by omega) hden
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
  have hH : H < multivariateExtensionProjectiveHeight k r K x := by
    exact_mod_cast lt_of_le_of_lt (le_max_right (1 : ℝ) (H : ℝ)) hh
  have hheight : (0 : ℝ) ≤ (multivariateExtensionProjectiveHeight k r K x : ℝ) :=
    by exact_mod_cast (multivariateExtensionHeightSystem k r K).tupleHeight_nonneg x hx
  have hi' : (∃ v ∈ S, ∃ i, formValue (L v) x i = 0) ∨
      ((Fintype.card I : ℤ)*(d+1 : ℕ)+1)*multivariateExtensionProjectiveHeight k r K x <
        ((d+1 : ℕ) : ℤ)*multivariateExtensionProximity k r K S L x := by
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
        (multivariateExtensionProjectiveHeight k r K x : ℝ) := by exact_mod_cast hlo
    dsimp [δ]
    rw [one_div,mul_comm,← div_eq_mul_inv]
    exact (le_div_iff₀ hDr).mpr (by simpa [mul_comm] using hh')
  · have hh' : (multivariateExtensionProjectiveHeight k r K x : ℝ) <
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

#print axioms FrobeniusSubspace.multivariateExtension_sst_integer_margin
#print axioms FrobeniusSubspace.multivariateExtension_schmidt_subspace_theorem
