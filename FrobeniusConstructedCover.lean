module

public import FrobeniusAuxiliarySpaces

@[expose] public section


/-! # Constructing the auxiliary spaces inside the scaled cover -/
noncomputable section
open scoped BigOperators
open Function Set
namespace FrobeniusSubspace
section ScaledCover
variable {K : Type*} [Field K] {p d : ℕ} [ExpChar K p]
variable (E : Subfield K)
variable {I V : Type*} [Fintype I] [DecidableEq I]
variable (H : HeightSystem K V)

variable {C : Type*} [Fintype C]
variable (r : C → ℕ) (R : C → Subring K) (s : ∀ i, Fin (r i) → K)

/-- The scaled subspace theorem with both the auxiliary spaces and the
local jet estimates constructed rather than assumed. -/
theorem exists_scaled_cover_without_auxiliary_hypotheses
    (hp : 1 < p) (f : ℕ) (hf : 0 < f)
    (hEF : ∀ n, E ≤ powerField K p n)
    (hintersection : ∀ x : K, (∀ n, x ∈ powerField K p n) → x ∈ E)
    (hNorthcott : ∀ D : ℤ, Set.Finite {x : K | H.height x ≤ D})
    (S : Finset V) (hE : ∀ v ∈ S, ∀ a : E, a ≠ 0 → H.val v (a : K) = 0)
    (L : V → I → I → K)
    (hL : ∀ v ∈ S, LinearIndependent K (L v))
    (num den : ℕ) (hden : 0 < den) (hnum : 0 < num)
    (t : Fin d → K)
    (hs : ∀ i j, s i j ∈ R i)
    (hroots : ∀ i (a : E), ∃ u : K, u ∈ R i ∧ u^p = (a : K))
    (hmodel : ∀ i, R i ≤ Subring.closure ((E : Set K) ∪ Set.range (s i)))
    (hcover : ∀ v, ∃ i, ModelAt (R i) (H.val v))
    (hπ : ∀ v, ∃ π : K, π ≠ 0 ∧ intOrder (H.val v) π = 1)
    (hbasis : ∀ n : ℕ, ∃ B : Module.Basis (Box d (p^n)) (powerField K p n) K,
      ∀ β, B β = ∏ i, t i ^ (β i).val) :
    ∃ (N : ℕ) (b : Fin N → K), 0 < N ∧ LinearIndependent E b ∧
      ∃ (D : ℕ) (H0 : ℤ) (U : Finset (I × Fin N → K)), 0 < D ∧
      ∀ x : I → K, (∃ i, x i ≠ 0) → H0 < H.tupleHeight x →
        ((∃ v ∈ S, ∃ i, formValue (L v) x i = 0) ∨
          ((Fintype.card I : ℤ)*den+num)*H.tupleHeight x <
            (den : ℤ)*proximitySum H S L x) →
        ∃ (e : ℕ) (u : I × Fin N → K), u ∈ U ∧
          (D : ℤ)*((p^f)^e : ℕ) ≤ H.tupleHeight x ∧
          H.tupleHeight x < (D : ℤ)*((p^f)^(e+1) : ℕ) ∧
          (∃ i, blockNormal ((p^f)^e) b u i ≠ 0) ∧
          (∑ i, x i * blockNormal ((p^f)^e) b u i) = 0 := by
  classical
  let g : (↥S × I × I) → K := fun j => L j.1.val j.2.1 j.2.2
  obtain ⟨M,N,a,b,hM,hN,ha,hbLI,hane,hb,hgap0,hcoeff⟩ :=
    exists_auxiliary_bases E g (2 * Fintype.card I * den) num hnum
  choose coord hcoord using hcoeff
  have hR : ∀ v ∈ S, ∃ R : (I × Fin M) → (I × Fin N) → E,
      ∀ ij k, (∑ l, R ij (k,l) • b l) = a ij.2 * L v ij.1 k := by
    intro v hv
    refine ⟨fun ij kl => coord (⟨v,hv⟩,ij.1,kl.1) ij.2 kl.2, ?_⟩
    intro ij k
    exact hcoord (⟨v,hv⟩,ij.1,k) ij.2
  have hgap : Fintype.card (I × Fin N)*den <
      Fintype.card (Fin M)*(Fintype.card I*den+num) := by
    simp only [Fintype.card_prod, Fintype.card_fin]
    nlinarith [Nat.zero_le (num*M)]
  exact ⟨N,b,hN,hbLI,exists_scaled_hyperplane_cover_of_affine_models E H r R s
    hp f hf hEF hintersection hNorthcott S hE L a b hL ha hbLI hane hb hR num den hden hnum
    hgap t hs hroots hmodel hcover hπ hbasis⟩

end ScaledCover
end FrobeniusSubspace

#print axioms FrobeniusSubspace.exists_scaled_cover_without_auxiliary_hypotheses
