module

public import FrobeniusScale
public import FrobeniusAffineModels

@[expose] public section


/-! # The scaled subspace theorem from finite affine models -/
noncomputable section
open scoped BigOperators
open Function Set
namespace FrobeniusSubspace
section ScaledCover
variable {K : Type*} [Field K] {p d : ℕ} [ExpChar K p]
variable (E : Subfield K)
variable {I A J V : Type*} [Fintype I] [DecidableEq I] [Fintype A]
  [Fintype J] [DecidableEq J]
variable (H : HeightSystem K V)

variable {C : Type*} [Fintype C]
variable (r : C → ℕ) (R : C → Subring K) (s : ∀ i, Fin (r i) → K)

/-- Scaled hyperplane cover with local Hasse estimates derived from finitely
many affine models, rather than assumed. -/
theorem exists_scaled_hyperplane_cover_of_affine_models
    (hp : 1 < p) (f : ℕ) (hf : 0 < f)
    (hEF : ∀ n, E ≤ powerField K p n)
    (hintersection : ∀ x : K, (∀ n, x ∈ powerField K p n) → x ∈ E)
    (hNorthcott : ∀ D : ℤ, Set.Finite {x : K | H.height x ≤ D})
    (S : Finset V) (hE : ∀ v ∈ S, ∀ a : E, a ≠ 0 → H.val v (a : K) = 0)
    (L : V → I → I → K) (a : A → K) (b : J → K)
    (hL : ∀ v ∈ S, LinearIndependent K (L v))
    (ha : LinearIndependent E a) (hbLI : LinearIndependent E b)
    (hane : ∃ j, a j ≠ 0) (hb : ∃ j, b j ≠ 0)
    (hR : ∀ v ∈ S, ∃ R : (I × A) → (I × J) → E,
      ∀ ij k, (∑ l, R ij (k,l) • b l) = a ij.2 * L v ij.1 k)
    (num den : ℕ) (hden : 0 < den) (_hnum : 0 < num)
    (hgap : Fintype.card (I × J)*den < Fintype.card A*(Fintype.card I*den+num))
    (t : Fin d → K)
    (hs : ∀ i j, s i j ∈ R i)
    (hroots : ∀ i (a : E), ∃ u : K, u ∈ R i ∧ u^p = (a : K))
    (hmodel : ∀ i, R i ≤ Subring.closure ((E : Set K) ∪ Set.range (s i)))
    (hcover : ∀ v, ∃ i, ModelAt (R i) (H.val v))
    (hπ : ∀ v, ∃ π : K, π ≠ 0 ∧ intOrder (H.val v) π = 1)
    (hbasis : ∀ n : ℕ, ∃ B : Module.Basis (Box d (p^n)) (powerField K p n) K,
      ∀ β, B β = ∏ i, t i ^ (β i).val) :
    ∃ (D : ℕ) (H0 : ℤ) (U : Finset (I × J → K)), 0 < D ∧
      ∀ x : I → K, (∃ i, x i ≠ 0) → H0 < H.tupleHeight x →
        ((∃ v ∈ S, ∃ i, formValue (L v) x i = 0) ∨
          ((Fintype.card I : ℤ)*den+num)*H.tupleHeight x <
            (den : ℤ)*proximitySum H S L x) →
        ∃ (e : ℕ) (u : I × J → K), u ∈ U ∧
          (D : ℤ)*((p^f)^e : ℕ) ≤ H.tupleHeight x ∧
          H.tupleHeight x < (D : ℤ)*((p^f)^(e+1) : ℕ) ∧
          (∃ i, blockNormal ((p^f)^e) b u i ≠ 0) ∧
          (∑ i, x i * blockNormal ((p^f)^e) b u i) = 0 := by
  classical
  choose B hB using hbasis
  obtain ⟨c,hc,hcfin,hjets⟩ := exists_uniform_jet_bounds_of_affine_models r R s
    (show 2 ≤ p by omega) E H S hs hroots hmodel hcover hπ t B hB
  exact exists_scaled_hyperplane_cover E H hp f hf hEF hintersection hNorthcott c hc hcfin
    S hE L a b hL ha hbLI hane hb hR num den hden _hnum hgap t
    (fun n => ⟨B n, hB n, (hjets n).1, (hjets n).2⟩)

end ScaledCover
end FrobeniusSubspace

#print axioms FrobeniusSubspace.exists_scaled_hyperplane_cover_of_affine_models
