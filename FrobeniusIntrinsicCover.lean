module

public import FrobeniusConstructedCover
public import FrobeniusConstants

@[expose] public section


/-! # The scaled cover with intrinsic constants and one p-basis -/
noncomputable section
open scoped BigOperators
open Function Set
namespace FrobeniusSubspace
section ScaledCover
variable {K : Type*} [Field K] {p d : ℕ} [ExpChar K p]
variable {I V : Type*} [Fintype I] [DecidableEq I]
variable (H : HeightSystem K V)

variable {C : Type*} [Fintype C]
variable (r : C → ℕ) (s : ∀ i, Fin (r i) → K)

/-- The affine coordinate ring generated over the intrinsic constants. -/
def intrinsicChart {D : ℕ} (s : Fin D → K) : Subring K :=
  Subring.closure ((intrinsicConstants K p : Set K) ∪ Set.range s)

/-- Theorem 1's scaled Frobenius-hyperplane conclusion from a Northcott
height, finite affine models, uniformizers and a single p-basis. The
constant field, higher bases, local bounds and auxiliary spaces are
constructed internally. -/
theorem exists_scaled_cover_from_height_and_p_basis
    (hp : 1 < p) (f : ℕ) (hf : 0 < f)
    (hNorthcott : ∀ D : ℤ, Set.Finite {x : K | H.height x ≤ D})
    (S : Finset V)
    (L : V → I → I → K)
    (hL : ∀ v ∈ S, LinearIndependent K (L v))
    (num den : ℕ) (hden : 0 < den) (hnum : 0 < num)
    (t : Fin d → K)
    (hcover : ∀ v, ∃ i, ModelAt (intrinsicChart (p := p) (s i)) (H.val v))
    (hπ : ∀ v, ∃ π : K, π ≠ 0 ∧ intOrder (H.val v) π = 1)
    (B : Module.Basis (Box d p) (powerField K p 1) K)
    (hB : ∀ β, B β = ∏ i, t i ^ (β i).val) :
    ∃ (N : ℕ) (b : Fin N → K), 0 < N ∧ LinearIndependent (intrinsicConstants K p) b ∧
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
  let E : Subfield K := intrinsicConstants K p
  let R : C → Subring K := fun i => intrinsicChart (p := p) (s i)
  let _ : Finite E := intrinsicConstants_finite H hp hNorthcott
  have hEF : ∀ n, E ≤ powerField K p n := intrinsicConstants_le_powerField
  have hintersection : ∀ x : K, (∀ n, x ∈ powerField K p n) → x ∈ E :=
    fun x hx => (mem_intrinsicConstants x).mpr hx
  have hE : ∀ v ∈ S, ∀ a : E, a ≠ 0 → H.val v (a : K) = 0 :=
    fun v _ a ha => finite_subfield_val_zero E (H.val v) a ha
  have hs : ∀ i j, s i j ∈ R i := by
    intro i j
    exact Subring.subset_closure (Or.inr ⟨j,rfl⟩)
  have hroots : ∀ i (a : E), ∃ u : K, u ∈ R i ∧ u^p = (a : K) := by
    intro i a
    obtain ⟨u,hu⟩ := finite_subfield_exists_p_root (p := p) E a
    refine ⟨(u : K),Subring.subset_closure (Or.inl u.property),?_⟩
    exact_mod_cast hu
  exact exists_scaled_cover_without_auxiliary_hypotheses E H r R s hp f hf hEF hintersection
    hNorthcott S hE L hL num den hden hnum t hs hroots (fun _ => le_rfl) hcover hπ
    (exists_power_monomial_bases t B hB)

end ScaledCover
end FrobeniusSubspace

#print axioms FrobeniusSubspace.exists_scaled_cover_from_height_and_p_basis
