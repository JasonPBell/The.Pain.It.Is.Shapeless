module

public import FrobeniusRelations

@[expose] public section


/-!
# Full rank branch: column amplification and the product formula

The derivative estimates required from geometry are explicit hypotheses.
The stronger relative jet bound at the finitely many marked places allows
us to retain the individual orders of changed columns. The resulting
global inequality uses one fixed nonzero Wronskian.
-/

noncomputable section
open scoped BigOperators Matrix
open Function Set
namespace FrobeniusSubspace

section ValuationAlgebra
variable {K : Type*} [Field K]

/-- A determinant estimate retaining both a row-dependent and a
column-dependent term, including when entries vanish. -/
theorem val_det_row_col_bound {I : Type*} [Fintype I] [DecidableEq I]
    (v : AddValuation K (WithTop ℤ)) (A : Matrix I I K)
    (l m : I → ℤ)
    (h : ∀ i j, ((l i + m j : ℤ) : WithTop ℤ) ≤ v (A i j)) :
    (((∑ i, l i) + (∑ j, m j) : ℤ) : WithTop ℤ) ≤ v A.det := by
  classical
  rw [Matrix.det_apply]
  apply v.map_le_sum
  intro σ _
  have hp := val_prod_bound v Finset.univ (fun i => A (σ i) i)
    (fun i => l (σ i) + m i) (fun i _ => h (σ i) i)
  rw [Finset.sum_add_distrib, Equiv.sum_comp σ l] at hp
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs
  · simpa [hs] using hp
  · simpa [hs] using hp

/-- The minimum order of a tensor product tuple is the sum of the minima.
Zeros are treated using the genuine extended-valued valuation. -/
theorem tupleOrder_tensor {I J : Type*} [Fintype I] [Fintype J]
    (v : AddValuation K (WithTop ℤ)) (x : I → K) (b : J → K)
    (hx : ∃ i, x i ≠ 0) (hb : ∃ j, b j ≠ 0) :
    tupleOrder v (fun ij : I × J => x ij.1 * b ij.2) =
      tupleOrder v x + tupleOrder v b := by
  classical
  obtain ⟨i, hi, hminx⟩ := exists_tuple_min v x hx
  obtain ⟨j, hj, hminb⟩ := exists_tuple_min v b hb
  let y : I × J → K := fun ij => x ij.1 * b ij.2
  have hy : ∃ k, y k ≠ 0 := ⟨(i,j), mul_ne_zero hi hj⟩
  have he : tupleVal v y = tupleVal v x + tupleVal v b := by
    apply le_antisymm
    · calc
        tupleVal v y ≤ v (y (i,j)) := tupleVal_le v y (i,j)
        _ = tupleVal v x + tupleVal v b := by
          rw [show y (i,j) = x i * b j from rfl, v.map_mul, ← hminx, ← hminb]
    · apply Finset.le_inf
      intro k _
      rw [show y k = x k.1 * b k.2 from rfl, v.map_mul]
      exact add_le_add (tupleVal_le v x k.1) (tupleVal_le v b k.2)
  change tupleOrder v y = _
  apply WithTop.coe_injective
  rw [tupleOrder_coe v y hy, WithTop.coe_add, tupleOrder_coe v x hx, tupleOrder_coe v b hb, he]

theorem HeightSystem.tupleHeight_tensor {V I J : Type*} [Fintype I] [Fintype J]
    (H : HeightSystem K V) (x : I → K) (b : J → K)
    (hx : ∃ i, x i ≠ 0) (hb : ∃ j, b j ≠ 0) :
    H.tupleHeight (fun ij : I × J => x ij.1 * b ij.2) =
      H.tupleHeight x + H.tupleHeight b := by
  unfold HeightSystem.tupleHeight
  have he : (∑ᶠ v, H.degree v * tupleOrder (H.val v) (fun ij : I × J => x ij.1 * b ij.2)) =
      ∑ᶠ v, (H.degree v * tupleOrder (H.val v) x + H.degree v * tupleOrder (H.val v) b) := by
    apply finsum_congr
    intro v
    rw [tupleOrder_tensor _ _ _ hx hb, mul_add]
  rw [he, finsum_add_distrib (H.finite_weighted_tuple x hx) (H.finite_weighted_tuple b hb)]
  ring

end ValuationAlgebra

section ColumnChange
variable {K : Type*} [Field K] {p n d : ℕ} [ExpChar K p]
variable (B : Module.Basis (Box d (p^n)) (powerField K p n) K)
variable (t : Fin d → K)
variable {J : Type*} [Fintype J] [DecidableEq J]
variable [o : LinearOrder (Box d (p^n))]

/-- Right multiplication of the row tuple by a matrix of Frobenius
constants. The matrix entries lie in K^Q, not arbitrary elements of K. -/
def changedTuple (C : Matrix J J (powerField K p n)) (y : J → K) : J → K :=
  fun j => ∑ k, C k j • y k

omit [DecidableEq J] o in
theorem jetMatrix_changedTuple (C : Matrix J J (powerField K p n)) (y : J → K) :
    jetMatrix (powerField K p n) B t (changedTuple C y) =
      jetMatrix (powerField K p n) B t y * C.map (fun a => (a : K)) := by
  ext a j
  have h := congrFun (map_sum (jetLinearMap (powerField K p n) B t)
    (fun k => C k j • y k) Finset.univ) a
  simp only [jetLinearMap_apply, map_smul, Finset.sum_apply, Pi.smul_apply] at h
  change jet (powerField K p n) B t (∑ k, C k j • y k) a =
    ∑ k, jet (powerField K p n) B t (y k) a * (C k j : K)
  change jet (powerField K p n) B t (∑ k, C k j • y k) a =
    ∑ k, (C k j : K) * jet (powerField K p n) B t (y k) a at h
  simpa only [mul_comm] using h

omit [DecidableEq J] in
/-- For full rank, a nonsingular minor can be chosen whose columns are
enumerated by an equivalence with the selected rows. -/
theorem exists_full_rank_minor (y : J → K)
    (hr : (wronskianRows B t y).card = Fintype.card J) :
    ∃ e : wronskianRows B t y ≃ J, wronskian B t y e ≠ 0 := by
  obtain ⟨f, hf, hW⟩ := exists_wronskian_ne_zero B t y
  have he : Bijective f := (Fintype.bijective_iff_injective_and_card f).mpr
    ⟨hf, by rw [Fintype.card_coe, hr]⟩
  exact ⟨Equiv.ofBijective f he, hW⟩

/-- Determinant of a changed tuple on the ORIGINAL selected rows.
No re-selection of derivative rows is used. -/
theorem full_minor_changedTuple (y : J → K)
    (e : wronskianRows B t y ≃ J)
    (C : Matrix J J (powerField K p n)) :
    ((jetMatrix (powerField K p n) B t (changedTuple C y)).submatrix Subtype.val e).det =
      wronskian B t y e * (C.det : K) := by
  classical
  rw [jetMatrix_changedTuple, Matrix.submatrix_mul _ _ Subtype.val e e e.bijective,
    Matrix.det_mul]
  congr 1
  rw [Matrix.det_submatrix_equiv_self e]
  exact ((powerField K p n).subtype.map_det C).symm

/-- Relative loss estimate at a marked place (the stronger bad-place
hypothesis in the local derivative lemma of the draft). -/
def RelativeJetBound (v : AddValuation K (WithTop ℤ)) (c : ℤ) : Prop :=
  ∀ x : K, x ≠ 0 → ∀ a : Box d (p^n),
    ((intOrder v x - c * (weight a : ℤ) : ℤ) : WithTop ℤ) ≤
      v (jet (powerField K p n) B t x a)

/-- In full rank the changed tuple has no vanishing coordinates, so each
column contributes its actual integer order. -/
theorem full_change_nonzero (y : J → K)
    (e : wronskianRows B t y ≃ J) (hW : wronskian B t y e ≠ 0)
    (C : Matrix J J (powerField K p n)) (hC : C.det ≠ 0) :
    ∀ j, changedTuple C y j ≠ 0 := by
  intro j hj
  let A : Matrix (wronskianRows B t y) (wronskianRows B t y) K :=
    (jetMatrix (powerField K p n) B t (changedTuple C y)).submatrix Subtype.val e
  have hdet : A.det ≠ 0 := by
    rw [show A.det = _ from full_minor_changedTuple B t y e C]
    exact mul_ne_zero hW (fun h => hC (Subtype.ext h))
  apply hdet
  apply Matrix.det_eq_zero_of_column_eq_zero (e.symm j)
  intro i
  change jet (powerField K p n) B t (changedTuple C y (e (e.symm j))) i = 0
  rw [Equiv.apply_symm_apply, hj, ← jetLinearMap_apply, map_zero]
  rfl

/-- At a marked place the determinant collects the actual orders of all
changed columns. The determinant of the change of coordinates has order
zero, e.g. for a nonsingular constant matrix. -/
theorem full_rank_local_estimate (v : AddValuation K (WithTop ℤ)) (c : ℤ)
    (hrel : RelativeJetBound B t v c)
    (y : J → K) (e : wronskianRows B t y ≃ J)
    (hW : wronskian B t y e ≠ 0)
    (C : Matrix J J (powerField K p n)) (hC : v (C.det : K) = 0) :
    (∑ j, intOrder v (changedTuple C y j)) - c * (wronskianWeight B t y : ℤ) ≤
      intOrder v (wronskian B t y e) := by
  classical
  have hCn : C.det ≠ 0 := by
    intro hz
    rw [hz] at hC
    simp at hC
  let A : Matrix (wronskianRows B t y) (wronskianRows B t y) K :=
    (jetMatrix (powerField K p n) B t (changedTuple C y)).submatrix Subtype.val e
  have hdet : A.det = wronskian B t y e * (C.det : K) := full_minor_changedTuple B t y e C
  have hAn : A.det ≠ 0 := by
    rw [hdet]
    exact mul_ne_zero hW (fun h => hCn (Subtype.ext h))
  have hval := val_det_row_col_bound v A
    (fun i => -c * (weight (i : Box d (p^n)) : ℤ))
    (fun j => intOrder v (changedTuple C y (e j))) (fun i j => by
      have h := hrel _ (full_change_nonzero B t y e hW C hCn (e j)) i
      have he : -c * (weight (i : Box d (p^n)) : ℤ) +
          intOrder v (changedTuple C y (e j)) =
          intOrder v (changedTuple C y (e j)) - c * (weight (i : Box d (p^n)) : ℤ) := by ring
      simpa only [he, A, Matrix.submatrix_apply, jetMatrix] using h)
  rw [← intOrder_coe v hAn, WithTop.coe_le_coe, hdet,
    intOrder_mul v hW (fun h => hCn (Subtype.ext h))] at hval
  have hs : (∑ i : wronskianRows B t y, -c * (weight (i : Box d (p^n)) : ℤ)) =
      -c * (wronskianWeight B t y : ℤ) := by
    rw [← Finset.mul_sum]
    congr 1
    rw [wronskianWeight, Nat.cast_sum]
    exact Finset.sum_coe_sort (wronskianRows B t y) (fun a => (weight a : ℤ))
  have h0 : intOrder v (C.det : K) = 0 := by simp [intOrder, hC]
  rw [hs, Equiv.sum_comp e (fun j => intOrder v (changedTuple C y j)), h0, add_zero] at hval
  linarith

end ColumnChange
section FullRankGlobal
variable {K : Type*} [Field K] {p n d : ℕ} [ExpChar K p]
variable (B : Module.Basis (Box d (p^n)) (powerField K p n) K)
variable (t : Fin d → K)
variable {J V : Type*} [Fintype J] [DecidableEq J]
variable [o : LinearOrder (Box d (p^n))]
variable (H : HeightSystem K V)

/-- The global inequality, retaining any extra gain measured at marked
places. Outside those places the ordinary Wronskian estimate suffices.
The places themselves need not form a finite type. -/
theorem full_rank_gain_bound
    (horder : ∀ i j, @LT.lt _ o.toLT i j → weight i ≤ weight j)
    (hB : ∀ b, B b = ∏ i, t i ^ (b i).val)
    (c : V → ℤ) (hcfin : Function.HasFiniteSupport c)
    (hlocal : ∀ v, IntegralJetBound B t (H.val v) (c v))
    (S : Finset V) (hrel : ∀ v ∈ S, RelativeJetBound B t (H.val v) (c v))
    (g : V → ℤ) (hg : ∀ v ∉ S, g v = 0)
    (y : J → K) (hy : ∃ j, y j ≠ 0)
    (hr : (wronskianRows B t y).card = Fintype.card J)
    (hchange : ∀ v ∈ S, ∃ C : Matrix J J (powerField K p n),
      H.val v (C.det : K) = 0 ∧
        (Fintype.card J : ℤ) * tupleOrder (H.val v) y + g v ≤
          ∑ j, intOrder (H.val v) (changedTuple C y j)) :
    (∑ v ∈ S, H.degree v * g v) ≤
      (Fintype.card J : ℤ) * H.tupleHeight y +
        (wronskianWeight B t y : ℤ) * H.defect c := by
  classical
  obtain ⟨e, hW⟩ := exists_full_rank_minor B t y hr
  let W := wronskian B t y e
  let N : ℤ := Fintype.card J
  let s : ℤ := wronskianWeight B t y
  have hb v : N * tupleOrder (H.val v) y + g v - s * c v ≤ intOrder (H.val v) W := by
    by_cases hv : v ∈ S
    · obtain ⟨C, hC, hgain⟩ := hchange v hv
      have h := full_rank_local_estimate B t (H.val v) (c v) (hrel v hv) y e hW C hC
      dsimp [W, N, s]
      linarith
    · rw [hg v hv, add_zero]
      have h := wronskian_local_bound_int B t horder hB (H.val v) (c v) (hlocal v)
        y hy e hW
      rw [hr] at h
      dsimp [W, N, s]
      linarith
  let A : V → ℤ := fun v => H.degree v * intOrder (H.val v) W
  let M : V → ℤ := fun v => H.degree v * tupleOrder (H.val v) y
  let C : V → ℤ := fun v => H.degree v * c v
  let G : V → ℤ := fun v => H.degree v * g v
  have hA : Function.HasFiniteSupport A := H.finite_weighted_order W
  have hM : Function.HasFiniteSupport M := H.finite_weighted_tuple y hy
  have hC : Function.HasFiniteSupport C := Function.HasFiniteSupport.mul_right H.degree hcfin
  have hGS : Function.support G ⊆ ↑S := by
    intro v hv
    by_contra hh
    exact hv (by simp [G, hg v hh])
  have hG : Function.HasFiniteSupport G := S.finite_toSet.subset hGS
  have hM' : Function.HasFiniteSupport (fun v => N * M v) :=
    Function.HasFiniteSupport.mul_right (fun _ => N) hM
  have hC' : Function.HasFiniteSupport (fun v => s * C v) :=
    Function.HasFiniteSupport.mul_right (fun _ => s) hC
  have hfin : Function.HasFiniteSupport (fun v => N * M v + G v - s * C v) :=
    (hM'.add hG).sub hC'
  have hp : (∑ᶠ v, (N * M v + G v - s * C v)) ≤ ∑ᶠ v, A v := by
    apply finsum_le_finsum hfin hA
    intro v
    have hh := mul_le_mul_of_nonneg_left (hb v) (H.degree_nonneg v)
    dsimp [A, M, C, G]
    nlinarith only [hh]
  rw [finsum_sub_distrib (f := fun v => N * M v + G v) (g := fun v => s*C v)
    (hM'.add hG) hC', finsum_add_distrib hM' hG,
    ← mul_finsum M, ← mul_finsum C, finsum_eq_sum_of_support_subset G hGS] at hp
  have hprod : (∑ᶠ v, A v) = 0 := H.product_formula W hW
  rw [hprod] at hp
  unfold HeightSystem.tupleHeight HeightSystem.defect
  change (∑ v ∈ S, G v) ≤ N * -(∑ᶠ v, M v) + s * ∑ᶠ v, C v
  linarith

/-- If the measured gain exceeds the maximum possible full-rank
Wronskian bound, the jet rank must be defective. -/
theorem rank_defect_of_gain
    (horder : ∀ i j, @LT.lt _ o.toLT i j → weight i ≤ weight j)
    (hB : ∀ b, B b = ∏ i, t i ^ (b i).val)
    (c : V → ℤ) (hc : ∀ v, 0 ≤ c v) (hcfin : Function.HasFiniteSupport c)
    (hlocal : ∀ v, IntegralJetBound B t (H.val v) (c v))
    (S : Finset V) (hrel : ∀ v ∈ S, RelativeJetBound B t (H.val v) (c v))
    (g : V → ℤ) (hg : ∀ v ∉ S, g v = 0)
    (y : J → K) (hy : ∃ j, y j ≠ 0)
    (hchange : ∀ v ∈ S, ∃ C : Matrix J J (powerField K p n),
      H.val v (C.det : K) = 0 ∧
        (Fintype.card J : ℤ) * tupleOrder (H.val v) y + g v ≤
          ∑ j, intOrder (H.val v) (changedTuple C y j))
    (hlarge : (Fintype.card J : ℤ) * H.tupleHeight y +
          (Fintype.card J : ℤ) * (d : ℤ) * (p^n : ℤ) * H.defect c <
        ∑ v ∈ S, H.degree v * g v) :
    (wronskianRows B t y).card < Fintype.card J := by
  obtain ⟨f, hf, hW⟩ := exists_wronskian_ne_zero B t y
  have hle : (wronskianRows B t y).card ≤ Fintype.card J := by
    have h := Fintype.card_le_of_injective f hf
    rwa [Fintype.card_coe] at h
  by_contra hnot
  have hr : (wronskianRows B t y).card = Fintype.card J := by omega
  have h := full_rank_gain_bound B t H horder hB c hcfin hlocal S hrel g hg y hy hr hchange
  have hs : (wronskianWeight B t y : ℤ) ≤ (Fintype.card J : ℤ) * d * (p^n : ℤ) := by
    have h' := (wronskianWeight_le B t y).trans
      (Nat.mul_le_mul_left ((wronskianRows B t y).card*d) (Nat.sub_le _ _))
    rw [hr] at h'
    exact_mod_cast h'
  have hh := mul_le_mul_of_nonneg_right hs (H.defect_nonneg c hc)
  linarith

end FullRankGlobal

end FrobeniusSubspace

#print axioms FrobeniusSubspace.val_det_row_col_bound
#print axioms FrobeniusSubspace.HeightSystem.tupleHeight_tensor
#print axioms FrobeniusSubspace.full_rank_local_estimate

#print axioms FrobeniusSubspace.full_rank_gain_bound
#print axioms FrobeniusSubspace.rank_defect_of_gain
