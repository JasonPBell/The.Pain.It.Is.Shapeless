module

public import FrobeniusFullRank

@[expose] public section


/-!
# Auxiliary-space amplification

The formal k-linear forms a_j L_i are independent and can be completed
to an invertible constant matrix. The only auxiliary-space input here is
that the coefficients of a_j L_i lie in the span of the fixed b_j.
-/

noncomputable section
open scoped BigOperators Matrix
open Function Set
namespace FrobeniusSubspace

section Extend
variable {E : Type*} [Field E] {I J : Type*} [Fintype J] [DecidableEq J]

/-- Extend independent column vectors to a square nonsingular matrix,
retaining an injection enumerating the original columns. -/
theorem exists_matrix_extending_columns (w : I → J → E)
    (hw : LinearIndependent E w) :
    ∃ (C : Matrix J J E) (f : I → J), C.det ≠ 0 ∧ Injective f ∧
      ∀ i k, C k (f i) = w i k := by
  classical
  let S := hw.linearIndepOn_id.extend (Set.subset_univ (Set.range w))
  let b : Module.Basis S E (J → E) := Module.Basis.extend hw.linearIndepOn_id
  let _ : Fintype S := b.fintypeIndexOfRankLtAleph0 (Module.rank_lt_aleph0 E (J → E))
  have hcard : Fintype.card S = Fintype.card J := by
    rw [← Module.finrank_eq_card_basis b, Module.finrank_fintype_fun_eq_card]
  let e : S ≃ J := Fintype.equivOfCardEq hcard
  let f0 : I → S := fun i => ⟨w i, hw.linearIndepOn_id.subset_extend _ ⟨i, rfl⟩⟩
  let f : I → J := e ∘ f0
  let C : Matrix J J E := fun k j => b (e.symm j) k
  have hLI : LinearIndependent E C.col := b.linearIndependent.comp e.symm e.symm.injective
  have hCd : C.det ≠ 0 :=
    ((C.isUnit_iff_isUnit_det).mp (Matrix.linearIndependent_cols_iff_isUnit.mp hLI)).ne_zero
  refine ⟨C, f, hCd, e.injective.comp (fun i j h => hw.injective (congrArg Subtype.val h)), ?_⟩
  intro i k
  change b (e.symm (e (f0 i))) k = w i k
  rw [Equiv.symm_apply_apply]
  exact congrFun (Module.Basis.extend_apply_self hw.linearIndepOn_id (f0 i)) k

end Extend

section Amplify
variable {K : Type*} [Field K] (E : Subfield K)
variable {I A J : Type*} [Fintype I] [Fintype A] [Fintype J]

/-- Actual values of independent linear forms. -/
def formValue (L : I → I → K) (x : I → K) (i : I) : K :=
  ∑ k, L i k * x k

/-- The formal coefficient vectors of the amplified forms a_j L_i,
written in the b-basis of the auxiliary space. -/
theorem amplified_forms_independent (L : I → I → K) (a : A → K) (b : J → K)
    (hL : LinearIndependent K L) (ha : LinearIndependent E a)
    (R : (I × A) → (I × J) → E)
    (hR : ∀ ij k, (∑ l, R ij (k,l) • b l) = a ij.2 * L ij.1 k) :
    LinearIndependent E R := by
  classical
  apply Fintype.linearIndependent_iff.mpr
  intro r hr
  have hsum (k : I) : (∑ i, (∑ j, r (i,j) • a j) * L i k) = 0 := by
    calc
      (∑ i, (∑ j, r (i,j) • a j) * L i k) =
          ∑ ij : I × A, r ij • (a ij.2 * L ij.1 k) := by
        rw [Fintype.sum_prod_type]
        apply Finset.sum_congr rfl
        intro i _
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro j _
        change ((r (i,j) : K) * a j) * L i k = (r (i,j) : K) * (a j * L i k)
        ring
      _ = ∑ ij : I × A, r ij • (∑ l, R ij (k,l) • b l) := by
        apply Finset.sum_congr rfl
        intro ij _
        rw [hR]
      _ = ∑ l, (∑ ij : I × A, r ij * R ij (k,l)) • b l := by
        simp only [Finset.smul_sum, smul_smul, Finset.sum_smul]
        rw [Finset.sum_comm]
      _ = 0 := by
        apply Finset.sum_eq_zero
        intro l _
        have hh := congrFun hr (k,l)
        have hh' : (∑ ij : I × A, r ij * R ij (k,l)) = 0 := by
          simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] using hh
        rw [hh', zero_smul]
  have hl : (∑ i, (∑ j, r (i,j) • a j) • L i) = 0 := by
    funext k
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] using hsum k
  have h := (Fintype.linearIndependent_iff.mp hL) _ hl
  rintro ⟨i,j⟩
  exact (Fintype.linearIndependent_iff.mp ha) _ (h i) j

omit [Fintype A] in
/-- Coefficients of a_j L_i evaluated on y_(k,l) = x_k b_l. -/
theorem amplified_evaluate (L : I → I → K) (a : A → K) (b : J → K)
    (R : (I × A) → (I × J) → E)
    (hR : ∀ ij k, (∑ l, R ij (k,l) • b l) = a ij.2 * L ij.1 k)
    (x : I → K) (ij : I × A) :
    (∑ kl : I × J, R ij kl • (x kl.1 * b kl.2)) = a ij.2 * formValue L x ij.1 := by
  classical
  rw [Fintype.sum_prod_type, formValue, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  calc
    (∑ l, R ij (k,l) • (x k * b l)) = x k * (∑ l, R ij (k,l) • b l) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro l _
      change (R ij (k,l) : K) * (x k * b l) = x k * ((R ij (k,l) : K) * b l)
      ring
    _ = a ij.2 * (L ij.1 k * x k) := by rw [hR]; ring

/-- Nonzero constants have order zero; every constant coefficient is
therefore integral. Any constant change of coordinates increases the
minimum valuation of each output coordinate. -/
theorem constant_combination_val (v : AddValuation K (WithTop ℤ))
    (hE : ∀ a : E, a ≠ 0 → v (a : K) = 0)
    {T : Type*} [Fintype T] (y : T → K) (r : T → E) :
    tupleVal v y ≤ v (∑ i, r i • y i) := by
  apply v.map_le_sum
  intro i _
  change tupleVal v y ≤ v ((r i : K) * y i)
  by_cases hi : r i = 0
  · simp [hi]
  · rw [v.map_mul, hE _ hi, zero_add]
    exact tupleVal_le v y i

/-- Complete all a_j L_i formal coefficient vectors to an invertible
constant matrix, simultaneously for every input x. -/
theorem exists_amplified_matrix [DecidableEq I] [DecidableEq J]
    (L : I → I → K) (a : A → K) (b : J → K)
    (hL : LinearIndependent K L) (ha : LinearIndependent E a)
    (R : (I × A) → (I × J) → E)
    (hR : ∀ ij k, (∑ l, R ij (k,l) • b l) = a ij.2 * L ij.1 k) :
    ∃ (C : Matrix (I × J) (I × J) E) (f : I × A → I × J),
      C.det ≠ 0 ∧ Injective f ∧
      ∀ x : I → K, ∀ ij : I × A,
        (∑ kl : I × J, C kl (f ij) • (x kl.1 * b kl.2)) =
          a ij.2 * formValue L x ij.1 := by
  obtain ⟨C, f, hdet, hf, hC⟩ :=
    exists_matrix_extending_columns R (amplified_forms_independent E L a b hL ha R hR)
  refine ⟨C, f, hdet, hf, fun x ij => ?_⟩
  simp only [hC]
  exact amplified_evaluate E L a b R hR x ij

/-- The additional gain from any injectively selected subset of columns
is bounded by the total gain, provided the other columns are integral
relative to the tuple minimum. -/
theorem selected_gain_le {T U : Type*} [Fintype T] [Fintype U]
    (v : AddValuation K (WithTop ℤ)) (m : ℤ) (z : T → K)
    (f : U → T) (hf : Injective f)
    (hz : ∀ j, z j ≠ 0) (hm : ∀ j, (m : WithTop ℤ) ≤ v (z j)) :
    (Fintype.card T : ℤ) * m + (∑ i, (intOrder v (z (f i)) - m)) ≤
      ∑ j, intOrder v (z j) := by
  classical
  let l : T → ℤ := fun j => intOrder v (z j) - m
  have hnonneg (j : T) : 0 ≤ l j := by
    have h := hm j
    rw [← intOrder_coe v (hz j), WithTop.coe_le_coe] at h
    exact sub_nonneg.mpr h
  have hle : (∑ j ∈ Finset.univ.image f, l j) ≤ ∑ j, l j :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun j _ _ => hnonneg j)
  rw [Finset.sum_image hf.injOn] at hle
  dsimp [l] at hle
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hle ⊢
  linarith


end Amplify
section Proximity
variable {K : Type*} [Field K]
variable {I A J V : Type*} [Fintype I] [Fintype A] [Fintype J]

/-- Integer local proximity, on the nonvanishing locus of the forms.
Vanishing forms are handled separately by rank defect. -/
def localProximity (v : AddValuation K (WithTop ℤ)) (L : I → I → K) (x : I → K) : ℤ :=
  ∑ i, (intOrder v (formValue L x i) - tupleOrder v x - tupleOrder v (L i))

/-- A signed offset independent of x. Using this exact offset is slightly
sharper than replacing it by a sum of absolute values. -/
def localOffset (v : AddValuation K (WithTop ℤ)) (L : I → I → K) (a : A → K) (b : J → K) : ℤ :=
  ∑ ij : I × A, (intOrder v (a ij.2) + tupleOrder v (L ij.1) - tupleOrder v b)

def amplifiedGain (v : AddValuation K (WithTop ℤ)) (L : I → I → K)
    (a : A → K) (b : J → K) (x : I → K) : ℤ :=
  ∑ ij : I × A, (intOrder v (a ij.2 * formValue L x ij.1) -
    tupleOrder v (fun kl : I × J => x kl.1 * b kl.2))

theorem amplifiedGain_eq (v : AddValuation K (WithTop ℤ)) (L : I → I → K)
    (a : A → K) (b : J → K) (x : I → K)
    (hx : ∃ i, x i ≠ 0) (hb : ∃ j, b j ≠ 0)
    (ha : ∀ j, a j ≠ 0) (hLx : ∀ i, formValue L x i ≠ 0) :
    amplifiedGain v L a b x = (Fintype.card A : ℤ) * localProximity v L x +
      localOffset v L a b := by
  unfold amplifiedGain localProximity localOffset
  have hh : (∑ ij : I × A, (intOrder v (formValue L x ij.1) -
    tupleOrder v x - tupleOrder v (L ij.1))) =
      (Fintype.card A : ℤ) * ∑ i, (intOrder v (formValue L x i) -
        tupleOrder v x - tupleOrder v (L i)) := by
    rw [Fintype.sum_prod_type, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    change (∑ _ : A, (intOrder v (formValue L x i) - tupleOrder v x - tupleOrder v (L i))) = _
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [← hh, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro ij _
  rw [intOrder_mul v (ha _) (hLx _), tupleOrder_tensor _ _ _ hx hb]
  ring

def proximitySum (H : HeightSystem K V) (S : Finset V)
    (L : V → I → I → K) (x : I → K) : ℤ :=
  ∑ v ∈ S, H.degree v * localProximity (H.val v) (L v) x

/-- The signed offset summed over marked places. -/
def offsetSum (H : HeightSystem K V) (S : Finset V)
    (L : V → I → I → K) (a : A → K) (b : J → K) : ℤ :=
  ∑ v ∈ S, H.degree v * localOffset (H.val v) (L v) a b

end Proximity

section AmplifiedGlobal
variable {K : Type*} [Field K] {p n d : ℕ} [ExpChar K p]
variable (E : Subfield K)
variable (B : Module.Basis (Box d (p^n)) (powerField K p n) K)
variable (t : Fin d → K)
variable {I A J V : Type*} [Fintype I] [DecidableEq I] [Fintype A]
  [Fintype J] [DecidableEq J]
variable [o : LinearOrder (Box d (p^n))]
variable (H : HeightSystem K V)

/-- Full-rank proximity bound for the actual enlarged tuple and the
independent linear forms, conditional on auxiliary-space containment. -/
theorem amplified_full_rank_bound
    (hEF : E ≤ powerField K p n)
    (horder : ∀ i j, @LT.lt _ o.toLT i j → weight i ≤ weight j)
    (hB : ∀ b, B b = ∏ i, t i ^ (b i).val)
    (c : V → ℤ) (hcfin : Function.HasFiniteSupport c)
    (hlocal : ∀ v, IntegralJetBound B t (H.val v) (c v))
    (S : Finset V) (hrel : ∀ v ∈ S, RelativeJetBound B t (H.val v) (c v))
    (hE : ∀ v ∈ S, ∀ a : E, a ≠ 0 → H.val v (a : K) = 0)
    (L : V → I → I → K) (a : A → K) (b : J → K)
    (hL : ∀ v ∈ S, LinearIndependent K (L v)) (ha : LinearIndependent E a)
    (hR : ∀ v ∈ S, ∃ R : (I × A) → (I × J) → E,
      ∀ ij k, (∑ l, R ij (k,l) • b l) = a ij.2 * L v ij.1 k)
    (x : I → K) (hx : ∃ i, x i ≠ 0) (hb : ∃ j, b j ≠ 0)
    (hane : ∃ j, a j ≠ 0)
    (hr : (wronskianRows B t (fun kl : I × J => x kl.1 * b kl.2)).card =
      Fintype.card (I × J)) :
    (Fintype.card A : ℤ) * proximitySum H S L x + offsetSum H S L a b ≤
      (Fintype.card (I × J) : ℤ) * (H.tupleHeight x + H.tupleHeight b) +
        (wronskianWeight B t (fun kl : I × J => x kl.1 * b kl.2) : ℤ) * H.defect c := by
  classical
  let y : I × J → K := fun kl => x kl.1 * b kl.2
  have hy : ∃ kl, y kl ≠ 0 := by
    obtain ⟨i, hi⟩ := hx
    obtain ⟨j, hj⟩ := hb
    exact ⟨(i,j), mul_ne_zero hi hj⟩
  let g : V → ℤ := fun v => if v ∈ S then amplifiedGain (H.val v) (L v) a b x else 0
  have hg : ∀ v ∉ S, g v = 0 := fun v hv => by simp [g, hv]
  obtain ⟨e,hW⟩ := exists_full_rank_minor B t y hr
  have hchange : ∀ v ∈ S, ∃ C : Matrix (I × J) (I × J) (powerField K p n),
      H.val v (C.det : K) = 0 ∧
        ((Fintype.card (I × J) : ℤ) * tupleOrder (H.val v) y + g v ≤
          ∑ j, intOrder (H.val v) (changedTuple C y j)) ∧
        ∀ i, formValue (L v) x i ≠ 0 := by
    intro v hv
    obtain ⟨R,hR'⟩ := hR v hv
    obtain ⟨C0,f,hCd,hf,hev⟩ :=
      exists_amplified_matrix E (L v) a b (hL v hv) ha R hR'
    let C := (Subfield.inclusion hEF).mapMatrix C0
    have hCval : H.val v (C.det : K) = 0 := by
      change H.val v (((Subfield.inclusion hEF).mapMatrix C0).det : K) = 0
      rw [← RingHom.map_det]
      exact hE v hv _ hCd
    have hCn : C.det ≠ 0 := by
      intro hzero
      rw [hzero] at hCval
      simp at hCval
    have hze (ij : I × A) : changedTuple C y (f ij) =
        a ij.2 * formValue (L v) x ij.1 := hev x ij
    have hz := full_change_nonzero B t y e hW C hCn
    refine ⟨C, hCval, ?_, ?_⟩
    · have hmin (j : I × J) : (tupleOrder (H.val v) y : WithTop ℤ) ≤
          H.val v (changedTuple C y j) := by
        rw [tupleOrder_coe (H.val v) y hy]
        exact constant_combination_val E (H.val v) (hE v hv) y (fun k => C0 k j)
      have hh := selected_gain_le (H.val v) (tupleOrder (H.val v) y) (changedTuple C y) f hf hz hmin
      simp only [hze] at hh
      simpa [g, hv, amplifiedGain, y] using hh
    · intro i hi
      obtain ⟨j,hj⟩ := hane
      exact hz (f (i,j)) (by rw [hze, hi, mul_zero])
  have h := full_rank_gain_bound B t H horder hB c hcfin hlocal S hrel g hg y hy hr
    (fun v hv => by
      obtain ⟨C,hC,hg',_⟩ := hchange v hv
      exact ⟨C,hC,hg'⟩)
  have hgae : (∑ v ∈ S, H.degree v * g v) =
      (Fintype.card A : ℤ) * proximitySum H S L x + offsetSum H S L a b := by
    unfold proximitySum offsetSum
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro v hv
    have hLx : ∀ i, formValue (L v) x i ≠ 0 := by
      obtain ⟨_,_,_,hn⟩ := hchange v hv
      exact hn
    rw [show g v = amplifiedGain (H.val v) (L v) a b x by simp [g, hv],
      amplifiedGain_eq _ _ _ _ _ hx hb (fun j => ha.ne_zero j) hLx]
    ring
  rw [hgae] at h
  have hyt : H.tupleHeight y = H.tupleHeight x + H.tupleHeight b := H.tupleHeight_tensor x b hx hb
  rwa [hyt] at h

/-- Rank defect follows from the amplified proximity inequality with the
explicit O(Q) error, without presupposing nonvanishing of the forms. -/
theorem amplified_rank_defect
    (hEF : E ≤ powerField K p n)
    (horder : ∀ i j, @LT.lt _ o.toLT i j → weight i ≤ weight j)
    (hB : ∀ b, B b = ∏ i, t i ^ (b i).val)
    (c : V → ℤ) (hc : ∀ v, 0 ≤ c v) (hcfin : Function.HasFiniteSupport c)
    (hlocal : ∀ v, IntegralJetBound B t (H.val v) (c v))
    (S : Finset V) (hrel : ∀ v ∈ S, RelativeJetBound B t (H.val v) (c v))
    (hE : ∀ v ∈ S, ∀ a : E, a ≠ 0 → H.val v (a : K) = 0)
    (L : V → I → I → K) (a : A → K) (b : J → K)
    (hL : ∀ v ∈ S, LinearIndependent K (L v)) (ha : LinearIndependent E a)
    (hR : ∀ v ∈ S, ∃ R : (I × A) → (I × J) → E,
      ∀ ij k, (∑ l, R ij (k,l) • b l) = a ij.2 * L v ij.1 k)
    (x : I → K) (hx : ∃ i, x i ≠ 0) (hb : ∃ j, b j ≠ 0)
    (hane : ∃ j, a j ≠ 0)
    (hlarge : (Fintype.card (I × J) : ℤ) * (H.tupleHeight x + H.tupleHeight b) +
          (Fintype.card (I × J) : ℤ) * (d : ℤ) * (p^n : ℤ) * H.defect c <
        (Fintype.card A : ℤ) * proximitySum H S L x + offsetSum H S L a b) :
    (wronskianRows B t (fun kl : I × J => x kl.1 * b kl.2)).card < Fintype.card (I × J) := by
  let y : I × J → K := fun kl => x kl.1 * b kl.2
  obtain ⟨f,hf,_⟩ := exists_wronskian_ne_zero B t y
  have hle : (wronskianRows B t y).card ≤ Fintype.card (I × J) := by
    have h := Fintype.card_le_of_injective f hf
    rwa [Fintype.card_coe] at h
  by_contra hnot
  have hr : (wronskianRows B t y).card = Fintype.card (I × J) := by
    change ¬ (wronskianRows B t y).card < Fintype.card (I × J) at hnot
    omega
  have h := amplified_full_rank_bound E B t H hEF horder hB c hcfin hlocal S hrel hE
    L a b hL ha hR x hx hb hane hr
  have hs : (wronskianWeight B t y : ℤ) ≤ (Fintype.card (I × J) : ℤ)*d*(p^n : ℤ) := by
    have h' := (wronskianWeight_le B t y).trans
      (Nat.mul_le_mul_left ((wronskianRows B t y).card*d) (Nat.sub_le _ _))
    rw [hr] at h'
    exact_mod_cast h'
  have hh := mul_le_mul_of_nonneg_right hs (H.defect_nonneg c hc)
  change (Fintype.card A : ℤ) * proximitySum H S L x + offsetSum H S L a b ≤
      (Fintype.card (I × J) : ℤ) * (H.tupleHeight x + H.tupleHeight b) +
        (wronskianWeight B t y : ℤ) * H.defect c at h
  linarith

end AmplifiedGlobal

end FrobeniusSubspace

#print axioms FrobeniusSubspace.exists_matrix_extending_columns
#print axioms FrobeniusSubspace.amplified_forms_independent
#print axioms FrobeniusSubspace.amplified_evaluate

#print axioms FrobeniusSubspace.exists_amplified_matrix
#print axioms FrobeniusSubspace.selected_gain_le

#print axioms FrobeniusSubspace.amplifiedGain_eq
#print axioms FrobeniusSubspace.amplified_full_rank_bound
#print axioms FrobeniusSubspace.amplified_rank_defect
