module

public import FrobeniusHeights

@[expose] public section


/-!
# The bounded-height Frobenius relation lemma

A nonzero tuple of rank less than its length has a normalized Frobenius
relation, with the heights of all roots bounded by the explicit Wronskian
estimate. All geometric inputs (basis, integral jet bound, product formula,
finite support) are hypotheses.
-/

noncomputable section
open scoped BigOperators Matrix
open Function Set
namespace FrobeniusSubspace

section ColumnBasis
variable {K : Type*} [Field K] {p n d : ℕ} [ExpChar K p]
variable (B : Module.Basis (Box d (p^n)) (powerField K p n) K)
variable (t : Fin d → K)
variable {J : Type*} [Fintype J]
variable [o : LinearOrder (Box d (p^n))]

/-- A nonzero Wronskian minor selects a basis of the original family over
the Frobenius subfield, not merely an independent family of jet columns. -/
theorem wronskian_columns_span (y : J → K) (f : wronskianRows B t y → J)
    (hf : wronskian B t y f ≠ 0) :
    Submodule.span (powerField K p n) (Set.range (fun i => y (f i))) =
      Submodule.span (powerField K p n) (Set.range y) := by
  classical
  let F := powerField K p n
  let A : Matrix (wronskianRows B t y) (wronskianRows B t y) K :=
    (jetMatrix F B t y).submatrix Subtype.val f
  have hLI : LinearIndependent K A.col := Matrix.linearIndependent_cols_of_det_ne_zero hf
  have hjet : LinearIndependent K (fun i => jet F B t (y (f i))) :=
    LinearIndependent.of_comp (LinearMap.funLeft K K (Subtype.val : wronskianRows B t y → Box d (p^n))) hLI
  have hyLI := (jet_linearIndependent_iff F B t (fun i => y (f i))).mp hjet
  let _ : Module.Finite F K := Module.Finite.of_basis B
  apply Submodule.eq_of_le_of_finrank_eq
  · apply Submodule.span_mono
    rintro _ ⟨i, rfl⟩
    exact ⟨f i, rfl⟩
  · rw [finrank_span_eq_card hyLI, Fintype.card_coe, wronskianRows_card]

omit [Fintype J] in
/-- Replacement of a column in a Wronskian is again a Wronskian on the
same row set. The replacement need not be injective. -/
theorem wronskian_replace_column (y : J → K)
    (f : wronskianRows B t y → J) (j : J) (i : wronskianRows B t y) :
    wronskian B t y (Function.update f i j) =
      (((jetMatrix (powerField K p n) B t y).submatrix Subtype.val f).updateCol i
        (fun a => jet (powerField K p n) B t (y j) a)).det := by
  classical
  unfold wronskian
  congr 1
  ext a k
  rw [Matrix.updateCol_apply]
  by_cases h : k = i
  · subst k
    simp [Matrix.submatrix, jetMatrix]
  · simp [Matrix.submatrix, jetMatrix, h, Function.update_of_ne]

omit [Fintype J] in
/-- The coordinate of a column in the Frobenius basis is exactly its
Cramer ratio on the canonical row set. -/
theorem wronskian_cramer (y : J → K) (f : wronskianRows B t y → J)
    (hf : wronskian B t y f ≠ 0) (j : J)
    (c : wronskianRows B t y → powerField K p n)
    (hc : (∑ i, c i • y (f i)) = y j) (i : wronskianRows B t y) :
    wronskian B t y (Function.update f i j) / wronskian B t y f = (c i : K) := by
  classical
  let A : Matrix (wronskianRows B t y) (wronskianRows B t y) K :=
    (jetMatrix (powerField K p n) B t y).submatrix Subtype.val f
  have hA : A.det ≠ 0 := hf
  have hmul : A *ᵥ (fun k => (c k : K)) =
      fun a : wronskianRows B t y => jet (powerField K p n) B t (y j) a := by
    funext a
    have h := congrFun (congrArg (jetLinearMap (powerField K p n) B t) hc) a
    simp only [map_sum, map_smul, jetLinearMap_apply, Finset.sum_apply,
      Pi.smul_apply] at h
    change (∑ k, A a k * (c k : K)) = _
    change (∑ k, (c k : K) * jet (powerField K p n) B t (y (f k)) a) = _ at h
    simpa only [A, Matrix.submatrix_apply, jetMatrix, mul_comm] using h
  rw [wronskian_replace_column B t y f j i, ← hmul]
  exact cramer_ratio A _ hA i

end ColumnBasis

section Relation
variable {K : Type*} [Field K] {p n d : ℕ} [ExpChar K p]
variable (B : Module.Basis (Box d (p^n)) (powerField K p n) K)
variable (t : Fin d → K)
variable {J V : Type*} [Fintype J]
variable [o : LinearOrder (Box d (p^n))]
variable (H : HeightSystem K V)

theorem wronskian_ratio_height
    (horder : ∀ i j, @LT.lt _ o.toLT i j → weight i ≤ weight j)
    (hB : ∀ b, B b = ∏ i, t i ^ (b i).val)
    (c : V → ℤ) (hc : ∀ v, 0 ≤ c v) (hcfin : Function.HasFiniteSupport c)
    (hlocal : ∀ v, IntegralJetBound B t (H.val v) (c v))
    (y : J → K) (hy : ∃ j, y j ≠ 0)
    (f g : wronskianRows B t y → J) (hf : wronskian B t y f ≠ 0) :
    H.height (wronskian B t y g / wronskian B t y f) ≤
      ((wronskianRows B t y).card : ℤ) * H.tupleHeight y +
        (wronskianWeight B t y : ℤ) * H.defect c := by
  apply H.height_ratio_le y hy c hc hcfin _ _ _ _ hf
  · intro v hg
    simpa [mul_comm] using wronskian_local_bound_int B t horder hB (H.val v) (c v)
      (hlocal v) y hy g hg
  · intro v
    simpa [mul_comm] using wronskian_local_bound_int B t horder hB (H.val v) (c v)
      (hlocal v) y hy f hf

/-- The bounded-height Frobenius relation (Lemma roots of the draft):
with rank r, total derivative order s and Q = p^n, there is a relation
sum_j u_j^Q y_j = 0, some u_j = 1, and Q h(u_j) ≤ r h(y) + C_X s. -/
theorem exists_bounded_frobenius_relation
    (horder : ∀ i j, @LT.lt _ o.toLT i j → weight i ≤ weight j)
    (hB : ∀ b, B b = ∏ i, t i ^ (b i).val)
    (c : V → ℤ) (hc : ∀ v, 0 ≤ c v) (hcfin : Function.HasFiniteSupport c)
    (hlocal : ∀ v, IntegralJetBound B t (H.val v) (c v))
    (y : J → K) (hy : ∃ j, y j ≠ 0)
    (hr : (wronskianRows B t y).card < Fintype.card J) :
    ∃ u : J → K, (∃ j, u j = 1) ∧ (∑ j, u j ^ (p^n) * y j) = 0 ∧
      ∀ j, (p^n : ℤ) * H.height (u j) ≤
        ((wronskianRows B t y).card : ℤ) * H.tupleHeight y +
          (wronskianWeight B t y : ℤ) * H.defect c := by
  classical
  let F := powerField K p n
  let I := ↥(wronskianRows B t y)
  let r := (wronskianRows B t y).card
  let s := wronskianWeight B t y
  let bound := (r : ℤ) * H.tupleHeight y + (s : ℤ) * H.defect c
  have hbound : 0 ≤ bound := add_nonneg
    (mul_nonneg (Int.natCast_nonneg _) (H.tupleHeight_nonneg y hy))
    (mul_nonneg (Int.natCast_nonneg _) (H.defect_nonneg c hc))
  obtain ⟨f, hf, hW⟩ := exists_wronskian_ne_zero B t y
  have hnotsurj : ¬ Surjective f := by
    intro hs
    have h := Fintype.card_le_of_surjective f hs
    rw [Fintype.card_coe] at h
    omega
  obtain ⟨j0, hj0⟩ : ∃ j0 : J, ¬ ∃ i : I, f i = j0 := by
    simpa only [Surjective, not_forall] using hnotsurj
  have hmem : y j0 ∈ Submodule.span F (Set.range (fun i : I => y (f i))) := by
    rw [wronskian_columns_span B t y f hW]
    exact Submodule.subset_span ⟨j0, rfl⟩
  obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun F).mp hmem
  have hex : ∀ i : I, ∃ z : K, z ^ (p^n) = (-a i : F) :=
    fun i => mem_powerField.mp (-a i).property
  choose z hz using hex
  have hzh (i : I) : (p^n : ℤ) * H.height (z i) ≤ bound := by
    have hratio := wronskian_cramer B t y f hW j0 a ha i
    have h := wronskian_ratio_height B t H horder hB c hc hcfin hlocal y hy f
      (Function.update f i j0) hW
    rw [hratio] at h
    rw [← Nat.cast_pow, ← H.height_pow, hz]
    change H.height (-(a i : K)) ≤ bound
    rwa [H.height_neg]
  let u : J → K := Function.update (Function.extend f z (fun _ => 0)) j0 1
  have hu0 : u j0 = 1 := Function.update_self _ _ _
  have huf (i : I) : u (f i) = z i := by
    unfold u
    rw [Function.update_of_ne (fun h => hj0 ⟨i, h⟩), hf.extend_apply]
  have huz (j : J) (hj : j ≠ j0) (hjr : ¬ ∃ i : I, f i = j) : u j = 0 := by
    unfold u
    rw [Function.update_of_ne hj, Function.extend_apply' _ _ _ hjr]
  have Qpos : p^n ≠ 0 := pow_ne_zero _ (expChar_ne_zero K p)
  refine ⟨u, ⟨j0, hu0⟩, ?_, ?_⟩
  · let S := Finset.univ.image f
    have hS : j0 ∉ S := by
      intro hj
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hj
      exact hj0 ⟨i, hi⟩
    have hsum : (∑ j, u j ^ (p^n) * y j) =
        ∑ j ∈ insert j0 S, u j ^ (p^n) * y j := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro j _ hj
      have hne : j ≠ j0 := fun he => hj (he ▸ Finset.mem_insert_self ..)
      have hnr : ¬ ∃ i : I, f i = j := by
        rintro ⟨i, rfl⟩
        exact hj (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩))
      rw [huz j hne hnr, zero_pow Qpos, zero_mul]
    rw [hsum, Finset.sum_insert hS, hu0, one_pow, one_mul]
    unfold S
    rw [Finset.sum_image hf.injOn]
    simp only [huf, hz, Subfield.coe_neg, neg_mul, Finset.sum_neg_distrib]
    change y j0 + -(∑ i, a i • y (f i)) = 0
    rw [ha, add_neg_cancel]
  · intro j
    by_cases hj : j = j0
    · subst j
      rw [hu0, H.height_one, mul_zero]
      exact hbound
    · by_cases hjr : ∃ i : I, f i = j
      · obtain ⟨i, rfl⟩ := hjr
        rw [huf]
        exact hzh i
      · rw [huz j hj hjr, H.height_zero, mul_zero]
        exact hbound

/-- Once h(y) ≤ L*Q, the bound for the roots is independent of Q.
Here L is a nonnegative integer; the draft's real constants may be
rounded up. -/
theorem exists_uniform_bounded_relation
    (horder : ∀ i j, @LT.lt _ o.toLT i j → weight i ≤ weight j)
    (hB : ∀ b, B b = ∏ i, t i ^ (b i).val)
    (c : V → ℤ) (hc : ∀ v, 0 ≤ c v) (hcfin : Function.HasFiniteSupport c)
    (hlocal : ∀ v, IntegralJetBound B t (H.val v) (c v))
    (y : J → K) (hy : ∃ j, y j ≠ 0)
    (hr : (wronskianRows B t y).card < Fintype.card J)
    (L : ℤ) (hL : 0 ≤ L) (hheight : H.tupleHeight y ≤ L * (p^n : ℤ)) :
    ∃ u : J → K, (∃ j, u j = 1) ∧ (∑ j, u j ^ (p^n) * y j) = 0 ∧
      ∀ j, H.height (u j) ≤ (Fintype.card J : ℤ) * (L + (d : ℤ) * H.defect c) := by
  obtain ⟨u, hu, hrel, hh⟩ :=
    exists_bounded_frobenius_relation B t H horder hB c hc hcfin hlocal y hy hr
  refine ⟨u, hu, hrel, fun j => ?_⟩
  let Q : ℤ := (p^n : ℤ)
  let r : ℤ := (wronskianRows B t y).card
  let s : ℤ := wronskianWeight B t y
  let C : ℤ := H.defect c
  let N : ℤ := Fintype.card J
  have hQ : 0 < Q := by
    dsimp [Q]
    exact pow_pos (by exact_mod_cast expChar_pos K p) _
  have hr0 : 0 ≤ r := Int.natCast_nonneg _
  have hrN : r ≤ N := by
    dsimp [r, N]
    exact_mod_cast hr.le
  have hC : 0 ≤ C := H.defect_nonneg c hc
  have hD : 0 ≤ (d : ℤ) := Int.natCast_nonneg _
  have hs : s ≤ r * d * Q := by
    have h := (wronskianWeight_le B t y).trans
      (Nat.mul_le_mul_left ((wronskianRows B t y).card * d) (Nat.sub_le _ _))
    dsimp [s, r, Q]
    exact_mod_cast h
  have ht : r * H.tupleHeight y ≤ r * (L * Q) :=
    mul_le_mul_of_nonneg_left hheight hr0
  have hsc : s * C ≤ (r * d * Q) * C := mul_le_mul_of_nonneg_right hs hC
  have hn : r * (L + (d : ℤ)*C) ≤ N * (L + (d : ℤ)*C) :=
    mul_le_mul_of_nonneg_right hrN (add_nonneg hL (mul_nonneg hD hC))
  have h := hh j
  change Q * H.height (u j) ≤ r * H.tupleHeight y + s * C at h
  apply (mul_le_mul_iff_right₀ hQ).mp
  calc
    Q * H.height (u j) ≤ r * H.tupleHeight y + s*C := h
    _ ≤ Q * (r * (L + (d : ℤ)*C)) := by nlinarith only [ht, hsc]
    _ ≤ Q * (N * (L + (d : ℤ)*C)) := mul_le_mul_of_nonneg_left hn hQ.le

end Relation

section FiniteFamily
variable {K : Type*} [Field K] {V J : Type*} [Fintype J]
variable (H : HeightSystem K V)

/-- Northcott is a geometric input. This set of coefficient vectors is
independent of the Frobenius exponent or the particular input tuple. -/
def boundedRootTuples (D : ℤ) : Set (J → K) :=
  {u | ∀ j, H.height (u j) ≤ D}

theorem boundedRootTuples_finite
    (hNorthcott : ∀ D : ℤ, Set.Finite {x : K | H.height x ≤ D}) (D : ℤ) :
    (boundedRootTuples (J := J) H D).Finite :=
  Set.Finite.pi' (fun _ => hNorthcott D)

/-- A single finite coefficient family suffices for every exponent and
every rank-defective tuple satisfying the uniform height comparison. -/
theorem exists_finite_relation_family {p d : ℕ} [ExpChar K p]
    (hNorthcott : ∀ D : ℤ, Set.Finite {x : K | H.height x ≤ D})
    (c : V → ℤ) (hc : ∀ v, 0 ≤ c v) (hcfin : Function.HasFiniteSupport c)
    (L : ℤ) (hL : 0 ≤ L) :
    ∃ S : Finset (J → K),
      ∀ (n : ℕ) (B : Module.Basis (Box d (p^n)) (powerField K p n) K)
        (t : Fin d → K) [o : LinearOrder (Box d (p^n))],
        (∀ i j, @LT.lt _ o.toLT i j → weight i ≤ weight j) →
        (∀ b, B b = ∏ i, t i ^ (b i).val) →
        (∀ v, IntegralJetBound B t (H.val v) (c v)) →
        ∀ y : J → K, (∃ j, y j ≠ 0) →
          (wronskianRows B t y).card < Fintype.card J →
          H.tupleHeight y ≤ L * (p^n : ℤ) →
          ∃ u ∈ S, (∃ j, u j = 1) ∧ (∑ j, u j ^ (p^n) * y j) = 0 := by
  classical
  let D := (Fintype.card J : ℤ) * (L + (d : ℤ) * H.defect c)
  let S := (boundedRootTuples_finite (J := J) H hNorthcott D).toFinset
  refine ⟨S, ?_⟩
  intro n B t o horder hB hlocal y hy hr hh
  obtain ⟨u, h1, hrel, hht⟩ :=
    exists_uniform_bounded_relation B t H horder hB c hc hcfin hlocal y hy hr L hL hh
  refine ⟨u, ?_, h1, hrel⟩
  exact (Set.Finite.mem_toFinset (boundedRootTuples_finite (J := J) H hNorthcott D)).mpr hht

end FiniteFamily

end FrobeniusSubspace

#print axioms FrobeniusSubspace.wronskian_columns_span
#print axioms FrobeniusSubspace.wronskian_cramer
#print axioms FrobeniusSubspace.wronskian_ratio_height
#print axioms FrobeniusSubspace.exists_bounded_frobenius_relation

#print axioms FrobeniusSubspace.exists_uniform_bounded_relation
#print axioms FrobeniusSubspace.exists_finite_relation_family
