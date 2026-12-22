module

public import Mathlib.Algebra.CharP.Frobenius
public import Mathlib.Algebra.Field.Subfield.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.LinearIndependent.BaseChange
public import Mathlib.Tactic

@[expose] public section


/-!
# Algebraic core of the positive-characteristic subspace theorem

The jet basis is indexed by the entire multi-index box [0,Q)^d.
The only field-theoretic hypothesis of the jet theorem is a basis of K over
the Frobenius image. No heights, curves or varieties occur here.
-/

noncomputable section
open scoped BigOperators Matrix
open Function Set
namespace FrobeniusSubspace

/-- The subfield of p^n-th powers. For q = p^f, use n = f*e. -/
def powerField (K : Type*) [Field K] (p n : ℕ) [ExpChar K p] : Subfield K :=
  (iterateFrobenius K p n).fieldRange

theorem mem_powerField {K : Type*} [Field K] {p n : ℕ} [ExpChar K p] {x : K} :
    x ∈ powerField K p n ↔ ∃ y : K, y ^ (p ^ n) = x := by
  rfl

theorem powerField_antitone {K : Type*} [Field K] (p : ℕ) [ExpChar K p] :
    Antitone (fun n => powerField K p n) := by
  intro n m h x hx
  obtain ⟨y, rfl⟩ := mem_powerField.mp hx
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  apply mem_powerField.mpr
  refine ⟨y ^ (p ^ k), ?_⟩
  rw [← pow_mul, pow_add, mul_comm]

/-- Finite box of multi-indices. -/
abbrev Box (d Q : ℕ) := Fin d → Fin Q

def weight {d Q : ℕ} (a : Box d Q) : ℕ :=
  ∑ i, (a i).val

theorem weight_le {d Q : ℕ} (a : Box d Q) :
    weight a ≤ d * (Q - 1) := by
  unfold weight
  calc
    ∑ i : Fin d, (a i).val ≤ ∑ _i : Fin d, (Q - 1) :=
      Finset.sum_le_sum fun i _ => by have := (a i).isLt; omega
    _ = d * (Q - 1) := by simp

theorem weight_lt_of_componentwise {d Q : ℕ} {a b : Box d Q}
    (hle : ∀ i, (a i).val ≤ (b i).val) (hne : a ≠ b) :
    weight a < weight b := by
  classical
  have hdiff : ∃ i, a i ≠ b i := by
    by_contra h
    push Not at h
    exact hne (funext h)
  obtain ⟨i, hi⟩ := hdiff
  apply Finset.sum_lt_sum (fun j _ => hle j)
  exact ⟨i, Finset.mem_univ i, lt_of_le_of_ne (hle i) (fun h => hi (Fin.ext h))⟩

/-- The total order of r selected derivatives is at most rd(Q-1). -/
theorem sum_weight_le {d Q r : ℕ} (a : Fin r → Box d Q) :
    ∑ i, weight (a i) ≤ r * d * (Q - 1) := by
  calc
    ∑ i : Fin r, weight (a i) ≤ ∑ _i : Fin r, d * (Q - 1) :=
      Finset.sum_le_sum fun i _ => weight_le (a i)
    _ = r * d * (Q - 1) := by simp [mul_assoc]

/-- The matrix of monomial Hasse derivatives, before multiplying by the coordinate matrix. -/
def monomialJets {K : Type*} [Field K] {d Q : ℕ} (t : Fin d → K) :
    Matrix (Box d Q) (Box d Q) K :=
  fun a b => ∏ i : Fin d,
    ((Nat.choose (b i).val (a i).val : ℕ) : K) *
      t i ^ ((b i).val - (a i).val)

@[simp] theorem monomialJets_diag {K : Type*} [Field K] {d Q : ℕ}
    (t : Fin d → K) (a : Box d Q) : monomialJets t a a = 1 := by
  simp [monomialJets]

theorem monomialJets_eq_zero_of_not_componentwise {K : Type*} [Field K]
    {d Q : ℕ} (t : Fin d → K) (a b : Box d Q)
    (h : ∃ i, (b i).val < (a i).val) : monomialJets t a b = 0 := by
  classical
  obtain ⟨i, hi⟩ := h
  unfold monomialJets
  apply Finset.prod_eq_zero (Finset.mem_univ i)
  simp [Nat.choose_eq_zero_of_lt hi]

theorem monomialJets_eq_zero_of_weight_le {K : Type*} [Field K]
    {d Q : ℕ} (t : Fin d → K) (a b : Box d Q) (hne : a ≠ b)
    (hw : weight b ≤ weight a) : monomialJets t a b = 0 := by
  apply monomialJets_eq_zero_of_not_componentwise
  by_contra h
  push Not at h
  exact (not_lt_of_ge hw) (weight_lt_of_componentwise h hne)

/-- A weighted triangular square matrix with diagonal 1 has zero kernel.
No order on the row index type is needed; ties in the weight cause no problem. -/
theorem weighted_triangular_kernel {K I : Type*} [Field K] [Fintype I]
    (A : Matrix I I K) (w : I → ℕ)
    (hd : ∀ i, A i i = 1)
    (hz : ∀ i j, i ≠ j → w j ≤ w i → A i j = 0)
    (x : I → K) (h : A *ᵥ x = 0) : x = 0 := by
  classical
  funext i
  by_contra hi
  let s : Finset I := Finset.univ.filter (fun j => x j ≠ 0)
  have hs : s.Nonempty := ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
  obtain ⟨j, hj, hmax⟩ := Finset.exists_max_image s w hs
  have hj0 : x j ≠ 0 := (Finset.mem_filter.mp hj).2
  have hrow : (∑ k, A j k * x k) = 0 := congrFun h j
  have hsum : (∑ k, A j k * x k) = x j := by
    rw [Finset.sum_eq_single j]
    · simp [hd]
    · intro k _ hkj
      by_cases hk : x k = 0
      · simp [hk]
      · have hmem : k ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩
        simp [hz j k (Ne.symm hkj) (hmax k hmem)]
    · simp
  exact hj0 (hsum.symm.trans hrow)

theorem monomialJets_injective {K : Type*} [Field K] {d Q : ℕ}
    (t : Fin d → K) :
    Function.Injective (monomialJets (Q := Q) t).mulVecLin := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro x hx
  exact weighted_triangular_kernel (monomialJets t) weight
    (monomialJets_diag t) (monomialJets_eq_zero_of_weight_le t) x hx

section SpanRank

variable {E L V W ι : Type*}
  [Field E] [Field L] [AddCommGroup V] [Module E V]
  [AddCommGroup W] [Module L W] [Finite ι]

/-- Comparing independence on every subset compares dimensions of the two spans.
This lets us obtain exact rank, not merely the full-rank criterion. -/
theorem finrank_span_le_of_indepOn (y : ι → V) (z : ι → W)
    (h : ∀ s : Set ι, LinearIndepOn E y s → LinearIndepOn L z s) :
    Module.finrank E (Submodule.span E (Set.range y)) ≤
      Module.finrank L (Submodule.span L (Set.range z)) := by
  classical
  obtain ⟨s, hs, hmax⟩ := exists_maximal_linearIndepOn E y
  let : Fintype s := Fintype.ofFinite s
  have hr : Set.range (fun i : s => y i) = y '' s := by
    ext v
    simp
  have hspan : Submodule.span E (Set.range y) =
      Submodule.span E (Set.range (fun i : s => y i)) := by
    apply le_antisymm
    · apply Submodule.span_le.mpr
      rintro _ ⟨i, rfl⟩
      by_cases hi : i ∈ s
      · exact Submodule.subset_span ⟨⟨i, hi⟩, rfl⟩
      · obtain ⟨a, ha, hm⟩ := hmax i hi
        rw [← hr] at hm
        have hh := (Submodule.span E (Set.range (fun i : s => y i))).smul_mem a⁻¹ hm
        simpa [smul_smul, inv_mul_cancel₀ ha] using hh
    · apply Submodule.span_mono
      rintro _ ⟨i, rfl⟩
      exact ⟨i, rfl⟩
  rw [hspan, finrank_span_eq_card hs]
  have hz : LinearIndependent L (fun i : s => z i) := h s hs
  rw [← finrank_span_eq_card hz]
  have : Module.Finite L (Submodule.span L (Set.range z)) :=
    Module.Finite.span_of_finite L (Set.finite_range z)
  apply Submodule.finrank_mono
  apply Submodule.span_mono
  rintro _ ⟨i, rfl⟩
  exact ⟨i, rfl⟩

theorem finrank_span_eq_of_indepOn_iff (y : ι → V) (z : ι → W)
    (h : ∀ s : Set ι, LinearIndepOn E y s ↔ LinearIndepOn L z s) :
    Module.finrank E (Submodule.span E (Set.range y)) =
      Module.finrank L (Submodule.span L (Set.range z)) :=
  le_antisymm (finrank_span_le_of_indepOn y z (fun s => (h s).mp))
    (finrank_span_le_of_indepOn z y (fun s => (h s).mpr))

end SpanRank

section Jets
variable {K : Type*} [Field K] (F : Subfield K)
variable {d Q : ℕ} (B : Module.Basis (Box d Q) F K)
variable (t : Fin d → K)

/-- Column of all derivatives computed in the Frobenius-monomial basis. -/
def jet (x : K) : Box d Q → K :=
  (monomialJets t) *ᵥ (fun b => algebraMap F K (B.repr x b))

/-- The entry of the jet column of a basis element is exactly its monomial derivative. -/
theorem jet_basis (a b : Box d Q) : jet F B t (B b) a = monomialJets t a b := by
  classical
  simp [jet, Matrix.mulVec, dotProduct, B.repr_self, Finsupp.single_apply, mul_ite]

/-- If B is the monomial basis, the jet agrees with the explicit Hasse
derivative formula on every monomial in the box. -/
theorem jet_monomial (hB : ∀ b : Box d Q, B b = ∏ i : Fin d, t i ^ (b i).val)
    (a b : Box d Q) :
    jet F B t (∏ i : Fin d, t i ^ (b i).val) a = monomialJets t a b := by
  rw [← hB b, jet_basis]

/-- Jet columns are independent over K precisely when the original elements
are independent over the coefficient subfield F. -/
theorem jet_linearIndependent_iff {ι : Type*} (y : ι → K) :
    LinearIndependent K (fun j => jet F B t (y j)) ↔ LinearIndependent F y := by
  classical
  let A := monomialJets (Q := Q) t
  let c : ι → Box d Q → F := fun j => B.equivFun (y j)
  have hA := monomialJets_injective (Q := Q) t
  have h1 : LinearIndependent K (fun j => A.mulVecLin (algebraMap F K ∘ c j)) ↔
      LinearIndependent K (fun j => algebraMap F K ∘ c j) :=
    A.mulVecLin.linearIndependent_iff_of_injOn hA.injOn
  have h2 : LinearIndependent K (fun j => algebraMap F K ∘ c j) ↔
      LinearIndependent F c := linearIndependent_algebraMap_comp_iff
  have h3 : LinearIndependent F c ↔ LinearIndependent F y :=
    B.equivFun.toLinearMap.linearIndependent_iff_of_injOn B.equivFun.injective.injOn
  exact h1.trans (h2.trans h3)

/-- Jets are linear over the coefficient subfield. This gives the column
operations used both in the rank test and in Cramer's rule. -/
def jetLinearMap : K →ₗ[F] (Box d Q → K) where
  toFun := jet F B t
  map_add' x y := by
    funext a
    simp [jet, Matrix.mulVec, dotProduct, mul_add, Finset.sum_add_distrib]
  map_smul' c x := by
    funext a
    simp only [jet, Matrix.mulVec, dotProduct, map_smul, Finsupp.smul_apply, Pi.smul_apply]
    simp only [smul_eq_mul, map_mul, Algebra.smul_def, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    simp only [RingHom.id_apply]
    ring

@[simp] theorem jetLinearMap_apply (x : K) :
    jetLinearMap F B t x = jet F B t x := rfl

def jetMatrix {ι : Type*} (y : ι → K) : Matrix (Box d Q) ι K :=
  fun a j => jet F B t (y j) a

/-- Exact jet rank: dim_F of the span of the original family. -/
theorem jetMatrix_rank {ι : Type*} [Fintype ι] (y : ι → K) :
    (jetMatrix F B t y).rank = Module.finrank F (Submodule.span F (Set.range y)) := by
  rw [Matrix.rank_eq_finrank_span_cols]
  apply finrank_span_eq_of_indepOn_iff
  intro s
  exact jet_linearIndependent_iff F B t (fun j : s => y j)

end Jets

section Dependence
variable {K : Type*} [Field K] {p n : ℕ} [ExpChar K p]

/-- A dependent family over the Frobenius subfield has a relation whose
coefficients are p^n-th powers and one of whose roots is 1. -/
theorem exists_normalized_power_relation {ι : Type*} [Fintype ι] (y : ι → K)
    (h : ¬ LinearIndependent (powerField K p n) y) :
    ∃ u : ι → K, (∃ j, u j = 1) ∧ (∑ j, u j ^ (p ^ n) * y j) = 0 := by
  classical
  rw [Fintype.linearIndependent_iff] at h
  push Not at h
  obtain ⟨c, hc, j, hj⟩ := h
  let a : ι → powerField K p n := fun i => (c j)⁻¹ * c i
  have haj : a j = 1 := inv_mul_cancel₀ hj
  have ha : ∑ i, a i • y i = 0 := by
    simp only [a, mul_smul, ← Finset.smul_sum, hc, smul_zero]
  have ha' : ∀ i, ∃ u : K, u ^ (p ^ n) = (a i : K) :=
    fun i => mem_powerField.mp (a i).property
  choose u hu using ha'
  refine ⟨Function.update u j 1, ⟨j, Function.update_self j 1 u⟩, ?_⟩
  calc
    (∑ i, (Function.update u j 1 i) ^ (p ^ n) * y i) =
        ∑ i, a i • y i := by
      apply Finset.sum_congr rfl
      intro i _
      by_cases hi : i = j
      · subst i
        simp [haj]
      · simp [Function.update_of_ne hi, hu]
        rfl
    _ = 0 := ha

/-- The concrete jet computation produces a normalized Frobenius relation. -/
theorem exists_relation_of_jet_dependence {d : ℕ} {ι : Type*} [Fintype ι]
    (B : Module.Basis (Box d (p ^ n)) (powerField K p n) K)
    (t : Fin d → K) (y : ι → K)
    (h : ¬ LinearIndependent K (fun j => jet (powerField K p n) B t (y j))) :
    ∃ u : ι → K, (∃ j, u j = 1) ∧ (∑ j, u j ^ (p ^ n) * y j) = 0 :=
  exists_normalized_power_relation y (fun hy =>
    h ((jet_linearIndependent_iff (powerField K p n) B t y).mpr hy))

/-- Rank defect in the jet matrix implies a normalized p^n-power relation. -/
theorem exists_relation_of_jet_rank_lt {d : ℕ} {ι : Type*} [Fintype ι]
    (B : Module.Basis (Box d (p ^ n)) (powerField K p n) K)
    (t : Fin d → K) (y : ι → K)
    (h : (jetMatrix (powerField K p n) B t y).rank < Fintype.card ι) :
    ∃ u : ι → K, (∃ j, u j = 1) ∧ (∑ j, u j ^ (p ^ n) * y j) = 0 := by
  apply exists_normalized_power_relation y
  intro hy
  rw [jetMatrix_rank, finrank_span_eq_card hy] at h
  omega

end Dependence

section Stabilization

variable {K : Type*} [Field K]

/-- Restricting scalars from a larger subfield preserves independence. -/
theorem independent_of_subfield_le {E L : Subfield K} (hEL : E ≤ L)
    {ι : Type*} [Fintype ι] {y : ι → K} (hy : LinearIndependent L y) :
    LinearIndependent E y := by
  classical
  rw [Fintype.linearIndependent_iff] at hy ⊢
  intro c hc i
  let c' : ι → L := fun j => ⟨c j, hEL (c j).property⟩
  have hc' : ∑ j, c' j • y j = 0 := hc
  apply Subtype.ext
  exact congrArg (fun x : L => (x : K)) (hy c' hc' i)

/-- Finite families independent over the intersection of a decreasing
sequence of subfields are independent over every sufficiently late subfield.
In the application, F n = K^(q^n) and C is the full constant field. -/
theorem eventually_independent_of_intersection {ι : Type*} [Fintype ι]
    (F : ℕ → Subfield K) (C : Subfield K) (hF : Antitone F)
    (hC : ∀ x : K, (∀ n, x ∈ F n) → x ∈ C)
    (y : ι → K) (hy : LinearIndependent C y) :
    ∃ N : ℕ, ∀ n ≥ N, LinearIndependent (F n) y := by
  classical
  let S : Set (Set ι) := {s | ∃ n, LinearIndepOn (F n) y s}
  have hS : S.Nonempty := ⟨∅, 0, linearIndepOn_empty (F 0) y⟩
  obtain ⟨s, hs⟩ := (Set.toFinite S).exists_maximal hS
  obtain ⟨N, hN⟩ := hs.1
  let : Fintype s := Fintype.ofFinite s
  have hind (n : ℕ) (hn : N ≤ n) : LinearIndepOn (F n) y s :=
    independent_of_subfield_le (hF hn) hN
  have hspan (n : ℕ) (hn : N ≤ n) (j : ι) :
      y j ∈ Submodule.span (F n) (Set.range (fun i : s => y i)) := by
    have hr : Set.range (fun i : s => y i) = y '' s := by
      ext x
      simp
    by_contra h
    have hinsert : LinearIndepOn (F n) y (insert j s) :=
      (hind n hn).insert (hr ▸ h)
    have hj : j ∈ s := hs.mem_of_prop_insert ⟨n, hinsert⟩
    exact h (Submodule.subset_span ⟨⟨j, hj⟩, rfl⟩)
  have hspanC (j : ι) : y j ∈ Submodule.span C (Set.range (fun i : s => y i)) := by
    obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun (F N)).mp
      (hspan N le_rfl j)
    have hainter (i : s) (m : ℕ) : (a i : K) ∈ F m := by
      by_cases hm : N ≤ m
      · obtain ⟨b, hb⟩ := (Submodule.mem_span_range_iff_exists_fun (F m)).mp
          (hspan m hm j)
        let b' : s → F N := fun k => ⟨b k, hF hm (b k).property⟩
        have hb' : ∑ k, b' k • y k = y j := hb
        have hcoord : a i = b' i := hN.eq_coords_of_eq (ha.trans hb'.symm) i
        rw [hcoord]
        exact (b i).property
      · exact hF (by omega : m ≤ N) (a i).property
    let a' : s → C := fun i => ⟨a i, hC (a i) (hainter i)⟩
    exact (Submodule.mem_span_range_iff_exists_fun C).mpr ⟨a', ha⟩
  have hsall : s = Set.univ := by
    apply Set.eq_univ_of_forall
    intro j
    by_contra hj
    have hinsert : LinearIndepOn C y (insert j s) := hy.linearIndepOn _
    have hout := hinsert.notMem_span_of_insert hj
    apply hout
    have hr : Set.range (fun i : s => y i) = y '' s := by
      ext x
      simp
    rw [← hr]
    exact hspanC j
  refine ⟨N, fun n hn => ?_⟩
  have hh := hind n hn
  rw [hsall] at hh
  exact linearIndepOn_univ_iff.mp hh

/-- Specialization of the stabilization theorem to the Frobenius subfields. -/
theorem eventually_independent_over_powerField {ι : Type*} [Fintype ι]
    (p : ℕ) [ExpChar K p] (C : Subfield K)
    (hC : ∀ x : K, (∀ n, x ∈ powerField K p n) → x ∈ C)
    (y : ι → K) (hy : LinearIndependent C y) :
    ∃ N : ℕ, ∀ n ≥ N, LinearIndependent (powerField K p n) y :=
  eventually_independent_of_intersection (fun n => powerField K p n) C
    (powerField_antitone p) hC y hy

/-- The intersection hypothesis follows from an integer-valued height
that scales under powers and has height-zero elements in the constant field. -/
theorem intersection_powerField_of_height (p : ℕ) [ExpChar K p]
    (hp : 1 < p) (C : Subfield K) (height : K → ℕ)
    (hpow : ∀ x n, height (x ^ (p ^ n)) = p ^ n * height x)
    (hzero : ∀ x, height x = 0 → x ∈ C)
    (x : K) (hx : ∀ n, x ∈ powerField K p n) : x ∈ C := by
  apply hzero
  by_contra hn
  obtain ⟨u, hu⟩ := mem_powerField.mp (hx (height x))
  have hh : height x = p ^ (height x) * height u := by
    rw [← hpow, hu]
  have hu0 : 1 ≤ height u := by
    by_contra h
    have : height u = 0 := by omega
    simp [this] at hh
    exact hn hh
  have hle : p ^ (height x) ≤ height x := calc
    p ^ (height x) ≤ p ^ (height x) * height u := by
      simpa using Nat.mul_le_mul_left (p ^ (height x)) hu0
    _ = height x := hh.symm
  exact (not_le_of_gt (Nat.lt_pow_self hp)) hle

/-- A nontrivial Frobenius linear combination of a fixed independent family
cannot vanish for arbitrarily large Frobenius powers. -/
theorem eventually_nonzero_power_sum {ι : Type*} [Fintype ι]
    (p : ℕ) [ExpChar K p] (C : Subfield K)
    (hC : ∀ x : K, (∀ n, x ∈ powerField K p n) → x ∈ C)
    (b u : ι → K) (hb : LinearIndependent C b) (hu : ∃ i, u i ≠ 0) :
    ∃ N : ℕ, ∀ n ≥ N, (∑ i, b i * u i ^ (p ^ n)) ≠ 0 := by
  classical
  obtain ⟨N, hN⟩ := eventually_independent_over_powerField p C hC b hb
  refine ⟨N, fun n hn heq => ?_⟩
  let c : ι → powerField K p n := fun i =>
    ⟨u i ^ (p ^ n), mem_powerField.mpr ⟨u i, rfl⟩⟩
  have hc : ∑ i, c i • b i = 0 := by
    change (∑ i, u i ^ (p ^ n) * b i) = 0
    simpa only [mul_comm] using heq
  obtain ⟨i, hi⟩ := hu
  have hzero := (Fintype.linearIndependent_iff.mp (hN n hn)) c hc i
  exact (pow_ne_zero _ hi) (congrArg (fun z : powerField K p n => (z : K)) hzero)

end Stabilization

section Minors
variable {K : Type*} [Field K]
variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Multiplying selected rows by a lower triangular matrix of constant
diagonal scales every maximal minor by the same power. -/
theorem det_scaled_rows [LinearOrder I] (L A : Matrix I I K) (a : K)
    (hL : L.IsLowerTriangular) (hd : ∀ i, L i i = a) :
    (L * A).det = a ^ Fintype.card I * A.det := by
  rw [Matrix.det_mul, Matrix.det_of_isLowerTriangular L hL]
  simp [hd]

/-- Cramer's rule, written as a signed-minor ratio. -/
theorem cramer_ratio (A : Matrix I I K) (c : I → K) (hA : A.det ≠ 0)
    (i : I) : (A.updateCol i (A *ᵥ c)).det / A.det = c i := by
  have h : A.cramer (A *ᵥ c) = A.det • c := by
    rw [Matrix.cramer_eq_adjugate_mulVec, Matrix.mulVec_mulVec,
      Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec]
  have hi := congrFun h i
  rw [Matrix.cramer_apply] at hi
  rw [hi]
  simp [hA, div_eq_mul_inv, mul_comm]

/-- If the coordinates of a column in a chosen basis belong to the Frobenius
subfield, the Cramer ratios are themselves p^n-th powers. -/
theorem cramer_power_roots {p n : ℕ} [ExpChar K p]
    (A : Matrix I I K) (c : I → powerField K p n) (hA : A.det ≠ 0) :
    ∃ u : I → K, ∀ i,
      (A.updateCol i (A *ᵥ fun j => (c j : K))).det / A.det = u i ^ (p ^ n) := by
  classical
  have h : ∀ i, ∃ u : K, u ^ (p ^ n) = (c i : K) :=
    fun i => mem_powerField.mp (c i).property
  choose u hu using h
  refine ⟨u, fun i => ?_⟩
  rw [cramer_ratio A _ hA, hu]

/-- Cramer ratios on any chosen square set of jet rows recover exactly the
coefficients of a relation over the Frobenius field (provided the minor is
nonzero). The rows are not assumed to be consecutive. -/
theorem selected_jet_minor_power_roots {p n d : ℕ} [ExpChar K p]
    (B : Module.Basis (Box d (p ^ n)) (powerField K p n) K)
    (t : Fin d → K) (b : I → K) (y : K) (rows : I → Box d (p ^ n))
    (c : I → powerField K p n) (hc : (∑ i, c i • b i) = y)
    (A : Matrix I I K) (hdef : ∀ i j, A i j =
      jet (powerField K p n) B t (b j) (rows i)) (hA : A.det ≠ 0) :
    ∃ u : I → K, ∀ i,
      (A.updateCol i (fun j => jet (powerField K p n) B t y (rows j))).det /
        A.det = u i ^ (p ^ n) := by
  have hmul : A *ᵥ (fun j => (c j : K)) =
      fun j => jet (powerField K p n) B t y (rows j) := by
    funext i
    have h := congrFun (congrArg (jetLinearMap (powerField K p n) B t) hc) (rows i)
    simp only [map_sum, map_smul, jetLinearMap_apply, Finset.sum_apply,
      Pi.smul_apply] at h
    change (∑ j, A i j * (c j : K)) = _
    change (∑ j, (c j : K) * jet (powerField K p n) B t (b j) (rows i)) = _ at h
    simpa only [hdef, mul_comm] using h
  rw [← hmul]
  exact cramer_power_roots A c hA

end Minors

section HeightArithmetic

/-- The numerical pole bound for a ratio of two minors. Both numerator and
denominator are bounded below by l; the latter satisfies the product formula.
The finite index type represents the union of the finitely many supports. -/
theorem weighted_pole_bound {V : Type*} [Fintype V]
    (w a b l : V → ℤ) (hw : ∀ v, 0 ≤ w v)
    (ha : ∀ v, l v ≤ a v) (hb : ∀ v, l v ≤ b v)
    (hproduct : ∑ v, w v * b v = 0) :
    ∑ v, w v * max 0 (b v - a v) ≤ -(∑ v, w v * l v) := by
  calc
    ∑ v, w v * max 0 (b v - a v) ≤ ∑ v, w v * (b v - l v) := by
      apply Finset.sum_le_sum
      intro v _
      apply mul_le_mul_of_nonneg_left _ (hw v)
      exact max_le (sub_nonneg.mpr (hb v)) (sub_le_sub_left (ha v) _)
    _ = -(∑ v, w v * l v) := by
      simp only [mul_sub, Finset.sum_sub_distrib, hproduct, zero_sub]

/-- Passing to a Frobenius root divides an abstract height by the exponent;
the inequality form also handles integer heights without division. -/
theorem root_height_bound {K : Type*} [Field K] (Q : ℕ)
    (height : K → ℤ) (hpow : ∀ x, height (x ^ Q) = (Q : ℤ) * height x)
    (u z : K) (hroot : u ^ Q = z) (H : ℤ) (hz : height z ≤ H) :
    (Q : ℤ) * height u ≤ H := by
  rw [← hpow, hroot]
  exact hz

/-- The Wronskian pole bound r*h(y) + s*C_X in its additive, finite-support
form. It is independent of how the divisorial valuations are constructed. -/
theorem wronskian_pole_bound {V : Type*} [Fintype V]
    (w a b m c : V → ℤ) (r s : ℤ) (hw : ∀ v, 0 ≤ w v)
    (ha : ∀ v, r * m v - s * c v ≤ a v)
    (hb : ∀ v, r * m v - s * c v ≤ b v)
    (hproduct : ∑ v, w v * b v = 0) :
    ∑ v, w v * max 0 (b v - a v) ≤
      r * (-(∑ v, w v * m v)) + s * (∑ v, w v * c v) := by
  have h := weighted_pole_bound w a b (fun v => r * m v - s * c v) hw ha hb hproduct
  have hsum : (∑ v, w v * (r * m v - s * c v)) =
      r * (∑ v, w v * m v) - s * (∑ v, w v * c v) := by
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro v _
    ring
  rw [hsum] at h
  calc
    _ ≤ -(r * (∑ v, w v * m v) - s * (∑ v, w v * c v)) := h
    _ = _ := by ring

end HeightArithmetic
end FrobeniusSubspace

#print axioms FrobeniusSubspace.monomialJets_injective
#print axioms FrobeniusSubspace.jet_linearIndependent_iff
#print axioms FrobeniusSubspace.exists_relation_of_jet_dependence

#print axioms FrobeniusSubspace.jetMatrix_rank
#print axioms FrobeniusSubspace.cramer_power_roots
#print axioms FrobeniusSubspace.det_scaled_rows

#print axioms FrobeniusSubspace.eventually_independent_over_powerField

#print axioms FrobeniusSubspace.intersection_powerField_of_height
#print axioms FrobeniusSubspace.eventually_nonzero_power_sum
#print axioms FrobeniusSubspace.wronskian_pole_bound

#print axioms FrobeniusSubspace.jetLinearMap
#print axioms FrobeniusSubspace.exists_relation_of_jet_rank_lt
#print axioms FrobeniusSubspace.selected_jet_minor_power_roots

#print axioms FrobeniusSubspace.jet_monomial
#print axioms FrobeniusSubspace.root_height_bound
