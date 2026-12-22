module

public import FrobeniusMultivariateValuations

@[expose] public section


/-! The total-degree height on a rational function field in finitely many variables. -/
noncomputable section
open scoped BigOperators Classical WithZero nonZeroDivisors FrobeniusSubspace
open Function Set UniqueFactorizationMonoid MvPolynomial
namespace FrobeniusSubspace
variable (k : Type*) [Field k] (d : ℕ)

theorem multiDegree_unit (f : MultiPoly k d) (hf : IsUnit f) : f.totalDegree = 0 := by
  obtain ⟨u,rfl⟩ := hf
  have h := totalDegree_mul_of_isDomain (Units.ne_zero u) (Units.ne_zero u⁻¹)
  simp at h
  omega

theorem multiDegree_associated {f g : MultiPoly k d} (hf : f ≠ 0) (h : Associated f g) :
    f.totalDegree = g.totalDegree := by
  obtain ⟨u,hu⟩ := h
  rw [← hu,totalDegree_mul_of_isDomain hf (Units.ne_zero u),multiDegree_unit k d _ u.isUnit,add_zero]

theorem multiDegree_prod (s : Multiset (MultiPoly k d)) (hs : ∀ f ∈ s, f ≠ 0) :
    s.prod.totalDegree = (s.map totalDegree).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.prod_cons,Multiset.map_cons,Multiset.sum_cons,
      totalDegree_mul_of_isDomain (hs a (Multiset.mem_cons_self ..))]
    · rw [ih (fun f hf => hs f (Multiset.mem_cons_of_mem hf))]
    · exact Multiset.prod_ne_zero (fun hf => hs 0 (Multiset.mem_cons_of_mem hf) rfl)

theorem multiCount_finite (f : MultiPoly k d) : HasFiniteSupport (fun P => multiCount k d P f) := by
  apply (Set.Finite.preimage_embedding
    (⟨fun P : MultiPrime k d => P.val, Subtype.val_injective⟩)
    ((normalizedFactors f).toFinset.finite_toSet)).subset
  intro P hP
  change P.val ∈ (normalizedFactors f).toFinset
  rw [Multiset.mem_toFinset]
  by_contra hn
  exact hP (by simp [multiCount,Multiset.count_eq_zero_of_notMem hn])

theorem multiCount_degree_sum (f : MultiPoly k d) (hf : f ≠ 0) :
    ∑ᶠ P : MultiPrime k d, (P.val.totalDegree : ℤ) * multiCount k d P f = (f.totalDegree : ℤ) := by
  change (∑ᶠ P : {P : MultiPoly k d // normalize P = P ∧ Irreducible P},
      (P.val.totalDegree : ℤ) * ((normalizedFactors f).count P.val : ℤ)) = _
  rw [finsum_subtype_eq_finsum_cond (f := fun P : MultiPoly k d =>
    (P.totalDegree : ℤ) * ((normalizedFactors f).count P : ℤ)) (fun P => normalize P = P ∧ Irreducible P)]
  have he : ∀ P : MultiPoly k d, (∑ᶠ _ : normalize P = P ∧ Irreducible P,
      (P.totalDegree : ℤ) * ((normalizedFactors f).count P : ℤ)) =
      (P.totalDegree : ℤ) * ((normalizedFactors f).count P : ℤ) := by
    intro P
    by_cases hp : normalize P = P ∧ Irreducible P
    · simp [hp]
    · have hn : P ∉ normalizedFactors f := fun hm => hp
        ⟨normalize_normalized_factor P hm,irreducible_of_normalized_factor P hm⟩
      simp [Multiset.count_eq_zero_of_notMem hn]
  calc
    _ = ∑ᶠ P : MultiPoly k d, (P.totalDegree : ℤ) * ((normalizedFactors f).count P : ℤ) :=
      finsum_congr he
    _ = ∑ P ∈ (normalizedFactors f).toFinset,
        (P.totalDegree : ℤ) * ((normalizedFactors f).count P : ℤ) := by
      apply finsum_eq_sum_of_support_subset
      intro P hP
      by_contra hn
      exact hP (by simp [Multiset.count_eq_zero_of_notMem (fun hm => hn (Multiset.mem_toFinset.mpr hm))])
    _ = (f.totalDegree : ℤ) := by
      have hm : ∀ P ∈ normalizedFactors f, P ≠ 0 := fun P hP =>
        (irreducible_of_normalized_factor P hP).ne_zero
      have hsum := (multiDegree_prod k d _ hm).symm.trans
        (multiDegree_associated k d (Multiset.prod_ne_zero (fun h => hm 0 h rfl)) (prod_normalizedFactors hf))
      rw [Finset.sum_multiset_map_count] at hsum
      exact_mod_cast (by simpa [nsmul_eq_mul,mul_comm] using hsum :
        ∑ P ∈ (normalizedFactors f).toFinset, P.totalDegree * (normalizedFactors f).count P = f.totalDegree)

abbrev multiNum (x : MultiRat k d) := IsFractionRing.num (MultiPoly k d) x
abbrev multiDen (x : MultiRat k d) : MultiPoly k d := IsFractionRing.den (MultiPoly k d) x

theorem multiDen_ne_zero (x : MultiRat k d) : multiDen k d x ≠ 0 :=
  nonZeroDivisors.ne_zero (IsFractionRing.den (MultiPoly k d) x).property

theorem multiOrder_fraction (x : MultiRat k d) (hx : x ≠ 0) (v : MultiPlace k d) :
    intOrder (multiVal k d v) x =
      match v with
      | none => (multiDen k d x).totalDegree - (multiNum k d x).totalDegree
      | some P => multiCount k d P (multiNum k d x) - multiCount k d P (multiDen k d x) := by
  have ha : multiNum k d x ≠ 0 := by simpa [multiNum] using hx
  have hb := multiDen_ne_zero k d x
  have ha' : algebraMap (MultiPoly k d) (MultiRat k d) (multiNum k d x) ≠ 0 :=
    fun h => ha ((IsFractionRing.injective _ _) (h.trans (map_zero _).symm))
  have hb' : algebraMap (MultiPoly k d) (MultiRat k d) (multiDen k d x) ≠ 0 :=
    fun h => hb ((IsFractionRing.injective _ _) (h.trans (map_zero _).symm))
  conv_lhs => rw [← IsFractionRing.mk'_num_den' (MultiPoly k d) x]
  rw [intOrder_div _ ha' hb']
  cases v with
  | none =>
    change intOrder (multiInftyVal k d) _ - intOrder (multiInftyVal k d) _ = _
    rw [multiInftyOrder_poly k d _ ha,multiInftyOrder_poly k d _ hb]
    ring
  | some P =>
    change intOrder (multiFiniteVal k d P) _ - intOrder (multiFiniteVal k d P) _ = _
    rw [multiFiniteOrder_poly k d P _ ha,multiFiniteOrder_poly k d P _ hb]

theorem multiFiniteOrder_finite (x : MultiRat k d) :
    HasFiniteSupport (fun P : MultiPrime k d => intOrder (multiFiniteVal k d P) x) := by
  by_cases hx : x = 0
  · subst x
    simp [HasFiniteSupport,Function.support]
  · convert (multiCount_finite k d (multiNum k d x)).sub (multiCount_finite k d (multiDen k d x)) using 1
    ext P
    exact multiOrder_fraction k d x hx (some P)

theorem multiOrder_finite (x : MultiRat k d) :
    HasFiniteSupport (fun v => intOrder (multiVal k d v) x) := by
  apply ((Set.finite_singleton (none : MultiPlace k d)).union
    ((multiFiniteOrder_finite k d x).image Option.some)).subset
  intro v hv
  cases v with
  | none => exact Or.inl rfl
  | some P => exact Or.inr ⟨P,hv,rfl⟩

theorem multiProductFormula (x : MultiRat k d) (hx : x ≠ 0) :
    ∑ᶠ v, multiDegree k d v * intOrder (multiVal k d v) x = 0 := by
  have hs : HasFiniteSupport ((fun v : MultiPlace k d =>
    multiDegree k d v * intOrder (multiVal k d v) x) ∘ Option.some) := by
    convert HasFiniteSupport.mul_right (fun P : MultiPrime k d => (P.val.totalDegree : ℤ))
      (multiFiniteOrder_finite k d x) using 1
    rfl
  rw [finsum_option hs]
  change 1 * intOrder (multiVal k d none) x +
    (∑ᶠ P : MultiPrime k d, (P.val.totalDegree : ℤ) * intOrder (multiVal k d (some P)) x) = _
  simp only [multiOrder_fraction k d x hx,one_mul,mul_sub]
  have hn := HasFiniteSupport.mul_right (fun P : MultiPrime k d => (P.val.totalDegree : ℤ))
    (multiCount_finite k d (multiNum k d x))
  have hd := HasFiniteSupport.mul_right (fun P : MultiPrime k d => (P.val.totalDegree : ℤ))
    (multiCount_finite k d (multiDen k d x))
  have he := finsum_sub_distrib hn hd
  change (∑ᶠ P : MultiPrime k d, ((P.val.totalDegree : ℤ) * multiCount k d P (multiNum k d x) -
      (P.val.totalDegree : ℤ) * multiCount k d P (multiDen k d x))) =
      (∑ᶠ P : MultiPrime k d, (P.val.totalDegree : ℤ) * multiCount k d P (multiNum k d x)) -
      (∑ᶠ P : MultiPrime k d, (P.val.totalDegree : ℤ) * multiCount k d P (multiDen k d x)) at he
  rw [he]
  rw [multiCount_degree_sum k d _ (by simpa [multiNum] using hx),
    multiCount_degree_sum k d _ (multiDen_ne_zero k d x)]
  ring

def multiHeightSystem : HeightSystem (MultiRat k d) (MultiPlace k d) where
  val := multiVal k d
  degree := multiDegree k d
  degree_nonneg v := by cases v <;> simp [multiDegree]
  finite_order := multiOrder_finite k d
  product_formula := multiProductFormula k d

theorem multiFinitePole_eq (P : MultiPrime k d) (x : MultiRat k d) (hx : x ≠ 0) :
    poleOrder (multiFiniteVal k d P) x = multiCount k d P (multiDen k d x) := by
  have hcop := IsFractionRing.num_den_reduced (MultiPoly k d) x
  have hzero : (normalizedFactors (multiDen k d x)).count P.val = 0 ∨
      (normalizedFactors (multiNum k d x)).count P.val = 0 := by
    by_contra hn
    push Not at hn
    have hd := dvd_of_mem_normalizedFactors (Multiset.count_pos.mp (Nat.pos_of_ne_zero hn.1))
    have hn' := dvd_of_mem_normalizedFactors (Multiset.count_pos.mp (Nat.pos_of_ne_zero hn.2))
    exact P.property.2.not_isUnit (hcop hn' hd)
  unfold poleOrder
  change max 0 (-intOrder (multiVal k d (some P)) x) = _
  rw [multiOrder_fraction k d x hx]
  change max 0 (-((multiCount k d P (multiNum k d x)) - (multiCount k d P (multiDen k d x)))) = _
  unfold multiCount
  rcases hzero with hd | hn
  · rw [hd]; simp
  · rw [hn]; simp

theorem multiHeight_eq_max_of_ne_zero (x : MultiRat k d) (hx : x ≠ 0) :
    (multiHeightSystem k d).height x =
      max ((multiNum k d x).totalDegree : ℤ) ((multiDen k d x).totalDegree : ℤ) := by
  unfold HeightSystem.height
  change (∑ᶠ v : MultiPlace k d, multiDegree k d v * poleOrder (multiVal k d v) x) = _
  have hs : HasFiniteSupport ((fun v : MultiPlace k d =>
    multiDegree k d v * poleOrder (multiVal k d v) x) ∘ Option.some) := by
    convert HasFiniteSupport.mul_right (fun P : MultiPrime k d => (P.val.totalDegree : ℤ))
      (multiCount_finite k d (multiDen k d x)) using 1
    ext P
    simp [multiDegree,multiVal,multiFinitePole_eq k d P x hx]
  rw [finsum_option hs]
  change 1 * poleOrder (multiVal k d none) x + (∑ᶠ P : MultiPrime k d,
    (P.val.totalDegree : ℤ) * poleOrder (multiFiniteVal k d P) x) = _
  simp only [one_mul,multiFinitePole_eq k d _ x hx]
  rw [multiCount_degree_sum k d _ (multiDen_ne_zero k d x)]
  unfold poleOrder
  rw [multiOrder_fraction k d x hx]
  change max 0 (-((multiDen k d x).totalDegree - (multiNum k d x).totalDegree : ℤ)) + _ = _
  omega

theorem boundedMultiPolynomials_finite [Finite k] (B : ℕ) :
    Set.Finite {f : MultiPoly k d | f.totalDegree ≤ B} := by
  let E := Fin d → Fin (B+1)
  let encode (f : MultiPoly k d) (a : E) :=
    f.coeff (Finsupp.equivFunOnFinite.symm (fun i => (a i).val))
  apply Set.Finite.of_injOn (f := encode) (t := Set.univ)
  · exact fun _ _ => Set.mem_univ _
  · intro f hf g hg he
    ext m
    by_cases hm : ∀ i, m i ≤ B
    · let a : E := fun i => ⟨m i,Nat.lt_succ_of_le (hm i)⟩
      have hh := congrFun he a
      have ha : Finsupp.equivFunOnFinite.symm (fun i => (a i).val) = m := by ext i; rfl
      simpa only [encode,ha] using hh
    · push Not at hm
      obtain ⟨i,hi⟩ := hm
      have hz (q : MultiPoly k d) (hq : q.totalDegree ≤ B) : q.coeff m = 0 := by
        by_contra h
        have hdeg := le_degreeOf_of_mem_support i (mem_support_iff.mpr h)
        exact (not_le_of_gt hi) (hdeg.trans ((degreeOf_le_totalDegree q i).trans hq))
      rw [hz f hf,hz g hg]
  · exact Set.finite_univ

theorem multiNorthcott [Finite k] (D : ℤ) :
    Set.Finite {x : MultiRat k d | (multiHeightSystem k d).height x ≤ D} := by
  let B := D.toNat
  apply ((Set.finite_singleton (0 : MultiRat k d)).union
    (((boundedMultiPolynomials_finite k d B).prod (boundedMultiPolynomials_finite k d B)).image
    (fun a : MultiPoly k d × MultiPoly k d =>
      algebraMap _ (MultiRat k d) a.1 / algebraMap _ (MultiRat k d) a.2))).subset
  intro x hx
  by_cases hz : x = 0
  · exact Or.inl hz
  right
  change (multiHeightSystem k d).height x ≤ D at hx
  rw [multiHeight_eq_max_of_ne_zero k d x hz] at hx
  refine ⟨(multiNum k d x,multiDen k d x),⟨?_,?_⟩,IsFractionRing.mk'_num_den' _ x⟩
  · have h := le_trans (le_max_left ((multiNum k d x).totalDegree : ℤ) ((multiDen k d x).totalDegree : ℤ)) hx
    change (multiNum k d x).totalDegree ≤ D.toNat
    omega
  · have h := le_trans (le_max_right ((multiNum k d x).totalDegree : ℤ) ((multiDen k d x).totalDegree : ℤ)) hx
    change (multiDen k d x).totalDegree ≤ D.toNat
    omega

end FrobeniusSubspace

#print axioms FrobeniusSubspace.multiProductFormula
#print axioms FrobeniusSubspace.multiNorthcott
