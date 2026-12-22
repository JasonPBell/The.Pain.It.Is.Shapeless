module

public import FrobeniusRationalValuations

@[expose] public section


noncomputable section
open scoped BigOperators Polynomial RatFunc WithZero Classical
open Function Set Polynomial IsDedekindDomain UniqueFactorizationMonoid
namespace FrobeniusSubspace
variable (k : Type*) [Field k]

def polyCount (f : k[X]) (P : RationalPrime k) : ℤ :=
  (normalizedFactors f).count (P : k[X])

theorem polyCount_finite (f : k[X]) : HasFiniteSupport (polyCount k f) := by
  apply (Set.Finite.preimage_embedding
    (⟨fun P : RationalPrime k => (P : k[X]), Subtype.val_injective⟩)
    ((normalizedFactors f).toFinset.finite_toSet)).subset
  intro P hP
  change (P : k[X]) ∈ (normalizedFactors f).toFinset
  rw [Multiset.mem_toFinset]
  by_contra hn
  exact hP (by simp [polyCount,Multiset.count_eq_zero_of_notMem hn])

theorem polyCount_degree_sum (f : k[X]) (hf : f ≠ 0) :
    ∑ᶠ P : RationalPrime k, ((P : k[X]).natDegree : ℤ) * polyCount k f P =
      (f.natDegree : ℤ) := by
  change (∑ᶠ P : {P : k[X] // P.Monic ∧ Irreducible P},
      (P.val.natDegree : ℤ) * ((normalizedFactors f).count P.val : ℤ)) = _
  rw [finsum_subtype_eq_finsum_cond (f := fun P : k[X] => (P.natDegree : ℤ) * ((normalizedFactors f).count P : ℤ)) (fun P => P.Monic ∧ Irreducible P)]
  have he : ∀ P : k[X], (∑ᶠ _ : P.Monic ∧ Irreducible P,
      (P.natDegree : ℤ) * ((normalizedFactors f).count P : ℤ)) =
      (P.natDegree : ℤ) * ((normalizedFactors f).count P : ℤ) := by
    intro P
    by_cases hp : P.Monic ∧ Irreducible P
    · simp [hp]
    · have hn : P ∉ normalizedFactors f := by
        intro hm
        obtain ⟨hi,hm',_⟩ := (Polynomial.mem_normalizedFactors_iff hf).mp hm
        exact hp ⟨hm',hi⟩
      simp [Multiset.count_eq_zero_of_notMem hn]
  calc
    _ = ∑ᶠ P : k[X], (P.natDegree : ℤ) * ((normalizedFactors f).count P : ℤ) :=
      finsum_congr he
    _ = ∑ P ∈ (normalizedFactors f).toFinset,
        (P.natDegree : ℤ) * ((normalizedFactors f).count P : ℤ) := by
      apply finsum_eq_sum_of_support_subset
      intro P hP
      by_contra hn
      exact hP (by simp [Multiset.count_eq_zero_of_notMem (fun hm => hn (Multiset.mem_toFinset.mpr hm))])
    _ = (f.natDegree : ℤ) := by
      have hm : ∀ P ∈ normalizedFactors f, (P : k[X]).Monic :=
        fun P hP => ((Polynomial.mem_normalizedFactors_iff hf).mp hP).2.1
      have hprod := congrArg Polynomial.natDegree (Polynomial.leadingCoeff_mul_prod_normalizedFactors f)
      rw [Polynomial.natDegree_C_mul (Polynomial.leadingCoeff_ne_zero.mpr hf)] at hprod
      have hsum := (Polynomial.natDegree_multiset_prod_of_monic _ hm).symm.trans hprod
      rw [Finset.sum_multiset_map_count] at hsum
      exact_mod_cast (by simpa [nsmul_eq_mul,mul_comm] using hsum :
        ∑ P ∈ (normalizedFactors f).toFinset, P.natDegree * (normalizedFactors f).count P = f.natDegree)

theorem rationalFiniteOrder_finite (x : RatFunc k) :
    HasFiniteSupport (fun P => intOrder (rationalFiniteVal k P) x) := by
  by_cases hx : x = 0
  · subst x
    simp [HasFiniteSupport, Function.support]
  · convert (polyCount_finite k x.num).sub (polyCount_finite k x.denom) using 1
    ext P
    exact rationalFiniteOrder_fraction k P x hx

theorem rationalOrder_finite (x : RatFunc k) :
    HasFiniteSupport (fun v => intOrder (rationalVal k v) x) := by
  apply ((Set.finite_singleton (none : RationalPlace k)).union
    ((rationalFiniteOrder_finite k x).image Option.some)).subset
  intro v hv
  cases v with
  | none => exact Or.inl rfl
  | some P => exact Or.inr ⟨P,hv,rfl⟩

theorem rationalProductFormula (x : RatFunc k) (hx : x ≠ 0) :
    ∑ᶠ v, rationalDegree k v * intOrder (rationalVal k v) x = 0 := by
  change (∑ᶠ v : Option (RationalPrime k), rationalDegree k v * intOrder (rationalVal k v) x) = 0
  have hs : HasFiniteSupport ((fun v : Option (RationalPrime k) =>
    rationalDegree k v * intOrder (rationalVal k v) x) ∘ Option.some) := by
    convert HasFiniteSupport.mul_right (fun P : RationalPrime k => ((P : k[X]).natDegree : ℤ))
      (rationalFiniteOrder_finite k x) using 1
    rfl
  rw [finsum_option hs]
  change 1 * intOrder (rationalInftyVal k) x +
    (∑ᶠ P : RationalPrime k, ((P : k[X]).natDegree : ℤ) * intOrder (rationalFiniteVal k P) x) = 0
  simp only [one_mul,rationalInftyOrder,rationalFiniteOrder_fraction k _ x hx,mul_sub]
  change -x.intDegree + (∑ᶠ P : RationalPrime k, (((P : k[X]).natDegree : ℤ) * polyCount k x.num P - ((P : k[X]).natDegree : ℤ) * polyCount k x.denom P)) = 0
  have hsum := finsum_sub_distrib (HasFiniteSupport.mul_right (fun P : RationalPrime k => ((P : k[X]).natDegree : ℤ)) (polyCount_finite k x.num))
    (HasFiniteSupport.mul_right (fun P : RationalPrime k => ((P : k[X]).natDegree : ℤ)) (polyCount_finite k x.denom))
  change (∑ᶠ P : RationalPrime k, (((P : k[X]).natDegree : ℤ) * polyCount k x.num P - ((P : k[X]).natDegree : ℤ) * polyCount k x.denom P)) =
    (∑ᶠ P : RationalPrime k, ((P : k[X]).natDegree : ℤ) * polyCount k x.num P) -
    (∑ᶠ P : RationalPrime k, ((P : k[X]).natDegree : ℤ) * polyCount k x.denom P) at hsum
  rw [hsum,polyCount_degree_sum k _ (RatFunc.num_ne_zero hx),polyCount_degree_sum k _ x.denom_ne_zero]
  unfold RatFunc.intDegree
  ring

def rationalHeightSystem : HeightSystem (RatFunc k) (RationalPlace k) where
  val := rationalVal k
  degree := rationalDegree k
  degree_nonneg := by intro v; cases v <;> simp [rationalDegree]
  finite_order := rationalOrder_finite k
  product_formula := rationalProductFormula k

theorem rationalFinitePole_eq (P : RationalPrime k) (x : RatFunc k) (hx : x ≠ 0) :
    poleOrder (rationalFiniteVal k P) x = polyCount k x.denom P := by
  have hcop := (RatFunc.isCoprime_num_denom x).isRelPrime
  have hzero : (normalizedFactors x.denom).count (P : k[X]) = 0 ∨
      (normalizedFactors x.num).count (P : k[X]) = 0 := by
    by_contra hn
    push Not at hn
    have hd := ((Polynomial.mem_normalizedFactors_iff x.denom_ne_zero).mp
      (Multiset.count_pos.mp (Nat.pos_of_ne_zero hn.1))).2.2
    have hn' := ((Polynomial.mem_normalizedFactors_iff (RatFunc.num_ne_zero hx)).mp
      (Multiset.count_pos.mp (Nat.pos_of_ne_zero hn.2))).2.2
    exact P.property.2.not_isUnit (hcop hn' hd)
  unfold poleOrder polyCount
  rw [rationalFiniteOrder_fraction k P x hx]
  rcases hzero with hd | hn
  · rw [hd]; simp
  · rw [hn]; simp

theorem rationalHeight_eq_max (x : RatFunc k) :
    (rationalHeightSystem k).height x = max (x.num.natDegree : ℤ) (x.denom.natDegree : ℤ) := by
  by_cases hx : x = 0
  · simp [hx]
  unfold HeightSystem.height
  change (∑ᶠ v : Option (RationalPrime k), rationalDegree k v * poleOrder (rationalVal k v) x) = _
  have hs : HasFiniteSupport ((fun v : Option (RationalPrime k) =>
    rationalDegree k v * poleOrder (rationalVal k v) x) ∘ Option.some) := by
    convert HasFiniteSupport.mul_right (fun P : RationalPrime k => ((P : k[X]).natDegree : ℤ))
      (polyCount_finite k x.denom) using 1
    ext P
    simp [rationalDegree,rationalVal,rationalFinitePole_eq k P x hx]
  rw [finsum_option hs]
  change 1 * poleOrder (rationalInftyVal k) x + (∑ᶠ P : RationalPrime k,
    ((P : k[X]).natDegree : ℤ) * poleOrder (rationalFiniteVal k P) x) = _
  simp only [one_mul,rationalFinitePole_eq k _ x hx]
  rw [polyCount_degree_sum k _ x.denom_ne_zero]
  unfold poleOrder
  rw [rationalInftyOrder]
  unfold RatFunc.intDegree
  omega


theorem boundedPolynomials_finite [Finite k] (B : ℕ) :
    Set.Finite {f : k[X] | f.natDegree ≤ B} := by
  let _ : Finite (Polynomial.degreeLT k (B+1)) :=
    Finite.of_injective (Polynomial.degreeLTEquiv k (B+1)) (Polynomial.degreeLTEquiv k (B+1)).injective
  apply (Set.finite_range (fun f : Polynomial.degreeLT k (B+1) => (f : k[X]))).subset
  intro f hf
  have hm : f ∈ Polynomial.degreeLT k (B+1) := by
    apply Polynomial.mem_degreeLT.mpr
    by_cases hz : f = 0
    · simp [hz]
    · rw [Polynomial.degree_eq_natDegree hz]
      apply WithBot.coe_lt_coe.mpr
      exact Nat.lt_succ_of_le hf
  exact ⟨⟨f,hm⟩,rfl⟩

theorem rationalNorthcott [Finite k] (D : ℤ) :
    Set.Finite {x : RatFunc k | (rationalHeightSystem k).height x ≤ D} := by
  let B := D.toNat
  apply ((boundedPolynomials_finite k B).prod (boundedPolynomials_finite k B) |>.image
    (fun a : k[X] × k[X] => algebraMap k[X] (RatFunc k) a.1 / algebraMap k[X] (RatFunc k) a.2)).subset
  intro x hx
  change (rationalHeightSystem k).height x ≤ D at hx
  rw [rationalHeight_eq_max] at hx
  refine ⟨(x.num,x.denom),⟨?_,?_⟩,RatFunc.num_div_denom x⟩
  · have h := le_trans (le_max_left (x.num.natDegree : ℤ) (x.denom.natDegree : ℤ)) hx
    change x.num.natDegree ≤ D.toNat
    omega
  · have h := le_trans (le_max_right (x.num.natDegree : ℤ) (x.denom.natDegree : ℤ)) hx
    change x.denom.natDegree ≤ D.toNat
    omega

end FrobeniusSubspace

#print axioms FrobeniusSubspace.rationalProductFormula
#print axioms FrobeniusSubspace.rationalHeight_eq_max
#print axioms FrobeniusSubspace.rationalNorthcott
