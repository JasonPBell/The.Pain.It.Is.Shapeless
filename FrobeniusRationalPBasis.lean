module

public import FrobeniusRationalCharts

@[expose] public section


noncomputable section
open scoped BigOperators Polynomial RatFunc WithZero Classical
open Function Set Polynomial
namespace FrobeniusSubspace
variable (k : Type*) [Field k] [Finite k] {p : ℕ} [ExpChar (RatFunc k) p]

def rationalParameter : Fin 1 → RatFunc k := fun _ => RatFunc.X

omit [Finite k] in
theorem rationalParameter_eq : rationalParameter k = rationalChartGenerator k false := rfl

theorem rationalLowRootSum_exists (hp : 1 < p) (x : RatFunc k) :
    ∃ y : Box 1 p → RatFunc k, lowRootSum (rationalParameter k) y = x := by
  let E := intrinsicConstants (RatFunc k) p
  let R := intrinsicChart (p := p) (rationalParameter k)
  have ht : ∀ i, rationalParameter k i ∈ R := fun i => Subring.subset_closure (Or.inr ⟨i,rfl⟩)
  let _ : Finite E := intrinsicConstants_finite (rationalHeightSystem k) hp (rationalNorthcott k)
  have hE : ∀ a : E, ∃ u : RatFunc k, u ∈ R ∧ u^p = (a : RatFunc k) := by
    intro a
    obtain ⟨u,hu⟩ := finite_subfield_exists_p_root (p := p) E a
    exact ⟨u,Subring.subset_closure (Or.inl u.property),by exact_mod_cast hu⟩
  let a : RatFunc k := algebraMap k[X] (RatFunc k) x.num
  let b : RatFunc k := algebraMap k[X] (RatFunc k) x.denom
  have ha : a ∈ R := rationalPolynomial_mem k hp x.num
  have hb : b ∈ R := rationalPolynomial_mem k hp x.denom
  have hb0 : b ≠ 0 := RatFunc.algebraMap_ne_zero x.denom_ne_zero
  obtain ⟨y,_,hy⟩ := affine_frobenius_finite R (rationalParameter k) (by omega : 2 ≤ p)
    E ht hE le_rfl (a*b^(p-1)) (R.mul_mem ha (R.pow_mem hb _))
  refine ⟨fun j => y j / b,?_⟩
  have hfrac : x = (a*b^(p-1))/b^p := by
    have hpow : b^(p-1)*b = b^p := by rw [← pow_succ]; congr 1; omega
    rw [← hpow]
    have he : x = a/b := (RatFunc.num_div_denom x).symm
    rw [he]
    field_simp
  rw [hfrac,hy,Finset.sum_div]
  unfold lowRootSum
  apply Finset.sum_congr rfl
  intro j _
  rw [div_pow]
  unfold powerMonomial
  ring

/-- A finite sum whose summands all have order strictly larger than c
has order strictly larger than c. -/
theorem val_sum_gt {K J : Type*} [Field K] (v : AddValuation K (WithTop ℤ))
    (s : Finset J) (f : J → K) (c : WithTop ℤ) (hc : c ≠ ⊤)
    (h : ∀ j ∈ s, c < v (f j)) : c < v (∑ j ∈ s, f j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using lt_top_iff_ne_top.mpr hc
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact lt_of_lt_of_le (lt_min (h a (Finset.mem_insert_self ..))
      (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))) (v.map_add _ _)

omit [Finite k] [ExpChar (RatFunc k) p] in
/-- At the place X, the nonzero summands of the p-root expansion have
distinct valuation residues modulo p. -/
theorem rationalLowRootSum_distinct
    (y : Box 1 p → RatFunc k) (i j : Box 1 p)
    (hi : y i ≠ 0) (hj : y j ≠ 0)
    (he : rationalFiniteVal k ⟨Polynomial.X,Polynomial.monic_X,Polynomial.irreducible_X⟩
      (y i^p * powerMonomial (rationalParameter k) i) =
      rationalFiniteVal k ⟨Polynomial.X,Polynomial.monic_X,Polynomial.irreducible_X⟩
      (y j^p * powerMonomial (rationalParameter k) j)) : i = j := by
  let v := rationalFiniteVal k (⟨Polynomial.X,Polynomial.monic_X,Polynomial.irreducible_X⟩ : RationalPrime k)
  have ht : intOrder v (RatFunc.X : RatFunc k) = 1 := by
    rw [← RatFunc.algebraMap_X]
    change intOrder (rationalFiniteVal k _) (algebraMap k[X] (RatFunc k) Polynomial.X) = _
    rw [intOrder,rationalFiniteVal_poly_self]
    rfl
  have ho (a : Box 1 p) (ha : y a ≠ 0) :
      intOrder v (y a^p * powerMonomial (rationalParameter k) a) =
        (p : ℤ)*intOrder v (y a) + (a 0).val := by
    simp only [powerMonomial,Fin.prod_univ_one,rationalParameter]
    rw [intOrder_mul _ (pow_ne_zero _ ha) (pow_ne_zero _ RatFunc.X_ne_zero),intOrder_pow,intOrder_pow,ht,mul_one]
  have h := congrArg (fun z : WithTop ℤ => z.untopD 0) he
  change intOrder v _ = intOrder v _ at h
  rw [ho i hi,ho j hj] at h
  have hm := congrArg (fun z : ℤ => z % (p : ℤ)) h
  have hmod (a : Box 1 p) (z : ℤ) : ((p : ℤ)*z + ((a 0).val : ℤ)) % (p : ℤ) = ((a 0).val : ℤ) := by
    rw [Int.add_emod,Int.mul_emod]
    simp only [Int.emod_self,zero_mul,Int.zero_emod,zero_add,Int.emod_emod]
    exact Int.emod_eq_of_lt (by positivity) (by exact_mod_cast (a 0).isLt)
  rw [hmod,hmod] at hm
  funext a
  have ha : a = 0 := Subsingleton.elim _ _
  subst a
  apply Fin.ext
  exact_mod_cast hm

omit [Finite k] in
theorem rationalLowRootSum_unique (_hp : 1 < p) (y : Box 1 p → RatFunc k)
    (hy : lowRootSum (rationalParameter k) y = 0) : ∀ b, y b = 0 := by
  intro b
  by_contra hb
  let v := rationalFiniteVal k (⟨Polynomial.X,Polynomial.monic_X,Polynomial.irreducible_X⟩ : RationalPrime k)
  let f : Box 1 p → RatFunc k := fun a => y a^p * powerMonomial (rationalParameter k) a
  have hf (a : Box 1 p) (ha : y a ≠ 0) : f a ≠ 0 := by
    unfold f
    apply mul_ne_zero (pow_ne_zero _ ha)
    simp [powerMonomial,rationalParameter,RatFunc.X_ne_zero]
  obtain ⟨i,hi,hmin⟩ := Finset.exists_min_image Finset.univ (fun a => v (f a))
    ⟨b,Finset.mem_univ _⟩
  have hitop : v (f i) ≠ ⊤ := ne_top_of_le_ne_top (v.ne_top_iff.mpr (hf b hb)) (hmin b (Finset.mem_univ b))
  have hiy : y i ≠ 0 := by
    intro hi0
    apply hitop
    simp [f,hi0,zero_pow (expChar_pos (RatFunc k) p).ne']
  have hgt : ∀ a ∈ (Finset.univ : Finset (Box 1 p)).erase i, v (f i) < v (f a) := by
    intro a ha
    by_cases hay : y a = 0
    · have hfa : f a = 0 := by simp [f,hay,zero_pow (expChar_pos (RatFunc k) p).ne']
      rw [hfa,v.map_zero]
      exact lt_top_iff_ne_top.mpr hitop
    · apply lt_of_le_of_ne (hmin a (Finset.mem_univ _))
      intro he
      exact (Finset.ne_of_mem_erase ha) (rationalLowRootSum_distinct k y i a hiy hay he).symm
  have hsum := val_sum_gt v (Finset.univ.erase i) f (v (f i)) hitop hgt
  have he := v.map_add_eq_of_lt_right hsum
  rw [Finset.sum_erase_add _ _ hi] at he
  change v (lowRootSum (rationalParameter k) y) = v (f i) at he
  rw [hy,v.map_zero] at he
  exact hitop he.symm

theorem rationalPBasis (hp : 1 < p) :
    ∃ B : Module.Basis (Box 1 p) (powerField (RatFunc k) p 1) (RatFunc k),
      ∀ β, B β = ∏ i, rationalParameter k i ^ (β i).val := by
  have hli : LinearIndependent (powerField (RatFunc k) p 1)
      (powerMonomial (Q := p) (rationalParameter k)) := by
    apply Fintype.linearIndependent_iff.mpr
    intro u hu b
    choose y hy using fun j => mem_powerField.mp (u j).property
    simp only [pow_one] at hy
    have he : lowRootSum (rationalParameter k) y = 0 := by
      unfold lowRootSum
      simp_rw [hy]
      exact hu
    apply Subtype.ext
    change (u b : RatFunc k) = 0
    rw [← hy,rationalLowRootSum_unique k hp y he b,zero_pow (expChar_pos (RatFunc k) p).ne']
  have hsp : ⊤ ≤ Submodule.span (powerField (RatFunc k) p 1)
      (Set.range (powerMonomial (Q := p) (rationalParameter k))) := by
    intro x _
    obtain ⟨y,hy⟩ := rationalLowRootSum_exists k (p := p) hp x
    rw [← hy]
    unfold lowRootSum
    apply Submodule.sum_mem
    intro b _
    let u : powerField (RatFunc k) p 1 := ⟨y b^p,mem_powerField.mpr ⟨y b,by simp⟩⟩
    exact Submodule.smul_mem _ u (Submodule.subset_span ⟨b,rfl⟩)
  exact ⟨Module.Basis.mk hli hsp,Module.Basis.mk_apply hli hsp⟩

end FrobeniusSubspace

#print axioms FrobeniusSubspace.rationalPBasis
