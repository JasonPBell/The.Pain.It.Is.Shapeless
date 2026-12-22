module

public import FrobeniusMultivariateHeight
public import Mathlib.RingTheory.MvPolynomial.Expand

@[expose] public section


/-! The monomials of exponent less than p are a basis over p-th powers
in an arbitrary finitely generated rational function field. -/
noncomputable section
open scoped BigOperators Classical WithZero nonZeroDivisors FrobeniusSubspace
open Function Set MvPolynomial
namespace FrobeniusSubspace
variable (k : Type*) [Field k] (d : ℕ) {p : ℕ}
variable [ExpChar k p] [ExpChar (MultiRat k d) p]

def multiParameter : Fin d → MultiRat k d := fun i => algebraMap _ _ (X i : MultiPoly k d)

theorem multiPolynomial_mem [Finite k] (hp : 1 < p) (f : MultiPoly k d) :
    algebraMap _ (MultiRat k d) f ∈ intrinsicChart (p := p) (multiParameter k d) := by
  let R := intrinsicChart (p := p) (multiParameter k d)
  induction f using MvPolynomial.induction_on with
  | C a =>
    exact Subring.subset_closure (Or.inl (finiteFieldImage_intrinsic k (MultiPoly k d) (MultiRat k d) a))
  | add f g hf hg => rw [map_add]; exact R.add_mem hf hg
  | mul_X f i hf =>
    rw [map_mul]
    exact R.mul_mem hf (Subring.subset_closure (Or.inr ⟨i,rfl⟩))

theorem multiLowRootSum_exists [Finite k] (hp : 1 < p) (x : MultiRat k d) :
    ∃ y : Box d p → MultiRat k d, lowRootSum (multiParameter k d) y = x := by
  let F := MultiRat k d
  let E := intrinsicConstants F p
  let R := intrinsicChart (p := p) (multiParameter k d)
  have ht : ∀ i, multiParameter k d i ∈ R := fun i => Subring.subset_closure (Or.inr ⟨i,rfl⟩)
  let _ : Finite E := intrinsicConstants_finite (multiHeightSystem k d) hp (multiNorthcott k d)
  have hE : ∀ a : E, ∃ u : F, u ∈ R ∧ u^p = (a : F) := by
    intro a
    obtain ⟨u,hu⟩ := finite_subfield_exists_p_root (p := p) E a
    exact ⟨u,Subring.subset_closure (Or.inl u.property),by exact_mod_cast hu⟩
  let a : F := algebraMap _ _ (multiNum k d x)
  let b : F := algebraMap _ _ (multiDen k d x)
  have ha : a ∈ R := multiPolynomial_mem k d (p := p) hp _
  have hb : b ∈ R := multiPolynomial_mem k d (p := p) hp _
  have hb0 : b ≠ 0 := fun h => multiDen_ne_zero k d x
    ((IsFractionRing.injective (MultiPoly k d) F) (h.trans (map_zero _).symm))
  obtain ⟨y,_,hy⟩ := affine_frobenius_finite R (multiParameter k d) (by omega : 2 ≤ p)
    E ht hE le_rfl (a*b^(p-1)) (R.mul_mem ha (R.pow_mem hb _))
  refine ⟨fun j => y j / b,?_⟩
  have hfrac : x = (a*b^(p-1))/b^p := by
    have hpow : b^(p-1)*b = b^p := by rw [← pow_succ]; congr 1; omega
    rw [← hpow]
    have he : x = a/b := (IsFractionRing.mk'_num_den' (MultiPoly k d) x).symm
    rw [he]
    rw [mul_comm a _,mul_div_mul_left _ _ (pow_ne_zero _ hb0)]
  rw [hfrac,hy,Finset.sum_div]
  unfold lowRootSum
  apply Finset.sum_congr rfl
  intro j _
  rw [div_pow]
  unfold powerMonomial
  ring

def digitExponent (a : Box d p) : Fin d →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun i => (a i).val)

@[simp] theorem digitExponent_apply (a : Box d p) (i : Fin d) :
    digitExponent d a i = (a i).val := rfl

theorem digitMonomial (a : Box d p) :
    algebraMap (MultiPoly k d) (MultiRat k d) (monomial (digitExponent d a) 1) =
      powerMonomial (multiParameter k d) a := by
  have he : Finsupp.indicator Finset.univ (fun (i : Fin d) _ => (a i).val) = digitExponent d a := by
    ext i
    simp
  have hh := prod_X_pow (R := k) (fun i : Fin d => (a i).val) Finset.univ
  rw [he] at hh
  rw [← hh,map_prod]
  simp [powerMonomial,multiParameter]

/-- Distinct digit vectors cannot meet in the support of pth powers
times their respective digit monomials. -/
theorem polyDigit_unique (hp : 1 < p) (c : Box d p → MultiPoly k d)
    (h : ∑ a, c a ^ p * monomial (digitExponent d a) 1 = 0) :
    ∀ b, c b = 0 := by
  intro b
  ext m
  have he := congrArg (fun f : MultiPoly k d => f.coeff (p • m + digitExponent d b)) h
  simp only [coeff_sum] at he
  change _ = (0 : k) at he
  have hterm (a : Box d p) :
      (c a ^ p * monomial (digitExponent d a) 1).coeff (p • m + digitExponent d b) =
        if a = b then (c b).coeff m ^ p else 0 := by
    rw [coeff_mul_monomial',← map_frobenius_expand]
    by_cases hle : digitExponent d a ≤ p • m + digitExponent d b
    · rw [if_pos hle,coeff_map,mul_one]
      by_cases hab : a = b
      · subst a
        simp only [if_pos rfl,add_tsub_cancel_right]
        rw [coeff_expand_smul p (by omega)]
        rfl
      · rw [if_neg hab]
        have hi : ∃ i, a i ≠ b i := by
          by_contra h'
          push Not at h'
          exact hab (funext h')
        obtain ⟨i,hi⟩ := hi
        have hnd : ¬ p ∣ ((p • m + digitExponent d b - digitExponent d a) i) := by
          intro hd
          have hl := hle i
          change (digitExponent d a) i ≤ (p • m + digitExponent d b) i at hl
          simp only [Finsupp.add_apply,Finsupp.smul_apply,nsmul_eq_mul,digitExponent_apply] at hl
          simp only [Finsupp.tsub_apply,Finsupp.add_apply,Finsupp.smul_apply,nsmul_eq_mul,digitExponent_apply] at hd
          obtain ⟨z,hz⟩ := hd
          have ha := (a i).isLt
          have hb := (b i).isLt
          have hsub := Nat.sub_add_cancel hl
          rw [hz] at hsub
          have hmod := congrArg (fun n : ℕ => n % p) hsub.symm
          simp [Nat.add_mod, Nat.mod_eq_of_lt ha,Nat.mod_eq_of_lt hb] at hmod
          exact hi (Fin.ext hmod.symm)
        rw [coeff_expand_of_not_dvd (c a) hnd,map_zero]
    · rw [if_neg hle]
      have hab : a ≠ b := by
        intro hab
        subst a
        exact hle le_add_self
      simp [hab]
  simp_rw [hterm] at he
  have hh : (c b).coeff m ^ p = 0 := by simpa using he
  exact eq_zero_of_pow_eq_zero hh

theorem multiLowRootSum_unique (hp : 1 < p) (y : Box d p → MultiRat k d)
    (hy : lowRootSum (multiParameter k d) y = 0) : ∀ b, y b = 0 := by
  let R := MultiPoly k d
  let F := MultiRat k d
  let a (j : Box d p) := multiNum k d (y j)
  let b (j : Box d p) := multiDen k d (y j)
  let B : R := ∏ j, b j
  have hB : B ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun j _ => multiDen_ne_zero k d _)
  let c (j : Box d p) := a j * ∏ i ∈ Finset.univ.erase j, b i
  have hc (j : Box d p) : algebraMap R F (c j) = y j * algebraMap R F B := by
    rw [← IsFractionRing.mk'_num_den' R (y j)]
    have hb : algebraMap R F (b j) ≠ 0 := fun h => multiDen_ne_zero k d (y j)
      ((IsFractionRing.injective R F) (h.trans (map_zero _).symm))
    have hprod := Finset.prod_erase_mul (s := Finset.univ) b (Finset.mem_univ j)
    unfold c B
    rw [← hprod,map_mul,map_mul]
    change _ = algebraMap R F (a j) / algebraMap R F (b j) * _
    rw [mul_comm (algebraMap R F (∏ i ∈ Finset.univ.erase j, b i)) _,← mul_assoc,div_mul_cancel₀ _ hb]
  have hh : ∑ j, c j ^ p * monomial (digitExponent d j) 1 = 0 := by
    apply IsFractionRing.injective R F
    rw [map_sum,map_zero]
    have hs : ∀ j : Box d p,
        algebraMap R F (c j ^ p * monomial (digitExponent d j) 1) =
        y j ^ p * algebraMap R F B ^ p * powerMonomial (multiParameter k d) j := by
      intro j
      rw [map_mul,map_pow,hc,mul_pow]
      congr 1
      exact digitMonomial k d j
    simp_rw [hs]
    have he : ∑ j, y j ^ p * algebraMap R F B ^ p * powerMonomial (multiParameter k d) j =
        lowRootSum (multiParameter k d) y * algebraMap R F B ^ p := by
      unfold lowRootSum
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro j _
      ring
    rw [he,hy,zero_mul]
  intro j
  have h := hc j
  rw [polyDigit_unique k d hp c hh j,map_zero] at h
  exact (mul_eq_zero.mp h.symm).resolve_right (fun he =>
    hB ((IsFractionRing.injective R F) (he.trans (map_zero _).symm)))

theorem multiPBasis [Finite k] (hp : 1 < p) :
    ∃ B : Module.Basis (Box d p) (powerField (MultiRat k d) p 1) (MultiRat k d),
      ∀ β, B β = ∏ i, multiParameter k d i ^ (β i).val := by
  have hli : LinearIndependent (powerField (MultiRat k d) p 1)
      (powerMonomial (Q := p) (multiParameter k d)) := by
    apply Fintype.linearIndependent_iff.mpr
    intro u hu b
    choose y hy using fun j => mem_powerField.mp (u j).property
    simp only [pow_one] at hy
    have he : lowRootSum (multiParameter k d) y = 0 := by
      unfold lowRootSum
      simp_rw [hy]
      exact hu
    apply Subtype.ext
    change (u b : MultiRat k d) = 0
    rw [← hy,multiLowRootSum_unique k d hp y he b,zero_pow (expChar_pos (MultiRat k d) p).ne']
  have hsp : ⊤ ≤ Submodule.span (powerField (MultiRat k d) p 1)
      (Set.range (powerMonomial (Q := p) (multiParameter k d))) := by
    intro x _
    obtain ⟨y,hy⟩ := multiLowRootSum_exists k d (p := p) hp x
    rw [← hy]
    unfold lowRootSum
    apply Submodule.sum_mem
    intro b _
    let u : powerField (MultiRat k d) p 1 := ⟨y b^p,mem_powerField.mpr ⟨y b,by simp⟩⟩
    exact Submodule.smul_mem _ u (Submodule.subset_span ⟨b,rfl⟩)
  exact ⟨Module.Basis.mk hli hsp,Module.Basis.mk_apply hli hsp⟩

end FrobeniusSubspace

#print axioms FrobeniusSubspace.multiPBasis
