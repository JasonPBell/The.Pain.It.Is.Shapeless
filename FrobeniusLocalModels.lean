module

public import FrobeniusLocalDerivatives

@[expose] public section


/-!
# First-level coordinate bounds via finite integral Frobenius generators

A common finite tuple of generators may be taken from finitely many affine
charts. Only the generators applicable at a place need appear in an expansion.
-/
noncomputable section
open scoped BigOperators
open Function Set
namespace FrobeniusSubspace

section Local
variable {K : Type*} [Field K] {p d : ℕ} [ExpChar K p]
variable {G : Type*} [Fintype G] (g : G → K)
variable (t : Fin d → K) (v : AddValuation K (WithTop ℤ))

/-- Every integral element is a sum of p-th powers of integral elements
times the fixed generators. The generators themselves may have poles
at this place (their coefficients can be zero). -/
def IntegralFrobeniusGenerators : Prop :=
  ∀ x : K, 0 ≤ v x → ∃ u : G → K,
    x = ∑ j, u j ^ p * g j ∧ ∀ j, 0 ≤ v (u j)

/-- The one-level monomial basis furnishes p-th-root expansions. -/
theorem exists_digit_expansion
    (B : Module.Basis (Box d (p^1)) (powerField K p 1) K)
    (hB : ∀ b, B b = ∏ k, t k ^ (b k).val) (x : K) :
    ∃ y : Box d p → K, DigitExpansion t x y := by
  have hs : ∀ b, ∃ r : K, r^(p^1) = (B.repr x b : K) :=
    fun b => mem_powerField.mp (B.repr x b).property
  choose r hr using hs
  have he : x = ∑ b, r b^(p^1) * ∏ k, t k ^ (b k).val := by
    simp_rw [hr, ← hB]
    exact (B.sum_repr x).symm
  have hex : ∃ y : Box d (p^1) → K,
      x = ∑ b, y b^(p^1) * ∏ k, t k ^ (b k).val := ⟨r, he⟩
  generalize hQ : p^1 = Q at hex
  rw [pow_one] at hQ
  subst Q
  exact hex

/-- Compose a finite-generator Frobenius expansion with the monomial
expansions of the generators. -/
theorem digitExpansion_combine (r : G → Box d p → K)
    (hr : ∀ j, DigitExpansion t (g j) (r j))
    (x : K) (u : G → K) (hx : x = ∑ j, u j^p*g j) :
    DigitExpansion t x (fun b => ∑ j, u j * r j b) := by
  unfold DigitExpansion at *
  rw [hx]
  simp_rw [frobenius_sum_pow, mul_pow, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [hr, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b _
  ring

/-- A fixed coordinate bound for integral elements. -/
theorem digitExpansion_integral_loss
    (r : G → Box d p → K) (hr : ∀ j, DigitExpansion t (g j) (r j))
    (hg : IntegralFrobeniusGenerators (p := p) g v)
    (C : ℤ) (hC : ∀ j b, ((-C : ℤ) : WithTop ℤ) ≤ v (r j b))
    (x : K) (hx : 0 ≤ v x) :
    ∃ y : Box d p → K, DigitExpansion t x y ∧
      ∀ b, ((-C : ℤ) : WithTop ℤ) ≤ v (y b) := by
  obtain ⟨u, hu, huv⟩ := hg x hx
  refine ⟨fun b => ∑ j, u j*r j b, digitExpansion_combine g t r hr x u hu, ?_⟩
  intro b
  apply v.map_le_sum
  intro j _
  rw [v.map_mul]
  calc
    ((-C : ℤ) : WithTop ℤ) = 0 + ((-C : ℤ) : WithTop ℤ) := (zero_add _).symm
    _ ≤ _ := add_le_add (huv j) (hC j b)

/-- At good places, the fixed monomial-expansion roots are integral. -/
theorem integralDigitBound_of_generators
    (r : G → Box d p → K) (hr : ∀ j, DigitExpansion t (g j) (r j))
    (hg : IntegralFrobeniusGenerators (p := p) g v) (h : ∀ j b, 0 ≤ v (r j b)) :
    IntegralDigitBound (p := p) t v := by
  intro x hx
  simpa using digitExpansion_integral_loss g t v r hr hg 0 (by simpa using h) x hx

theorem intOrder_zpow (π : K) (hπ : π ≠ 0) (m : ℤ) :
    intOrder v (π^m) = m * intOrder v π := by
  cases m with
  | ofNat n => rw [Int.ofNat_eq_natCast, zpow_natCast, intOrder_pow]
  | negSucc n =>
    rw [zpow_negSucc, intOrder_inv v (pow_ne_zero _ hπ), intOrder_pow]
    rw [Int.negSucc_eq]
    push_cast
    ring

/-- Normalize by a p-th power of a uniformizer, losing at most p-1 on
the residual order. This turns an integral-element bound into the
relative coordinate estimate needed for all field elements. -/
theorem relativeDigitBound_of_generators
    (r : G → Box d p → K) (hr : ∀ j, DigitExpansion t (g j) (r j))
    (hg : IntegralFrobeniusGenerators (p := p) g v)
    (π : K) (hπ : π ≠ 0) (hπord : intOrder v π = 1)
    (C : ℤ) (hC : ∀ j b, ((-C : ℤ) : WithTop ℤ) ≤ v (r j b)) :
    RelativeDigitBound (p := p) t v ((p : ℤ)*C+(p : ℤ)-1) := by
  intro x hx
  let m : ℤ := intOrder v x / (p : ℤ)
  let z := π ^ m
  have hz : z ≠ 0 := zpow_ne_zero _ hπ
  have hzo : intOrder v z = m := by simp [z, intOrder_zpow v π hπ, hπord]
  let x' := x / z^p
  have hx' : x' ≠ 0 := div_ne_zero hx (pow_ne_zero _ hz)
  have hxo : intOrder v x' = intOrder v x % (p : ℤ) := by
    rw [show x' = x/z^p from rfl, intOrder_div v hx (pow_ne_zero _ hz),
      intOrder_pow, hzo]
    have h := Int.emod_add_mul_ediv (intOrder v x) (p : ℤ)
    dsimp [m]
    omega
  have hpz : 0 < (p : ℤ) := by exact_mod_cast expChar_pos K p
  have hrem := Int.emod_nonneg (intOrder v x) hpz.ne'
  have hrem' := Int.emod_lt_of_pos (intOrder v x) hpz
  have hint : 0 ≤ v x' := by
    rw [← intOrder_coe v hx', hxo, ← WithTop.coe_zero, WithTop.coe_le_coe]
    exact hrem
  obtain ⟨w, hw, hval⟩ := digitExpansion_integral_loss g t v r hr hg C hC x' hint
  refine ⟨fun b => z*w b, ?_, ?_⟩
  · unfold DigitExpansion at *
    have he : x = z^p * x' := by
      dsimp [x']
      field_simp
    calc
      x = z^p * x' := he
      _ = ∑ b, (z*w b)^p * ∏ k, t k ^ (b k).val := by
        rw [hw, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro b _
        rw [mul_pow, mul_assoc]
  · intro b
    rw [mul_pow]
    have h1 : (((p : ℤ)*m : ℤ) : WithTop ℤ) ≤ v (z^p) := by
      rw [← intOrder_coe v (pow_ne_zero _ hz), intOrder_pow, hzo]
    have h2 := val_pow_bound v (w b) (-C) (hval b) p
    apply le_trans _ (val_mul_bound v _ _ _ _ h1 h2)
    apply WithTop.coe_le_coe.mpr
    have hm := Int.emod_add_mul_ediv (intOrder v x) (p : ℤ)
    dsimp [m]
    linarith

/-- A common lower bound for a finite tuple (zero entries allowed). -/
theorem exists_finite_val_lower_bound {I : Type*} [Fintype I] (f : I → K) :
    ∃ C : ℤ, 0 ≤ C ∧ ∀ i, ((-C : ℤ) : WithTop ℤ) ≤ v (f i) := by
  classical
  let C := ∑ i, poleOrder v (f i)
  have hn : ∀ i, 0 ≤ poleOrder v (f i) := fun i => le_max_left _ _
  refine ⟨C, Finset.sum_nonneg (fun i _ => hn i), ?_⟩
  intro i
  by_cases h : f i = 0
  · simp [h]
  rw [← intOrder_coe v h, WithTop.coe_le_coe]
  have hi : poleOrder v (f i) ≤ C :=
    Finset.single_le_sum (fun i _ => hn i) (Finset.mem_univ i)
  have hi' : -intOrder v (f i) ≤ poleOrder v (f i) := le_max_right _ _
  omega

theorem relativeJetBound_imp_integral {n : ℕ}
    (B : Module.Basis (Box d (p^n)) (powerField K p n) K) (c : ℤ)
    (h : RelativeJetBound B t v c) : IntegralJetBound B t v c := by
  intro x hx a
  by_cases hzero : x = 0
  · simp [hzero, ← jetLinearMap_apply]
  have hu := h x hzero a
  have hv : 0 ≤ intOrder v x := intOrder_ge_of_val_ge v hzero (by simpa using hx)
  apply le_trans _ hu
  apply WithTop.coe_le_coe.mpr
  linarith

/-- A bad-place constant exists for every exponent simultaneously. -/
theorem exists_relative_jet_bound_of_generators
    (B : ∀ n, Module.Basis (Box d (p^n)) (powerField K p n) K)
    (hB : ∀ n b, B n b = ∏ k, t k ^ (b k).val)
    (hp : 2 ≤ p)
    (r : G → Box d p → K) (hr : ∀ j, DigitExpansion t (g j) (r j))
    (hg : IntegralFrobeniusGenerators (p := p) g v)
    (π : K) (hπ : π ≠ 0) (hπord : intOrder v π = 1) :
    ∃ c : ℤ, 0 ≤ c ∧ ∀ n, RelativeJetBound (B n) t v c := by
  obtain ⟨C,hC,hCv⟩ := exists_finite_val_lower_bound v (fun j : G × Box d p => r j.1 j.2)
  obtain ⟨M,hM,hMv⟩ := exists_finite_val_lower_bound v
    (fun j : Box d p × Box d p => monomialJets t j.1 j.2)
  let A : ℤ := (p : ℤ)*C+(p : ℤ)-1
  have hpz : 2 ≤ (p : ℤ) := by exact_mod_cast hp
  have hA : 0 ≤ A := by dsimp [A]; nlinarith
  refine ⟨2*(A+M), by positivity, ?_⟩
  intro n
  exact relativeJetBound_of_digits t B hB v hp A M hA hM
    (relativeDigitBound_of_generators g t v r hr hg π hπ hπord C (fun j b => hCv (j,b)))
    (fun i b => hMv (i,b)) n

end Local
section Global
variable {K V : Type*} [Field K] {p d : ℕ} [ExpChar K p]
variable {G : Type*} [Fintype G] (g : G → K)
variable (t : Fin d → K) (H : HeightSystem K V)

/-- An element is integral outside its finite-support integer order. -/
theorem val_nonneg_of_order_zero (v : AddValuation K (WithTop ℤ)) (x : K)
    (hx : intOrder v x = 0) : 0 ≤ v x := by
  by_cases h : x = 0
  · simp [h]
  rw [← intOrder_coe v h, hx, WithTop.coe_zero]

/-- Finite-support losses for all p-power exponents, assuming only a
common finite family of integral Frobenius generators and uniformizers.
No assumption about higher Hasse derivatives occurs. -/
theorem exists_uniform_jet_bounds_of_finite_generators
    (hp : 2 ≤ p) (S : Finset V)
    (B : ∀ n, Module.Basis (Box d (p^n)) (powerField K p n) K)
    (hB : ∀ n b, B n b = ∏ k, t k ^ (b k).val)
    (hg : ∀ v, IntegralFrobeniusGenerators (p := p) g (H.val v))
    (hπ : ∀ v, ∃ π : K, π ≠ 0 ∧ intOrder (H.val v) π = 1) :
    ∃ c : V → ℤ, (∀ v, 0 ≤ c v) ∧ Function.HasFiniteSupport c ∧
      ∀ n, (∀ v, IntegralJetBound (B n) t (H.val v) (c v)) ∧
        (∀ v ∈ S, RelativeJetBound (B n) t (H.val v) (c v)) := by
  classical
  choose r hr using fun j => exists_digit_expansion t (B 1) (hB 1) (g j)
  let T : Set V := (S : Set V) ∪
    (⋃ i : Fin d, Function.support (fun v => intOrder (H.val v) (t i))) ∪
    (⋃ j : G × Box d p, Function.support (fun v => intOrder (H.val v) (r j.1 j.2)))
  have hT : T.Finite := (S.finite_toSet.union
    (Set.finite_iUnion (fun i : Fin d => H.finite_order (t i)))).union
    (Set.finite_iUnion (fun j : G × Box d p => H.finite_order (r j.1 j.2)))
  have hbad : ∀ v : V, ∃ c : ℤ, 0 ≤ c ∧ ∀ n, RelativeJetBound (B n) t (H.val v) c := by
    intro v
    obtain ⟨π,hπ0,hπ1⟩ := hπ v
    exact exists_relative_jet_bound_of_generators g t (H.val v) B hB hp r hr (hg v) π hπ0 hπ1
  choose C hC hCv using hbad
  let c : V → ℤ := fun v => if v ∈ T then C v else 0
  refine ⟨c, ?_, ?_, ?_⟩
  · intro v
    dsimp [c]
    split <;> simp [hC]
  · apply hT.subset
    intro v hv
    by_contra hn
    exact hv (by simp [c, hn])
  · intro n
    constructor
    · intro v
      by_cases hv : v ∈ T
      · simpa [c, hv] using relativeJetBound_imp_integral t (H.val v) (B n) (C v) (hCv v n)
      · have ht : ∀ i, 0 ≤ H.val v (t i) := by
          intro i
          apply val_nonneg_of_order_zero
          by_contra hn
          exact hv (Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨i, hn⟩)))
        have hroot : ∀ j b, 0 ≤ H.val v (r j b) := by
          intro j b
          apply val_nonneg_of_order_zero
          by_contra hn
          exact hv (Or.inr (Set.mem_iUnion.mpr ⟨(j,b), hn⟩))
        simpa [c, hv] using integralJetBound_of_digits t B hB (H.val v) ht
          (integralDigitBound_of_generators g t (H.val v) r hr (hg v) hroot) n
    · intro v hv
      have hvt : v ∈ T := Or.inl (Or.inl hv)
      simpa [c, hvt] using hCv v n

end Global

end FrobeniusSubspace

#print axioms FrobeniusSubspace.exists_digit_expansion
#print axioms FrobeniusSubspace.integralDigitBound_of_generators
#print axioms FrobeniusSubspace.relativeDigitBound_of_generators

#print axioms FrobeniusSubspace.exists_uniform_jet_bounds_of_finite_generators
