module

public import FrobeniusCover

@[expose] public section


/-! # Choosing the Frobenius scale

All epsilon comparisons are cleared of denominators. A reciprocal
integer delta = 1/D suffices, and the exponent is the largest one
allowed by the given height.
-/
noncomputable section
open scoped BigOperators
open Function Set
namespace FrobeniusSubspace

/-- Choose the unique q-power in the multiplicative window, with an
explicit lower bound on the exponent. -/
theorem exists_frobenius_scale (q D H n0 : ℕ)
    (hq : 1 < q) (hD : 0 < D) (hH : D*q^n0 ≤ H) :
    ∃ e : ℕ, n0 ≤ e ∧ D*q^e ≤ H ∧ H < D*q^(e+1) := by
  have hquot : q^n0 ≤ H/D :=
    (Nat.le_div_iff_mul_le hD).mpr (by simpa [mul_comm] using hH)
  have hpos : H/D ≠ 0 := by
    have hp : 0 < q^n0 := pow_pos (by omega) _
    omega
  refine ⟨Nat.log q (H/D), Nat.le_log_of_pow_le hq hquot, ?_, ?_⟩
  · simpa [mul_comm] using
      (Nat.le_div_iff_mul_le hD).mp (Nat.pow_log_le_self q hpos)
  · simpa [mul_comm] using
      (Nat.div_lt_iff_lt_mul hD).mp (Nat.lt_pow_succ_log_self hq (H/D))

/-- The O(Q) error and the bounded auxiliary height are absorbed by the
strict dimension gap after clearing the denominator of epsilon. -/
theorem scaled_proximity_arithmetic
    (N M k d den num : ℕ) (hden : 0 < den) (hM : 0 < M)
    (hgap : N*den < M*(k*den+num))
    (H B C O Λ D Q : ℤ)
    (hH : 0 ≤ H) (hQ : 0 ≤ Q)
    (hineq : (den : ℤ)*Λ > ((k : ℤ)*den+num)*H)
    (hD : 2*(den : ℤ)*N*d*C ≤ D)
    (hScale : D*Q ≤ H)
    (hlargeH : 2*(den : ℤ)*((N : ℤ)*B+|O|) < H) :
    (N : ℤ)*(H+B) + (N : ℤ)*d*Q*C < (M : ℤ)*Λ+O := by
  have hden' : 0 < (den : ℤ) := by exact_mod_cast hden
  have hM' : 0 < (M : ℤ) := by exact_mod_cast hM
  have hg : (N : ℤ)*den < (M : ℤ)*((k : ℤ)*den+num) := by exact_mod_cast hgap
  have hg' : (N : ℤ)*den+1 ≤ (M : ℤ)*((k : ℤ)*den+num) := by omega
  have h1 := mul_le_mul_of_nonneg_right hg' hH
  have h2 := mul_lt_mul_of_pos_left hineq hM'
  have h3 := mul_le_mul_of_nonneg_right hD hQ
  have h4 := mul_le_mul_of_nonneg_left (neg_le_abs O) (show 0 ≤ 2*(den : ℤ) by positivity)
  apply (mul_lt_mul_iff_right₀ hden').mp
  nlinarith only [h1,h2,h3,h4,hScale,hlargeH]

/-- The lower side of the scale window gives a uniform bound for h(y)/Q. -/
theorem scaled_height_comparison (H B D q Q : ℤ)
    (hB : 0 ≤ B) (hQ : 1 ≤ Q) (hscale : H < D*q*Q) :
    H+B ≤ (D*q+B)*Q := by
  have h := mul_le_mul_of_nonneg_left hQ hB
  nlinarith only [h,hscale]

section ScaledCover
variable {K : Type*} [Field K] {p d : ℕ} [ExpChar K p]
variable (E : Subfield K)
variable {I A J V : Type*} [Fintype I] [DecidableEq I] [Fintype A]
  [Fintype J] [DecidableEq J]
variable (H : HeightSystem K V)

/-- The scaled, finite Frobenius hyperplane conclusion of Theorem 1,
conditional on the geometric inputs and auxiliary-space data.

epsilon is num/den; the proximity hypothesis is the integer inequality
obtained by clearing its denominator. The scale is q^e ≤ h(x)/D < q^(e+1)
where q = p^f. A vanishing marked form satisfies the alternative
without any integer convention for its infinite proximity. -/
theorem exists_scaled_hyperplane_cover
    (hp : 1 < p) (f : ℕ) (hf : 0 < f)
    (hEF : ∀ n, E ≤ powerField K p n)
    (hintersection : ∀ x : K, (∀ n, x ∈ powerField K p n) → x ∈ E)
    (hNorthcott : ∀ D : ℤ, Set.Finite {x : K | H.height x ≤ D})
    (c : V → ℤ) (hc : ∀ v, 0 ≤ c v) (hcfin : Function.HasFiniteSupport c)
    (S : Finset V) (hE : ∀ v ∈ S, ∀ a : E, a ≠ 0 → H.val v (a : K) = 0)
    (L : V → I → I → K) (a : A → K) (b : J → K)
    (hL : ∀ v ∈ S, LinearIndependent K (L v))
    (ha : LinearIndependent E a) (hbLI : LinearIndependent E b)
    (hane : ∃ j, a j ≠ 0) (hb : ∃ j, b j ≠ 0)
    (hR : ∀ v ∈ S, ∃ R : (I × A) → (I × J) → E,
      ∀ ij k, (∑ l, R ij (k,l) • b l) = a ij.2 * L v ij.1 k)
    (num den : ℕ) (hden : 0 < den) (_hnum : 0 < num)
    (hgap : Fintype.card (I × J)*den < Fintype.card A*(Fintype.card I*den+num))
    (t : Fin d → K)
    (hjets : ∀ n : ℕ, ∃ B : Module.Basis (Box d (p^n)) (powerField K p n) K,
      (∀ β, B β = ∏ i, t i ^ (β i).val) ∧
      (∀ v, IntegralJetBound B t (H.val v) (c v)) ∧
      (∀ v ∈ S, RelativeJetBound B t (H.val v) (c v))) :
    ∃ (D : ℕ) (H0 : ℤ) (U : Finset (I × J → K)), 0 < D ∧
      ∀ x : I → K, (∃ i, x i ≠ 0) → H0 < H.tupleHeight x →
        ((∃ v ∈ S, ∃ i, formValue (L v) x i = 0) ∨
          ((Fintype.card I : ℤ)*den+num)*H.tupleHeight x <
            (den : ℤ)*proximitySum H S L x) →
        ∃ (e : ℕ) (u : I × J → K), u ∈ U ∧
          (D : ℤ)*((p^f)^e : ℕ) ≤ H.tupleHeight x ∧
          H.tupleHeight x < (D : ℤ)*((p^f)^(e+1) : ℕ) ∧
          (∃ i, blockNormal ((p^f)^e) b u i ≠ 0) ∧
          (∑ i, x i * blockNormal ((p^f)^e) b u i) = 0 := by
  classical
  let q := p^f
  let N := Fintype.card (I × J)
  let M := Fintype.card A
  let k := Fintype.card I
  let C := H.defect c
  let B0 := H.tupleHeight b
  let O := offsetSum H S L a b
  let D : ℕ := (2*(den : ℤ)*N*d*C).toNat+1
  let R : ℤ := (D : ℤ)*q+B0
  have hq : 1 < q := by
    have h := Nat.pow_le_pow_right (show 0 < p by omega) (show 1 ≤ f by omega)
    simpa [q] using (lt_of_lt_of_le hp (by simpa using h))
  have hD : 0 < D := Nat.succ_pos _
  have hC : 0 ≤ C := H.defect_nonneg c hc
  have hB0 : 0 ≤ B0 := H.tupleHeight_nonneg b hb
  have hR0 : 0 ≤ R := by dsimp [R]; positivity
  have hD' : 2*(den : ℤ)*N*d*C ≤ (D : ℤ) := by
    have hn : 0 ≤ 2*(den : ℤ)*N*d*C := by positivity
    dsimp [D]
    rw [Int.toNat_of_nonneg hn]
    omega
  have hM : 0 < M := by
    obtain ⟨j,hj⟩ := hane
    let _ : Nonempty A := ⟨j⟩
    exact Fintype.card_pos
  obtain ⟨U,n0,hcover⟩ := exists_amplified_hyperplane_cover (p := p) (d := d)
    E H hEF hintersection hNorthcott c hc hcfin S hE L a b hL ha hbLI hane hb hR R hR0
  let H0 : ℤ := max ((D : ℤ)*(q^n0 : ℕ)) (2*(den : ℤ)*((N : ℤ)*B0+|O|))
  refine ⟨D,H0,U,hD,?_⟩
  intro x hx hlarge hbad
  let X := H.tupleHeight x
  have hX : 0 ≤ X := H.tupleHeight_nonneg x hx
  have hXcast : (X.toNat : ℤ) = X := Int.toNat_of_nonneg hX
  have hXlarge : (D : ℤ)*(q^n0 : ℕ) ≤ X := le_of_lt
    ((le_max_left _ _).trans_lt hlarge)
  have hXnat : D*q^n0 ≤ X.toNat := by
    exact_mod_cast (show ((D*q^n0 : ℕ) : ℤ) ≤ (X.toNat : ℤ) by
      push_cast
      rwa [hXcast])
  obtain ⟨e,he,hlo,hhi⟩ := exists_frobenius_scale q D X.toNat n0 hq hD hXnat
  have hlow : (D : ℤ)*(q^e : ℕ) ≤ X := by exact_mod_cast (show (D*q^e : ℤ) ≤ X from by
    rw [← hXcast]; exact_mod_cast hlo)
  have hhigh : X < (D : ℤ)*(q^(e+1) : ℕ) := by
    rw [← hXcast]; exact_mod_cast hhi
  let n := f*e
  have hn : n0 ≤ n := he.trans (Nat.le_mul_of_pos_left e hf)
  have hQ : (p^n : ℕ) = q^e := Nat.pow_mul p f e
  have hQZ : (p^n : ℤ) = (q^e : ℕ) := by exact_mod_cast hQ
  have hQpos : (1 : ℤ) ≤ (p^n : ℤ) := by
    have hp' : 0 < (p^n : ℕ) := pow_pos (by omega) _
    exact_mod_cast hp'
  have hXQ : X < (D : ℤ)*q*(p^n : ℤ) := by
    rw [hQZ, mul_assoc, mul_comm (q : ℤ)]
    norm_cast
  have hheight : H.tupleHeight x + H.tupleHeight b ≤ R * (p^n : ℤ) :=
    scaled_height_comparison X B0 D q (p^n : ℤ) hB0 hQpos hXQ
  have hthreshold : 2*(den : ℤ)*((N : ℤ)*B0+|O|) < X :=
    (le_max_right _ _).trans_lt hlarge
  have hbad' : (∃ v ∈ S, ∃ i, formValue (L v) x i = 0) ∨
      (N : ℤ)*(X+B0)+(N : ℤ)*d*(p^n : ℤ)*C <
        (M : ℤ)*proximitySum H S L x+O := by
    rcases hbad with hh | hh
    · exact Or.inl hh
    · right
      exact scaled_proximity_arithmetic N M k d den num hden hM hgap X B0 C O _
        D (p^n : ℤ) hX (by omega) hh hD' (by rwa [hQZ]) hthreshold
  obtain ⟨B,hB,hlocal,hrel⟩ := hjets n
  let _ : LinearOrder (Box d (p^n)) := boxOrder d (p^n)
  obtain ⟨u,hu,hnonzero,hrelation⟩ :=
    hcover n B t hn (fun i j hij => boxOrder_weight_mono hij) hB hlocal hrel x hx hheight hbad'
  rw [hQ] at hnonzero hrelation
  exact ⟨e,u,hu,hlow,hhigh,hnonzero,hrelation⟩

end ScaledCover
end FrobeniusSubspace

#print axioms FrobeniusSubspace.exists_frobenius_scale
#print axioms FrobeniusSubspace.scaled_proximity_arithmetic
#print axioms FrobeniusSubspace.exists_scaled_hyperplane_cover
