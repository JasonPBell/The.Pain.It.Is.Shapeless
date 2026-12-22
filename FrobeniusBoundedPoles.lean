module

public import FrobeniusDivisorDegrees

@[expose] public section


/-! Clearing all poles supported on a fixed finite set of primes of a
Dedekind domain, uniformly for a bounded pole order. -/
noncomputable section
open scoped Classical BigOperators WithZero
open Function Set IsDedekindDomain
namespace FrobeniusSubspace

variable (R K : Type*) [CommRing R] [IsDedekindDomain R] [Field K]
  [Algebra R K] [IsFractionRing R K]

theorem dedekindOrder_nonneg (w : HeightOneSpectrum R) (a : R) (ha : a ≠ 0) :
    0 ≤ intOrder (dedekindVal R K w) (algebraMap R K a) := by
  rw [dedekindOrder_integer R K w a ha]
  positivity

theorem dedekindOrder_pos_of_mem (w : HeightOneSpectrum R) (a : R)
    (ha : a ≠ 0) (hw : a ∈ w.asIdeal) :
    0 < intOrder (dedekindVal R K w) (algebraMap R K a) := by
  have hn : algebraMap R K a ≠ 0 := fun h => ha ((IsFractionRing.injective R K) (h.trans (map_zero _).symm))
  have hlt := (w.valuation_lt_one_iff_mem (K := K) a).mpr hw
  have hne : dedekindVal R K w (algebraMap R K a) ≠ 0 := by
    intro hz
    have h := intOrder_additiveIntValuation (w.valuation K) (algebraMap R K a)
    rw [← intOrder_coe _ hn] at hz
    have hzero : intOrder (dedekindVal R K w) (algebraMap R K a) = 0 := by exact_mod_cast hz
    change intOrder (additiveIntValuation (w.valuation K)) _ = 0 at hzero
    rw [h] at hzero
    have hh : WithZero.log (w.valuation K (algebraMap R K a)) = 0 := by omega
    have hv0 : w.valuation K (algebraMap R K a) ≠ 0 := (Valuation.ne_zero_iff _).mpr hn
    have hval := WithZero.exp_log hv0
    rw [hh,WithZero.exp_zero] at hval
    exact (ne_of_lt hlt) hval.symm
  have hnon := dedekindOrder_nonneg R K w a ha
  by_contra h
  have ho : intOrder (dedekindVal R K w) (algebraMap R K a) = 0 := by omega
  apply hne
  rw [← intOrder_coe _ hn,ho,WithTop.coe_zero]

/-- One common denominator clears every element with pole order at most B
at the primes in s and no poles elsewhere. -/
theorem exists_common_pole_denominator (s : Finset (HeightOneSpectrum R)) (B : ℕ) :
    ∃ d : R, d ≠ 0 ∧ ∀ w : HeightOneSpectrum R,
      (if w ∈ s then (B : ℤ) else 0) ≤
        intOrder (dedekindVal R K w) (algebraMap R K d) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨1,one_ne_zero,fun w => by simp⟩
  | @insert w s hw ih =>
    obtain ⟨d,hd,hord⟩ := ih
    obtain ⟨a,haw,ha⟩ := Submodule.exists_mem_ne_zero_of_ne_bot w.ne_bot
    have haK : algebraMap R K a ≠ 0 := fun h => ha ((IsFractionRing.injective R K) (h.trans (map_zero _).symm))
    have hdK : algebraMap R K d ≠ 0 := fun h => hd ((IsFractionRing.injective R K) (h.trans (map_zero _).symm))
    refine ⟨a^B*d,mul_ne_zero (pow_ne_zero _ ha) hd,?_⟩
    intro v
    rw [map_mul,map_pow,intOrder_mul _ (pow_ne_zero _ haK) hdK,intOrder_pow]
    have h0 := dedekindOrder_nonneg R K v a ha
    have hnon : 0 ≤ (B : ℤ) * intOrder (dedekindVal R K v) (algebraMap R K a) := mul_nonneg (by positivity) h0
    have hprev := hord v
    by_cases hv : v = w
    · subst v
      have hpos := dedekindOrder_pos_of_mem R K w a ha haw
      have hle : (1 : ℤ) ≤ intOrder (dedekindVal R K w) (algebraMap R K a) := by omega
      have hmul := mul_le_mul_of_nonneg_left hle (show (0 : ℤ) ≤ B by positivity)
      simp [hw] at hprev
      simp only [Finset.mem_insert, true_or, ite_true]
      rw [mul_one] at hmul
      omega
    · simp [hv]
      omega


/-- Every element with the given pole bounds becomes integral after
multiplication by the same nonzero denominator. -/
theorem exists_uniform_integral_multiple (s : Finset (HeightOneSpectrum R)) (B : ℕ) :
    ∃ d : R, d ≠ 0 ∧ ∀ x : K,
      (∀ w : HeightOneSpectrum R, -(if w ∈ s then (B : ℤ) else 0) ≤
        intOrder (dedekindVal R K w) x) →
      algebraMap R K d * x ∈ (algebraMap R K).range := by
  obtain ⟨d,hd,hord⟩ := exists_common_pole_denominator R K s B
  have hdK : algebraMap R K d ≠ 0 := fun h => hd ((IsFractionRing.injective R K) (h.trans (map_zero _).symm))
  refine ⟨d,hd,?_⟩
  intro x hx
  by_cases hzero : x = 0
  · simp [hzero]
  apply HeightOneSpectrum.mem_integers_of_valuation_le_one K
  intro v
  apply (additiveIntValuation_nonneg_iff _ _).mp
  change 0 ≤ dedekindVal R K v (algebraMap R K d * x)
  rw [← intOrder_coe _ (mul_ne_zero hdK hzero),← WithTop.coe_zero,WithTop.coe_le_coe,
    intOrder_mul _ hdK hzero]
  have h1 := hord v
  have h2 := hx v
  omega

end FrobeniusSubspace
#print axioms FrobeniusSubspace.exists_common_pole_denominator

#print axioms FrobeniusSubspace.exists_uniform_integral_multiple
