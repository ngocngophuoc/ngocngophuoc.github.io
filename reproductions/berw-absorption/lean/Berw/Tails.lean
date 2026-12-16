import Mathlib

set_option autoImplicit false

namespace Berw

open scoped BigOperators

/-- R18: concavity of `u ↦ exp (-c*u)` bounds it by its chord on `[0,1]`.
The result holds for every real `c`; positivity of `c` is not needed for this
scalar step. -/
lemma one_sub_exp_neg_mul_ge {c u : ℝ} (hu₀ : 0 ≤ u) (hu₁ : u ≤ 1) :
    u * (1 - Real.exp (-c)) ≤ 1 - Real.exp (-(c * u)) := by
  have h := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (-c))
    (sub_nonneg.mpr hu₁) hu₀ (by ring)
  simp only [smul_eq_mul] at h
  have hexponent : (1 - u) * 0 + u * -c = -(c * u) := by ring
  rw [hexponent] at h
  simp only [Real.exp_zero] at h
  nlinarith

/-- R18's exponential-versus-negative-power estimate, in a multiplication
form that does not require division. The constant is optimal: equality holds
at `v = θ`. -/
lemma rpow_mul_exp_neg_le {θ v : ℝ} (hθ : 0 < θ) (hv : 0 < v) :
    v ^ θ * Real.exp (-v) ≤ θ ^ θ * Real.exp (-θ) := by
  have hlog := Real.log_le_sub_one_of_pos (div_pos hv hθ)
  have hmul := mul_le_mul_of_nonneg_left hlog hθ.le
  rw [Real.log_div hv.ne' hθ.ne'] at hmul
  have hdiv : θ * (v / θ - 1) = v - θ := by
    field_simp
  rw [Real.rpow_def_of_pos hv, Real.rpow_def_of_pos hθ,
    ← Real.exp_add, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  nlinarith

/-- R18, with an explicit constant `θ^θ * exp (-θ)`:
`exp (-v) ≤ Cθ * v^(-θ)` for every positive `v`. -/
lemma exp_neg_le_mul_rpow_neg {θ v : ℝ} (hθ : 0 < θ) (hv : 0 < v) :
    Real.exp (-v) ≤ (θ ^ θ * Real.exp (-θ)) * v ^ (-θ) := by
  rw [Real.rpow_neg hv.le, ← div_eq_mul_inv]
  apply (le_div_iff₀ (Real.rpow_pos_of_pos hv θ)).2
  simpa only [mul_comm] using rpow_mul_exp_neg_le hθ hv

/-- The scalar one-step factor in a Bernoulli exponential transform. -/
lemma bernoulli_exp_factor (q a : ℝ) :
    (1 - q) + q * Real.exp (-a) = 1 - q * (1 - Real.exp (-a)) := by
  ring

/-- A smaller guaranteed Bernoulli probability gives a larger upper bound for
the exponential-transform factor. -/
lemma one_sub_mul_le_one_sub_of_le {q ρ a : ℝ}
    (hρq : ρ ≤ q) (ha : 0 ≤ 1 - Real.exp (-a)) :
    1 - q * (1 - Real.exp (-a)) ≤ 1 - ρ * (1 - Real.exp (-a)) := by
  nlinarith [mul_le_mul_of_nonneg_right hρq ha]

/-- The second inequality in R18's iterated conditional-expectation estimate.
The assumptions `0 ≤ ρ ≤ 1` and `0 ≤ a ≤ 1` make every factor a genuine
probability factor, rather than hiding sign conditions in algebra. -/
lemma one_sub_mul_pow_le_exp_neg {ρ a : ℝ} (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1)
    (ha₀ : 0 ≤ a) (ha₁ : a ≤ 1) (n : ℕ) :
    (1 - ρ * a) ^ n ≤ Real.exp (-(n : ℝ) * (ρ * a)) := by
  have hρa_nonneg : 0 ≤ ρ * a := mul_nonneg hρ₀ ha₀
  have hbase_nonneg : 0 ≤ 1 - ρ * a := by nlinarith
  have hbase : 1 - ρ * a ≤ Real.exp (-(ρ * a)) := by
    have h := Real.add_one_le_exp (-(ρ * a))
    linarith
  calc
    (1 - ρ * a) ^ n ≤ Real.exp (-(ρ * a)) ^ n :=
      pow_le_pow_left₀ hbase_nonneg hbase n
    _ = Real.exp ((n : ℝ) * (-(ρ * a))) := (Real.exp_nat_mul _ n).symm
    _ = Real.exp (-(n : ℝ) * (ρ * a)) := by ring_nf

/-- R18's two displayed scalar inequalities combined. This is the exact
finite-product-to-exponential estimate after the conditional expectations
have supplied the factors on the left. -/
lemma one_sub_exp_factor_pow_le_exp_neg {ρ c u : ℝ}
    (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1) (hc : 0 ≤ c)
    (hu₀ : 0 ≤ u) (hu₁ : u ≤ 1) (n : ℕ) :
    (1 - ρ * (1 - Real.exp (-(c * u)))) ^ n ≤
      Real.exp (-(n : ℝ) * ρ * u * (1 - Real.exp (-c))) := by
  have hcu : 0 ≤ c * u := mul_nonneg hc hu₀
  have hexp_le : Real.exp (-(c * u)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by linarith)
  have ha₀ : 0 ≤ 1 - Real.exp (-(c * u)) := by linarith
  have ha₁ : 1 - Real.exp (-(c * u)) ≤ 1 := by
    linarith [Real.exp_pos (-(c * u))]
  have hpow := one_sub_mul_pow_le_exp_neg hρ₀ hρ₁ ha₀ ha₁ n
  have hchord := one_sub_exp_neg_mul_ge (c := c) hu₀ hu₁
  have hscaled := mul_le_mul_of_nonneg_left hchord
    (mul_nonneg (Nat.cast_nonneg n) hρ₀)
  calc
    (1 - ρ * (1 - Real.exp (-(c * u)))) ^ n
        ≤ Real.exp (-(n : ℝ) * (ρ * (1 - Real.exp (-(c * u))))) := hpow
    _ ≤ Real.exp (-(n : ℝ) * ρ * u * (1 - Real.exp (-c))) := by
      apply Real.exp_le_exp.mpr
      nlinarith

end Berw
