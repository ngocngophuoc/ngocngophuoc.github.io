import Berw.R20FirstStep

/-!
# Exact R20 preparation moments

This file completes the first/second-moment assembly for the actual full-history
preparation limit with a Bernoulli first step.  The probability law is
`Berw.R20.bernoulliFirstStepMeasure`; no switched-window absorption limit is
assumed or asserted.
-/

open scoped BigOperators ENNReal NNReal Topology unitInterval ProbabilityTheory
open Filter MeasureTheory ProbabilityTheory Preorder

namespace Berw.R20

/-- The randomized preparation limit is measurable, including its zero branch. -/
theorem stronglyMeasurable_mixedFullLimit (p : I) :
    StronglyMeasurable (mixedFullLimit p) := by
  unfold mixedFullLimit
  exact StronglyMeasurable.ite (by measurability)
    (stronglyMeasurable_fullLimit p) stronglyMeasurable_const

/-- R23 gives square integrability of the one-branch preparation limit. -/
theorem memLp_two_fullLimit {p : I}
    (hp₀ : 0 < (p : ℝ)) (hp₁ : (p : ℝ) < 1) :
    MemLp (fullLimit p) 2 (fullMeasure p) := by
  exact (memLp_two_iff_integrable_sq
    (stronglyMeasurable_fullLimit p).aestronglyMeasurable).2
      (integrable_fullLimit_pow hp₀ hp₁ 2)

/-- Square integrability on the one-branch, with the zero branch retained in
`mixedFullLimit`. -/
theorem memLp_two_mixedFullLimit_fullMeasure {p : I}
    (hp₀ : 0 < (p : ℝ)) (hp₁ : (p : ℝ) < 1) :
    MemLp (mixedFullLimit p) 2 (fullMeasure p) := by
  apply (memLp_two_iff_integrable_sq
    (stronglyMeasurable_mixedFullLimit p).aestronglyMeasurable).2
  apply (integrable_fullLimit_pow hp₀ hp₁ 2).congr
  filter_upwards [initial_step_ae p] with ω hω
  simp [mixedFullLimit, hω]

/-- Square integrability for the actual Bernoulli-first-step path law. -/
theorem memLp_two_mixedFullLimit {p : I}
    (hp₀ : 0 < (p : ℝ)) (hp₁ : (p : ℝ) < 1) :
    MemLp (mixedFullLimit p) 2 (bernoulliFirstStepMeasure p) :=
  memLp_two_bernoulliFirstStepMeasure p (mixedFullLimit p)
    (memLp_two_mixedFullLimit_fullMeasure hp₀ hp₁)
    (stronglyMeasurable_mixedFullLimit p).measurable

/-- The exact first moment on the deterministic-first-step branch. -/
theorem integral_fullLimit_one {p : I}
    (hp₀ : 0 < (p : ℝ)) (hp₁ : (p : ℝ) < 1) :
    ∫ ω, fullLimit p ω ∂fullMeasure p =
      1 / Real.Gamma (1 + (p : ℝ)) := by
  have h := integral_fullLimit_pow hp₀ hp₁ 1
  norm_num [Nat.factorial] at h ⊢
  exact h

/-- The exact second moment on the deterministic-first-step branch. -/
theorem integral_fullLimit_two {p : I}
    (hp₀ : 0 < (p : ℝ)) (hp₁ : (p : ℝ) < 1) :
    ∫ ω, (fullLimit p ω) ^ 2 ∂fullMeasure p =
      2 / Real.Gamma (1 + (p : ℝ) * 2) := by
  have h := integral_fullLimit_pow hp₀ hp₁ 2
  norm_num [Nat.factorial] at h ⊢
  exact h

/-- The exact first moment under the Bernoulli-first-step law. -/
theorem integral_mixedFullLimit_one {p : I}
    (hp₀ : 0 < (p : ℝ)) (hp₁ : (p : ℝ) < 1) :
    ∫ ω, mixedFullLimit p ω ∂bernoulliFirstStepMeasure p =
      (p : ℝ) / Real.Gamma (1 + (p : ℝ)) := by
  have h := integral_mixedFullLimit_pow hp₀ hp₁ 1
  norm_num [Nat.factorial] at h
  rw [h]
  ring

/-- The exact second moment under the Bernoulli-first-step law. -/
theorem integral_mixedFullLimit_two {p : I}
    (hp₀ : 0 < (p : ℝ)) (hp₁ : (p : ℝ) < 1) :
    ∫ ω, (mixedFullLimit p ω) ^ 2 ∂bernoulliFirstStepMeasure p =
      2 * (p : ℝ) / Real.Gamma (1 + (p : ℝ) * 2) := by
  have h := integral_mixedFullLimit_pow hp₀ hp₁ 2
  norm_num [Nat.factorial] at h
  rw [h]
  ring

/-- Exact variance of R23's actual one-branch preparation limit. -/
theorem variance_fullLimit {p : I}
    (hp₀ : 0 < (p : ℝ)) (hp₁ : (p : ℝ) < 1) :
    variance (fullLimit p) (fullMeasure p) =
      2 / Real.Gamma (1 + (p : ℝ) * 2) -
        (1 / Real.Gamma (1 + (p : ℝ))) ^ 2 := by
  rw [variance_eq_sub (memLp_two_fullLimit hp₀ hp₁)]
  simp only [Pi.pow_apply]
  rw [integral_fullLimit_two hp₀ hp₁, integral_fullLimit_one hp₀ hp₁]

/-- **Exact R20 preparation variance.**  The initial-zero atom changes both
the second moment and the squared mean; this is the resulting closed formula,
not an asymptotic or a statement about switched-window absorption. -/
theorem variance_mixedFullLimit {p : I}
    (hp₀ : 0 < (p : ℝ)) (hp₁ : (p : ℝ) < 1) :
    variance (mixedFullLimit p) (bernoulliFirstStepMeasure p) =
      2 * (p : ℝ) / Real.Gamma (1 + (p : ℝ) * 2) -
        ((p : ℝ) / Real.Gamma (1 + (p : ℝ))) ^ 2 := by
  rw [variance_eq_sub (memLp_two_mixedFullLimit hp₀ hp₁)]
  simp only [Pi.pow_apply]
  rw [integral_mixedFullLimit_two hp₀ hp₁, integral_mixedFullLimit_one hp₀ hp₁]

end Berw.R20
