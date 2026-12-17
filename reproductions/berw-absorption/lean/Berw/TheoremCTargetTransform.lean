import Berw.TheoremCHeightIntegral
import Berw.TheoremCCompactTailPPP

/-!
# Closed target transforms for Theorem C

This file contains target-side identifications only. It makes no assertion
about convergence of the actual disappearance process.
-/

namespace Berw

open scoped BigOperators BoundedContinuousFunction ENNReal NNReal Topology
open MeasureTheory ProbabilityTheory Set Filter

set_option autoImplicit false
set_option maxHeartbeats 800000

/-- The transformed nonnegative test is integrable against every finite
position/upper-height product intensity. -/
lemma integrable_one_sub_exp_neg_upperHeight
    {β : Type*} [MeasurableSpace β]
    (ν : Measure β) [IsFiniteMeasure ν]
    {f : β × WithTop ℝ → ℝ} (hf : Measurable f) (hf0 : ∀ z, 0 ≤ f z)
    (L : ℝ) :
    Integrable (fun z => 1 - Real.exp (-f z))
      (ν.prod (theoremCUpperHeightMeasure L)) := by
  let q : β × WithTop ℝ → ℝ := fun z => 1 - Real.exp (-f z)
  have hq : Measurable q := measurable_const.sub (Real.measurable_exp.comp hf.neg)
  have hq0 : ∀ z, 0 ≤ q z := by
    intro z
    exact sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hf0 z)))
  have hq1 : ∀ z, q z ≤ 1 := by
    intro z
    dsimp [q]
    linarith [Real.exp_pos (-f z)]
  apply Integrable.of_bound hq.aestronglyMeasurable 1
  filter_upwards [] with z
  rw [Real.norm_eq_abs, abs_of_nonneg (hq0 z)]
  exact hq1 z

/-- Product form of the full intensity exponent for an arbitrary nonnegative
compactly supported measurable test. Compact support supplies the finite
upper-height restriction; no finite-total-intensity assumption is made. -/
lemma integral_theoremCIntensity_exp_neg_prod_of_hasCompactSupport
    {β : Type*} [MeasurableSpace β] [TopologicalSpace β]
    (κ : ℝ≥0) (ν : Measure β) [IsFiniteMeasure ν]
    {f : β × WithTop ℝ → ℝ} (hcompact : HasCompactSupport f)
    (hf : Measurable f) (hf0 : ∀ z, 0 ≤ f z) :
    (∫ z, (1 - Real.exp (-f z)) ∂theoremCIntensity κ ν) =
      (κ : ℝ) * ∫ s, (∫ x, (1 - Real.exp (-f (s, x)))
        ∂theoremCHeightMeasure) ∂ν := by
  obtain ⟨L, hL⟩ := exists_real_level_eq_zero_of_hasCompactSupport hcompact
  let q : β × WithTop ℝ → ℝ := fun z => 1 - Real.exp (-f z)
  have hq : Measurable q := measurable_const.sub (Real.measurable_exp.comp hf.neg)
  have hq0 : ∀ z, 0 ≤ q z := by
    intro z
    exact sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hf0 z)))
  have hqout : ∀ z, z.2 ≤ (L : WithTop ℝ) → q z = 0 := by
    intro z hz
    simp [q, hL z hz]
  rw [integral_theoremCIntensity_eq_above κ ν L hq hq0 hqout]
  have hprod : Integrable q (ν.prod (theoremCUpperHeightMeasure L)) :=
    integrable_one_sub_exp_neg_upperHeight ν hf hf0 L
  unfold theoremCIntensityAbove
  rw [integral_smul_measure q (κ : ℝ≥0∞), MeasureTheory.integral_prod _ hprod]
  simp only [smul_eq_mul]
  apply congrArg (fun t : ℝ => (κ : ℝ) * t)
  apply integral_congr_ae
  filter_upwards [] with s
  unfold theoremCUpperHeightMeasure
  symm
  apply integral_restrict_eq_of_nonneg_of_eq_zero_outside
    _ measurableSet_Ioi (hq.comp (measurable_const.prodMk measurable_id))
    (fun x => hq0 (s, x))
  intro x hx
  exact hqout (s, x) (le_of_not_gt hx)

/-- **Arbitrary-test global target identification.** The global marked PPP
Laplace functional is the explicitly scaled position/height integral. -/
theorem integral_theoremCGlobalPointProcess_exp_neg_prod
    {β : Type*} [MeasurableSpace β] [MeasurableSingletonClass β] [Inhabited β]
    [TopologicalSpace β]
    (κ : ℝ≥0) (ν : Measure β) [IsFiniteMeasure ν]
    {f : β × WithTop ℝ → ℝ} (hcompact : HasCompactSupport f)
    (hf : Measurable f) (hf0 : ∀ z, 0 ≤ f z) :
    (∫ ξ, finitePPPLaplaceIntegrand f ξ ∂theoremCGlobalPointProcess κ ν) =
      Real.exp (-((κ : ℝ) * ∫ s, (∫ x, (1 - Real.exp (-f (s, x)))
        ∂theoremCHeightMeasure) ∂ν)) := by
  rw [integral_theoremCGlobalPointProcess_exp_neg κ ν hcompact hf hf0,
    integral_theoremCIntensity_exp_neg_prod_of_hasCompactSupport κ ν hcompact hf hf0]

/-- Bounded-continuous form of the arbitrary compact-support target formula. -/
theorem integral_theoremCGlobalPointProcess_exp_neg_prod_bcf
    {β : Type*} [MeasurableSpace β] [MeasurableSingletonClass β] [Inhabited β]
    [TopologicalSpace β] [OpensMeasurableSpace β]
    (κ : ℝ≥0) (ν : Measure β) [IsFiniteMeasure ν]
    (f : (β × WithTop ℝ) →ᵇ ℝ)
    (hcompact : HasCompactSupport (f : β × WithTop ℝ → ℝ))
    (hf0 : ∀ z, 0 ≤ f z) :
    (∫ ξ, Real.exp (-(∫ z, f z ∂ξ)) ∂theoremCGlobalPointProcess κ ν) =
      Real.exp (-((κ : ℝ) * ∫ s, (∫ x, (1 - Real.exp (-f (s, x)))
        ∂theoremCHeightMeasure) ∂ν)) := by
  change (∫ ξ, finitePPPLaplaceIntegrand (f : β × WithTop ℝ → ℝ) ξ
    ∂theoremCGlobalPointProcess κ ν) = _
  exact integral_theoremCGlobalPointProcess_exp_neg_prod κ ν hcompact
    f.continuous.measurable hf0

/-- Closed form of the global PPP transform for every measurable nonnegative
finite marked-tail family. -/
theorem integral_theoremCGlobalPointProcess_markedTailTest
    {δ β : Type*} [Fintype δ] [DecidableEq δ]
    [TopologicalSpace β] [CompactSpace β]
    [MeasurableSpace β] [MeasurableSingletonClass β] [Inhabited β]
    [BorelSpace β]
    (κ : ℝ≥0) (ν : Measure β) [IsFiniteMeasure ν] (L : ℝ)
    (f : δ → β → ℝ) (τ : δ → ℝ)
    (hfm : ∀ k, Measurable (f k)) (hf0 : ∀ k s, 0 ≤ f k s)
    (hL : ∀ k, L ≤ τ k) :
    (∫ ξ, finitePPPLaplaceIntegrand (markedTailTest f τ) ξ
      ∂theoremCGlobalPointProcess κ ν) =
      Real.exp (-((κ : ℝ) * ∫ s, laplaceInner f τ s ∂ν)) := by
  rw [integral_theoremCGlobalPointProcess_markedTailTest_for_ppp
    κ ν L f τ hfm hf0 hL,
    integral_theoremCIntensity_markedTailTest κ ν L f τ hfm hf0 hL]

end Berw

#print axioms Berw.integrable_one_sub_exp_neg_upperHeight
#print axioms Berw.integral_theoremCIntensity_exp_neg_prod_of_hasCompactSupport
#print axioms Berw.integral_theoremCGlobalPointProcess_exp_neg_prod
#print axioms Berw.integral_theoremCGlobalPointProcess_exp_neg_prod_bcf
#print axioms Berw.integral_theoremCGlobalPointProcess_markedTailTest
