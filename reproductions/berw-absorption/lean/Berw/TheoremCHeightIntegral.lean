import Berw.TheoremCCompactLimit
import Berw.MarkedPPP

/-!
# Exact height and full-intensity evaluations for marked tail tests

Only deterministic transform calculations are proved here; no compact-support
limit is asserted.
-/

namespace Berw

open scoped BigOperators BoundedContinuousFunction Topology NNReal ENNReal
open MeasureTheory ProbabilityTheory Set Filter

set_option autoImplicit false
set_option maxHeartbeats 800000

/-- A marked tail test is measurable when all position coefficients are
measurable, with no continuity assumption on the height indicators. -/
lemma measurable_markedTailTest_of_measurable {δ β : Type*} [Fintype δ]
    [DecidableEq δ] [MeasurableSpace β] (f : δ → β → ℝ) (τ : δ → ℝ)
    (hf : ∀ k, Measurable (f k)) : Measurable (markedTailTest f τ) := by
  have heq : markedTailTest f τ = fun z => ∑ k,
      f k z.1 * strictTailIndicator (τ k) z.2 := by
    funext z
    rcases z with ⟨s, x⟩
    induction x using WithTop.recTopCoe with
    | top => simp [markedTailTest, tailFWithTop, strictTailIndicator]
    | coe x =>
        simp only [markedTailTest, tailFWithTop_coe, tailF, strictTailIndicator,
          Set.indicator, Set.mem_Ioi, WithTop.coe_lt_coe]
        apply Finset.sum_congr rfl
        intro k hk
        by_cases h : τ k < x <;> simp [h]
  rw [heq]
  apply Finset.measurable_sum
  intro k hk
  exact ((hf k).comp measurable_fst).mul
    ((measurable_const.indicator measurableSet_Ioi).comp measurable_snd)

/-- The real height integral of a marked tail exponent is precisely the
Step-1 `laplaceInner`. -/
lemma integral_theoremCUpperHeightMeasure_markedTailTest
    {δ β : Type*} [Fintype δ] [DecidableEq δ] [MeasurableSpace β]
    [TopologicalSpace β] [BorelSpace β]
    (L : ℝ) (f : δ → β → ℝ) (τ : δ → ℝ)
    (hfm : ∀ k, Measurable (f k)) (hf0 : ∀ k s, 0 ≤ f k s)
    (hL : ∀ k, L ≤ τ k) (s : β) :
    (∫ x, (1 - Real.exp (-markedTailTest f τ (s, x)))
      ∂theoremCUpperHeightMeasure L) = laplaceInner f τ s := by
  let q : β × WithTop ℝ → ℝ := fun z => 1 - Real.exp (-markedTailTest f τ z)
  have hFm : Measurable (markedTailTest f τ) :=
    measurable_markedTailTest_of_measurable f τ hfm
  have hq : Measurable q := measurable_const.sub (Real.measurable_exp.comp hFm.neg)
  have hqmap : AEStronglyMeasurable (fun x : WithTop ℝ => q (s, x))
      (Measure.map (fun x : ℝ => ((x : ℝ) : WithTop ℝ))
        (theoremCRealHeightMeasure.restrict (Set.Ioi L))) := by
    exact (hq.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
  have hrealq : Measurable (fun x : ℝ =>
      (1 - Real.exp (-tailF (fun k => f k s) τ x)) * Real.exp (-x)) := by
    apply Measurable.mul
    · apply Measurable.sub measurable_const
      apply Real.measurable_exp.comp
      apply Measurable.neg
      unfold tailF
      apply Finset.measurable_fun_sum
      intro k hk
      exact Measurable.ite (measurableSet_lt measurable_const measurable_id)
        measurable_const measurable_const
    · fun_prop
  have hq0 : ∀ x : ℝ, 0 ≤ (1 - Real.exp (-tailF (fun k => f k s) τ x)) *
      Real.exp (-x) := by
    intro x
    have ht : 0 ≤ tailF (fun k => f k s) τ x := by
      apply Finset.sum_nonneg
      intro k hk
      by_cases h : τ k < x <;> simp [h, hf0 k s]
    exact mul_nonneg (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht)))
      (Real.exp_pos _).le
  have hout : ∀ x : ℝ, x ∉ Set.Ioi L →
      (1 - Real.exp (-tailF (fun k => f k s) τ x)) * Real.exp (-x) = 0 := by
    intro x hx
    have hxle : x ≤ L := le_of_not_gt hx
    have ht : tailF (fun k => f k s) τ x = 0 := by
      unfold tailF
      apply Finset.sum_eq_zero
      intro k hk
      rw [if_neg]
      exact not_lt_of_ge (hxle.trans (hL k))
    simp [ht]
  unfold theoremCUpperHeightMeasure theoremCHeightMeasure
  rw [Measure.restrict_map WithTop.measurable_coe measurableSet_Ioi,
    WithTop.preimage_coe_Ioi, integral_map WithTop.measurable_coe.aemeasurable hqmap]
  change (∫ x : ℝ, q (s, ((x : ℝ) : WithTop ℝ))
    ∂(MeasureTheory.volume.withDensity (fun x : ℝ =>
      ENNReal.ofReal (Real.exp (-x)))).restrict (Set.Ioi L)) = _
  have hdensity : Measurable (fun x : ℝ => ENNReal.ofReal (Real.exp (-x))) :=
    (Real.measurable_exp.comp measurable_neg).ennreal_ofReal
  rw [setIntegral_withDensity_eq_setIntegral_toReal_smul hdensity
    (Filter.Eventually.of_forall fun x => ENNReal.ofReal_lt_top) _ measurableSet_Ioi]
  simp only [ENNReal.toReal_ofReal (Real.exp_pos _).le, q, markedTailTest,
    tailFWithTop_coe, smul_eq_mul]
  calc
    (∫ x in Set.Ioi L, Real.exp (-x) *
        (1 - Real.exp (-tailF (fun k => f k s) τ x))) =
        ∫ x in Set.Ioi L, (1 - Real.exp (-tailF (fun k => f k s) τ x)) *
          Real.exp (-x) := by
      apply integral_congr_ae
      filter_upwards [] with x
      ring
    _ = ∫ x, (1 - Real.exp (-tailF (fun k => f k s) τ x)) * Real.exp (-x) :=
      (integral_restrict_eq_of_nonneg_of_eq_zero_outside MeasureTheory.volume
        measurableSet_Ioi hrealq hq0 hout).symm
    _ = laplaceInner f τ s := rfl

/-- The finite upper intensity exponent is the profile integral times `κ`. -/
lemma integral_theoremCIntensityAbove_markedTailTest
    {δ β : Type*} [Fintype δ] [DecidableEq δ] [MeasurableSpace β]
    [TopologicalSpace β] [BorelSpace β]
    (κ : ℝ≥0) (ν : Measure β) [IsFiniteMeasure ν] (L : ℝ)
    (f : δ → β → ℝ) (τ : δ → ℝ)
    (hfm : ∀ k, Measurable (f k)) (hf0 : ∀ k s, 0 ≤ f k s)
    (hL : ∀ k, L ≤ τ k) :
    (∫ z, (1 - Real.exp (-markedTailTest f τ z)) ∂theoremCIntensityAbove κ ν L) =
      (κ : ℝ) * ∫ s, laplaceInner f τ s ∂ν := by
  let q : β × WithTop ℝ → ℝ := fun z => 1 - Real.exp (-markedTailTest f τ z)
  have hFm : Measurable (markedTailTest f τ) :=
    measurable_markedTailTest_of_measurable f τ hfm
  have hq : Measurable q := measurable_const.sub (Real.measurable_exp.comp hFm.neg)
  have hq0 : ∀ z, 0 ≤ q z := by
    intro z
    have ht := markedTailTest_nonneg f τ hf0 z
    exact sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht))
  have hq1 : ∀ z, q z ≤ 1 := by
    intro z
    dsimp [q]
    linarith [Real.exp_pos (-markedTailTest f τ z)]
  have hprod : Integrable q (ν.prod (theoremCUpperHeightMeasure L)) := by
    apply Integrable.of_bound hq.aestronglyMeasurable 1
    filter_upwards [] with z
    rw [Real.norm_eq_abs, abs_of_nonneg (hq0 z)]
    exact hq1 z
  unfold theoremCIntensityAbove
  rw [integral_smul_measure
    (fun z => 1 - Real.exp (-markedTailTest f τ z)) (κ : ℝ≥0∞),
    MeasureTheory.integral_prod _ hprod]
  simp only [smul_eq_mul]
  apply congrArg (fun t : ℝ => (κ : ℝ) * t)
  apply integral_congr_ae
  filter_upwards [] with s
  exact integral_theoremCUpperHeightMeasure_markedTailTest L f τ hfm hf0 hL s

/-- Full-intensity form of the same exponent, using compact tail support below
all thresholds. -/
lemma integral_theoremCIntensity_markedTailTest
    {δ β : Type*} [Fintype δ] [DecidableEq δ] [MeasurableSpace β]
    [TopologicalSpace β] [BorelSpace β]
    (κ : ℝ≥0) (ν : Measure β) [IsFiniteMeasure ν] (L : ℝ)
    (f : δ → β → ℝ) (τ : δ → ℝ)
    (hfm : ∀ k, Measurable (f k)) (hf0 : ∀ k s, 0 ≤ f k s)
    (hL : ∀ k, L ≤ τ k) :
    (∫ z, (1 - Real.exp (-markedTailTest f τ z)) ∂theoremCIntensity κ ν) =
      (κ : ℝ) * ∫ s, laplaceInner f τ s ∂ν := by
  let q : β × WithTop ℝ → ℝ := fun z => 1 - Real.exp (-markedTailTest f τ z)
  have hFm : Measurable (markedTailTest f τ) :=
    measurable_markedTailTest_of_measurable f τ hfm
  have hq : Measurable q := measurable_const.sub (Real.measurable_exp.comp hFm.neg)
  have hq0 : ∀ z, 0 ≤ q z := by
    intro z
    have ht := markedTailTest_nonneg f τ hf0 z
    exact sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht))
  have hzero : ∀ z, z.2 ≤ (L : WithTop ℝ) → q z = 0 := by
    rintro ⟨s, x⟩ hx
    have ht : markedTailTest f τ (s, x) = 0 := by
      induction x using WithTop.recTopCoe with
      | top => simp at hx
      | coe x =>
          change tailF (fun k => f k s) τ x = 0
          unfold tailF
          apply Finset.sum_eq_zero
          intro k hk
          rw [if_neg]
          apply not_lt_of_ge
          exact (WithTop.coe_le_coe.mp hx).trans (hL k)
    simp [q, ht]
  rw [integral_theoremCIntensity_eq_above κ ν L hq hq0 hzero]
  exact integral_theoremCIntensityAbove_markedTailTest κ ν L f τ hfm hf0 hL

#print axioms Berw.measurable_markedTailTest_of_measurable
#print axioms Berw.integral_theoremCUpperHeightMeasure_markedTailTest
#print axioms Berw.integral_theoremCIntensityAbove_markedTailTest
#print axioms Berw.integral_theoremCIntensity_markedTailTest

end Berw
