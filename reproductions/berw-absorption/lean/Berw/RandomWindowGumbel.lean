import Berw.RandomWindowMixing
import Mathlib.Probability.CDF

/-!
# The explicit Gumbel law in the random-window corollary

This file identifies the exponential appearing in `RandomWindowMixing` as the
CDF of an actual probability law.  No absorption approximation is assumed.
-/

namespace Berw

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators Topology BoundedContinuousFunction

/-- The standard Gumbel distribution function, bundled as a Stieltjes
function. -/
noncomputable def standardGumbelCDF : StieltjesFunction ℝ where
  toFun x := Real.exp (-Real.exp (-x))
  mono' := by
    intro x y hxy
    apply Real.exp_monotone
    apply neg_le_neg
    apply Real.exp_monotone
    exact neg_le_neg hxy
  right_continuous' x := by
    exact (by fun_prop : Continuous (fun y : ℝ => Real.exp (-Real.exp (-y)))).continuousAt.continuousWithinAt

lemma standardGumbelCDF_apply (x : ℝ) :
    standardGumbelCDF x = Real.exp (-Real.exp (-x)) := rfl

lemma tendsto_standardGumbelCDF_atBot :
    Tendsto standardGumbelCDF atBot (𝓝 0) := by
  have h₁ : Tendsto (fun x : ℝ => -x) atBot atTop := tendsto_neg_atBot_atTop
  have h₂ : Tendsto (fun x : ℝ => Real.exp (-x)) atBot atTop :=
    Real.tendsto_exp_atTop.comp h₁
  have h₃ : Tendsto (fun x : ℝ => -Real.exp (-x)) atBot atBot :=
    tendsto_neg_atTop_atBot.comp h₂
  exact Real.tendsto_exp_atBot.comp h₃

lemma tendsto_standardGumbelCDF_atTop :
    Tendsto standardGumbelCDF atTop (𝓝 1) := by
  have h₁ : Tendsto (fun x : ℝ => Real.exp (-x)) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero
  have h₂ : Tendsto (fun x : ℝ => -Real.exp (-x)) atTop (𝓝 0) := by
    simpa using h₁.neg
  exact Real.tendsto_exp_nhds_zero_nhds_one.comp h₂

/-- The actual standard Gumbel probability measure on `ℝ`. -/
noncomputable def standardGumbelMeasure : Measure ℝ := standardGumbelCDF.measure

instance : IsProbabilityMeasure standardGumbelMeasure :=
  standardGumbelCDF.isProbabilityMeasure
    tendsto_standardGumbelCDF_atBot tendsto_standardGumbelCDF_atTop

lemma cdf_standardGumbelMeasure :
    cdf standardGumbelMeasure = standardGumbelCDF :=
  cdf_measure_stieltjesFunction standardGumbelCDF
    tendsto_standardGumbelCDF_atBot tendsto_standardGumbelCDF_atTop

lemma standardGumbelMeasure_real_Iic (x : ℝ) :
    standardGumbelMeasure.real (Set.Iic x) = Real.exp (-Real.exp (-x)) := by
  rw [← cdf_eq_real, cdf_standardGumbelMeasure]
  rfl

/-- Adding `log c` to a standard Gumbel variable multiplies its decay rate by
`c`.  This is the pointwise identity behind the random shift in Corollary 2.1. -/
lemma standardGumbelMeasure_add_log_real_Iic {c : ℝ} (hc : 0 < c) (x : ℝ) :
    (standardGumbelMeasure.map (fun g => g + Real.log c)).real (Set.Iic x) =
      Real.exp (-(c * Real.exp (-x))) := by
  have hpre : (fun g : ℝ => g + Real.log c) ⁻¹' Set.Iic x =
      Set.Iic (x - Real.log c) := by
    ext g
    simp only [Set.mem_preimage, Set.mem_Iic]
    constructor <;> intro h <;> linarith
  rw [map_measureReal_apply (by fun_prop) measurableSet_Iic, hpre,
    standardGumbelMeasure_real_Iic]
  congr 2
  rw [show -(x - Real.log c) = Real.log c + -x by ring,
    Real.exp_add, Real.exp_log hc]

/-- The shifted Gumbel coordinate in the limiting random-window law. -/
noncomputable def randomWindowShift (kappa w g : ℝ) : ℝ :=
  g + Real.log (kappa * w)

lemma standardGumbelMeasure_randomWindowShift_real_Iic
    {kappa w : ℝ} (hkw : 0 < kappa * w) (x : ℝ) :
    (standardGumbelMeasure.map (randomWindowShift kappa w)).real (Set.Iic x) =
      Real.exp (-(kappa * w * Real.exp (-x))) := by
  exact standardGumbelMeasure_add_log_real_Iic hkw x

variable {Ω : Type*} [MeasurableSpace Ω]

/-- On a product space carrying the initial-window ratio and an independent
standard Gumbel variable, this is the absorption event at level `x`. -/
noncomputable def randomWindowAbsorptionEvent (W : Ω → ℝ) (kappa x : ℝ) :
    Set (Ω × ℝ) :=
  (fun z => randomWindowShift kappa (W z.1) z.2) ⁻¹' Set.Iic x

lemma measurableSet_randomWindowAbsorptionEvent {W : Ω → ℝ}
    (hW : Measurable W) (kappa x : ℝ) :
    MeasurableSet (randomWindowAbsorptionEvent W kappa x) := by
  have hWfst : Measurable (fun z : Ω × ℝ => W z.1) := hW.comp measurable_fst
  have hshift : Measurable (fun z : Ω × ℝ => randomWindowShift kappa (W z.1) z.2) := by
    exact measurable_snd.add
      (Real.measurable_log.comp (measurable_const.mul hWfst))
  exact hshift measurableSet_Iic

/-- **Exact joint CDF-test formula for Corollary 2.1.**  If `G` is the second
coordinate of `μ.prod standardGumbelMeasure`, the expectation of a bounded
measurable `f(W)` times the indicator of `G + log(κW) ≤ x` is exactly
`E[f(W) exp(-κW exp(-x))]`. -/
lemma integral_randomWindowAbsorptionEvent_test
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (W : Ω → ℝ) (hW : Measurable W) (f : ℝ → ℝ) (hf : Measurable f)
    (F kappa x : ℝ) (hF : 0 ≤ F) (hf_bound : ∀ r, |f r| ≤ F)
    (hpos : ∀ᵐ ω ∂μ, 0 < kappa * W ω) :
    (∫ z : Ω × ℝ, f (W z.1) *
        (randomWindowAbsorptionEvent W kappa x).indicator (fun _ => (1 : ℝ)) z
        ∂(μ.prod standardGumbelMeasure)) =
      ∫ ω, f (W ω) * Real.exp (-(kappa * W ω * Real.exp (-x))) ∂μ := by
  let E := randomWindowAbsorptionEvent W kappa x
  let H : Ω × ℝ → ℝ := fun z => f (W z.1) * E.indicator (fun _ => (1 : ℝ)) z
  have hWfst : Measurable (fun z : Ω × ℝ => W z.1) := hW.comp measurable_fst
  have hE : MeasurableSet E := measurableSet_randomWindowAbsorptionEvent hW kappa x
  have hHmeas : Measurable H :=
    (hf.comp hWfst).mul (measurable_const.indicator hE)
  have hH : Integrable H (μ.prod standardGumbelMeasure) := by
    apply Integrable.of_bound hHmeas.aestronglyMeasurable F
    filter_upwards with z
    change ‖f (W z.1) * E.indicator (fun _ => (1 : ℝ)) z‖ ≤ F
    rw [Real.norm_eq_abs]
    by_cases hz : z ∈ E
    · simpa [Set.indicator_of_mem hz] using hf_bound (W z.1)
    · simp [Set.indicator_of_notMem hz, hF]
  change (∫ z, H z ∂(μ.prod standardGumbelMeasure)) = _
  rw [integral_prod H hH]
  apply integral_congr_ae
  filter_upwards [hpos] with ω hωpos
  change (∫ g : ℝ, f (W ω) *
      ((randomWindowShift kappa (W ω)) ⁻¹' Set.Iic x).indicator
        (fun _ => (1 : ℝ)) g ∂standardGumbelMeasure) = _
  have hsec : MeasurableSet ((randomWindowShift kappa (W ω)) ⁻¹' Set.Iic x) := by
    have hm : Measurable (randomWindowShift kappa (W ω)) := by
      unfold randomWindowShift
      fun_prop
    exact hm measurableSet_Iic
  rw [integral_const_mul, integral_indicator_const (1 : ℝ) hsec]
  simp only [smul_eq_mul, mul_one]
  congr 1
  rw [← map_measureReal_apply (by unfold randomWindowShift; fun_prop) measurableSet_Iic,
    standardGumbelMeasure_randomWindowShift_real_Iic hωpos x]

/-- The joint limiting pair `(W, G + log(κW))`, realized on the product of
the law of `W` with the explicit standard Gumbel law. -/
noncomputable def randomWindowLimitPair (W : Ω → ℝ) (kappa : ℝ) :
    Ω × ℝ → ℝ × ℝ :=
  fun z => (W z.1, randomWindowShift kappa (W z.1) z.2)

lemma measurable_randomWindowLimitPair {W : Ω → ℝ} (hW : Measurable W)
    (kappa : ℝ) : Measurable (randomWindowLimitPair W kappa) := by
  have hWfst : Measurable (fun z : Ω × ℝ => W z.1) := hW.comp measurable_fst
  apply hWfst.prodMk
  exact measurable_snd.add
    (Real.measurable_log.comp (measurable_const.mul hWfst))

/-- **Exact joint rectangle law.**  For every measurable `s ⊆ ℝ`,
`P(W ∈ s, G + log(κW) ≤ x)` is the displayed mixed-Gumbel integral over
`W⁻¹(s)`.  In particular, the target in `tendsto_randomWindow_gumbel_cdf_tests`
is a genuine CDF expectation, not merely a formal exponential. -/
lemma randomWindowLimitPair_real_prod_Iic
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (W : Ω → ℝ) (hW : Measurable W) (kappa x : ℝ)
    (s : Set ℝ) (hs : MeasurableSet s) (hpos : ∀ᵐ ω ∂μ, 0 < kappa * W ω) :
    ((μ.prod standardGumbelMeasure).map (randomWindowLimitPair W kappa)).real
        (s ×ˢ Set.Iic x) =
      ∫ ω in W ⁻¹' s, Real.exp (-(kappa * W ω * Real.exp (-x))) ∂μ := by
  let f : ℝ → ℝ := s.indicator (fun _ => (1 : ℝ))
  have hf : Measurable f := measurable_const.indicator hs
  have hf_bound : ∀ r, |f r| ≤ (1 : ℝ) := by
    intro r
    by_cases hr : r ∈ s <;> simp [f, hr]
  have h := integral_randomWindowAbsorptionEvent_test μ W hW f hf
    1 kappa x zero_le_one hf_bound hpos
  let E := randomWindowAbsorptionEvent W kappa x
  have hpair : MeasurableSet ((randomWindowLimitPair W kappa) ⁻¹' (s ×ˢ Set.Iic x)) :=
    measurable_randomWindowLimitPair hW kappa (hs.prod measurableSet_Iic)
  have hfun : (fun z : Ω × ℝ => f (W z.1) *
      (randomWindowAbsorptionEvent W kappa x).indicator (fun _ => (1 : ℝ)) z) =
      ((randomWindowLimitPair W kappa) ⁻¹' (s ×ˢ Set.Iic x)).indicator
        (fun _ => (1 : ℝ)) := by
    funext z
    by_cases hWs : W z.1 ∈ s <;>
      by_cases hz : randomWindowShift kappa (W z.1) z.2 ≤ x <;>
      simp [f, randomWindowLimitPair, randomWindowAbsorptionEvent, hWs, hz]
  rw [hfun, integral_indicator_const (1 : ℝ) hpair] at h
  simp only [smul_eq_mul, mul_one] at h
  rw [← map_measureReal_apply (measurable_randomWindowLimitPair hW kappa)
      (hs.prod measurableSet_Iic)] at h
  have hright : (fun ω => f (W ω) * Real.exp (-(kappa * W ω * Real.exp (-x)))) =
      (W ⁻¹' s).indicator
        (fun ω => Real.exp (-(kappa * W ω * Real.exp (-x)))) := by
    funext ω
    by_cases hω : W ω ∈ s <;> simp [f, hω]
  rw [hright, integral_indicator (hW hs)] at h
  exact h

/-- The mixed absorption CDF itself, obtained from the joint rectangle law by
taking the first coordinate unrestricted. -/
lemma randomWindowLimitPair_real_univ_prod_Iic
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (W : Ω → ℝ) (hW : Measurable W) (kappa x : ℝ)
    (hpos : ∀ᵐ ω ∂μ, 0 < kappa * W ω) :
    ((μ.prod standardGumbelMeasure).map (randomWindowLimitPair W kappa)).real
        (Set.univ ×ˢ Set.Iic x) =
      ∫ ω, Real.exp (-(kappa * W ω * Real.exp (-x))) ∂μ := by
  simpa using randomWindowLimitPair_real_prod_Iic μ W hW kappa x Set.univ
    MeasurableSet.univ hpos

/-- The cutoff-mixing limit with its limit expressed as an actual CDF test of
`randomWindowLimitPair`.  The hypothesis `hcdf` is the same deterministic
zero-family approximation used by `tendsto_randomWindow_gumbel_cdf_tests`;
this theorem does not assert or discharge that Theorem-B input. -/
lemma tendsto_randomWindowLimitPair_cdf_tests
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (μ : Measure Ω) (ν : Measure Ω') [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (R : ℕ → Ω → ℝ) (W : Ω' → ℝ)
    (C : ℕ → Ω → ℝ) (err : ℕ → ℝ) (f : ℝ → ℝ) (hf : Continuous f)
    (F kappa x : ℝ) (hF : 0 ≤ F) (hkappa : 0 ≤ kappa)
    (hf_bound : ∀ r, |f r| ≤ F)
    (hRW : TendstoInDistribution R atTop W (fun _ => μ) ν)
    (hR : ∀ n, Measurable (R n)) (hW : Measurable W)
    (hC : ∀ n, AEStronglyMeasurable (C n) μ)
    (hR0 : ∀ n ω, 0 ≤ R n ω) (hW0 : ∀ ω, 0 ≤ W ω)
    (hpos : ∀ᵐ ω ∂ν, 0 < kappa * W ω)
    (hC0 : ∀ n ω, 0 ≤ C n ω) (hC1 : ∀ n ω, C n ω ≤ 1)
    (herr0 : ∀ n, 0 ≤ err n) (herr : Tendsto err atTop (𝓝 0))
    (hcdf : ∀ M n ω, R n ω ≤ M →
      |C n ω - Real.exp (-(kappa * R n ω * Real.exp (-x)))| ≤ err n) :
    Tendsto (fun n => ∫ ω, f (R n ω) * C n ω ∂μ) atTop
      (𝓝 (∫ z : Ω' × ℝ, f (W z.1) *
        (randomWindowAbsorptionEvent W kappa x).indicator (fun _ => (1 : ℝ)) z
        ∂(ν.prod standardGumbelMeasure))) := by
  rw [integral_randomWindowAbsorptionEvent_test ν W hW f hf.measurable
    F kappa x hF hf_bound hpos]
  exact tendsto_randomWindow_gumbel_cdf_tests μ ν R W C err f hf F kappa x
    hF hkappa hf_bound hRW hR hC hR0 hW0 hC0 hC1 herr0 herr hcdf

end Berw
