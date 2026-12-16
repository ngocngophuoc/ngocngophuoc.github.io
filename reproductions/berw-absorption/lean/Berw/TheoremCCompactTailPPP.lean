import Berw.GlobalMarkedPPP
import Berw.TheoremCCompactLimit

/-!
# Compact finite-tail transforms of the actual Theorem C Poisson laws

This module contains only the specialization/transport layer.  The evaluation
of the full height intensity against `laplaceInner` is kept as a separate
hypothesis in the final bridge theorem.
-/

namespace Berw

open scoped BigOperators ENNReal NNReal Topology
open MeasureTheory ProbabilityTheory Set Filter

set_option autoImplicit false
set_option maxHeartbeats 800000

/-- A marked tail test is measurable when its position coefficients are
measurable.  No continuity is assumed at strict height thresholds. -/
lemma measurable_markedTailTest_for_ppp {δ β : Type*} [Fintype δ]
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

/-- Below every threshold, a marked tail test vanishes, including its strict
indicator at the threshold itself. -/
lemma markedTailTest_eq_zero_of_le_for_ppp {δ β : Type*} [Fintype δ]
    [DecidableEq δ] (f : δ → β → ℝ) (τ : δ → ℝ) (L : ℝ)
    (hL : ∀ k, L ≤ τ k) (z : β × WithTop ℝ) (hz : z.2 ≤ (L : WithTop ℝ)) :
    markedTailTest f τ z = 0 := by
  rcases z with ⟨s, x⟩
  induction x using WithTop.recTopCoe with
  | top => simp at hz
  | coe x =>
    change tailF (fun k => f k s) τ x = 0
    unfold tailF
    apply Finset.sum_eq_zero
    intro k hk
    rw [if_neg]
    exact not_lt_of_ge ((WithTop.coe_le_coe.mp hz).trans (hL k))

/-- On a compact positioning space, every finite tail family with a common
lower threshold has compact support in position-height space. -/
lemma hasCompactSupport_markedTailTest_for_ppp {δ β : Type*} [Fintype δ]
    [DecidableEq δ] [TopologicalSpace β] [CompactSpace β]
    (f : δ → β → ℝ) (τ : δ → ℝ) (L : ℝ) (hL : ∀ k, L ≤ τ k) :
    HasCompactSupport (markedTailTest f τ) := by
  apply HasCompactSupport.intro' (isCompact_univ.prod (isCompact_withTop_Ici L))
    (isClosed_univ.prod isClosed_Ici)
  intro z hz
  apply markedTailTest_eq_zero_of_le_for_ppp f τ L hL z
  by_contra h
  exact hz ⟨Set.mem_univ _, (lt_of_not_ge h).le⟩

/-- The full global Poisson transform specializes to an arbitrary measurable
nonnegative finite marked-tail test. -/
theorem integral_theoremCGlobalPointProcess_markedTailTest_for_ppp
    {δ β : Type*} [Fintype δ] [DecidableEq δ]
    [TopologicalSpace β] [CompactSpace β]
    [MeasurableSpace β] [MeasurableSingletonClass β] [Inhabited β]
    (κ : ℝ≥0) (ν : Measure β) [IsFiniteMeasure ν] (L : ℝ)
    (f : δ → β → ℝ) (τ : δ → ℝ)
    (hfm : ∀ k, Measurable (f k)) (hf0 : ∀ k s, 0 ≤ f k s)
    (hL : ∀ k, L ≤ τ k) :
    (∫ ξ, finitePPPLaplaceIntegrand (markedTailTest f τ) ξ
      ∂theoremCGlobalPointProcess κ ν) =
      Real.exp (-(∫ z, 1 - Real.exp (-markedTailTest f τ z)
        ∂theoremCIntensity κ ν)) := by
  exact integral_theoremCGlobalPointProcess_exp_neg κ ν
    (hasCompactSupport_markedTailTest_for_ppp f τ L hL)
    (measurable_markedTailTest_for_ppp f τ hfm)
    (markedTailTest_nonneg f τ hf0)

/-- A globally measurable nonnegative integral of a test against a counting
measure.  On finite configurations this is the ordinary real integral. -/
noncomputable def markedTailLintegralPPP {P : Type*} [MeasurableSpace P]
    (f : P → ℝ) (ξ : Measure P) : ℝ :=
  (∫⁻ z, ENNReal.ofReal (f z) ∂ξ).toReal

lemma measurable_markedTailLintegralPPP {P : Type*} [MeasurableSpace P]
    {f : P → ℝ} (hf : Measurable f) : Measurable (markedTailLintegralPPP f) := by
  exact (Measure.measurable_lintegral hf.ennreal_ofReal).ennreal_toReal

lemma markedTailLintegralPPP_configuration {P : Type*} [MeasurableSpace P]
    [MeasurableSingletonClass P] (g : P → ℝ) (hg : ∀ x, 0 ≤ g x)
    (ω : ℕ × (ℕ → P)) :
    markedTailLintegralPPP g (finitePPPConfiguration ω) =
      ∑ i ∈ Finset.range ω.1, g (ω.2 i) := by
  unfold markedTailLintegralPPP
  rw [lintegral_finitePPPConfiguration, ENNReal.toReal_sum]
  · apply Finset.sum_congr rfl
    intro i hi
    exact ENNReal.toReal_ofReal (hg _)
  · intro i hi
    exact ENNReal.ofReal_ne_top

lemma markedTailLintegralPPP_initial {P : Type*} [MeasurableSpace P]
    [MeasurableSingletonClass P] [Inhabited P] (g : P → ℝ) (N : ℕ)
    (ω : ℕ → (ℕ × (ℕ → P))) :
    markedTailLintegralPPP g (sigmaFinitePPPInitialConfiguration N ω) =
      ∑ n ∈ Finset.range N,
        markedTailLintegralPPP g (finitePPPConfiguration (ω n)) := by
  have hfin (n : ℕ) :
      (∫⁻ z, ENNReal.ofReal (g z) ∂finitePPPConfiguration (ω n)) ≠ ∞ := by
    rw [lintegral_finitePPPConfiguration]
    exact ENNReal.sum_ne_top.mpr fun i _ => ENNReal.ofReal_ne_top
  unfold markedTailLintegralPPP sigmaFinitePPPInitialConfiguration
  rw [lintegral_finsetSum_measure, ENNReal.toReal_sum (fun n _ => hfin n)]

/-- Joint tail sums on one finite canonical configuration. -/
lemma sum_markedTailLintegralPPP_configuration
    {α δ β : Type*} [Fintype α] [DecidableEq α] [Fintype δ] [DecidableEq δ]
    [MeasurableSpace β] [MeasurableSingletonClass β]
    (u : α → ℝ) (f : α → δ → β → ℝ) (τ : δ → ℝ)
    (hu : ∀ r, 0 ≤ u r) (hf : ∀ r k s, 0 ≤ f r k s)
    (ω : ℕ × (ℕ → β × WithTop ℝ)) :
    (∑ r, u r * markedTailLintegralPPP (markedTailTest (f r) τ)
      (finitePPPConfiguration ω)) =
    markedTailLintegralPPP
      (markedTailTest (combinedTailCoefficients u f) (combinedTailThresholds τ))
      (finitePPPConfiguration ω) := by
  have hlin (r : α) :
      markedTailLintegralPPP (markedTailTest (f r) τ) (finitePPPConfiguration ω) =
        ∑ i ∈ Finset.range ω.1, markedTailTest (f r) τ (ω.2 i) :=
    markedTailLintegralPPP_configuration (markedTailTest (f r) τ)
      (fun z => markedTailTest_nonneg (f r) τ (hf r) z) ω
  have hF0 : ∀ z, 0 ≤ markedTailTest
      (combinedTailCoefficients u f) (combinedTailThresholds τ) z :=
    markedTailTest_nonneg _ _ (fun q s => mul_nonneg (hu q.1) (hf q.1 q.2 s))
  have hcombined : markedTailLintegralPPP
      (markedTailTest (combinedTailCoefficients u f) (combinedTailThresholds τ))
      (finitePPPConfiguration ω) =
      ∑ i ∈ Finset.range ω.1,
        markedTailTest (combinedTailCoefficients u f) (combinedTailThresholds τ) (ω.2 i) :=
    markedTailLintegralPPP_configuration
      (markedTailTest (combinedTailCoefficients u f) (combinedTailThresholds τ)) hF0 ω
  rw [hcombined]
  simp_rw [hlin, markedTailTest_combined, Finset.mul_sum]
  rw [Finset.sum_comm]

/-- The same joint identity for every finite initial superposition. -/
lemma sum_markedTailLintegralPPP_initial
    {α δ β : Type*} [Fintype α] [DecidableEq α] [Fintype δ] [DecidableEq δ]
    [MeasurableSpace β] [MeasurableSingletonClass β] [Inhabited β]
    (u : α → ℝ) (f : α → δ → β → ℝ) (τ : δ → ℝ)
    (hu : ∀ r, 0 ≤ u r) (hf : ∀ r k s, 0 ≤ f r k s) (N : ℕ)
    (ω : ℕ → (ℕ × (ℕ → β × WithTop ℝ))) :
    (∑ r, u r * markedTailLintegralPPP (markedTailTest (f r) τ)
      (sigmaFinitePPPInitialConfiguration N ω)) =
    markedTailLintegralPPP
      (markedTailTest (combinedTailCoefficients u f) (combinedTailThresholds τ))
      (sigmaFinitePPPInitialConfiguration N ω) := by
  simp_rw [markedTailLintegralPPP_initial]
  calc
    (∑ r, u r * ∑ n ∈ Finset.range N,
        markedTailLintegralPPP (markedTailTest (f r) τ)
          (finitePPPConfiguration (ω n))) =
        ∑ n ∈ Finset.range N, ∑ r, u r *
          markedTailLintegralPPP (markedTailTest (f r) τ)
            (finitePPPConfiguration (ω n)) := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
    _ = ∑ n ∈ Finset.range N, markedTailLintegralPPP
        (markedTailTest (combinedTailCoefficients u f) (combinedTailThresholds τ))
        (finitePPPConfiguration (ω n)) := by
      apply Finset.sum_congr rfl
      intro n hn
      exact sum_markedTailLintegralPPP_configuration u f τ hu hf (ω n)

/-- The combined Laplace integrand is exactly the joint exponential of the
individual nonnegative tail variables on every finite initial configuration. -/
lemma finitePPPLaplaceIntegrand_combined_initial
    {α δ β : Type*} [Fintype α] [DecidableEq α] [Fintype δ] [DecidableEq δ]
    [MeasurableSpace β] [MeasurableSingletonClass β] [Inhabited β]
    [TopologicalSpace β] [BorelSpace β]
    (u : α → ℝ) (f : α → δ → β → ℝ) (τ : δ → ℝ)
    (hu : ∀ r, 0 ≤ u r) (hf : ∀ r k s, 0 ≤ f r k s)
    (hfm : ∀ r k, Measurable (f r k)) (N : ℕ)
    (ω : ℕ → (ℕ × (ℕ → β × WithTop ℝ))) :
    finitePPPLaplaceIntegrand
      (markedTailTest (combinedTailCoefficients u f) (combinedTailThresholds τ))
      (sigmaFinitePPPInitialConfiguration N ω) =
    Real.exp (-∑ r, u r * markedTailLintegralPPP (markedTailTest (f r) τ)
      (sigmaFinitePPPInitialConfiguration N ω)) := by
  let F := combinedTailCoefficients u f
  let T : α × δ → ℝ := combinedTailThresholds τ
  have hF0 : ∀ z, 0 ≤ markedTailTest F T z :=
    markedTailTest_nonneg F T (fun q s => mul_nonneg (hu q.1) (hf q.1 q.2 s))
  have hFm : Measurable (markedTailTest F T) := by
    apply measurable_markedTailTest_for_ppp
    intro q
    exact measurable_const.mul (hfm q.1 q.2)
  rw [← finitePPPLaplaceEnvelope_eq hFm hF0]
  unfold finitePPPLaplaceEnvelope
  change Real.exp (-markedTailLintegralPPP (markedTailTest F T)
    (sigmaFinitePPPInitialConfiguration N ω)) = _
  rw [← sum_markedTailLintegralPPP_initial u f τ hu hf N ω]

/-- Exact joint transform for the explicit finite initial-superposition law. -/
theorem integral_sigmaFinitePPPInitialLaw_exp_markedTailLintegralPPP_sum
    {α δ β : Type*} [Fintype α] [DecidableEq α] [Fintype δ] [DecidableEq δ]
    [MeasurableSpace β] [MeasurableSingletonClass β] [Inhabited β]
    [TopologicalSpace β] [BorelSpace β]
    (μ : ℕ → Measure (β × WithTop ℝ)) [∀ n, IsFiniteMeasure (μ n)]
    (u : α → ℝ) (f : α → δ → β → ℝ) (τ : δ → ℝ)
    (hu : ∀ r, 0 ≤ u r) (hf : ∀ r k s, 0 ≤ f r k s)
    (hfm : ∀ r k, Measurable (f r k)) (N : ℕ) :
    (∫ ξ, Real.exp (-∑ r, u r * markedTailLintegralPPP (markedTailTest (f r) τ) ξ)
      ∂sigmaFinitePPPInitialLaw μ N) =
      Real.exp (-∫ z, 1 - Real.exp (-markedTailTest
        (combinedTailCoefficients u f) (combinedTailThresholds τ) z)
        ∂∑ n ∈ Finset.range N, μ n) := by
  let F := combinedTailCoefficients u f
  let T : α × δ → ℝ := combinedTailThresholds τ
  have hF0 : ∀ z, 0 ≤ markedTailTest F T z :=
    markedTailTest_nonneg F T (fun q s => mul_nonneg (hu q.1) (hf q.1 q.2 s))
  have hFm : Measurable (markedTailTest F T) := by
    apply measurable_markedTailTest_for_ppp
    intro q
    exact measurable_const.mul (hfm q.1 q.2)
  have hsum : Measurable (fun ξ : Measure (β × WithTop ℝ) =>
      ∑ r, u r * markedTailLintegralPPP (markedTailTest (f r) τ) ξ) := by
    apply Finset.measurable_sum
    intro r hr
    exact measurable_const.mul (measurable_markedTailLintegralPPP
      (measurable_markedTailTest_for_ppp (f r) τ (hfm r)))
  have hleft : AEStronglyMeasurable
      (fun ξ : Measure (β × WithTop ℝ) =>
        Real.exp (-∑ r, u r * markedTailLintegralPPP (markedTailTest (f r) τ) ξ))
      (sigmaFinitePPPInitialLaw μ N) :=
    (Real.measurable_exp.comp hsum.neg).aestronglyMeasurable
  have hright : AEStronglyMeasurable (finitePPPLaplaceIntegrand (markedTailTest F T))
      (sigmaFinitePPPInitialLaw μ N) := by
    have heq : finitePPPLaplaceIntegrand (markedTailTest F T) =
        finitePPPLaplaceEnvelope (markedTailTest F T) := by
      funext ξ
      exact (finitePPPLaplaceEnvelope_eq hFm hF0 ξ).symm
    rw [heq]
    exact (measurable_finitePPPLaplaceEnvelope hFm).aestronglyMeasurable
  calc
    (∫ ξ, Real.exp (-∑ r, u r * markedTailLintegralPPP (markedTailTest (f r) τ) ξ)
        ∂sigmaFinitePPPInitialLaw μ N) =
        ∫ ω, Real.exp (-∑ r, u r * markedTailLintegralPPP (markedTailTest (f r) τ)
          (sigmaFinitePPPInitialConfiguration N ω)) ∂sigmaFinitePPPBaseMeasure μ := by
      rw [sigmaFinitePPPInitialLaw, integral_map
        (measurable_sigmaFinitePPPInitialConfiguration N).aemeasurable hleft]
    _ = ∫ ω, finitePPPLaplaceIntegrand (markedTailTest F T)
          (sigmaFinitePPPInitialConfiguration N ω) ∂sigmaFinitePPPBaseMeasure μ := by
      apply integral_congr_ae
      filter_upwards [] with ω
      exact (finitePPPLaplaceIntegrand_combined_initial u f τ hu hf hfm N ω).symm
    _ = ∫ ξ, finitePPPLaplaceIntegrand (markedTailTest F T) ξ
          ∂sigmaFinitePPPInitialLaw μ N := by
      rw [sigmaFinitePPPInitialLaw, integral_map
        (measurable_sigmaFinitePPPInitialConfiguration N).aemeasurable hright]
    _ = _ := integral_sigmaFinitePPPInitialLaw_exp_neg μ hFm hF0 N

/-- The integer projective restriction of the actual global law has the exact
joint transform of its compact-tail variables. -/
theorem integral_map_restrict_theoremCGlobalPointProcess_integer_joint_tail
    {α δ β : Type*} [Fintype α] [DecidableEq α] [Fintype δ] [DecidableEq δ]
    [MeasurableSpace β] [MeasurableSingletonClass β] [Inhabited β]
    [TopologicalSpace β] [BorelSpace β]
    (κ : ℝ≥0) (ν : Measure β) [IsFiniteMeasure ν] (K : ℕ)
    (u : α → ℝ) (f : α → δ → β → ℝ) (τ : δ → ℝ)
    (hu : ∀ r, 0 ≤ u r) (hf : ∀ r k s, 0 ≤ f r k s)
    (hfm : ∀ r k, Measurable (f r k)) :
    (∫ ξ, Real.exp (-∑ r, u r * markedTailLintegralPPP (markedTailTest (f r) τ) ξ)
      ∂Measure.map (fun ξ => ξ.restrict (theoremCIntegerUpperRegion K))
        (theoremCGlobalPointProcess κ ν)) =
      Real.exp (-∫ z, 1 - Real.exp (-markedTailTest
        (combinedTailCoefficients u f) (combinedTailThresholds τ) z)
        ∂theoremCIntensityAbove κ ν (-(K : ℝ))) := by
  rw [map_restrict_theoremCGlobalPointProcess_integer,
    integral_sigmaFinitePPPInitialLaw_exp_markedTailLintegralPPP_sum
      (theoremCIntensitySlab κ ν) u f τ hu hf hfm (K + 1),
    sum_range_theoremCIntensitySlab_integer]

/-- Full-intensity form of the integer projective joint transform.  The only
external analytic input is the displayed height/intensity evaluation. -/
theorem integral_map_restrict_theoremCGlobalPointProcess_integer_joint_tail_full
    {α δ β : Type*} [Fintype α] [DecidableEq α] [Fintype δ] [DecidableEq δ]
    [MeasurableSpace β] [MeasurableSingletonClass β] [Inhabited β]
    [TopologicalSpace β] [BorelSpace β]
    (κ : ℝ≥0) (ν : Measure β) [IsFiniteMeasure ν] (K : ℕ) (L : ℝ)
    (u : α → ℝ) (f : α → δ → β → ℝ) (τ : δ → ℝ)
    (hu : ∀ r, 0 ≤ u r) (hf : ∀ r k s, 0 ≤ f r k s)
    (hfm : ∀ r k, Measurable (f r k)) (hL : ∀ k, L ≤ τ k)
    (hcut : -(K : ℝ) ≤ L)
    (hExponent :
      (∫ z, 1 - Real.exp (-markedTailTest
        (combinedTailCoefficients u f) (combinedTailThresholds τ) z)
        ∂theoremCIntensity κ ν) =
      (κ : ℝ) * ∫ s, laplaceInner
        (combinedTailCoefficients u f) (combinedTailThresholds τ) s ∂ν) :
    (∫ ξ, Real.exp (-∑ r, u r * markedTailLintegralPPP (markedTailTest (f r) τ) ξ)
      ∂Measure.map (fun ξ => ξ.restrict (theoremCIntegerUpperRegion K))
        (theoremCGlobalPointProcess κ ν)) =
      Real.exp (-((κ : ℝ) * ∫ s, laplaceInner
        (combinedTailCoefficients u f) (combinedTailThresholds τ) s ∂ν)) := by
  let F := combinedTailCoefficients u f
  let T : α × δ → ℝ := combinedTailThresholds τ
  have hF0 : ∀ z, 0 ≤ markedTailTest F T z :=
    markedTailTest_nonneg F T (fun q s => mul_nonneg (hu q.1) (hf q.1 q.2 s))
  have hFm : Measurable (markedTailTest F T) := by
    apply measurable_markedTailTest_for_ppp
    intro q
    exact measurable_const.mul (hfm q.1 q.2)
  have hq : Measurable (fun z => 1 - Real.exp (-markedTailTest F T z)) :=
    measurable_const.sub (Real.measurable_exp.comp hFm.neg)
  have hq0 : ∀ z, 0 ≤ 1 - Real.exp (-markedTailTest F T z) := by
    intro z
    exact sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hF0 z)))
  have hTL : ∀ q, L ≤ T q := fun q => hL q.2
  have hqout : ∀ z, z.2 ≤ ((-(K : ℝ) : ℝ) : WithTop ℝ) →
      1 - Real.exp (-markedTailTest F T z) = 0 := by
    intro z hz
    have hzL : z.2 ≤ (L : WithTop ℝ) :=
      hz.trans (WithTop.coe_le_coe.mpr hcut)
    rw [markedTailTest_eq_zero_of_le_for_ppp F T L hTL z hzL]
    norm_num
  rw [integral_map_restrict_theoremCGlobalPointProcess_integer_joint_tail
    κ ν K u f τ hu hf hfm]
  change Real.exp (-(∫ z, 1 - Real.exp (-markedTailTest F T z)
    ∂theoremCIntensityAbove κ ν (-(K : ℝ)))) = _
  rw [← integral_theoremCIntensity_eq_above κ ν (-(K : ℝ)) hq hq0 hqout]
  exact congrArg (fun t : ℝ => Real.exp (-t)) hExponent

/-- **Actual finite-tail limit identified with the global PPP transform.**
The height/intensity evaluation is an explicit input, so this theorem does not
hide the remaining analytic step of the arbitrary-support campaign. -/
theorem exists_tendsto_joint_selectedThreshold_markedLaplace_to_global
    {p B M : ℝ} {α δ β : Type*} [Fintype α] [DecidableEq α]
    [Fintype δ] [DecidableEq δ]
    [MeasurableSpace β] [MeasurableSingletonClass β] [Inhabited β]
    [TopologicalSpace β] [OpensMeasurableSpace β] [BorelSpace β]
    [CompactSpace β] [FirstCountableTopology β]
    (hp : 0 < p) (hp1 : p < 1) (hB : 0 < B) (hM : 0 < M)
    (a : ℕ → ℝ) (ha : Tendsto a atTop atTop)
    (ha_le : ∀ m, a m ≤ (((m + 1 : ℕ) : ℝ)))
    (J : ℕ → Finset ℕ)
    (hJ : ∀ m, ∀ j ∈ J m, 1 ≤ j ∧ j ≤ m + 1)
    (pos : (m : ℕ) → Fin (m + 1) → β)
    (ν : FiniteMeasure β) (u : α → ℝ) (f : α → δ → β → ℝ) (τ : δ → ℝ) (L : ℝ)
    (hu : ∀ r, 0 ≤ u r) (hτB : ∀ k, |τ k| ≤ B)
    (hfc : ∀ r k, Continuous (f r k)) (hf : ∀ r k s, 0 ≤ f r k s)
    (hL : ∀ k, L ≤ τ k)
    (hExponent : ∀ κ : ℝ≥0,
      (∫ z, 1 - Real.exp (-markedTailTest
        (combinedTailCoefficients u f) (combinedTailThresholds τ) z)
        ∂theoremCIntensity κ (ν : Measure β)) =
      (κ : ℝ) * ∫ s, laplaceInner
        (combinedTailCoefficients u f) (combinedTailThresholds τ) s ∂(ν : Measure β)) :
    ∃ lam : ℝ, ∃ hlam : 0 < lam, p * (Real.exp lam - 1) = lam ∧
      ((∀ m, ∑ j ∈ J m, weight p lam ((j : ℝ) / (((m + 1 : ℕ) : ℝ))) ≤
          M * a m) →
        Tendsto (fun m => initialProfileFiniteMeasure (a m)
          (initialPositionWeights p lam (J m)) (pos m)) atTop (𝓝 ν) →
        Tendsto (fun m => ∫ ξ, Real.exp (-∑ r, u r * (∫ z, markedTailTest (f r) τ z
            ∂disappearancePointMeasure ξ Finset.univ (pos m) lam
              (((m + 1 : ℕ) : ℝ)) (a m)))
          ∂selectedBerwPathMeasure hp.le hp1.le m (J m)) atTop
          (𝓝 (∫ ξ, finitePPPLaplaceIntegrand
            (markedTailTest (combinedTailCoefficients u f) (combinedTailThresholds τ)) ξ
            ∂theoremCGlobalPointProcess
              ⟨kappa p lam, (R10.kappa_pos_of_root hp hp1 hlam).le⟩ (ν : Measure β)))) := by
  obtain ⟨lam, hlam, hroot, hlim⟩ := tendsto_joint_selectedThreshold_markedLaplace
    hp hp1 hB hM a ha ha_le J hJ pos ν u f τ L hu hτB hfc hf hL
  refine ⟨lam, hlam, hroot, ?_⟩
  intro hV hprofile
  have hactual := hlim hV hprofile
  have hκ : 0 < kappa p lam := R10.kappa_pos_of_root hp hp1 hlam
  let κ : ℝ≥0 := ⟨kappa p lam, hκ.le⟩
  let F := combinedTailCoefficients u f
  let T : α × δ → ℝ := combinedTailThresholds τ
  have hF0 : ∀ q s, 0 ≤ F q s := by
    intro q s
    exact mul_nonneg (hu q.1) (hf q.1 q.2 s)
  have hFm : ∀ q, Measurable (F q) := by
    intro q
    exact measurable_const.mul (hfc q.1 q.2).measurable
  have hTL : ∀ q, L ≤ T q := fun q => hL q.2
  have htarget := integral_theoremCGlobalPointProcess_markedTailTest_for_ppp
    κ (ν : Measure β) L F T hFm hF0 hTL
  rw [hExponent κ] at htarget
  have heq : (∫ ξ, finitePPPLaplaceIntegrand (markedTailTest F T) ξ
      ∂theoremCGlobalPointProcess κ (ν : Measure β)) =
      Real.exp (-kappa p lam * ∫ s, laplaceInner F T s ∂(ν : Measure β)) := by
    calc
      (∫ ξ, finitePPPLaplaceIntegrand (markedTailTest F T) ξ
        ∂theoremCGlobalPointProcess κ (ν : Measure β)) =
          Real.exp (-((κ : ℝ) * ∫ s, laplaceInner F T s ∂(ν : Measure β))) := htarget
      _ = _ := by
        simp only [κ, neg_mul]
        rfl
  rw [heq]
  exact hactual

end Berw

#print axioms Berw.exists_tendsto_joint_selectedThreshold_markedLaplace_to_global
#print axioms Berw.integral_map_restrict_theoremCGlobalPointProcess_integer_joint_tail_full
#print axioms Berw.integral_map_restrict_theoremCGlobalPointProcess_integer_joint_tail
#print axioms Berw.integral_sigmaFinitePPPInitialLaw_exp_markedTailLintegralPPP_sum
#print axioms Berw.integral_theoremCGlobalPointProcess_markedTailTest_for_ppp
