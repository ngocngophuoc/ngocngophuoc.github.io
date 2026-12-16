import Berw.R16ConditionalPackage
import Berw.CompactMoments
import Berw.MarkedPPP

/-! Actual finite-tail vector limits on the R16 switched path. -/
namespace Berw
open scoped BigOperators ENNReal NNReal Topology unitInterval
open Filter MeasureTheory ProbabilityTheory Set
open BoundedContinuousFunction
set_option autoImplicit false
set_option maxHeartbeats 800000

local instance r16UnitIntervalInhabited : Inhabited I := ⟨(0 : I)⟩

lemma measurable_r16MarkedTailTest {δ β : Type*} [Fintype δ]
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

/-- Globally measurable nonnegative integral envelope of a marked tail test. -/
noncomputable def r16TailLintegral {P : Type*} [MeasurableSpace P]
    (f : P → ℝ) (ξ : Measure P) : ℝ :=
  (∫⁻ z, ENNReal.ofReal (f z) ∂ξ).toReal

lemma measurable_r16TailLintegral {P : Type*} [MeasurableSpace P]
    {f : P → ℝ} (hf : Measurable f) : Measurable (r16TailLintegral f) := by
  exact (Measure.measurable_lintegral hf.ennreal_ofReal).ennreal_toReal

lemma r16TailLintegral_configuration
    {P : Type*} [MeasurableSpace P] [MeasurableSingletonClass P]
    (g : P → ℝ) (hg : ∀ x, 0 ≤ g x) (ω : ℕ × (ℕ → P)) :
    (∫⁻ z, ENNReal.ofReal (g z) ∂finitePPPConfiguration ω).toReal =
      ∑ i ∈ Finset.range ω.1, g (ω.2 i) := by
  rw [lintegral_finitePPPConfiguration, ENNReal.toReal_sum]
  · apply Finset.sum_congr rfl
    intro i hi
    exact ENNReal.toReal_ofReal (hg _)
  · intro i hi
    exact ENNReal.ofReal_ne_top

lemma sum_r16TailLintegral_configuration
    {α δ β : Type*} [Fintype α] [DecidableEq α] [Fintype δ] [DecidableEq δ]
    [MeasurableSpace β] [MeasurableSingletonClass β]
    (u : α → ℝ) (f : α → δ → β → ℝ) (τ : δ → ℝ)
    (hf : ∀ r k s, 0 ≤ f r k s) (ω : ℕ × (ℕ → β × WithTop ℝ)) :
    (∑ r, u r * (∫⁻ z, ENNReal.ofReal (markedTailTest (f r) τ z)
      ∂finitePPPConfiguration ω).toReal) =
      ∫ z, markedTailTest (combinedTailCoefficients u f) (combinedTailThresholds τ) z
        ∂finitePPPConfiguration ω := by
  have hlin (r : α) :
      (∫⁻ z, ENNReal.ofReal (markedTailTest (f r) τ z) ∂finitePPPConfiguration ω).toReal =
        ∑ i ∈ Finset.range ω.1, markedTailTest (f r) τ (ω.2 i) :=
    r16TailLintegral_configuration (markedTailTest (f r) τ)
      (fun z => markedTailTest_nonneg (f r) τ (hf r) z) ω
  simp_rw [hlin]
  rw [integral_finitePPPConfiguration]
  simp_rw [markedTailTest_combined, Finset.mul_sum]
  rw [Finset.sum_comm]

/-- Exact joint Laplace transform of finitely many nonnegative tail integrals
under the actual finite-PPP law. -/
theorem integral_finitePPPLaw_exp_r16TailLintegral_sum
    {α δ β : Type*} [Fintype α] [DecidableEq α] [Fintype δ] [DecidableEq δ]
    [MeasurableSpace β] [MeasurableSingletonClass β] [TopologicalSpace β] [BorelSpace β]
    (r : ℝ≥0) (ρ : Measure (β × WithTop ℝ)) [IsProbabilityMeasure ρ]
    (u : α → ℝ) (f : α → δ → β → ℝ) (τ : δ → ℝ)
    (hu : ∀ r, 0 ≤ u r) (hf : ∀ r k s, 0 ≤ f r k s)
    (hfm : ∀ r k, Measurable (f r k)) :
    (∫ ξ, Real.exp (-∑ r, u r * (∫⁻ z, ENNReal.ofReal (markedTailTest (f r) τ z)
        ∂ξ).toReal) ∂finitePPPLaw r ρ) =
      Real.exp (-∫ z, 1 - Real.exp (-markedTailTest
        (combinedTailCoefficients u f) (combinedTailThresholds τ) z)
        ∂finitePPPIntensity r ρ) := by
  let F := combinedTailCoefficients u f
  let T : α × δ → ℝ := combinedTailThresholds τ
  have hF0 : ∀ z, 0 ≤ markedTailTest F T z :=
    markedTailTest_nonneg F T (fun q s => mul_nonneg (hu q.1) (hf q.1 q.2 s))
  have hFm : Measurable (markedTailTest F T) := by
    apply measurable_r16MarkedTailTest
    intro q
    exact measurable_const.mul (hfm q.1 q.2)
  have hsum : Measurable (fun ξ : Measure (β × WithTop ℝ) =>
      ∑ r, u r * (∫⁻ z, ENNReal.ofReal (markedTailTest (f r) τ z) ∂ξ).toReal) := by
    apply Finset.measurable_sum
    intro r hr
    exact measurable_const.mul ((Measure.measurable_lintegral
      (measurable_r16MarkedTailTest (f r) τ (hfm r)).ennreal_ofReal).ennreal_toReal)
  have hleft : AEStronglyMeasurable (fun ξ : Measure (β × WithTop ℝ) =>
      Real.exp (-∑ r, u r * (∫⁻ z, ENNReal.ofReal (markedTailTest (f r) τ z)
        ∂ξ).toReal)) (finitePPPLaw r ρ) :=
    (Real.measurable_exp.comp hsum.neg).aestronglyMeasurable
  have hright := aestronglyMeasurable_finitePPPLaplaceIntegrand r ρ hFm hF0
  have heq : (∫ ξ, Real.exp (-∑ r, u r *
      (∫⁻ z, ENNReal.ofReal (markedTailTest (f r) τ z) ∂ξ).toReal)
        ∂finitePPPLaw r ρ) =
      ∫ ξ, finitePPPLaplaceIntegrand (markedTailTest F T) ξ
        ∂finitePPPLaw r ρ := by
    unfold finitePPPLaw
    rw [integral_map measurable_finitePPPConfiguration.aemeasurable hleft,
      integral_map measurable_finitePPPConfiguration.aemeasurable hright]
    apply integral_congr_ae
    filter_upwards [] with ω
    have hs := sum_r16TailLintegral_configuration u f τ hf ω
    unfold finitePPPLaplaceIntegrand
    change Real.exp (-∑ r, u r * (∫⁻ z, ENNReal.ofReal (markedTailTest (f r) τ z)
      ∂finitePPPConfiguration ω).toReal) = _
    rw [hs]
  rw [heq, integral_finitePPPLaw_exp_neg _ _ hFm hF0]

/-- The real height integral of a marked tail exponent is precisely the
Step-1 `laplaceInner`. -/
lemma integral_r16UpperHeight_markedTailTest
    {δ β : Type*} [Fintype δ] [DecidableEq δ] [MeasurableSpace β]
    [TopologicalSpace β] [BorelSpace β]
    (L : ℝ) (f : δ → β → ℝ) (τ : δ → ℝ)
    (hfm : ∀ k, Measurable (f k)) (hf0 : ∀ k s, 0 ≤ f k s)
    (hL : ∀ k, L ≤ τ k) (s : β) :
    (∫ x, (1 - Real.exp (-markedTailTest f τ (s, x)))
      ∂theoremCUpperHeightMeasure L) = laplaceInner f τ s := by
  let q : β × WithTop ℝ → ℝ := fun z => 1 - Real.exp (-markedTailTest f τ z)
  have hFm : Measurable (markedTailTest f τ) :=
    measurable_r16MarkedTailTest f τ hfm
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
  rw [setIntegral_withDensity_eq_setIntegral_toReal_smul
      (μ := MeasureTheory.volume) (E := ℝ)
      (f := fun x : ℝ => ENNReal.ofReal (Real.exp (-x))) (s := Set.Ioi L)
      (by fun_prop)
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
lemma integral_r16IntensityAbove_markedTailTest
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
    measurable_r16MarkedTailTest f τ hfm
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
  exact integral_r16UpperHeight_markedTailTest L f τ hfm hf0 hL s

/-- Full-intensity form of the same exponent, using compact tail support below
all thresholds. -/
lemma integral_r16Intensity_markedTailTest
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
    measurable_r16MarkedTailTest f τ hfm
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
  exact integral_r16IntensityAbove_markedTailTest κ ν L f τ hfm hf0 hL


lemma r16TailLintegral_nonneg {P : Type*} [MeasurableSpace P]
    (f : P → ℝ) (ξ : Measure P) : 0 ≤ r16TailLintegral f ξ :=
  ENNReal.toReal_nonneg

lemma r16TailLintegral_eq_integral {P : Type*} [MeasurableSpace P]
    {f : P → ℝ} (hf : Measurable f) (hf0 : ∀ x, 0 ≤ f x) (ξ : Measure P) :
    r16TailLintegral f ξ = ∫ x, f x ∂ξ := by
  unfold r16TailLintegral
  exact (integral_eq_lintegral_of_nonneg_ae
    (Filter.Eventually.of_forall hf0) hf.aestronglyMeasurable).symm

/-- Joint Laplace transform of the actual finite upper Theorem C marginal. -/
theorem integral_r16PointProcessAbove_exp_tailLintegral_sum
    {α δ β : Type*} [Fintype α] [DecidableEq α] [Fintype δ] [DecidableEq δ]
    [MeasurableSpace β] [MeasurableSingletonClass β] [Inhabited β]
    [TopologicalSpace β] [BorelSpace β]
    (κ : ℝ≥0) (ν : Measure β) [IsFiniteMeasure ν] (L : ℝ)
    (u : α → ℝ) (f : α → δ → β → ℝ) (τ : δ → ℝ)
    (hu : ∀ r, 0 ≤ u r) (hf : ∀ r k s, 0 ≤ f r k s)
    (hfm : ∀ r k, Measurable (f r k)) (hL : ∀ k, L ≤ τ k) :
    (∫ ξ, Real.exp (-∑ r, u r * r16TailLintegral (markedTailTest (f r) τ) ξ)
      ∂theoremCPointProcessAbove κ ν L) =
      Real.exp (-((κ : ℝ) * ∫ s, laplaceInner
        (combinedTailCoefficients u f) (combinedTailThresholds τ) s ∂ν)) := by
  unfold theoremCPointProcessAbove finitePPPOfIntensity
  unfold r16TailLintegral
  rw [integral_finitePPPLaw_exp_r16TailLintegral_sum _ _ u f τ hu hf hfm,
    finitePPPIntensity_rate_mark]
  have hF0 : ∀ q s, 0 ≤ combinedTailCoefficients u f q s := by
    intro q s
    exact mul_nonneg (hu q.1) (hf q.1 q.2 s)
  have hFm : ∀ q, Measurable (combinedTailCoefficients u f q) := by
    intro q
    exact measurable_const.mul (hfm q.1 q.2)
  have hTL : ∀ q : α × δ, L ≤ combinedTailThresholds τ q := fun q => hL q.2
  rw [integral_r16IntensityAbove_markedTailTest κ ν L
    (combinedTailCoefficients u f) (combinedTailThresholds τ) hFm hF0 hTL]

end Berw

#print axioms Berw.integral_r16PointProcessAbove_exp_tailLintegral_sum
#print axioms Berw.integral_r16IntensityAbove_markedTailTest
#print axioms Berw.integral_r16UpperHeight_markedTailTest

namespace Berw
open scoped BigOperators ENNReal NNReal Topology unitInterval
open Filter MeasureTheory ProbabilityTheory Set
set_option autoImplicit false
set_option maxHeartbeats 800000

local instance r16TailOptionFinMeasurableSpace (m : ℕ) :
    MeasurableSpace (Option (Fin m)) := ⊤

local instance r16TailWindowMeasurableSpace (m : ℕ) (ι : Type*) :
    MeasurableSpace (Window m ι) := ⊤

local instance r16TailUnitIntervalInhabited : Inhabited I := ⟨(0 : I)⟩

/-- The root selected by R25 is unique, so independently returned roots agree. -/
theorem r16LambdaUniqueOfRoots {p lam mu : ℝ} (hp : 0 < p) (hp1 : p < 1)
    (hlam : 0 < lam) (hlamroot : p * (Real.exp lam - 1) = lam)
    (hmu : 0 < mu) (hmuroot : p * (Real.exp mu - 1) = mu) : lam = mu := by
  exact (exists_unique_lambda hp hp1).unique ⟨hlam, hlamroot⟩ ⟨hmu, hmuroot⟩

/-- The existing all-index count tail gives genuine tightness of every finite
family of bounded nonnegative actual tail-integral vectors. -/
theorem isTightMeasureSet_r16ActualTailVector_of_root
    {p B M : ℝ} {α δ β : Type*} [Fintype α] [DecidableEq α]
    [Fintype δ] [DecidableEq δ] [MeasurableSpace β] [MeasurableSingletonClass β]
    (hp : 0 < p) (hp1 : p < 1) (hB : 0 < B) (hM : 0 < M)
    (lam : ℝ) (hlam : 0 < lam) (hlamroot : p * (Real.exp lam - 1) = lam)
    (a : ℕ → ℝ) (ha : Tendsto a atTop atTop)
    (ha_le : ∀ m, a m ≤ (((m + 1 : ℕ) : ℝ)))
    (J : ℕ → Finset ℕ)
    (hJ : ∀ m, ∀ j ∈ J m, 1 ≤ j ∧ j ≤ m + 1)
    (pos : (m : ℕ) → Fin (m + 1) → β)
    (f : α → δ → β → ℝ) (τ : δ → ℝ) (C : α → δ → ℝ) (L : ℝ)
    (hf : ∀ r k s, 0 ≤ f r k s) (hC : ∀ r k s, f r k s ≤ C r k)
    (hC0 : ∀ r k, 0 ≤ C r k) (hL : ∀ k, L ≤ τ k)
    (hV : ∀ m, ∑ j ∈ J m, weight p lam ((j : ℝ) / (((m + 1 : ℕ) : ℝ))) ≤
      M * a m) :
    IsTightMeasureSet {ρ : Measure (NonnegativeRealVector α) | ∃ m,
      ρ = (selectedBerwPathMeasure hp.le hp1.le m (J m)).map
        (fun ξ => (⟨fun r =>
          ∫ z, markedTailTest (f r) τ z ∂disappearancePointMeasure ξ
            Finset.univ (pos m) lam (((m + 1 : ℕ) : ℝ)) (a m),
          fun r => integral_nonneg (fun z => markedTailTest_nonneg (f r) τ (hf r) z)⟩ :
          NonnegativeRealVector α)) } := by
  let R : ℝ := max B |L|
  have hR : 0 < R := lt_of_lt_of_le hB (le_max_left _ _)
  let X : ∀ m, (ℕ → Window (m + 1) (Fin (m + 1))) → α → ℝ := fun m ξ r =>
    ∫ z, markedTailTest (f r) τ z ∂disappearancePointMeasure ξ Finset.univ (pos m)
      lam (((m + 1 : ℕ) : ℝ)) (a m)
  let N : ∀ m, (ℕ → Window (m + 1) (Fin (m + 1))) → ℝ := fun m ξ =>
    (marksAbove ξ Finset.univ (pos m) lam (((m + 1 : ℕ) : ℝ)) (a m) L).card
  have hX0 : ∀ m ξ r, 0 ≤ X m ξ r := fun m ξ r =>
    integral_nonneg (fun z => markedTailTest_nonneg (f r) τ (hf r) z)
  have hcs0 : ∀ r, 0 ≤ ∑ k, C r k := fun r => Finset.sum_nonneg fun k _ => hC0 r k
  let D : ℝ := 1 + ∑ r, ∑ k, C r k
  have hD : 0 < D := by
    dsimp [D]
    have hs : 0 ≤ ∑ r, ∑ k, C r k := Finset.sum_nonneg fun r _ => hcs0 r
    linarith
  have hbound : ∀ m ξ, ‖nonnegativeRealVectorOf (X m ξ) (hX0 m ξ)‖ ≤ D * N m ξ := by
    intro m ξ
    have hN0 : 0 ≤ N m ξ := by exact Nat.cast_nonneg _
    have hDN0 : 0 ≤ D * N m ξ := mul_nonneg hD.le hN0
    apply (pi_norm_le_iff_of_nonneg hDN0).2
    intro r
    change |X m ξ r| ≤ D * N m ξ
    rw [abs_of_nonneg (hX0 m ξ r)]
    have hbase : X m ξ r ≤ (∑ k, C r k) * N m ξ :=
      integral_markedTailTest_le_card_marksAbove (f r) τ (C r) L (hC r) (hC0 r)
        hL ξ (pos m) lam (a m)
    refine hbase.trans (mul_le_mul_of_nonneg_right ?_ hN0)
    have hr : (∑ k, C r k) ≤ ∑ r, ∑ k, C r k :=
      Finset.single_le_sum (fun q _ => hcs0 q) (Finset.mem_univ r)
    dsimp [D]
    linarith
  have htail' : ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, ∀ m,
      (selectedBerwPathMeasure hp.le hp1.le m (J m)).real {ξ | K < N m ξ} ≤ ε := by
    intro ε hε
    obtain ⟨lam', hlam', hlamroot', htail⟩ := exists_uniform_marksAbove_tail_of_theoremB
      hp hp1 hR hM a ha ha_le J hJ pos L (le_max_right _ |L|) hε
    have heq : lam' = lam := r16LambdaUniqueOfRoots hp hp1 hlam' hlamroot' hlam hlamroot
    subst lam'
    obtain ⟨K, hK⟩ := htail hV
    refine ⟨(K : ℝ), fun m => ?_⟩
    have heq : {ξ | (K : ℝ) < N m ξ} =ᵐ[selectedBerwPathMeasure hp.le hp1.le m (J m)]
        {ξ | K < (marksAbove ξ Finset.univ (pos m) lam (((m + 1 : ℕ) : ℝ))
          (a m) L).card} := by
      filter_upwards [] with ξ
      apply propext
      change ((K : ℝ) < N m ξ ↔
        K < (marksAbove ξ Finset.univ (pos m) lam (((m + 1 : ℕ) : ℝ)) (a m) L).card)
      dsimp [N]
      exact_mod_cast Iff.rfl
    rw [measureReal_congr heq]
    exact hK m
  exact isTightMeasureSet_nonnegativeVector_of_bounded_count
    (fun m => selectedBerwPathMeasure hp.le hp1.le m (J m)) X N
    (fun m => (measurable_actualTailVector f τ (pos m) lam (a m))) hX0 hD hbound htail'

/-- Actual selected-window convergence in distribution of every bounded finite
family of nonnegative tail integrals, to the corresponding finite upper PPP. -/
theorem tendstoInDistribution_r16SelectedTailVector
    {p B M : ℝ} {α δ β : Type*} [Fintype α] [DecidableEq α]
    [Fintype δ] [DecidableEq δ] [MeasurableSpace β] [MeasurableSingletonClass β]
    [Inhabited β] [TopologicalSpace β] [BorelSpace β]
    [CompactSpace β] [FirstCountableTopology β]
    (hp : 0 < p) (hp1 : p < 1) (hB : 0 < B) (hM : 0 < M)
    (a : ℕ → ℝ) (ha : Tendsto a atTop atTop)
    (ha_le : ∀ m, a m ≤ (((m + 1 : ℕ) : ℝ)))
    (J : ℕ → Finset ℕ)
    (hJ : ∀ m, ∀ j ∈ J m, 1 ≤ j ∧ j ≤ m + 1)
    (pos : (m : ℕ) → Fin (m + 1) → β)
    (ν : FiniteMeasure β) (f : α → δ → β → ℝ) (τ : δ → ℝ)
    (C : α → δ → ℝ) (L : ℝ)
    (hτB : ∀ k, |τ k| ≤ B) (hfc : ∀ r k, Continuous (f r k))
    (hf : ∀ r k s, 0 ≤ f r k s) (hC : ∀ r k s, f r k s ≤ C r k)
    (hC0 : ∀ r k, 0 ≤ C r k) (hL : ∀ k, L ≤ τ k) :
    ∃ lam : ℝ, 0 < lam ∧ p * (Real.exp lam - 1) = lam ∧
      ((∀ m, ∑ j ∈ J m, weight p lam ((j : ℝ) / (((m + 1 : ℕ) : ℝ))) ≤
          M * a m) →
        Tendsto (fun m => initialProfileFiniteMeasure (a m)
          (initialPositionWeights p lam (J m)) (pos m)) atTop (𝓝 ν) →
        TendstoInDistribution
          (fun m (ξ : ℕ → Window (m + 1) (Fin (m + 1))) (r : α) =>
            ∫ z, markedTailTest (f r) τ z ∂disappearancePointMeasure ξ
              Finset.univ (pos m) lam (((m + 1 : ℕ) : ℝ)) (a m)) atTop
          (fun ξ (r : α) => r16TailLintegral (markedTailTest (f r) τ) ξ)
          (fun m => selectedBerwPathMeasure hp.le hp1.le m (J m))
          (theoremCPointProcessAbove (Real.toNNReal (kappa p lam))
            (ν : Measure β) L)) := by
  obtain ⟨lam, ⟨hlam, hroot⟩, hunique⟩ := exists_unique_lambda hp hp1
  refine ⟨lam, hlam, hroot, ?_⟩
  intro hV hprofile
  let μ : ∀ m, Measure (ℕ → Window (m + 1) (Fin (m + 1))) :=
    fun m => selectedBerwPathMeasure hp.le hp1.le m (J m)
  let target : Measure (Measure (β × WithTop ℝ)) :=
    theoremCPointProcessAbove (Real.toNNReal (kappa p lam)) (ν : Measure β) L
  let X : ∀ m, (ℕ → Window (m + 1) (Fin (m + 1))) → α → ℝ := fun m ξ r =>
    ∫ z, markedTailTest (f r) τ z ∂disappearancePointMeasure ξ
      Finset.univ (pos m) lam (((m + 1 : ℕ) : ℝ)) (a m)
  let Z : Measure (β × WithTop ℝ) → α → ℝ := fun ξ r =>
    r16TailLintegral (markedTailTest (f r) τ) ξ
  have hX : ∀ m, AEMeasurable (X m) (μ m) := by
    intro m
    exact (measurable_actualTailVector f τ (pos m) lam (a m)).aemeasurable
  have hZ : AEMeasurable Z target := by
    apply Measurable.aemeasurable
    apply measurable_pi_lambda
    intro r
    exact measurable_r16TailLintegral
      (measurable_r16MarkedTailTest (f r) τ (fun k => (hfc r k).measurable))
  have hX0 : ∀ m ξ r, 0 ≤ X m ξ r := by
    intro m ξ r
    exact integral_nonneg (fun z => markedTailTest_nonneg (f r) τ (hf r) z)
  have hZ0 : ∀ ξ r, 0 ≤ Z ξ r := by
    intro ξ r
    exact r16TailLintegral_nonneg _ _
  have htight : IsTightMeasureSet {ρ : Measure (NonnegativeRealVector α) | ∃ m,
      ρ = (μ m).map (fun ω => nonnegativeRealVectorOf (X m ω) (hX0 m ω))} := by
    simpa only [μ, X, nonnegativeRealVectorOf] using
      (isTightMeasureSet_r16ActualTailVector_of_root hp hp1 hB hM lam hlam hroot
        a ha ha_le J hJ pos f τ C L hf hC hC0 hL hV)
  have hlap : ∀ u : α → ℝ, (∀ j, 0 ≤ u j) →
      Tendsto (fun m => ∫ ω, Real.exp (-∑ j, u j * X m ω j) ∂μ m) atTop
        (𝓝 (∫ ω, Real.exp (-∑ j, u j * Z ω j) ∂target)) := by
    intro u hu
    obtain ⟨lam', hlam', hroot', hlim⟩ :=
      tendsto_joint_selectedThreshold_markedLaplace hp hp1 hB hM a ha ha_le
        J hJ pos ν u f τ L hu hτB hfc hf hL
    have heq : lam' = lam := hunique lam' ⟨hlam', hroot'⟩
    subst lam'
    have hsource : Tendsto (fun m => ∫ ω, Real.exp (-∑ j, u j * X m ω j) ∂μ m)
        atTop (𝓝 (Real.exp (-kappa p lam * ∫ s, laplaceInner
          (combinedTailCoefficients u f) (combinedTailThresholds τ) s
            ∂(ν : Measure β)))) := by
      simpa only [X, μ] using hlim hV hprofile
    have htarget : (∫ ω, Real.exp (-∑ j, u j * Z ω j) ∂target) =
        Real.exp (-((Real.toNNReal (kappa p lam) : ℝ) * ∫ s, laplaceInner
          (combinedTailCoefficients u f) (combinedTailThresholds τ) s
            ∂(ν : Measure β))) := by
      simpa only [Z, target] using
        (integral_r16PointProcessAbove_exp_tailLintegral_sum
          (Real.toNNReal (kappa p lam)) (ν : Measure β) L u f τ hu hf
            (fun r k => (hfc r k).measurable) hL)
    have hk : 0 ≤ kappa p lam := (R10.kappa_pos_of_root hp hp1 hlam).le
    rw [Real.coe_toNNReal _ hk] at htarget
    rw [htarget]
    simpa only [neg_mul] using hsource
  simpa only [X, Z, μ, target] using
    (tendstoInDistribution_nonnegative_of_joint_laplace_of_tight
      μ target X Z hX hZ hX0 hZ0 htight hlap)

/-- **Actual pathwise R16 finite-tail vector limit.**  On one almost-sure
full-history event, the fresh switched continuations converge in distribution
to the finite upper Poisson marginal with the actual weighted R16 profile. -/
theorem exists_lambda_ae_tendstoInDistribution_switchedTailVector
    {p : I} (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    {B : ℝ} (hB : 0 < B) {α δ : Type*} [Fintype α] [DecidableEq α]
    [Fintype δ] [DecidableEq δ]
    (f : α → δ → I → ℝ) (τ : δ → ℝ) (C : α → δ → ℝ) (L : ℝ)
    (hτB : ∀ k, |τ k| ≤ B) (hfc : ∀ r k, Continuous (f r k))
    (hf : ∀ r k s, 0 ≤ f r k s) (hC : ∀ r k s, f r k s ≤ C r k)
    (hC0 : ∀ r k, 0 ≤ C r k) (hL : ∀ k, L ≤ τ k) :
    ∃ lam : ℝ, 0 < lam ∧ (p : ℝ) * (Real.exp lam - 1) = lam ∧
      ∀ᵐ ω ∂fullMeasure p,
        TendstoInDistribution
          (fun m (ξ : ℕ → Window (m + 1) (Fin (m + 1))) (r : α) =>
            ∫ z, markedTailTest (f r) τ z ∂disappearancePointMeasure ξ
              Finset.univ (fun i : Fin (m + 1) => empiricalPoint i) lam
                (((m + 1 : ℕ) : ℝ)) (((m + 1 : ℕ) : ℝ) ^ (p : ℝ))) atTop
          (fun ξ (r : α) => r16TailLintegral (markedTailTest (f r) τ) ξ)
          (fun m => switchedWindowKernel p m ω)
          (theoremCPointProcessAbove (Real.toNNReal (kappa (p : ℝ) lam))
            (weightedProfile (profileLimitMeasure hp0 (fullLimit p ω))
              (p : ℝ) lam : Measure I) L) := by
  obtain ⟨lam, ⟨hlam, hroot⟩, hunique⟩ := exists_unique_lambda hp0 hp1
  refine ⟨lam, hlam, hroot, ?_⟩
  filter_upwards [ae_tendsto_initialProfile_switchedActiveIndices hp0 hp1 hlam]
    with ω hprofile
  let a : ℕ → ℝ := fun m => (((m + 1 : ℕ) : ℝ) ^ (p : ℝ))
  have ha : Tendsto a atTop atTop := by
    exact (tendsto_rpow_atTop hp0).comp
      (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
  have ha_pos : ∀ m, 0 < a m := fun m => Real.rpow_pos_of_pos (by positivity) _
  have ha_le : ∀ m, a m ≤ (((m + 1 : ℕ) : ℝ)) := by
    intro m
    have hx : (1 : ℝ) ≤ (((m + 1 : ℕ) : ℝ)) := by
      exact_mod_cast (Nat.succ_le_succ (Nat.zero_le m))
    simpa only [a, Real.rpow_one] using
      (Real.rpow_le_rpow_of_exponent_le hx hp1.le)
  obtain ⟨M, hM, hV⟩ := exists_positive_scale_weight_bound_of_initialProfile_tendsto
    hp0 hlam a ha_pos (fun m => switchedActiveIndices m ω)
    (fun m => switchedActiveIndices_valid m ω)
    (fun _ i => empiricalPoint i)
    (weightedProfile (profileLimitMeasure hp0 (fullLimit p ω)) (p : ℝ) lam)
    hprofile
  obtain ⟨lam', hlam', hroot', hlim⟩ :=
    tendstoInDistribution_r16SelectedTailVector
      (p := (p : ℝ)) (B := B) (M := M) hp0 hp1 hB hM a ha ha_le
      (fun m => switchedActiveIndices m ω)
      (fun m => switchedActiveIndices_valid m ω)
      (fun _ i => empiricalPoint i)
      (weightedProfile (profileLimitMeasure hp0 (fullLimit p ω)) (p : ℝ) lam)
      f τ C L hτB hfc hf hC hC0 hL
  have heq : lam' = lam := hunique lam' ⟨hlam', hroot'⟩
  subst lam'
  have hfinal := hlim hV hprofile
  simpa only [a, selectedBerwPathMeasure_switchedActiveIndices] using hfinal

end Berw
#print axioms Berw.isTightMeasureSet_r16ActualTailVector_of_root
#print axioms Berw.tendstoInDistribution_r16SelectedTailVector
#print axioms Berw.exists_lambda_ae_tendstoInDistribution_switchedTailVector
