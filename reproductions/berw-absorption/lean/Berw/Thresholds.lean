import Mathlib

/-!
# Random thresholds for Theorem C

This file formalizes the independent-selection construction in Step 1 of the
proof of `thm:points` (BERW_absorption.tex, lines 459--484).  A threshold
`τ i` is selected with probability `1 - exp (-f i)`.  The probability that no
selected threshold is strictly below `x` is `exp (-tailF f τ x)`, where
`tailF` is exactly the nested test function used in the manuscript.
-/

namespace Berw

open scoped BigOperators unitInterval ENNReal
open MeasureTheory ProbabilityTheory Set

variable {ι : Type*}

/-- The selection probability `1 - exp (-f)` as an element of `[0,1]`. -/
noncomputable def selectionProbability {f : ℝ} (hf : 0 ≤ f) : I :=
  ⟨1 - Real.exp (-f), by
    constructor
    · have h : Real.exp (-f) ≤ 1 := by
        rw [Real.exp_le_one_iff]
        exact neg_nonpos.mpr hf
      linarith
    · have h : 0 ≤ Real.exp (-f) := (Real.exp_pos _).le
      linarith⟩

@[simp] lemma coe_selectionProbability {f : ℝ} (hf : 0 ≤ f) :
    (selectionProbability hf : ℝ) = 1 - Real.exp (-f) := rfl

@[simp] lemma one_sub_selectionProbability {f : ℝ} (hf : 0 ≤ f) :
    1 - (selectionProbability hf : ℝ) = Real.exp (-f) := by
  simp only [coe_selectionProbability]
  ring

/-- Independent Bernoulli selections, with heterogeneous selection
probabilities. `true` means that the threshold is selected. -/
noncomputable def selectionMeasure [Fintype ι] (q : ι → I) : Measure (ι → Bool) :=
  Measure.pi fun i => Ber(true, false, q i)

instance [Fintype ι] (q : ι → I) : IsProbabilityMeasure (selectionMeasure q) := by
  unfold selectionMeasure
  infer_instance

/-- The event that every selected threshold is at least `x`. -/
def noSelectionBefore (τ : ι → ℝ) (x : ℝ) : Set (ι → Bool) :=
  {b | ∀ i, τ i < x → b i = false}

/-- The nested test function from Step 1 of Theorem C. -/
noncomputable def tailF [Fintype ι] (f τ : ι → ℝ) (x : ℝ) : ℝ :=
  ∑ i, if τ i < x then f i else 0

/-- The indices whose thresholds were selected. -/
def selectedIndices [Fintype ι] [DecidableEq ι] (b : ι → Bool) : Finset ι :=
  Finset.univ.filter fun i => b i = true

@[simp] lemma mem_selectedIndices [Fintype ι] [DecidableEq ι]
    (b : ι → Bool) (i : ι) : i ∈ selectedIndices b ↔ b i = true := by
  simp [selectedIndices]

/-- The smallest selected threshold, with `⊤` representing `+∞` when no
threshold is selected.  Ties are harmless. -/
noncomputable def firstSelectedThreshold [Fintype ι] [DecidableEq ι]
    (τ : ι → ℝ) (b : ι → Bool) : WithTop ℝ :=
  if h : (selectedIndices b).Nonempty then
    (selectedIndices b).inf' h (fun i => (τ i : WithTop ℝ))
  else ⊤

/-- The rectangle event is precisely the survival event for the first selected
threshold. -/
lemma noSelectionBefore_eq_firstSelectedThreshold [Fintype ι] [DecidableEq ι]
    (τ : ι → ℝ) (x : ℝ) :
    noSelectionBefore τ x = {b | (x : WithTop ℝ) ≤ firstSelectedThreshold τ b} := by
  ext b
  simp only [noSelectionBefore, mem_ofPred_eq]
  by_cases h : (selectedIndices b).Nonempty
  · rw [firstSelectedThreshold, dif_pos h, Finset.le_inf'_iff]
    constructor
    · intro hb i hi
      exact WithTop.coe_le_coe.mpr (le_of_not_gt fun hτ => by
        have hfalse := hb i hτ
        have htrue := (mem_selectedIndices b i).mp hi
        simp [hfalse] at htrue)
    · intro hb i hτ
      cases hbi : b i with
      | false => rfl
      | true =>
          exfalso
          have hselected : i ∈ selectedIndices b := (mem_selectedIndices b i).mpr hbi
          have h' := hb i hselected
          exact (not_le_of_gt hτ) (WithTop.coe_le_coe.mp h')
  · rw [firstSelectedThreshold, dif_neg h]
    simp only [le_top, iff_true]
    intro i hτ
    by_contra hne
    have hi : i ∈ selectedIndices b :=
      (mem_selectedIndices b i).mpr (Bool.eq_true_of_not_eq_false hne)
    exact h ⟨i, hi⟩

private lemma noSelectionBefore_eq_pi [Fintype ι] [DecidableEq ι]
    (τ : ι → ℝ) (x : ℝ) :
    noSelectionBefore τ x =
      ((Finset.univ.filter fun i => τ i < x : Finset ι) : Set ι).pi
        (fun _ => {false}) := by
  ext b
  simp [noSelectionBefore]

/-- Exact independent-selection probability, before inserting the exponential
selection probabilities. -/
lemma selectionMeasure_noSelectionBefore_real [Fintype ι] [DecidableEq ι]
    (q : ι → I) (τ : ι → ℝ) (x : ℝ) :
    (selectionMeasure q).real (noSelectionBefore τ x) =
      ∏ i ∈ Finset.univ.filter (fun i => τ i < x), (1 - (q i : ℝ)) := by
  rw [Measure.real, noSelectionBefore_eq_pi]
  rw [selectionMeasure, Measure.pi_pi_finset, ENNReal.toReal_prod]
  apply Finset.prod_congr rfl
  intro i hi
  rw [bernoulliMeasure_apply_of_notMem_of_mem]
  · rfl
  · exact measurableSet_singleton false
  · simp
  · simp

/-- **Step 1 (`eq:select`), finite independent-selection form.**
The mass of configurations with no selected threshold below `x` is exactly
`exp (-∑_{τ i < x} f i)`.  No ordering or distinctness of the thresholds is
needed. -/
lemma selectionSurvival_real [Fintype ι] [DecidableEq ι]
    (f τ : ι → ℝ) (hf : ∀ i, 0 ≤ f i) (x : ℝ) :
    (selectionMeasure fun i => selectionProbability (hf i)).real
        (noSelectionBefore τ x) = Real.exp (-tailF f τ x) := by
  rw [selectionMeasure_noSelectionBefore_real]
  simp_rw [one_sub_selectionProbability]
  rw [← Real.exp_sum]
  congr 1
  simp only [tailF, Finset.sum_neg_distrib, Finset.sum_filter]

/-- The same identity stated for `R = +∞` if no threshold is selected and
`R = min {τ i : i is selected}` otherwise. -/
lemma firstSelectedThreshold_survival_real [Fintype ι] [DecidableEq ι]
    (f τ : ι → ℝ) (hf : ∀ i, 0 ≤ f i) (x : ℝ) :
    (selectionMeasure fun i => selectionProbability (hf i)).real
        {b | (x : WithTop ℝ) ≤ firstSelectedThreshold τ b} =
      Real.exp (-tailF f τ x) := by
  rw [← noSelectionBefore_eq_firstSelectedThreshold]
  exact selectionSurvival_real f τ hf x

section ExpectationIdentity

/-- Extension of `r ↦ exp (-r)` by zero at `+∞`. -/
noncomputable def expNegWithTop : WithTop ℝ → ℝ :=
  WithTop.recTopCoe 0 fun r => Real.exp (-r)

@[simp] lemma expNegWithTop_top : expNegWithTop ⊤ = 0 := rfl

@[simp] lemma expNegWithTop_coe (r : ℝ) :
    expNegWithTop (r : WithTop ℝ) = Real.exp (-r) := rfl

private noncomputable def thresholdTailIntegrand (r : WithTop ℝ) (x : ℝ) : ℝ :=
  if r < (x : WithTop ℝ) then Real.exp (-x) else 0

private lemma thresholdTailIntegrand_coe (r : ℝ) :
    (fun x => thresholdTailIntegrand (r : WithTop ℝ) x) =
      (Set.Ioi r).indicator (fun x => Real.exp (-x)) := by
  ext x
  simp [thresholdTailIntegrand, Set.indicator]

private lemma thresholdTailIntegrand_top :
    (fun x => thresholdTailIntegrand (⊤ : WithTop ℝ) x) = 0 := by
  ext x
  simp [thresholdTailIntegrand]

private lemma expNegWithTop_eq_integral (r : WithTop ℝ) :
    expNegWithTop r = ∫ x, thresholdTailIntegrand r x := by
  induction r using WithTop.recTopCoe with
  | top => simp [thresholdTailIntegrand_top]
  | coe r =>
      rw [thresholdTailIntegrand_coe, integral_indicator measurableSet_Ioi,
        integral_exp_neg_Ioi, expNegWithTop_coe]

private lemma integrable_thresholdTailIntegrand (c : ℝ) (r : WithTop ℝ) :
    Integrable (fun x => c * thresholdTailIntegrand r x) := by
  induction r using WithTop.recTopCoe with
  | top => simp [thresholdTailIntegrand_top]
  | coe r =>
      have h := congrArg (fun g : ℝ → ℝ => fun x => c * g x)
        (thresholdTailIntegrand_coe r)
      rw [h]
      apply Integrable.const_mul
      exact (integrable_indicator_iff measurableSet_Ioi).mpr (integrableOn_exp_neg_Ioi r)

/-- A finite-probability CDF formula for `exp (-R)`, including an atom at
`R = +∞` (which contributes zero). -/
lemma integral_expNegWithTop_eq_integral_cdf {Ω : Type*} [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] [Fintype Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    (R : Ω → WithTop ℝ) :
    (∫ ω, expNegWithTop (R ω) ∂μ) =
      ∫ (x : ℝ), μ.real {ω | R ω < (x : WithTop ℝ)} * Real.exp (-x) := by
  classical
  rw [integral_fintype .of_finite]
  simp_rw [expNegWithTop_eq_integral]
  calc
    (∑ ω, μ.real {ω} • ∫ x, thresholdTailIntegrand (R ω) x) =
        ∑ ω, ∫ x, μ.real {ω} * thresholdTailIntegrand (R ω) x := by
      apply Finset.sum_congr rfl
      intro ω hω
      rw [integral_const_mul]
      rfl
    _ = ∫ x, ∑ ω, μ.real {ω} * thresholdTailIntegrand (R ω) x := by
      symm
      apply integral_finsetSum
      intro ω hω
      exact integrable_thresholdTailIntegrand _ _
    _ = ∫ (x : ℝ), μ.real {ω | R ω < (x : WithTop ℝ)} * Real.exp (-x) := by
      apply integral_congr_ae
      apply Filter.Eventually.of_forall
      intro x
      calc
        (∑ ω, μ.real {ω} * thresholdTailIntegrand (R ω) x) =
            ∑ ω ∈ Finset.univ.filter (fun ω => R ω < (x : WithTop ℝ)),
              μ.real {ω} * Real.exp (-x) := by
          rw [Finset.sum_filter]
          apply Finset.sum_congr rfl
          intro ω hω
          by_cases h : R ω < (x : WithTop ℝ) <;>
            simp [thresholdTailIntegrand, h]
        _ = (∑ ω ∈ Finset.univ.filter (fun ω => R ω < (x : WithTop ℝ)),
              μ.real {ω}) * Real.exp (-x) := by
          rw [Finset.sum_mul]
        _ = μ.real {ω | R ω < (x : WithTop ℝ)} * Real.exp (-x) := by
          rw [sum_measureReal_singleton]
          congr 2
          ext ω
          simp

end ExpectationIdentity

section InnerIntegral

variable {β : Type*}

/-- The inner integral to which weak convergence of the initial positional
measures is applied in Step 1. -/
noncomputable def laplaceInner [Fintype ι] (f : ι → β → ℝ) (τ : ι → ℝ)
    (s : β) : ℝ :=
  ∫ x, (1 - Real.exp (-tailF (fun i => f i s) τ x)) * Real.exp (-x)

private noncomputable def exponentialTailBound (L : ℝ) : ℝ → ℝ :=
  (Set.Ioi L).indicator fun x => Real.exp (-x)

private lemma tailF_nonneg [Fintype ι] (f τ : ι → ℝ) (hf : ∀ i, 0 ≤ f i)
    (x : ℝ) : 0 ≤ tailF f τ x := by
  apply Finset.sum_nonneg
  intro i hi
  by_cases h : τ i < x
  · simpa [h] using hf i
  · simp [h]

private lemma tailF_eq_zero_of_le [Fintype ι] (f τ : ι → ℝ) {L x : ℝ}
    (hL : ∀ i, L ≤ τ i) (hx : x ≤ L) : tailF f τ x = 0 := by
  apply Finset.sum_eq_zero
  intro i hi
  rw [if_neg]
  exact not_lt_of_ge ((hx.trans (hL i)))

private lemma one_sub_exp_neg_bounds {u : ℝ} (hu : 0 ≤ u) :
    0 ≤ 1 - Real.exp (-u) ∧ 1 - Real.exp (-u) ≤ 1 := by
  have hpos := Real.exp_pos (-u)
  have hle : Real.exp (-u) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hu)
  constructor <;> linarith

private lemma laplaceIntegrand_aestronglyMeasurable [Fintype ι]
    (f τ : ι → ℝ) :
    AEStronglyMeasurable
      (fun x => (1 - Real.exp (-tailF f τ x)) * Real.exp (-x))
      MeasureTheory.volume := by
  apply Measurable.aestronglyMeasurable
  unfold tailF
  apply Measurable.mul
  · apply Measurable.sub measurable_const
    apply Real.measurable_exp.comp
    apply Measurable.neg
    apply Finset.measurable_fun_sum
    intro i hi
    exact Measurable.ite (measurableSet_lt measurable_const measurable_id)
      measurable_const measurable_const
  · fun_prop

private lemma exponentialTailBound_integrable (L : ℝ) :
    Integrable (exponentialTailBound L) := by
  rw [exponentialTailBound, integrable_indicator_iff measurableSet_Ioi]
  exact integrableOn_exp_neg_Ioi L

private lemma laplaceIntegrand_le_bound [Fintype ι] (f τ : ι → ℝ) (L x : ℝ)
    (hf : ∀ i, 0 ≤ f i) (hL : ∀ i, L ≤ τ i) :
    ‖(1 - Real.exp (-tailF f τ x)) * Real.exp (-x)‖ ≤ exponentialTailBound L x := by
  obtain ⟨hnonneg, hle⟩ := one_sub_exp_neg_bounds (tailF_nonneg f τ hf x)
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hnonneg (Real.exp_pos _).le)]
  by_cases hx : L < x
  · rw [exponentialTailBound, Set.indicator_of_mem (Set.mem_Ioi.mpr hx)]
    calc
      (1 - Real.exp (-tailF f τ x)) * Real.exp (-x) ≤ 1 * Real.exp (-x) :=
        mul_le_mul_of_nonneg_right hle (Real.exp_pos _).le
      _ = Real.exp (-x) := one_mul _
  · have hx' : x ≤ L := le_of_not_gt hx
    have hzero := tailF_eq_zero_of_le f τ hL hx'
    simp [exponentialTailBound, hx, hzero]

private lemma laplaceIntegrand_integrable [Fintype ι] (f τ : ι → ℝ) (L : ℝ)
    (hf : ∀ i, 0 ≤ f i) (hL : ∀ i, L ≤ τ i) :
    Integrable (fun x => (1 - Real.exp (-tailF f τ x)) * Real.exp (-x)) := by
  apply (exponentialTailBound_integrable L).mono'
    (laplaceIntegrand_aestronglyMeasurable f τ)
  exact Filter.Eventually.of_forall fun x =>
    laplaceIntegrand_le_bound f τ L x hf hL

/-- The inner integral is continuous in the position mark.  The explicit
cutoff `L` may be any lower bound for all thresholds. -/
lemma continuous_laplaceInner [Fintype ι] [TopologicalSpace β]
    [FirstCountableTopology β] (f : ι → β → ℝ) (τ : ι → ℝ)
    (hf : ∀ i s, 0 ≤ f i s) (hfc : ∀ i, Continuous (f i))
    (L : ℝ) (hL : ∀ i, L ≤ τ i) :
    Continuous (laplaceInner f τ) := by
  unfold laplaceInner
  apply continuous_of_dominated (bound := exponentialTailBound L)
  · intro s
    exact laplaceIntegrand_aestronglyMeasurable (fun i => f i s) τ
  · intro s
    exact Filter.Eventually.of_forall fun x =>
      laplaceIntegrand_le_bound (fun i => f i s) τ L x (fun i => hf i s) hL
  · exact exponentialTailBound_integrable L
  · apply Filter.Eventually.of_forall
    intro x
    apply Continuous.mul
    · apply Continuous.sub continuous_const
      apply Real.continuous_exp.comp
      apply Continuous.neg
      apply continuous_finsetSum
      intro i hi
      by_cases h : τ i < x
      · simpa [h] using hfc i
      · simp only [h]
        exact continuous_const
    · exact continuous_const

/-- The inner integral is nonnegative. -/
lemma laplaceInner_nonneg [Fintype ι] (f : ι → β → ℝ) (τ : ι → ℝ)
    (hf : ∀ i s, 0 ≤ f i s) (s : β) : 0 ≤ laplaceInner f τ s := by
  apply integral_nonneg
  intro x
  exact mul_nonneg (one_sub_exp_neg_bounds (tailF_nonneg _ _ (fun i => hf i s) x)).1
    (Real.exp_pos _).le

/-- Uniform bound used in the weak-convergence step. -/
lemma laplaceInner_le_exp [Fintype ι] (f : ι → β → ℝ) (τ : ι → ℝ)
    (hf : ∀ i s, 0 ≤ f i s) (L : ℝ) (hL : ∀ i, L ≤ τ i) (s : β) :
    laplaceInner f τ s ≤ Real.exp (-L) := by
  calc
    laplaceInner f τ s ≤ ∫ x, exponentialTailBound L x := by
      apply integral_mono_ae
        (laplaceIntegrand_integrable (fun i => f i s) τ L (fun i => hf i s) hL)
        (exponentialTailBound_integrable L)
      apply Filter.Eventually.of_forall
      intro x
      have hbound := laplaceIntegrand_le_bound (fun i => f i s) τ L x
        (fun i => hf i s) hL
      rw [Real.norm_eq_abs] at hbound
      exact (le_abs_self _).trans hbound
    _ = Real.exp (-L) := by
      rw [exponentialTailBound, integral_indicator measurableSet_Ioi]
      exact integral_exp_neg_Ioi L

end InnerIntegral

/-- **The expectation--integral identity in Step 1.**  At every position mark
`s`, the expectation of `exp (-R)` for the first selected threshold is exactly
the inner integral used in the Poisson Laplace functional. -/
lemma integral_expNeg_firstSelectedThreshold [Fintype ι] [DecidableEq ι]
    {β : Type*} (f : ι → β → ℝ) (τ : ι → ℝ)
    (hf : ∀ i s, 0 ≤ f i s) (s : β) :
    (∫ b, expNegWithTop (firstSelectedThreshold τ b)
      ∂selectionMeasure (fun i => selectionProbability (hf i s))) =
      laplaceInner f τ s := by
  rw [integral_expNegWithTop_eq_integral_cdf]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro x
  dsimp only
  have hset : {b | firstSelectedThreshold τ b < (x : WithTop ℝ)} =
      {b | (x : WithTop ℝ) ≤ firstSelectedThreshold τ b}ᶜ := by
    ext b
    simp [not_le]
  rw [hset, measureReal_compl (Set.toFinite _).measurableSet]
  have huniv : (selectionMeasure (fun i => selectionProbability (hf i s))).real
      Set.univ = 1 := by
    simp [measureReal_def]
  rw [huniv, firstSelectedThreshold_survival_real]

section Labels

variable {α : Type*}

/-- Independent selections for all family labels and all thresholds. -/
noncomputable def labelSelectionMeasure [Fintype α] [Fintype ι]
    (q : α → ι → I) : Measure (α → ι → Bool) :=
  Measure.pi fun a => selectionMeasure (q a)

instance [Fintype α] [Fintype ι] (q : α → ι → I) :
    IsProbabilityMeasure (labelSelectionMeasure q) := by
  unfold labelSelectionMeasure
  infer_instance

/-- Conditioned on the disappearance heights `x a`, this is the event that
`x a ≤ R a` for every family label. -/
def jointNoSelectionBefore [Fintype ι] (τ : ι → ℝ) (x : α → ℝ) :
    Set (α → ι → Bool) :=
  {b | ∀ a, b a ∈ noSelectionBefore τ (x a)}

private lemma jointNoSelectionBefore_eq_pi [Fintype α] [Fintype ι]
    (τ : ι → ℝ) (x : α → ℝ) :
    jointNoSelectionBefore τ x =
      Set.univ.pi (fun a => noSelectionBefore τ (x a)) := by
  ext b
  simp [jointNoSelectionBefore]

/-- Conditional joint Laplace identity for finitely many independent labels:
independent random thresholds turn a product of nested-tail exponentials into
one joint survival event. -/
lemma jointSelectionSurvival_real [Fintype α] [Fintype ι] [DecidableEq ι]
    (f : α → ι → ℝ) (τ : ι → ℝ) (x : α → ℝ)
    (hf : ∀ a i, 0 ≤ f a i) :
    (labelSelectionMeasure fun a i => selectionProbability (hf a i)).real
        (jointNoSelectionBefore τ x) =
      Real.exp (-∑ a, tailF (f a) τ (x a)) := by
  rw [Measure.real, jointNoSelectionBefore_eq_pi]
  rw [labelSelectionMeasure, Measure.pi_pi, ENNReal.toReal_prod]
  have hfactor : ∀ a ∈ (Finset.univ : Finset α),
      (selectionMeasure (fun i => selectionProbability (hf a i))
          (noSelectionBefore τ (x a))).toReal = Real.exp (-tailF (f a) τ (x a)) := by
    intro a ha
    exact selectionSurvival_real (f a) τ (hf a) (x a)
  rw [Finset.prod_congr rfl hfactor, ← Real.exp_sum, Finset.sum_neg_distrib]

/-- Linearity and coordinate marginalization give the exact mean of a weighted
sum of `exp (-R_a)`.  This is the finite-selection form of the manuscript's
`E Q_m` display. -/
lemma integral_weighted_expNeg_firstSelectedThreshold [Fintype α] [Fintype ι]
    [DecidableEq α] [DecidableEq ι] {β : Type*}
    (f : α → ι → β → ℝ) (τ : ι → ℝ)
    (hf : ∀ a i s, 0 ≤ f a i s) (s : β) (c : α → ℝ) :
    (∫ b, ∑ a, c a * expNegWithTop (firstSelectedThreshold τ (b a))
      ∂labelSelectionMeasure (fun a i => selectionProbability (hf a i s))) =
      ∑ a, c a * laplaceInner (f a) τ s := by
  classical
  calc
    (∫ b, ∑ a, c a * expNegWithTop (firstSelectedThreshold τ (b a))
        ∂labelSelectionMeasure (fun a i => selectionProbability (hf a i s))) =
        ∑ a, ∫ b, c a * expNegWithTop (firstSelectedThreshold τ (b a))
          ∂labelSelectionMeasure (fun a i => selectionProbability (hf a i s)) := by
      apply integral_finsetSum
      intro a ha
      apply Integrable.const_mul
      unfold labelSelectionMeasure
      exact integrable_comp_eval (X := fun _ : α => (ι → Bool))
        (μ := fun a' : α => selectionMeasure (fun i => selectionProbability (hf a' i s)))
        (i := a) (f := fun u : ι → Bool => expNegWithTop (firstSelectedThreshold τ u))
        .of_finite
    _ = ∑ a, c a * laplaceInner (f a) τ s := by
      apply Finset.sum_congr rfl
      intro a ha
      have hcoord :
          (∫ b, expNegWithTop (firstSelectedThreshold τ (b a))
            ∂labelSelectionMeasure (fun a i => selectionProbability (hf a i s))) =
            laplaceInner (f a) τ s := by
        unfold labelSelectionMeasure
        exact (integral_comp_eval (X := fun _ : α => (ι → Bool))
          (μ := fun a' : α => selectionMeasure (fun i => selectionProbability (hf a' i s)))
          (i := a) (f := fun u : ι → Bool => expNegWithTop (firstSelectedThreshold τ u))
          (measurable_of_finite _).aestronglyMeasurable).trans
            (integral_expNeg_firstSelectedThreshold (f a) τ (hf a) s)
      rw [integral_const_mul, hcoord]

/-- Every first selected threshold respects a common lower cutoff, including
when there is no selected threshold. -/
lemma le_firstSelectedThreshold [Fintype ι] [DecidableEq ι] (τ : ι → ℝ)
    (L : ℝ) (hL : ∀ i, L ≤ τ i) (b : ι → Bool) :
    (L : WithTop ℝ) ≤ firstSelectedThreshold τ b := by
  have hb : b ∈ noSelectionBefore τ L := by
    intro i hi
    exfalso
    exact (not_lt_of_ge (hL i)) hi
  rw [noSelectionBefore_eq_firstSelectedThreshold] at hb
  exact hb

private lemma expNegWithTop_mem_Icc {r : WithTop ℝ} {L : ℝ}
    (h : (L : WithTop ℝ) ≤ r) : expNegWithTop r ∈ Set.Icc 0 (Real.exp (-L)) := by
  induction r using WithTop.recTopCoe with
  | top => exact ⟨le_rfl, (Real.exp_pos _).le⟩
  | coe r =>
      have hr : L ≤ r := WithTop.coe_le_coe.mp h
      exact ⟨(Real.exp_pos _).le, Real.exp_le_exp.mpr (neg_le_neg hr)⟩

private lemma bounded_expNeg_firstSelectedThreshold [Fintype ι] [DecidableEq ι]
    (c : ℝ) (τ : ι → ℝ) (L : ℝ) (hL : ∀ i, L ≤ τ i) (b : ι → Bool) :
    c * expNegWithTop (firstSelectedThreshold τ b) ∈
      Set.Icc (-(|c| * Real.exp (-L))) (|c| * Real.exp (-L)) := by
  obtain ⟨h0, h1⟩ := expNegWithTop_mem_Icc (le_firstSelectedThreshold τ L hL b)
  apply abs_le.mp
  rw [abs_mul, abs_of_nonneg h0]
  exact mul_le_mul_of_nonneg_left h1 (abs_nonneg c)

/-- A cutoff-dependent second-moment bound for one independently selected
coordinate. -/
lemma variance_expNeg_firstSelectedThreshold_le [Fintype ι] [DecidableEq ι]
    (q : ι → I) (c : ℝ) (τ : ι → ℝ) (L : ℝ) (hL : ∀ i, L ≤ τ i) :
    ProbabilityTheory.variance
        (fun b => c * expNegWithTop (firstSelectedThreshold τ b))
        (selectionMeasure q) ≤ c ^ 2 * Real.exp (-2 * L) := by
  have hbounded : ∀ᵐ b ∂selectionMeasure q,
      c * expNegWithTop (firstSelectedThreshold τ b) ∈
        Set.Icc (-(|c| * Real.exp (-L))) (|c| * Real.exp (-L)) :=
    Filter.Eventually.of_forall (bounded_expNeg_firstSelectedThreshold c τ L hL)
  calc
    ProbabilityTheory.variance
        (fun b => c * expNegWithTop (firstSelectedThreshold τ b))
        (selectionMeasure q) ≤
        ((|c| * Real.exp (-L) - -(|c| * Real.exp (-L))) / 2) ^ 2 :=
      variance_le_sq_of_bounded hbounded (measurable_of_finite _).aemeasurable
    _ = (|c| * Real.exp (-L)) ^ 2 := by ring
    _ = c ^ 2 * Real.exp (-2 * L) := by
      rw [show -2 * L = -L + -L by ring, Real.exp_add, mul_pow, sq_abs]
      ring

/-- Independence of the label coordinates gives an exact sum of variances, and
the cutoff bound is summable without any additional moment assumptions. -/
lemma variance_weighted_expNeg_firstSelectedThreshold_le [Fintype α] [Fintype ι]
    [DecidableEq α] [DecidableEq ι] {β : Type*}
    (f : α → ι → β → ℝ) (τ : ι → ℝ)
    (hf : ∀ a i s, 0 ≤ f a i s) (s : β) (c : α → ℝ)
    (L : ℝ) (hL : ∀ i, L ≤ τ i) :
    ProbabilityTheory.variance
        (fun b => ∑ a, c a * expNegWithTop (firstSelectedThreshold τ (b a)))
        (labelSelectionMeasure (fun a i => selectionProbability (hf a i s))) ≤
      ∑ a, c a ^ 2 * Real.exp (-2 * L) := by
  classical
  have hmem : ∀ a, MemLp
      (fun u : ι → Bool => c a * expNegWithTop (firstSelectedThreshold τ u)) 2
      (selectionMeasure (fun i => selectionProbability (hf a i s))) := by
    intro a
    exact memLp_of_bounded
      (Filter.Eventually.of_forall (bounded_expNeg_firstSelectedThreshold (c a) τ L hL))
      (measurable_of_finite _).aestronglyMeasurable 2
  have hfun :
      (fun b : α → ι → Bool =>
        ∑ a, c a * expNegWithTop (firstSelectedThreshold τ (b a))) =
      ∑ a, fun b : α → ι → Bool =>
        c a * expNegWithTop (firstSelectedThreshold τ (b a)) := by
    ext b
    simp
  calc
    ProbabilityTheory.variance
        (fun b => ∑ a, c a * expNegWithTop (firstSelectedThreshold τ (b a)))
        (labelSelectionMeasure (fun a i => selectionProbability (hf a i s))) =
        ∑ a, ProbabilityTheory.variance
          (fun u : ι → Bool => c a * expNegWithTop (firstSelectedThreshold τ u))
          (selectionMeasure (fun i => selectionProbability (hf a i s))) := by
      unfold labelSelectionMeasure
      rw [hfun]
      exact variance_sum_pi (μ := fun a : α =>
        selectionMeasure (fun i => selectionProbability (hf a i s)))
        (X := fun a (u : ι → Bool) =>
          c a * expNegWithTop (firstSelectedThreshold τ u)) hmem
    _ ≤ ∑ a, c a ^ 2 * Real.exp (-2 * L) := by
      apply Finset.sum_le_sum
      intro a ha
      exact variance_expNeg_firstSelectedThreshold_le _ _ _ _ hL

end Labels

end Berw
