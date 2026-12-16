import Berw.TheoremCObservations
import Berw.TheoremCLaplace

/-!
# Theorem C, Step 1: selected thresholds on actual BERW paths

This module joins the independent-threshold construction to the canonical
labelled BERW path. It treats `+∞` explicitly, both for a family which never
dies and for a label on which no threshold is selected.
-/

namespace Berw

open scoped BigOperators
open MeasureTheory ProbabilityTheory Set Filter

set_option autoImplicit false
set_option maxHeartbeats 800000

section ObservationDeadline

/-- The manuscript's observation deadline `n_m(a,x)`. Here `memory` and
`scale` are the real numbers `m` and `a`; `Nat.floor` is used, rather than an
integer floor followed by a potentially lossy conversion. -/
noncomputable def observationDeadline (lam memory scale x : ℝ) : ℕ :=
  ⌊memory / lam * (Real.log scale + x)⌋₊

/-- The exact real inequality behind the floor-indexed deadline. -/
lemma rescaledDeathTime_nat_le_iff (lam memory scale x : ℝ)
    (hlam : 0 < lam) (hmemory : 0 < memory) (n : ℕ)
    (hx : 0 ≤ memory / lam * (Real.log scale + x)) :
    rescaledDeathTime lam memory scale (n : WithTop ℕ) ≤ (x : WithTop ℝ) ↔
      n ≤ observationDeadline lam memory scale x := by
  rw [rescaledDeathTime_nat, WithTop.coe_le_coe, observationDeadline,
    Nat.le_floor_iff hx, div_mul_eq_mul_div, le_div_iff₀ hlam]
  constructor <;> intro h
  · have hn : lam * (n : ℝ) / memory ≤ Real.log scale + x := by linarith
    have hn' := (div_le_iff₀ hmemory).mp hn
    nlinarith
  · have hn' : lam * (n : ℝ) ≤ (Real.log scale + x) * memory := by nlinarith
    have hn := (div_le_iff₀ hmemory).mpr hn'
    linarith

/-- For a finite height, comparison of a rescaled extended extinction time is
exactly comparison with the natural observation deadline. No update or
absorption hypothesis is needed for this timeline equivalence. -/
lemma rescaledDeathTime_le_coe_iff (lam memory scale x : ℝ)
    (hlam : 0 < lam) (hmemory : 0 < memory)
    (hx : 0 ≤ memory / lam * (Real.log scale + x)) (T : WithTop ℕ) :
    rescaledDeathTime lam memory scale T ≤ (x : WithTop ℝ) ↔
      T ≤ (observationDeadline lam memory scale x : WithTop ℕ) := by
  induction T using WithTop.recTopCoe with
  | top => simp
  | coe n =>
      simpa only [Nat.cast_withTop, WithTop.coe_le_coe] using
        (rescaledDeathTime_nat_le_iff lam memory scale x hlam hmemory n hx)

/-- On an actual BERW path, the selected-height event is vanishing of the
family count at precisely the manuscript's floor-indexed observation time. -/
lemma rescaledDeathTime_le_coe_iff_count (lam memory scale x : ℝ)
    (hlam : 0 < lam) (hmemory : 0 < memory)
    (hx : 0 ≤ memory / lam * (Real.log scale + x))
    {m : ℕ} {ι : Type*} [DecidableEq ι]
    {ξ : ℕ → Window (m + 1) ι} (hξ : IsBERWPath ξ) (i : ι) :
    rescaledDeathTime lam memory scale (familyDeath ξ i) ≤ (x : WithTop ℝ) ↔
      familyCount (ξ (observationDeadline lam memory scale x)) i = 0 := by
  rw [rescaledDeathTime_le_coe_iff lam memory scale x hlam hmemory hx,
    familyDeath_le_nat_iff hξ]

end ObservationDeadline

section ExtendedSelection

variable {δ α : Type*} [Fintype δ] [Fintype α] [DecidableEq δ]

/-- The nested test exponent, extended to `x = +∞`. At `+∞` every strict
threshold indicator is one, so the exponent is the sum of all weights. -/
noncomputable def tailFWithTop (f : δ → ℝ) (τ : δ → ℝ) (x : WithTop ℝ) : ℝ :=
  WithTop.recTopCoe (∑ i, f i) (fun x => tailF f τ x) x

omit [DecidableEq δ] in
@[simp] lemma tailFWithTop_top (f τ : δ → ℝ) :
    tailFWithTop f τ ⊤ = ∑ i, f i := rfl

omit [DecidableEq δ] in
@[simp] lemma tailFWithTop_coe (f τ : δ → ℝ) (x : ℝ) :
    tailFWithTop f τ (x : WithTop ℝ) = tailF f τ x := rfl

/-- A strict majorant for a finite list of thresholds. -/
noncomputable def thresholdMajorant (τ : δ → ℝ) : ℝ := ∑ i, |τ i| + 1

omit [DecidableEq δ] in
lemma threshold_lt_thresholdMajorant (τ : δ → ℝ) (i : δ) :
    τ i < thresholdMajorant τ := by
  have hi : |τ i| ≤ ∑ j, |τ j| :=
    Finset.single_le_sum (fun j _ => abs_nonneg (τ j)) (Finset.mem_univ i)
  have habs : τ i ≤ |τ i| := le_abs_self _
  unfold thresholdMajorant
  linarith

omit [DecidableEq δ] in
lemma tailF_thresholdMajorant (f τ : δ → ℝ) :
    tailF f τ (thresholdMajorant τ) = ∑ i, f i := by
  unfold tailF
  apply Finset.sum_congr rfl
  intro i hi
  simp [threshold_lt_thresholdMajorant τ i]

/-- At `+∞`, first-selected-threshold survival means that no threshold was
selected. Choosing a strict majorant identifies this with an ordinary
`noSelectionBefore` event. -/
lemma top_le_firstSelectedThreshold_iff (τ : δ → ℝ) (b : δ → Bool) :
    (⊤ : WithTop ℝ) ≤ firstSelectedThreshold τ b ↔
      b ∈ noSelectionBefore τ (thresholdMajorant τ) := by
  constructor
  · intro h i hi
    cases hbi : b i with
    | false => rfl
    | true =>
        exfalso
        have hmem : i ∈ selectedIndices b := (mem_selectedIndices b i).mpr hbi
        have hne : (selectedIndices b).Nonempty := ⟨i, hmem⟩
        have hle : firstSelectedThreshold τ b ≤ (τ i : WithTop ℝ) := by
          rw [firstSelectedThreshold, dif_pos hne]
          exact Finset.inf'_le _ hmem
        have htop : (⊤ : WithTop ℝ) ≤ (τ i : WithTop ℝ) := h.trans hle
        simp at htop
  · intro hb
    by_cases hne : (selectedIndices b).Nonempty
    · obtain ⟨i, hi⟩ := hne
      have hfalse := hb i (threshold_lt_thresholdMajorant τ i)
      have htrue := (mem_selectedIndices b i).mp hi
      simp [hfalse] at htrue
    · simp [firstSelectedThreshold, hne]

/-- Independent-selection survival at an extended real height. The finite
case is `firstSelectedThreshold_survival_real`; the `+∞` case is proved from
the same actual product selection measure, not by a limiting assertion. -/
lemma firstSelectedThreshold_survival_withTop_real
    (f τ : δ → ℝ) (hf : ∀ i, 0 ≤ f i) (x : WithTop ℝ) :
    (selectionMeasure fun i => selectionProbability (hf i)).real
        {b | x ≤ firstSelectedThreshold τ b} =
      Real.exp (-tailFWithTop f τ x) := by
  induction x using WithTop.recTopCoe with
  | coe x => exact firstSelectedThreshold_survival_real f τ hf x
  | top =>
      have hset : {b | (⊤ : WithTop ℝ) ≤ firstSelectedThreshold τ b} =
          noSelectionBefore τ (thresholdMajorant τ) := by
        ext b
        exact top_le_firstSelectedThreshold_iff τ b
      rw [hset, selectionSurvival_real f τ hf, tailFWithTop_top,
        tailF_thresholdMajorant]

/-- Joint survival of independent first selected thresholds at extended real
heights. -/
def jointThresholdSurvival (τ : δ → ℝ) (x : α → WithTop ℝ) :
    Set (α → δ → Bool) :=
  {b | ∀ a, x a ≤ firstSelectedThreshold τ (b a)}

omit [Fintype α] in
lemma jointThresholdSurvival_eq_pi (τ : δ → ℝ) (x : α → WithTop ℝ) :
    jointThresholdSurvival τ x =
      Set.univ.pi (fun a => {b | x a ≤ firstSelectedThreshold τ b}) := by
  ext b
  simp [jointThresholdSurvival]

/-- The extended-height joint selection law, with no finiteness assumption on
any observed disappearance height. -/
lemma jointSelectionSurvival_withTop_real
    (f : α → δ → ℝ) (τ : δ → ℝ) (x : α → WithTop ℝ)
    (hf : ∀ a i, 0 ≤ f a i) :
    (labelSelectionMeasure fun a i => selectionProbability (hf a i)).real
        (jointThresholdSurvival τ x) =
      Real.exp (-∑ a, tailFWithTop (f a) τ (x a)) := by
  rw [Measure.real, jointThresholdSurvival_eq_pi]
  rw [labelSelectionMeasure, Measure.pi_pi, ENNReal.toReal_prod]
  have hfactor : ∀ a ∈ (Finset.univ : Finset α),
      (selectionMeasure (fun i => selectionProbability (hf a i))
          {b | x a ≤ firstSelectedThreshold τ b}).toReal =
        Real.exp (-tailFWithTop (f a) τ (x a)) := by
    intro a ha
    exact firstSelectedThreshold_survival_withTop_real (f a) τ (hf a) (x a)
  rw [Finset.prod_congr rfl hfactor, ← Real.exp_sum, Finset.sum_neg_distrib]

end ExtendedSelection

section FirstThresholdValues

variable {δ : Type*} [Fintype δ] [DecidableEq δ]

/-- A first selected threshold is either `+∞` or one of the finitely many
thresholds in the input list. -/
lemma firstSelectedThreshold_eq_top_or_coe (τ : δ → ℝ) (b : δ → Bool) :
    firstSelectedThreshold τ b = ⊤ ∨
      ∃ j, firstSelectedThreshold τ b = (τ j : WithTop ℝ) := by
  classical
  by_cases hne : (selectedIndices b).Nonempty
  · right
    obtain ⟨j, hj, hle⟩ :=
      (Finset.inf'_le_iff hne (f := fun j => (τ j : WithTop ℝ))).mp le_rfl
    refine ⟨j, ?_⟩
    rw [firstSelectedThreshold, dif_pos hne]
    exact le_antisymm (Finset.inf'_le _ hj) hle
  · left
    simp [firstSelectedThreshold, hne]

end FirstThresholdValues

section ActualPathStepOne

variable {m : ℕ} {ι δ β : Type*} [Fintype ι] [DecidableEq ι]
  [Fintype δ] [DecidableEq δ]

/-- A deadline assigned to an extended threshold. The value at `+∞` is
irrelevant because the corresponding PGF argument is one. -/
noncomputable def selectedObservationDeadline (lam memory scale : ℝ)
    (R : WithTop ℝ) : ℕ :=
  WithTop.recTopCoe 0 (fun x => observationDeadline lam memory scale x) R

/-- At a finite selected threshold the PGF argument is zero, giving the
extinction indicator. At `+∞` it is one, imposing no observation constraint. -/
noncomputable def selectedObservationArgument (R : WithTop ℝ) : ℝ :=
  WithTop.recTopCoe 1 (fun _ => 0) R

/-- Joint disappearance below the prescribed extended random thresholds. -/
def jointSelectedExtinction (lam memory scale : ℝ) (R : ι → WithTop ℝ) :
    Set (ℕ → Window (m + 1) ι) :=
  {ξ | ∀ i, rescaledDeathTime lam memory scale (familyDeath ξ i) ≤ R i}

/-- The actual distinct-time zero-PGF product associated with selected
thresholds. Natural-number deadlines are read directly from the thresholds. -/
noncomputable def selectedObservationProduct (lam memory scale : ℝ)
    (R : ι → WithTop ℝ) (ξ : ℕ → Window (m + 1) ι) : ℝ :=
  ∏ i, selectedObservationArgument (R i) ^
    familyCount (ξ (selectedObservationDeadline lam memory scale (R i))) i

/-- Pathwise finite-time identity: the selected zero-PGF product is exactly the
indicator of the joint `familyDeath` event. -/
lemma selectedObservationProduct_eq_indicator (lam memory scale : ℝ)
    (R : ι → WithTop ℝ) {ξ : ℕ → Window (m + 1) ι} (hξ : IsBERWPath ξ)
    (hR : ∀ i (x : ℝ), R i = (x : WithTop ℝ) →
      0 ≤ memory / lam * (Real.log scale + x))
    (hlam : 0 < lam) (hmemory : 0 < memory) :
    selectedObservationProduct lam memory scale R ξ =
      (jointSelectedExtinction lam memory scale R).indicator
        (1 : (ℕ → Window (m + 1) ι) → ℝ) ξ := by
  classical
  by_cases h : ξ ∈ jointSelectedExtinction lam memory scale R
  · rw [Set.indicator_of_mem h]
    apply Finset.prod_eq_one
    intro i hi
    have hiDeath := h i
    by_cases htop : R i = ⊤
    · simp [selectedObservationArgument, htop]
    · obtain ⟨x, hx⟩ := WithTop.ne_top_iff_exists.mp htop
      have hxi : R i = (x : WithTop ℝ) := hx.symm
      have hdead : rescaledDeathTime lam memory scale (familyDeath ξ i) ≤
          (x : WithTop ℝ) := by simpa [hxi] using hiDeath
      have hz := (rescaledDeathTime_le_coe_iff_count lam memory scale x
        hlam hmemory (hR i x hxi) hξ i).mp hdead
      simp [selectedObservationArgument, selectedObservationDeadline, hxi, hz]
  · rw [Set.indicator_of_notMem h]
    have hex : ∃ i, ¬rescaledDeathTime lam memory scale (familyDeath ξ i) ≤ R i := by
      simpa [jointSelectedExtinction] using h
    obtain ⟨i, hi⟩ := hex
    have htop : R i ≠ ⊤ := by
      intro ht
      exact hi (by simp [ht])
    obtain ⟨x, hx⟩ := WithTop.ne_top_iff_exists.mp htop
    have hxi : R i = (x : WithTop ℝ) := hx.symm
    have hcount : familyCount
        (ξ (selectedObservationDeadline lam memory scale (R i))) i ≠ 0 := by
      intro hz
      apply hi
      have hz' : familyCount (ξ (observationDeadline lam memory scale x)) i = 0 := by
        simpa [selectedObservationDeadline, hxi] using hz
      have hdead := (rescaledDeathTime_le_coe_iff_count lam memory scale x
        hlam hmemory (hR i x hxi) hξ i).mpr hz'
      simpa [hxi] using hdead
    rw [hxi] at hcount
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    simp [selectedObservationArgument, hxi, hcount]

/-- The nested-tail exponent of the actual marked disappearance configuration. -/
noncomputable def markedTailExponent (f : δ → β → ℝ) (τ : δ → ℝ)
    (pos : ι → β) (lam memory scale : ℝ) (ξ : ℕ → Window (m + 1) ι) : ℝ :=
  ∑ i, tailFWithTop (fun j => f j (pos i)) τ
    (rescaledDeathTime lam memory scale (familyDeath ξ i))

/-- **Conditional Step 1 identity on an actual path.** Independent first
selected thresholds convert the finite-time zero-PGF observation product into
the nested-tail Laplace exponential. This covers non-extinct labels at `+∞`. -/
lemma integral_selectedObservationProduct (f : δ → β → ℝ) (τ : δ → ℝ)
    (hf : ∀ j s, 0 ≤ f j s) (pos : ι → β) (lam memory scale : ℝ)
    (hlam : 0 < lam) (hmemory : 0 < memory)
    (hτ : ∀ j, 0 ≤ memory / lam * (Real.log scale + τ j))
    {ξ : ℕ → Window (m + 1) ι} (hξ : IsBERWPath ξ) :
    (∫ b, selectedObservationProduct lam memory scale
        (fun i => firstSelectedThreshold τ (b i)) ξ
      ∂labelSelectionMeasure (fun i j => selectionProbability (hf j (pos i)))) =
      Real.exp (-markedTailExponent f τ pos lam memory scale ξ) := by
  classical
  let μ := labelSelectionMeasure (fun i j => selectionProbability (hf j (pos i)))
  let x : ι → WithTop ℝ := fun i =>
    rescaledDeathTime lam memory scale (familyDeath ξ i)
  have hR : ∀ (b : ι → δ → Bool) (i : ι) (r : ℝ),
      firstSelectedThreshold τ (b i) = (r : WithTop ℝ) →
        0 ≤ memory / lam * (Real.log scale + r) := by
    intro b i r hr
    rcases firstSelectedThreshold_eq_top_or_coe τ (b i) with ht | ⟨j, hj⟩
    · rw [ht] at hr
      simp at hr
    · have hjr : τ j = r := WithTop.coe_inj.mp (hj.symm.trans hr)
      simpa [← hjr] using hτ j
  have hind : ∀ b : ι → δ → Bool,
      selectedObservationProduct lam memory scale
          (fun i => firstSelectedThreshold τ (b i)) ξ =
        (jointThresholdSurvival τ x).indicator (1 : (ι → δ → Bool) → ℝ) b := by
    intro b
    rw [selectedObservationProduct_eq_indicator lam memory scale _ hξ (hR b)
      hlam hmemory]
    by_cases hb : b ∈ jointThresholdSurvival τ x
    · have he : ξ ∈ jointSelectedExtinction lam memory scale
          (fun i => firstSelectedThreshold τ (b i)) := hb
      simp [Set.indicator_of_mem he, Set.indicator_of_mem hb]
    · have he : ξ ∉ jointSelectedExtinction lam memory scale
          (fun i => firstSelectedThreshold τ (b i)) := hb
      simp [Set.indicator_of_notMem he, Set.indicator_of_notMem hb]
  calc
    (∫ b, selectedObservationProduct lam memory scale
        (fun i => firstSelectedThreshold τ (b i)) ξ ∂μ) =
        ∫ b, (jointThresholdSurvival τ x).indicator
          (1 : (ι → δ → Bool) → ℝ) b ∂μ := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall hind
    _ = μ.real (jointThresholdSurvival τ x) :=
      integral_indicator_one (Set.toFinite _).measurableSet
    _ = Real.exp (-∑ i, tailFWithTop (fun j => f j (pos i)) τ (x i)) := by
      exact jointSelectionSurvival_withTop_real
        (fun i j => f j (pos i)) τ x (fun i j => hf j (pos i))
    _ = Real.exp (-markedTailExponent f τ pos lam memory scale ξ) := rfl

/-- The discontinuous rectangle test integrated against the actual marked
point configuration. It is finite-sum measurable only at the Dirac points, so
no continuity assertion is smuggled into Step 1. -/
noncomputable def markedTailTest (f : δ → β → ℝ) (τ : δ → ℝ) :
    β × WithTop ℝ → ℝ :=
  fun z => tailFWithTop (fun j => f j z.1) τ z.2

omit [DecidableEq δ] in
/-- The marked exponent is literally the integral of the rectangle test against
`disappearancePointMeasure`. -/
lemma integral_markedTailTest [MeasurableSpace β] [MeasurableSingletonClass β]
    (f : δ → β → ℝ) (τ : δ → ℝ) (pos : ι → β)
    (lam memory scale : ℝ) (ξ : ℕ → Window (m + 1) ι) :
    (∫ z, markedTailTest f τ z
      ∂disappearancePointMeasure ξ Finset.univ pos lam memory scale) =
      markedTailExponent f τ pos lam memory scale ξ := by
  classical
  unfold disappearancePointMeasure
  rw [integral_finsetSum_measure]
  · simp [markedTailTest, markedTailExponent]
  · intro i hi
    exact integrable_dirac (by simp)

local instance windowStepOneMeasurableSpace (m : ℕ) (ι : Type*) :
    MeasurableSpace (Window m ι) := ⊤

/-- **Canonical-path Step 1 Laplace identity.** The walk and the selections
are independent coordinates of the iterated expectation. All observation
indices are the genuine floor deadlines of the selected thresholds. -/
theorem berwPathMeasure_integral_selectedObservationProduct
    (η : Window (m + 1) ι) (b : NNReal)
    (hb : ((m + 1 : ℕ) : NNReal) * b ≤ 1)
    (f : δ → β → ℝ) (τ : δ → ℝ) (hf : ∀ j s, 0 ≤ f j s) (pos : ι → β)
    (lam memory scale : ℝ) (hlam : 0 < lam) (hmemory : 0 < memory)
    (hτ : ∀ j, 0 ≤ memory / lam * (Real.log scale + τ j)) :
    (∫ ξ, ∫ selections, selectedObservationProduct lam memory scale
        (fun i => firstSelectedThreshold τ (selections i)) ξ
        ∂labelSelectionMeasure (fun i j => selectionProbability (hf j (pos i)))
      ∂berwPathMeasure η b hb) =
      ∫ ξ, Real.exp (-markedTailExponent f τ pos lam memory scale ξ)
        ∂berwPathMeasure η b hb := by
  apply integral_congr_ae
  filter_upwards [ae_isBERWPath_berwPathMeasure η b hb] with ξ hξ
  exact integral_selectedObservationProduct f τ hf pos lam memory scale
    hlam hmemory hτ hξ

/-- The same identity with the right side written exactly as the Laplace
functional of the existing `disappearancePointMeasure`. -/
theorem berwPathMeasure_selectedThreshold_laplace
    [MeasurableSpace β] [MeasurableSingletonClass β]
    (η : Window (m + 1) ι) (b : NNReal)
    (hb : ((m + 1 : ℕ) : NNReal) * b ≤ 1)
    (f : δ → β → ℝ) (τ : δ → ℝ) (hf : ∀ j s, 0 ≤ f j s) (pos : ι → β)
    (lam memory scale : ℝ) (hlam : 0 < lam) (hmemory : 0 < memory)
    (hτ : ∀ j, 0 ≤ memory / lam * (Real.log scale + τ j)) :
    (∫ ξ, ∫ selections, selectedObservationProduct lam memory scale
        (fun i => firstSelectedThreshold τ (selections i)) ξ
        ∂labelSelectionMeasure (fun i j => selectionProbability (hf j (pos i)))
      ∂berwPathMeasure η b hb) =
      ∫ ξ, Real.exp (-(∫ z, markedTailTest f τ z
        ∂disappearancePointMeasure ξ Finset.univ pos lam memory scale))
        ∂berwPathMeasure η b hb := by
  rw [berwPathMeasure_integral_selectedObservationProduct η b hb f τ hf pos
    lam memory scale hlam hmemory hτ]
  apply integral_congr_ae
  filter_upwards [] with ξ
  rw [integral_markedTailTest]

end ActualPathStepOne

section SelectedObservationPGF

variable {m : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]

@[simp] lemma selectedObservationDeadline_top (lam memory scale : ℝ) :
    selectedObservationDeadline lam memory scale ⊤ = 0 := rfl

@[simp] lemma selectedObservationDeadline_coe (lam memory scale x : ℝ) :
    selectedObservationDeadline lam memory scale (x : WithTop ℝ) =
      observationDeadline lam memory scale x := rfl

@[simp] lemma selectedObservationArgument_top :
    selectedObservationArgument (⊤ : WithTop ℝ) = 1 := rfl

@[simp] lemma selectedObservationArgument_coe (x : ℝ) :
    selectedObservationArgument (x : WithTop ℝ) = 0 := rfl

lemma selectedObservationArgument_nonneg (R : WithTop ℝ) :
    0 ≤ selectedObservationArgument R := by
  induction R using WithTop.recTopCoe <;> simp

lemma selectedObservationArgument_le_one (R : WithTop ℝ) :
    selectedObservationArgument R ≤ 1 := by
  induction R using WithTop.recTopCoe <;> simp

omit [Fintype ι] in
/-- For a deterministic finite threshold vector, the selected disappearance
event is exactly the existing finite-deadline extinction event. -/
lemma jointSelectedExtinction_coe (lam memory scale : ℝ) (x : ι → ℝ)
    (hlam : 0 < lam) (hmemory : 0 < memory)
    (hx : ∀ i, 0 ≤ memory / lam * (Real.log scale + x i)) :
    jointSelectedExtinction (m := m) lam memory scale (fun i => (x i : WithTop ℝ)) =
      jointDeadlineExtinction (m := m)
        (fun i => observationDeadline lam memory scale (x i)) := by
  ext ξ
  simp only [jointSelectedExtinction, jointDeadlineExtinction, Set.mem_ofPred_eq]
  apply forall_congr'
  intro i
  exact rescaledDeathTime_le_coe_iff lam memory scale (x i) hlam hmemory (hx i)
    (familyDeath ξ i)

local instance windowSelectedPGFMeasurableSpace (m : ℕ) (ι : Type*) :
    MeasurableSpace (Window m ι) := ⊤

/-- Fixed finite selected thresholds recover the canonical path's exact joint
void probability from `berwPathMeasure_jointExtinction_real`. -/
theorem berwPathMeasure_jointSelectedExtinction_real
    (η : Window (m + 1) ι) (b : NNReal)
    (hb : ((m + 1 : ℕ) : NNReal) * b ≤ 1)
    (lam memory scale : ℝ) (x : ι → ℝ) (hlam : 0 < lam) (hmemory : 0 < memory)
    (hx : ∀ i, 0 ≤ memory / lam * (Real.log scale + x i)) :
    (berwPathMeasure η b hb).real
        (jointSelectedExtinction lam memory scale (fun i => (x i : WithTop ℝ))) =
      ∫ ξ, selectedObservationProduct lam memory scale (fun i => (x i : WithTop ℝ)) ξ
        ∂berwPathMeasure η b hb := by
  rw [jointSelectedExtinction_coe lam memory scale x hlam hmemory hx]
  simpa [selectedObservationProduct] using
    (berwPathMeasure_jointExtinction_real η b hb
      (fun i => observationDeadline lam memory scale (x i)))

/-- **R5 at every fixed random-threshold selection.** The actual zero/one
observation product has the multivariate PGF comparison at its own floor
observation times. This theorem makes no R8, R10, or asymptotic assumption. -/
theorem berwPathMeasure_selectedObservationProduct_comparison
    (η : Window (m + 1) ι) (b : NNReal)
    (hb : ((m + 1 : ℕ) : NNReal) * b ≤ 1)
    (lam memory scale : ℝ) (R : ι → WithTop ℝ) (H : ℕ)
    (hH : ∀ i, selectedObservationDeadline lam memory scale (R i) ≤ H) :
    0 ≤ independentRemaining (b : ℝ)
        (fun i => selectedObservationDeadline lam memory scale (R i))
        (fun i => selectedObservationArgument (R i)) 0 η -
        (∫ ξ, selectedObservationProduct lam memory scale R ξ
          ∂berwPathMeasure η b hb) ∧
      independentRemaining (b : ℝ)
        (fun i => selectedObservationDeadline lam memory scale (R i))
        (fun i => selectedObservationArgument (R i)) 0 η -
        (∫ ξ, selectedObservationProduct lam memory scale R ξ
          ∂berwPathMeasure η b hb) ≤
      ∑ s ∈ Finset.range H, ∫ ξ, observationActivity (b : ℝ)
        (fun i => selectedObservationDeadline lam memory scale (R i))
        (fun i => selectedObservationArgument (R i)) s ξ ^ 2
        ∂(trajectory η b hb s).toMeasure := by
  have hz0 : ∀ i, 0 ≤ selectedObservationArgument (R i) :=
    fun i => selectedObservationArgument_nonneg (R i)
  have hz1 : ∀ i, selectedObservationArgument (R i) ≤ 1 :=
    fun i => selectedObservationArgument_le_one (R i)
  simpa only [selectedObservationProduct] using
    (berwPathMeasure_multivariate_pgf_comparison η b hb
      (fun i => selectedObservationDeadline lam memory scale (R i))
      (z := fun i => selectedObservationArgument (R i)) hz0 hz1 H hH)

end SelectedObservationPGF

end Berw
