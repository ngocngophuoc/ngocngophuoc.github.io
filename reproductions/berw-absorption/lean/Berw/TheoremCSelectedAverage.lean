import Berw.TheoremCStep1
import Berw.TheoremB

/-!
# Selected-threshold averaging for Theorem C

This file joins the two-set actual-path R10 estimate to the extended-threshold
Step 1 Laplace identity.  Natural source positions are used only at the R10
interface; all marked labels remain the original `Fin (m + 1)` labels.
-/

namespace Berw

open scoped BigOperators
open MeasureTheory ProbabilityTheory Set Filter
open Berw.R10

set_option autoImplicit false
set_option maxHeartbeats 800000

/-- The label at a valid source position `1,...,m+1`; outside that range the
value is immaterial and is chosen to be the zero label. -/
noncomputable def positionLabel (m j : ℕ) : Fin (m + 1) :=
  if h : 1 ≤ j ∧ j ≤ m + 1 then ⟨j - 1, by omega⟩ else ⟨0, by omega⟩

@[simp] lemma positionLabel_val_add_one {m j : ℕ}
    (hj : 1 ≤ j ∧ j ≤ m + 1) :
    (positionLabel m j).val + 1 = j := by
  simp only [positionLabel, dif_pos hj]
  omega

@[simp] lemma positionLabel_val_add_one_fin {m : ℕ} (i : Fin (m + 1)) :
    positionLabel m (i.val + 1) = i := by
  apply Fin.ext
  have hi : 1 ≤ i.val + 1 ∧ i.val + 1 ≤ m + 1 := by omega
  have h := positionLabel_val_add_one (m := m) hi
  omega

/-- The real height of a finite extended threshold.  The value at `⊤` is
immaterial because its PGF argument and `expNegWithTop` weight vanish. -/
noncomputable def realHeightOfWithTop (R : WithTop ℝ) : ℝ :=
  WithTop.recTopCoe 0 id R

@[simp] lemma realHeightOfWithTop_top : realHeightOfWithTop (⊤ : WithTop ℝ) = 0 := rfl
@[simp] lemma realHeightOfWithTop_coe (x : ℝ) :
    realHeightOfWithTop (x : WithTop ℝ) = x := rfl

/-- The observed positions are initially occupied positions assigned a finite
threshold.  Top thresholds are deliberately omitted from the R10 product. -/
noncomputable def observedPositions {m : ℕ} (I : Finset ℕ)
    (R : Fin (m + 1) → WithTop ℝ) : Finset ℕ :=
  I.filter fun j => R (positionLabel m j) ≠ ⊤

/-- Heights in natural-position form, as required by R10. -/
noncomputable def observedHeights {m : ℕ} (R : Fin (m + 1) → WithTop ℝ) : ℕ → ℝ :=
  fun j => realHeightOfWithTop (R (positionLabel m j))

/-- The initial positional weights, with zero weight on labels which were not
initially occupied. -/
noncomputable def initialPositionWeights {m : ℕ} (p lam : ℝ) (I : Finset ℕ) :
    Fin (m + 1) → ℝ :=
  fun i => if i.val + 1 ∈ I then
    weight p lam ((i.val + 1 : ℕ) / ((m + 1 : ℕ) : ℝ)) else 0

/-- The exponential/Poisson exponent attached to any extended threshold
vector.  At `⊤` the corresponding term is zero. -/
noncomputable def selectedExtendedExponent {m : ℕ} (p lam scale : ℝ)
    (I : Finset ℕ) (R : Fin (m + 1) → WithTop ℝ) : ℝ :=
  ∑ i, (kappa p lam / scale * initialPositionWeights p lam I i) *
    expNegWithTop (R i)

lemma observedPositions_subset {m : ℕ} (I : Finset ℕ)
    (R : Fin (m + 1) → WithTop ℝ) : observedPositions I R ⊆ I :=
  Finset.filter_subset _ _

lemma mem_observedPositions_iff {m : ℕ} {I : Finset ℕ}
    {R : Fin (m + 1) → WithTop ℝ} {j : ℕ} :
    j ∈ observedPositions I R ↔ j ∈ I ∧ R (positionLabel m j) ≠ ⊤ := by
  simp [observedPositions]

lemma mem_observedPositions_fin_iff {m : ℕ} {I : Finset ℕ}
    {R : Fin (m + 1) → WithTop ℝ} (i : Fin (m + 1)) :
    i.val + 1 ∈ observedPositions I R ↔ i.val + 1 ∈ I ∧ R i ≠ ⊤ := by
  rw [mem_observedPositions_iff, positionLabel_val_add_one_fin]

lemma observedPositions_valid {m : ℕ} {I : Finset ℕ}
    (hI : ∀ j ∈ I, 1 ≤ j ∧ j ≤ m + 1) (R : Fin (m + 1) → WithTop ℝ) :
    ∀ j ∈ observedPositions I R, 1 ≤ j ∧ j ≤ m + 1 :=
  fun j hj => hI j (observedPositions_subset I R hj)

lemma selectedHeight_observedPositions {m : ℕ} {I : Finset ℕ}
    {R : Fin (m + 1) → WithTop ℝ} (i : Fin (m + 1))
    (hi : i.val + 1 ∈ observedPositions I R) :
    R10.selectedHeight (observedPositions I R) (observedHeights R) i =
      realHeightOfWithTop (R i) := by
  simp only [R10.selectedHeight, hi, ↓reduceIte, observedHeights,
    positionLabel_val_add_one_fin]

lemma initialPositionWeights_eq_weight {m : ℕ} {p lam : ℝ} {I : Finset ℕ}
    {i : Fin (m + 1)} (hi : i.val + 1 ∈ I) :
    initialPositionWeights p lam I i =
      weight p lam ((i.val + 1 : ℕ) / ((m + 1 : ℕ) : ℝ)) := by
  simp [initialPositionWeights, hi]

lemma initialPositionWeights_eq_zero {m : ℕ} {p lam : ℝ} {I : Finset ℕ}
    {i : Fin (m + 1)} (hi : i.val + 1 ∉ I) :
    initialPositionWeights p lam I i = 0 := by
  simp [initialPositionWeights, hi]

lemma initialPositionWeights_nonneg {m : ℕ} {p lam : ℝ}
    (hp : 0 < p) (hlam : 0 < lam) (I : Finset ℕ) (i : Fin (m + 1)) :
    0 ≤ initialPositionWeights p lam I i := by
  by_cases hi : i.val + 1 ∈ I
  · rw [initialPositionWeights_eq_weight hi]
    have hs : 0 ≤ ((i.val + 1 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ) := by positivity
    exact (mul_nonneg hp.le hs).trans (mul_pos_le_weight hp.le hlam.le hs)
  · simp [initialPositionWeights, hi]

/-- On an actual path started at `selectedInitialWindow I`, the extended
threshold product is exactly the two-set R10 integrand.  A finite threshold on
an initially absent label is harmless: that family has count zero forever. -/
lemma selectedObservationProduct_eq_observedR10Product {m : ℕ}
    (I : Finset ℕ) (R : Fin (m + 1) → WithTop ℝ) (lam scale : ℝ)
    (ξ : ℕ → Window (m + 1) (Fin (m + 1)))
    (hstart : ξ 0 = R10.selectedInitialWindow I) (hpath : IsBERWPath ξ) :
    selectedObservationProduct lam ((m + 1 : ℕ) : ℝ) scale R ξ =
      ∏ i, R10.selectedArgument (observedPositions I R) (fun _ => 0) i ^
        familyCount (ξ (R10.observationTime lam (m + 1) scale
          (R10.selectedHeight (observedPositions I R) (observedHeights R) i))) i := by
  classical
  unfold selectedObservationProduct
  apply Finset.prod_congr rfl
  intro i _hi
  by_cases hj : i.val + 1 ∈ observedPositions I R
  · have hR : R i ≠ ⊤ := (mem_observedPositions_fin_iff i).mp hj |>.2
    obtain ⟨x, hx⟩ := WithTop.ne_top_iff_exists.mp hR
    have hxi : R i = (x : WithTop ℝ) := hx.symm
    simp [R10.selectedArgument, hj, selectedHeight_observedPositions i hj,
      selectedObservationArgument, selectedObservationDeadline, hxi,
      observationDeadline, R10.observationTime, R10.observationTimeReal]
  · by_cases htop : R i = ⊤
    · simp [R10.selectedArgument, hj, selectedObservationArgument, htop]
    · have hiI : i.val + 1 ∉ I := by
        intro hiI
        exact hj ((mem_observedPositions_fin_iff i).mpr ⟨hiI, htop⟩)
      have hzero : familyCount (ξ 0) i = 0 := by
        rw [hstart, R10.selectedInitialWindow, familyCount_initialWindow]
        simp [hiI]
      have hfuture : ∀ n : ℕ, familyCount (ξ n) i = 0 := by
        intro n
        exact familyCount_eq_zero_of_le hpath i hzero (Nat.zero_le n)
      obtain ⟨x, hx⟩ := WithTop.ne_top_iff_exists.mp htop
      have hxi : R i = (x : WithTop ℝ) := hx.symm
      simp [R10.selectedArgument, hj, selectedObservationArgument, hxi, hfuture]

/-- The natural-position R10 sum is the extended-threshold exponent.  This
uses `g_p(0)=0`; no value at a top threshold enters either side. -/
lemma r10Sum_eq_selectedExtendedExponent {m : ℕ} (p lam scale : ℝ)
    (I : Finset ℕ) (R : Fin (m + 1) → WithTop ℝ)
    (hI : ∀ j ∈ I, 1 ≤ j ∧ j ≤ m + 1) :
    (kappa p lam / scale) * ∑ j ∈ observedPositions I R,
        weight p lam ((j : ℝ) / ((m + 1 : ℕ) : ℝ)) *
          Real.exp (-observedHeights R j) * (1 - geometricPGF p 0) =
      selectedExtendedExponent p lam scale I R := by
  classical
  let J := observedPositions I R
  let F : ℕ → ℝ := fun j =>
    weight p lam ((j : ℝ) / ((m + 1 : ℕ) : ℝ)) *
      Real.exp (-observedHeights R j) * (1 - geometricPGF p 0)
  have hJ : ∀ j ∈ J, 1 ≤ j ∧ j ≤ m + 1 := observedPositions_valid hI R
  have hsum := R10.sum_fin_positions J hJ F
  change (kappa p lam / scale) * ∑ j ∈ J, F j = _
  rw [← hsum]
  unfold selectedExtendedExponent
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _hi
  by_cases hj : i.val + 1 ∈ J
  · have hj' : i.val + 1 ∈ observedPositions I R := hj
    have hparts := (mem_observedPositions_fin_iff i).mp hj'
    obtain ⟨x, hx⟩ := WithTop.ne_top_iff_exists.mp hparts.2
    have hxi : R i = (x : WithTop ℝ) := hx.symm
    simp only [hj, ↓reduceIte, F, J, observedHeights,
      positionLabel_val_add_one_fin, hxi, realHeightOfWithTop_coe,
      expNegWithTop_coe, initialPositionWeights_eq_weight hparts.1,
      geometricPGF, mul_zero, zero_div, sub_zero, mul_one]
    ring
  · have hj' : i.val + 1 ∉ observedPositions I R := hj
    simp only [hj, ↓reduceIte]
    by_cases hiI : i.val + 1 ∈ I
    · have htop : R i = ⊤ := by
        by_contra hne
        exact hj' ((mem_observedPositions_fin_iff i).mpr ⟨hiI, hne⟩)
      simp [htop]
    · simp [initialPositionWeights, hiI]

lemma neg_r10Sum_eq_neg_selectedExtendedExponent {m : ℕ} (p lam scale : ℝ)
    (I : Finset ℕ) (R : Fin (m + 1) → WithTop ℝ)
    (hI : ∀ j ∈ I, 1 ≤ j ∧ j ≤ m + 1) :
    -(kappa p lam / scale) * ∑ j ∈ observedPositions I R,
        weight p lam ((j : ℝ) / ((m + 1 : ℕ) : ℝ)) *
          Real.exp (-observedHeights R j) * (1 - geometricPGF p 0) =
      -selectedExtendedExponent p lam scale I R := by
  rw [show -(kappa p lam / scale) * (∑ j ∈ observedPositions I R,
      weight p lam ((j : ℝ) / ((m + 1 : ℕ) : ℝ)) *
        Real.exp (-observedHeights R j) * (1 - geometricPGF p 0)) =
      -((kappa p lam / scale) * ∑ j ∈ observedPositions I R,
        weight p lam ((j : ℝ) / ((m + 1 : ℕ) : ℝ)) *
          Real.exp (-observedHeights R j) * (1 - geometricPGF p 0)) by ring,
    r10Sum_eq_selectedExtendedExponent p lam scale I R hI]

/-- **Uniform two-set R10 for extended thresholds on actual selected-window
paths.**  Finite thresholds form the observation set `J`; top thresholds are
omitted, while every initially occupied label remains in `I` and in the path
measure. -/
theorem exists_uniform_selectedExtendedThreshold_error {p B M : ℝ}
    (hp : 0 < p) (hp1 : p < 1) (hB : 0 < B) (hM : 0 < M) :
    ∃ lam a0 : ℝ, 0 < lam ∧ p * (Real.exp lam - 1) = lam ∧ 1 < a0 ∧
      0 < R10.observationDecayRate p lam ∧ R10.observationDecayRate p lam ≤ 1 ∧
      ∀ (m : ℕ) (a : ℝ), 1 ≤ m → a0 ≤ a → a ≤ ((m + 1 : ℕ) : ℝ) →
        ∀ (I : Finset ℕ) (R : Fin (m + 1) → WithTop ℝ),
          (∀ j ∈ I, 1 ≤ j ∧ j ≤ m + 1) →
          (∀ j ∈ observedPositions I R, |observedHeights R j| ≤ B) →
          (∑ j ∈ I, weight p lam ((j : ℝ) / ((m + 1 : ℕ) : ℝ))) ≤ M * a →
          let pn : NNReal := ⟨p, hp.le⟩
          let b : NNReal := pn / ((m + 1 : ℕ) : NNReal)
          let hb : ((m + 1 : ℕ) : NNReal) * b ≤ 1 := birthParam_mul_le pn hp1.le
          |(∫ ξ, selectedObservationProduct lam ((m + 1 : ℕ) : ℝ) a R ξ
              ∂berwPathMeasure (R10.selectedInitialWindow I :
                Window (m + 1) (Fin (m + 1))) b hb) -
            Real.exp (-selectedExtendedExponent p lam a I R)| ≤
          R10.jointProductDecayCoeff p lam B M * a ^ (-R10.observationDecayRate p lam) +
            R10.jointProductLogCoeff p lam B M *
              (Real.log a / ((m + 1 : ℕ) : ℝ)) := by
  obtain ⟨lam, a0, hlam, hroot, ha0, hc, hc1, hR10⟩ :=
    R10.exists_uniform_actual_prod_observationTime_error hp hp1 hB hM
  refine ⟨lam, a0, hlam, hroot, ha0, hc, hc1, ?_⟩
  intro m a hmm ha0a ham I R hI hheight hV
  let pn : NNReal := ⟨p, hp.le⟩
  let b : NNReal := pn / ((m + 1 : ℕ) : NNReal)
  let hb : ((m + 1 : ℕ) : NNReal) * b ≤ 1 := birthParam_mul_le pn hp1.le
  let μ := berwPathMeasure (R10.selectedInitialWindow I :
    Window (m + 1) (Fin (m + 1))) b hb
  have hbase := hR10 m a hmm ha0a ham I (observedPositions I R)
    (observedHeights R) (fun _ => 0) (observedPositions_subset I R) hI hheight
    (fun _ _ => le_rfl) (fun _ _ => zero_le_one) hV
  have hintegral : (∫ ξ, selectedObservationProduct lam ((m + 1 : ℕ) : ℝ) a R ξ ∂μ) =
      ∫ ξ, ∏ i, R10.selectedArgument (observedPositions I R) (fun _ => 0) i ^
        familyCount (ξ (R10.observationTime lam (m + 1) a
          (R10.selectedHeight (observedPositions I R) (observedHeights R) i))) i ∂μ := by
    apply integral_congr_ae
    filter_upwards [ae_isBERWPath_berwPathMeasure
      (R10.selectedInitialWindow I : Window (m + 1) (Fin (m + 1))) b hb,
      ae_theoremB_start I b hb] with ξ hpath hstart
    exact selectedObservationProduct_eq_observedR10Product I R lam a ξ hstart hpath
  change |(∫ ξ, selectedObservationProduct lam ((m + 1 : ℕ) : ℝ) a R ξ ∂μ) - _| ≤ _
  rw [hintegral]
  change |(∫ ξ, ∏ i, R10.selectedArgument (observedPositions I R) (fun _ => 0) i ^
      familyCount (ξ (R10.observationTime lam (m + 1) a
        (R10.selectedHeight (observedPositions I R) (observedHeights R) i))) i ∂μ) - _| ≤ _
  change |(∫ ξ, ∏ i, R10.selectedArgument (observedPositions I R) (fun _ => 0) i ^
      familyCount (ξ (R10.observationTime lam (m + 1) a
        (R10.selectedHeight (observedPositions I R) (observedHeights R) i))) i ∂μ) - _| ≤ _ at hbase
  rw [neg_r10Sum_eq_neg_selectedExtendedExponent p lam a I R hI] at hbase
  exact hbase

/-- Every zero/one selected observation product takes values in `[0,1]`. -/
lemma selectedObservationProduct_mem_Icc {m : ℕ} (lam memory scale : ℝ)
    (R : Fin (m + 1) → WithTop ℝ) (ξ : ℕ → Window (m + 1) (Fin (m + 1))) :
    selectedObservationProduct lam memory scale R ξ ∈ Set.Icc (0 : ℝ) 1 := by
  classical
  have hfactor (i : Fin (m + 1)) :
      selectedObservationArgument (R i) ^
        familyCount (ξ (selectedObservationDeadline lam memory scale (R i))) i ∈
          Set.Icc (0 : ℝ) 1 :=
    ⟨pow_nonneg (selectedObservationArgument_nonneg _) _,
      pow_le_one₀ (selectedObservationArgument_nonneg _)
        (selectedObservationArgument_le_one _)⟩
  exact ⟨Finset.prod_nonneg (fun i _ => (hfactor i).1),
    Finset.prod_le_one (fun i _ => (hfactor i).1) (fun i _ => (hfactor i).2)⟩

local instance selectedAverageWindowMeasurableSpace (m : ℕ) :
    MeasurableSpace (Window (m + 1) (Fin (m + 1))) := ⊤

local instance selectedAverageObservationStateMeasurableSpace (m : ℕ) (ι : Type*) :
    MeasurableSpace (ObservationState m ι) := ⊤

/-- For a fixed threshold vector the selected observation product is a
measurable finite-time readout of the canonical path. -/
lemma measurable_selectedObservationProduct {m : ℕ} (lam memory scale : ℝ)
    (R : Fin (m + 1) → WithTop ℝ) :
    Measurable (fun ξ : ℕ → Window (m + 1) (Fin (m + 1)) =>
      selectedObservationProduct lam memory scale R ξ) := by
  classical
  let n : Fin (m + 1) → ℕ := fun i => selectedObservationDeadline lam memory scale (R i)
  let z : Fin (m + 1) → ℝ := fun i => selectedObservationArgument (R i)
  let H : ℕ := ∑ i, n i
  have hH : ∀ i, n i ≤ H := by
    intro i
    exact Finset.single_le_sum (fun j _ => Nat.zero_le (n j)) (Finset.mem_univ i)
  have hEq : (fun ξ : ℕ → Window (m + 1) (Fin (m + 1)) =>
      selectedObservationProduct lam memory scale R ξ) =
      fun ξ => observedProduct n z H (pathObservationState n H ξ) := by
    funext ξ
    exact (observedProduct_on_path n z H hH ξ).symm
  rw [hEq]
  exact (measurable_of_finite (observedProduct n z H)).comp
    (measurable_pathObservationState n H)

/-- Measurability in the path variable extends to a product with a finite
selection space, without any measurable-structure assumption on the paths
beyond the canonical one. -/
lemma measurable_of_finite_selection {Ω Δ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Δ] [Fintype Δ] [MeasurableSingletonClass Δ]
    (F : Ω × Δ → ℝ) (hF : ∀ b, Measurable fun ξ => F (ξ, b)) :
    Measurable F := by
  classical
  have hset (b : Δ) : MeasurableSet {z : Ω × Δ | z.2 = b} := by
    exact measurable_snd (measurableSet_singleton b)
  have hterm (b : Δ) : Measurable (fun z : Ω × Δ =>
      if z.2 = b then F (z.1, b) else 0) :=
    Measurable.ite (hset b) ((hF b).comp measurable_fst) measurable_const
  have hsum : Measurable (fun z : Ω × Δ =>
      ∑ b, if z.2 = b then F (z.1, b) else 0) := by
    fun_prop
  convert hsum using 1
  ext z
  simp

/-- The two integration orders for the actual selected observation product.
Both measures are probabilities and the integrand is bounded by one. -/
lemma integral_selectedObservationProduct_swap {m : ℕ} {Δ : Type*}
    [Fintype Δ] [MeasurableSpace Δ] [MeasurableSingletonClass Δ]
    (μ : Measure (ℕ → Window (m + 1) (Fin (m + 1)))) [IsProbabilityMeasure μ]
    (ν : Measure Δ) [IsProbabilityMeasure ν]
    (lam memory scale : ℝ) (R : Δ → Fin (m + 1) → WithTop ℝ) :
    (∫ b, ∫ ξ, selectedObservationProduct lam memory scale (R b) ξ ∂μ ∂ν) =
      ∫ ξ, ∫ b, selectedObservationProduct lam memory scale (R b) ξ ∂ν ∂μ := by
  let F : (ℕ → Window (m + 1) (Fin (m + 1))) × Δ → ℝ := fun z =>
    selectedObservationProduct lam memory scale (R z.2) z.1
  have hFmeas : Measurable F := measurable_of_finite_selection F (fun b =>
    measurable_selectedObservationProduct lam memory scale (R b))
  have hF : ∀ z, F z ∈ Set.Icc (-1 : ℝ) 1 := by
    intro z
    have h := selectedObservationProduct_mem_Icc lam memory scale (R z.2) z.1
    exact ⟨by linarith [h.1], h.2⟩
  have hswap := integral_thinning_swap μ ν F 1 hF hFmeas
  exact hswap.2.1.symm.trans hswap.2.2

/-- A uniform pointwise error bound averages over any finite probability
space.  The constant is not multiplied by the cardinality of that space. -/
lemma abs_integral_sub_integral_le_of_uniform {Δ : Type*} [Fintype Δ]
    [MeasurableSpace Δ] [MeasurableSingletonClass Δ]
    (ν : Measure Δ) [IsProbabilityMeasure ν] (A B : Δ → ℝ) (C : ℝ)
    (h : ∀ b, |A b - B b| ≤ C) :
    |(∫ b, A b ∂ν) - ∫ b, B b ∂ν| ≤ C := by
  rw [← integral_sub (Integrable.of_finite) (Integrable.of_finite)]
  calc
    |∫ b, (A b - B b) ∂ν| ≤ ∫ b, |A b - B b| ∂ν := abs_integral_le_integral_abs
    _ ≤ ∫ _b, C ∂ν := by
      apply integral_mono_ae Integrable.of_finite.abs (integrable_const C)
      exact Filter.Eventually.of_forall h
    _ = C := by simp

lemma observedHeights_firstSelectedThreshold_le {m : ℕ} {δ : Type*}
    [Fintype δ] [DecidableEq δ] (τ : δ → ℝ) (B : ℝ)
    (hτ : ∀ k, |τ k| ≤ B) (I : Finset ℕ) (b : Fin (m + 1) → δ → Bool) :
    ∀ j ∈ observedPositions I (fun i => firstSelectedThreshold τ (b i)),
      |observedHeights (fun i => firstSelectedThreshold τ (b i)) j| ≤ B := by
  intro j hj
  have hR := (mem_observedPositions_iff.mp hj).2
  rcases firstSelectedThreshold_eq_top_or_coe τ (b (positionLabel m j)) with htop | ⟨k, hk⟩
  · exact (hR htop).elim
  · simp only [observedHeights, hk, realHeightOfWithTop_coe]
    exact hτ k

lemma selectedExtendedExponent_firstSelectedThreshold {m : ℕ} {δ : Type*}
    [Fintype δ] [DecidableEq δ] (p lam scale : ℝ) (I : Finset ℕ)
    (τ : δ → ℝ) (b : Fin (m + 1) → δ → Bool) :
    selectedExtendedExponent p lam scale I (fun i => firstSelectedThreshold τ (b i)) =
      selectedThresholdQ τ (fun i => kappa p lam / scale *
        initialPositionWeights p lam I i) b := rfl

/-- **Selected-threshold averaging on the actual marked BERW configuration.**
For every fixed finite threshold family, the R10 error averages without loss,
and the selection-side Taylor estimate gives the exponential of the exact
Poisson mean.  The left integral is the actual disappearance point measure;
no vague-convergence or tightness premise occurs. -/
theorem exists_uniform_selectedThreshold_markedLaplace_error
    {p B M : ℝ} {δ β : Type*} [Fintype δ] [DecidableEq δ]
    [MeasurableSpace β] [MeasurableSingletonClass β]
    (hp : 0 < p) (hp1 : p < 1) (hB : 0 < B) (hM : 0 < M) :
    ∃ lam a0 : ℝ, 0 < lam ∧ p * (Real.exp lam - 1) = lam ∧ 1 < a0 ∧
      0 < R10.observationDecayRate p lam ∧ R10.observationDecayRate p lam ≤ 1 ∧
      ∀ (m : ℕ) (a : ℝ), 1 ≤ m → a0 ≤ a → a ≤ ((m + 1 : ℕ) : ℝ) →
        ∀ (I : Finset ℕ) (f : δ → β → ℝ) (τ : δ → ℝ) (pos : Fin (m + 1) → β) (L : ℝ),
          (∀ j ∈ I, 1 ≤ j ∧ j ≤ m + 1) →
          (∀ k, |τ k| ≤ B) →
          (∑ j ∈ I, weight p lam ((j : ℝ) / ((m + 1 : ℕ) : ℝ))) ≤ M * a →
          (∀ k, 0 ≤ ((m + 1 : ℕ) : ℝ) / lam * (Real.log a + τ k)) →
          (∀ k s, 0 ≤ f k s) → (∀ k, L ≤ τ k) →
          let pn : NNReal := ⟨p, hp.le⟩
          let b : NNReal := pn / ((m + 1 : ℕ) : NNReal)
          let hb : ((m + 1 : ℕ) : NNReal) * b ≤ 1 := birthParam_mul_le pn hp1.le
          |(∫ ξ, Real.exp (-(∫ z, markedTailTest f τ z
              ∂disappearancePointMeasure ξ Finset.univ pos lam ((m + 1 : ℕ) : ℝ) a))
              ∂berwPathMeasure (R10.selectedInitialWindow I :
                Window (m + 1) (Fin (m + 1))) b hb) -
            Real.exp (-∑ i, (kappa p lam / a * initialPositionWeights p lam I i) *
              laplaceInner f τ (pos i))| ≤
          R10.jointProductDecayCoeff p lam B M * a ^ (-R10.observationDecayRate p lam) +
            R10.jointProductLogCoeff p lam B M *
              (Real.log a / ((m + 1 : ℕ) : ℝ)) +
            (((kappa p lam / a) ^ 2 * ∑ i : Fin (m + 1),
              (initialPositionWeights p lam I i) ^ 2 * Real.exp (-2 * L)) / 2) := by
  obtain ⟨lam, a0, hlam, hroot, ha0, hc, hc1, hext⟩ :=
    exists_uniform_selectedExtendedThreshold_error hp hp1 hB hM
  refine ⟨lam, a0, hlam, hroot, ha0, hc, hc1, ?_⟩
  intro m a hmm ha0a ham I f τ pos L hI hτB hV hτtime hf hL
  let pn : NNReal := ⟨p, hp.le⟩
  let b : NNReal := pn / ((m + 1 : ℕ) : NNReal)
  let hb : ((m + 1 : ℕ) : NNReal) * b ≤ 1 := birthParam_mul_le pn hp1.le
  let μ := berwPathMeasure (R10.selectedInitialWindow I :
    Window (m + 1) (Fin (m + 1))) b hb
  let Δ := Fin (m + 1) → δ → Bool
  let R : Δ → Fin (m + 1) → WithTop ℝ := fun selections i =>
    firstSelectedThreshold τ (selections i)
  let ν : Measure Δ := labelSelectionMeasure
    (fun i k => selectionProbability (hf k (pos i)))
  let w : Fin (m + 1) → ℝ := initialPositionWeights p lam I
  let c : Fin (m + 1) → ℝ := fun i => kappa p lam / a * w i
  let A : Δ → ℝ := fun selections => ∫ ξ,
    selectedObservationProduct lam ((m + 1 : ℕ) : ℝ) a (R selections) ξ ∂μ
  let Q : Δ → ℝ := fun selections => selectedThresholdQ τ c selections
  let E : ℝ :=
    R10.jointProductDecayCoeff p lam B M * a ^ (-R10.observationDecayRate p lam) +
      R10.jointProductLogCoeff p lam B M * (Real.log a / ((m + 1 : ℕ) : ℝ))
  have hpoint : ∀ selections, |A selections - Real.exp (-Q selections)| ≤ E := by
    intro selections
    have h := hext m a hmm ha0a ham I (R selections) hI
      (observedHeights_firstSelectedThreshold_le τ B hτB I selections) hV
    change |A selections - Real.exp (-Q selections)| ≤ E
    simpa only [A, Q, R, c, w, E, μ, b, hb, pn,
      selectedExtendedExponent_firstSelectedThreshold] using h
  have havg := abs_integral_sub_integral_le_of_uniform ν A
    (fun selections => Real.exp (-Q selections)) E hpoint
  have hswap : (∫ selections, A selections ∂ν) =
      ∫ ξ, ∫ selections,
        selectedObservationProduct lam ((m + 1 : ℕ) : ℝ) a (R selections) ξ ∂ν ∂μ :=
    integral_selectedObservationProduct_swap μ ν lam ((m + 1 : ℕ) : ℝ) a R
  have hstep := berwPathMeasure_selectedThreshold_laplace
    (R10.selectedInitialWindow I : Window (m + 1) (Fin (m + 1))) b hb
    f τ hf pos lam ((m + 1 : ℕ) : ℝ) a hlam (by positivity) hτtime
  have hactual : (∫ selections, A selections ∂ν) =
      ∫ ξ, Real.exp (-(∫ z, markedTailTest f τ z
        ∂disappearancePointMeasure ξ Finset.univ pos lam ((m + 1 : ℕ) : ℝ) a)) ∂μ := by
    rw [hswap]
    exact hstep
  rw [hactual] at havg
  have ha : 0 < a := by linarith
  have hκ : 0 < kappa p lam := R10.kappa_pos_of_root hp hp1 hlam
  have hw : ∀ i, 0 ≤ w i := initialPositionWeights_nonneg hp hlam I
  have hTaylor := abs_integral_exp_neg_normalizedSelectedThresholdQ_sub_exp_mean_le
    (fun _ : Fin (m + 1) => f) τ (fun _ => hf) pos (kappa p lam) a w
    hκ.le ha hw L hL
  change |(∫ selections, Real.exp (-Q selections) ∂ν) -
    Real.exp (-∑ i, c i * laplaceInner f τ (pos i))| ≤
      (((kappa p lam / a) ^ 2 * ∑ i, w i ^ 2 * Real.exp (-2 * L)) / 2) at hTaylor
  change |(∫ ξ, Real.exp (-(∫ z, markedTailTest f τ z
      ∂disappearancePointMeasure ξ Finset.univ pos lam ((m + 1 : ℕ) : ℝ) a)) ∂μ) -
    Real.exp (-∑ i, c i * laplaceInner f τ (pos i))| ≤ E + _
  calc
    |(∫ ξ, Real.exp (-(∫ z, markedTailTest f τ z
        ∂disappearancePointMeasure ξ Finset.univ pos lam ((m + 1 : ℕ) : ℝ) a)) ∂μ) -
      Real.exp (-∑ i, c i * laplaceInner f τ (pos i))| ≤
        |(∫ ξ, Real.exp (-(∫ z, markedTailTest f τ z
          ∂disappearancePointMeasure ξ Finset.univ pos lam ((m + 1 : ℕ) : ℝ) a)) ∂μ) -
          ∫ selections, Real.exp (-Q selections) ∂ν| +
        |(∫ selections, Real.exp (-Q selections) ∂ν) -
          Real.exp (-∑ i, c i * laplaceInner f τ (pos i))| := abs_sub_le _ _ _
    _ ≤ E + (((kappa p lam / a) ^ 2 * ∑ i,
        w i ^ 2 * Real.exp (-2 * L)) / 2) := add_le_add havg hTaylor

end Berw
