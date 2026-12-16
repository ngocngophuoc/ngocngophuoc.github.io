import Berw.TheoremCSelectedAverage
import Berw.TheoremCTightness
import Berw.TheoremCStep2Approx

/-!
# Sequence-level Laplace limits for Theorem C

The first main result passes the exact selected-window approximation to the
limit for every finite family of nonnegative continuous tail coefficients.
-/

namespace Berw

open scoped BigOperators BoundedContinuousFunction Topology
open MeasureTheory ProbabilityTheory Set Filter

set_option autoImplicit false
set_option maxHeartbeats 800000

lemma sum_initialPositionWeights {m : ℕ} {p lam : ℝ} (I : Finset ℕ)
    (hI : ∀ j ∈ I, 1 ≤ j ∧ j ≤ m + 1) :
    (∑ i : Fin (m + 1), initialPositionWeights p lam I i) =
      ∑ j ∈ I, weight p lam ((j : ℝ) / ((m + 1 : ℕ) : ℝ)) := by
  exact R10.sum_fin_positions I hI
    (fun j => weight p lam ((j : ℝ) / ((m + 1 : ℕ) : ℝ)))

lemma initialPositionWeights_le_one_of_root {m : ℕ} {p lam : ℝ}
    (hp : 0 < p) (hlam : 0 < lam)
    (hroot : p * (Real.exp lam - 1) = lam) (I : Finset ℕ)
    (i : Fin (m + 1)) : initialPositionWeights p lam I i ≤ 1 := by
  by_cases hi : i.val + 1 ∈ I
  · rw [initialPositionWeights_eq_weight hi]
    apply R10.weight_le_one_of_root hp hlam hroot (by positivity)
    exact (div_le_one (by positivity)).2 (by exact_mod_cast i.isLt)
  · simp [initialPositionWeights, hi]

/-- The second-moment term in the selected-threshold estimate is `O(1/a)`. -/
lemma normalizedSelectedThresholdQ_secondMoment_le_inv_scale
    {α : Type*} [Fintype α] (κ scale W M L : ℝ) (w : α → ℝ)
    (hκ : 0 ≤ κ) (hscale : 0 < scale) (hw : ∀ a, 0 ≤ w a)
    (hW : 0 ≤ W) (hwW : ∀ a, w a ≤ W) (hsum : ∑ a, w a ≤ M * scale) :
    ((κ / scale) ^ 2 * ∑ a, w a ^ 2 * Real.exp (-2 * L)) / 2 ≤
      (κ ^ 2 * W * M * Real.exp (-2 * L)) / (2 * scale) := by
  have hsum2 : ∑ a, w a ^ 2 ≤ W * (M * scale) :=
    (sum_sq_le_mul_sum_of_nonneg w W hw hwW).trans
      (mul_le_mul_of_nonneg_left hsum hW)
  have hsume : (∑ a, w a ^ 2 * Real.exp (-2 * L)) ≤
      (W * (M * scale)) * Real.exp (-2 * L) := by
    calc
      (∑ a, w a ^ 2 * Real.exp (-2 * L)) =
          (∑ a, w a ^ 2) * Real.exp (-2 * L) := by rw [Finset.sum_mul]
      _ ≤ (W * (M * scale)) * Real.exp (-2 * L) :=
        mul_le_mul_of_nonneg_right hsum2 (Real.exp_pos _).le
  have hleft : (κ / scale) ^ 2 * (∑ a, w a ^ 2 * Real.exp (-2 * L)) ≤
      (κ / scale) ^ 2 * ((W * (M * scale)) * Real.exp (-2 * L)) :=
    mul_le_mul_of_nonneg_left hsume (sq_nonneg _)
  calc
    ((κ / scale) ^ 2 * ∑ a, w a ^ 2 * Real.exp (-2 * L)) / 2 ≤
        ((κ / scale) ^ 2 * ((W * (M * scale)) * Real.exp (-2 * L))) / 2 :=
      div_le_div_of_nonneg_right hleft (by norm_num)
    _ = (κ ^ 2 * W * M * Real.exp (-2 * L)) / (2 * scale) := by
      field_simp [hscale.ne']

/-- **Actual finite-tail Laplace limit.** Along deterministic selected
windows with source-admissible scales, weak convergence of the exact atomic
initial profiles implies convergence of the Laplace functional of the actual
disappearance configuration for every finite nonnegative continuous tail
test. Only finitely many small indices are discarded by the eventual R10
hypotheses. -/
theorem tendsto_selectedThreshold_markedLaplace
    {p B M : ℝ} {δ β : Type*} [Fintype δ] [DecidableEq δ]
    [MeasurableSpace β] [MeasurableSingletonClass β]
    [TopologicalSpace β] [OpensMeasurableSpace β]
    [CompactSpace β] [FirstCountableTopology β]
    (hp : 0 < p) (hp1 : p < 1) (hB : 0 < B) (hM : 0 < M)
    (a : ℕ → ℝ) (ha : Tendsto a atTop atTop)
    (ha_le : ∀ m, a m ≤ (((m + 1 : ℕ) : ℝ)))
    (J : ℕ → Finset ℕ)
    (hJ : ∀ m, ∀ j ∈ J m, 1 ≤ j ∧ j ≤ m + 1)
    (pos : (m : ℕ) → Fin (m + 1) → β)
    (ν : FiniteMeasure β) (f : δ → β → ℝ) (τ : δ → ℝ) (L : ℝ)
    (hτB : ∀ k, |τ k| ≤ B) (hfc : ∀ k, Continuous (f k))
    (hf : ∀ k s, 0 ≤ f k s) (hL : ∀ k, L ≤ τ k) :
    ∃ lam : ℝ, 0 < lam ∧ p * (Real.exp lam - 1) = lam ∧
      ((∀ m, ∑ j ∈ J m, weight p lam ((j : ℝ) / (((m + 1 : ℕ) : ℝ))) ≤
          M * a m) →
        Tendsto (fun m => initialProfileFiniteMeasure (a m)
          (initialPositionWeights p lam (J m)) (pos m)) atTop (𝓝 ν) →
        Tendsto (fun m => ∫ ξ, Real.exp (-(∫ z, markedTailTest f τ z
            ∂disappearancePointMeasure ξ Finset.univ (pos m) lam
              (((m + 1 : ℕ) : ℝ)) (a m)))
          ∂selectedBerwPathMeasure hp.le hp1.le m (J m)) atTop
          (𝓝 (Real.exp (-kappa p lam *
            ∫ s, laplaceInner f τ s ∂(ν : Measure β))))) := by
  classical
  obtain ⟨lam, a0, hlam, hroot, ha0, hc, hc1, happrox⟩ :=
    exists_uniform_selectedThreshold_markedLaplace_error
      (δ := δ) (β := β) hp hp1 hB hM
  refine ⟨lam, hlam, hroot, ?_⟩
  intro hV hprofile
  let w : (m : ℕ) → Fin (m + 1) → ℝ := fun m => initialPositionWeights p lam (J m)
  let mean : ℕ → ℝ := fun m => ∑ i : Fin (m + 1),
    (kappa p lam / a m * w m i) * laplaceInner f τ (pos m i)
  let A : ℕ → ℝ := fun m => ∫ ξ, Real.exp (-(∫ z, markedTailTest f τ z
      ∂disappearancePointMeasure ξ Finset.univ (pos m) lam
        (((m + 1 : ℕ) : ℝ)) (a m)))
    ∂selectedBerwPathMeasure hp.le hp1.le m (J m)
  let E : ℕ → ℝ := fun m =>
    R10.jointProductDecayCoeff p lam B M *
        a m ^ (-R10.observationDecayRate p lam) +
      R10.jointProductLogCoeff p lam B M *
        (Real.log (a m) / (((m + 1 : ℕ) : ℝ))) +
      (kappa p lam ^ 2 * 1 * M * Real.exp (-2 * L)) / (2 * a m)
  have hw0 : ∀ m i, 0 ≤ w m i := fun m i =>
    initialPositionWeights_nonneg hp hlam (J m) i
  have hw1 : ∀ m i, w m i ≤ 1 := fun m i =>
    initialPositionWeights_le_one_of_root hp hlam hroot (J m) i
  have hwsum : ∀ m, ∑ i, w m i ≤ M * a m := by
    intro m
    rw [sum_initialPositionWeights (J m) (hJ m)]
    exact hV m
  have hE1 : Tendsto (fun m =>
      R10.jointProductDecayCoeff p lam B M * a m ^ (-R10.observationDecayRate p lam) +
      R10.jointProductLogCoeff p lam B M *
        (Real.log (a m) / (((m + 1 : ℕ) : ℝ)))) atTop (𝓝 0) :=
    tendsto_theoremB_error_components a ha ha_le _ _ _ hc
  have hE2 : Tendsto (fun m =>
      (kappa p lam ^ 2 * 1 * M * Real.exp (-2 * L)) / (2 * a m)) atTop (𝓝 0) := by
    simpa using tendsto_normalizedSelectedThresholdQ_error_bound ha
      (kappa p lam) 1 M L
  have hE : Tendsto E atTop (𝓝 0) := by
    simpa only [E, add_zero] using hE1.add hE2
  have hpre : ∀ᶠ m in atTop, 1 ≤ m ∧ a0 ≤ a m ∧ 1 ≤ a m ∧
      ∀ k, 0 ≤ (((m + 1 : ℕ) : ℝ)) / lam * (Real.log (a m) + τ k) := by
    filter_upwards [eventually_ge_atTop 1,
      ha.eventually (eventually_ge_atTop (max a0 (max 1 (Real.exp B))))] with m hm hma
    have ha0m : a0 ≤ a m := (le_max_left _ _).trans hma
    have ha1 : 1 ≤ a m := ((le_max_left 1 (Real.exp B)).trans
      (le_max_right a0 _)).trans hma
    have hae : Real.exp B ≤ a m := ((le_max_right 1 (Real.exp B)).trans
      (le_max_right a0 _)).trans hma
    have hlog : B ≤ Real.log (a m) := by
      have h := Real.log_le_log (Real.exp_pos B) hae
      rwa [Real.log_exp] at h
    refine ⟨hm, ha0m, ha1, fun k => mul_nonneg (by positivity) ?_⟩
    have hk := (abs_le.mp (hτB k)).1
    linarith
  have herr : ∀ᶠ m in atTop, |A m - Real.exp (-mean m)| ≤ E m := by
    filter_upwards [hpre] with m hm
    obtain ⟨hm1, ha0m, ha1, htime⟩ := hm
    have hbase := happrox m (a m) hm1 ha0m (ha_le m) (J m) f τ (pos m) L
      (hJ m) hτB (hV m) htime hf hL
    have hκ : 0 < kappa p lam := R10.kappa_pos_of_root hp hp1 hlam
    have hsecond := normalizedSelectedThresholdQ_secondMoment_le_inv_scale
      (α := Fin (m + 1)) (kappa p lam) (a m) 1 M L (w m)
      hκ.le (zero_lt_one.trans_le ha1) (hw0 m) zero_le_one (hw1 m) (hwsum m)
    change |A m - Real.exp (-mean m)| ≤ E m
    dsimp only [E]
    exact hbase.trans (add_le_add (le_refl _) hsecond)
  have hmean : Tendsto mean atTop
      (𝓝 (kappa p lam * ∫ s, laplaceInner f τ s ∂(ν : Measure β))) := by
    have hlim := tendsto_scaled_integral_laplaceInner hprofile (kappa p lam)
      f τ hf hfc L hL
    apply hlim.congr'
    filter_upwards [ha.eventually (eventually_ge_atTop 1)] with m hma
    have hscale : 0 < a m := zero_lt_one.trans_le hma
    have hint := integral_initialProfileMeasure (a m) (w m) (pos m) hscale
      (hw0 m) (laplaceInnerBCF f τ hf hfc L hL)
    simp only [laplaceInnerBCF_apply] at hint
    change kappa p lam * (∫ s, laplaceInner f τ s
      ∂(initialProfileFiniteMeasure (a m) (w m) (pos m) : Measure β)) = mean m
    rw [initialProfileFiniteMeasure_coe, hint, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    ring
  have hdiff : Tendsto (fun m => A m - Real.exp (-mean m)) atTop (𝓝 0) := by
    apply (tendsto_zero_iff_abs_tendsto_zero _).2
    exact squeeze_zero' (Filter.Eventually.of_forall fun m => abs_nonneg _) herr hE
  have hexp : Tendsto (fun m => Real.exp (-mean m)) atTop
      (𝓝 (Real.exp (-(kappa p lam *
        ∫ s, laplaceInner f τ s ∂(ν : Measure β))))) := by
    exact (Real.continuous_exp.tendsto _).comp hmean.neg
  change Tendsto A atTop (𝓝 (Real.exp (-kappa p lam *
    ∫ s, laplaceInner f τ s ∂(ν : Measure β))))
  convert hdiff.add hexp using 1 <;> simp

/-- Combine several threshold families, with nonnegative scalar multipliers,
into one finite threshold family indexed by pairs. -/
noncomputable def combinedTailCoefficients {α δ β : Type*}
    (u : α → ℝ) (f : α → δ → β → ℝ) : α × δ → β → ℝ :=
  fun q s => u q.1 * f q.1 q.2 s

noncomputable def combinedTailThresholds {α δ : Type*} (τ : δ → ℝ) : α × δ → ℝ :=
  fun q => τ q.2

lemma tailFWithTop_combined {α δ : Type*} [Fintype α] [Fintype δ]
    [DecidableEq α] [DecidableEq δ] (u : α → ℝ) (f : α → δ → ℝ) (τ : δ → ℝ)
    (x : WithTop ℝ) :
    tailFWithTop (fun q => u q.1 * f q.1 q.2) (combinedTailThresholds τ) x =
      ∑ r, u r * tailFWithTop (f r) τ x := by
  induction x using WithTop.recTopCoe with
  | top =>
      simp only [tailFWithTop_top, Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro r hr
      rw [Finset.mul_sum]
  | coe x =>
      simp only [tailFWithTop_coe, tailF, combinedTailThresholds,
        Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro r hr
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k hk
      by_cases h : τ k < x <;> simp [h]

lemma markedTailTest_combined {α δ β : Type*} [Fintype α] [Fintype δ]
    [DecidableEq α] [DecidableEq δ] (u : α → ℝ) (f : α → δ → β → ℝ)
    (τ : δ → ℝ) (z : β × WithTop ℝ) :
    markedTailTest (combinedTailCoefficients u f) (combinedTailThresholds τ) z =
      ∑ r, u r * markedTailTest (f r) τ z := by
  simpa only [markedTailTest, combinedTailCoefficients] using
    tailFWithTop_combined u (fun r k => f r k z.1) τ z.2

lemma integral_disappearance_markedTailTest_combined
    {m : ℕ} {α δ β : Type*} [Fintype α] [Fintype δ]
    [DecidableEq α] [DecidableEq δ] [MeasurableSpace β] [MeasurableSingletonClass β]
    (u : α → ℝ) (f : α → δ → β → ℝ) (τ : δ → ℝ)
    (ξ : ℕ → Window (m + 1) (Fin (m + 1))) (pos : Fin (m + 1) → β)
    (lam scale : ℝ) :
    (∫ z, markedTailTest (combinedTailCoefficients u f) (combinedTailThresholds τ) z
      ∂disappearancePointMeasure ξ Finset.univ pos lam (((m + 1 : ℕ) : ℝ)) scale) =
      ∑ r, u r * ∫ z, markedTailTest (f r) τ z
        ∂disappearancePointMeasure ξ Finset.univ pos lam
          (((m + 1 : ℕ) : ℝ)) scale := by
  classical
  simp_rw [integral_disappearancePointMeasure_any, markedTailTest_combined,
    Finset.mul_sum]
  rw [Finset.sum_comm]

/-- Joint Laplace limit for finitely many actual tail-test integrals and all
fixed nonnegative multipliers. This is the transform input for the signed
staircase step; the exponent is that of the combined test, not a sum of the
separate nonlinear inner integrals. -/
theorem tendsto_joint_selectedThreshold_markedLaplace
    {p B M : ℝ} {α δ β : Type*} [Fintype α] [DecidableEq α]
    [Fintype δ] [DecidableEq δ]
    [MeasurableSpace β] [MeasurableSingletonClass β]
    [TopologicalSpace β] [OpensMeasurableSpace β]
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
    (hL : ∀ k, L ≤ τ k) :
    ∃ lam : ℝ, 0 < lam ∧ p * (Real.exp lam - 1) = lam ∧
      ((∀ m, ∑ j ∈ J m, weight p lam ((j : ℝ) / (((m + 1 : ℕ) : ℝ))) ≤
          M * a m) →
        Tendsto (fun m => initialProfileFiniteMeasure (a m)
          (initialPositionWeights p lam (J m)) (pos m)) atTop (𝓝 ν) →
        Tendsto (fun m => ∫ ξ, Real.exp (-∑ r, u r * (∫ z, markedTailTest (f r) τ z
            ∂disappearancePointMeasure ξ Finset.univ (pos m) lam
              (((m + 1 : ℕ) : ℝ)) (a m)))
          ∂selectedBerwPathMeasure hp.le hp1.le m (J m)) atTop
          (𝓝 (Real.exp (-kappa p lam * ∫ s, laplaceInner
            (combinedTailCoefficients u f) (combinedTailThresholds τ) s
              ∂(ν : Measure β))))) := by
  let F : α × δ → β → ℝ := combinedTailCoefficients u f
  let T : α × δ → ℝ := combinedTailThresholds τ
  have hF0 : ∀ q s, 0 ≤ F q s := by
    intro q s
    change 0 ≤ u q.1 * f q.1 q.2 s
    exact mul_nonneg (hu q.1) (hf q.1 q.2 s)
  have hFc : ∀ q, Continuous (F q) := by
    intro q
    change Continuous (fun s => u q.1 * f q.1 q.2 s)
    exact continuous_const.mul (hfc q.1 q.2)
  have hTB : ∀ q, |T q| ≤ B := fun q => hτB q.2
  have hTL : ∀ q, L ≤ T q := fun q => hL q.2
  obtain ⟨lam, hlam, hroot, hlim⟩ := tendsto_selectedThreshold_markedLaplace
    hp hp1 hB hM a ha ha_le J hJ pos ν F T L hTB hFc hF0 hTL
  refine ⟨lam, hlam, hroot, ?_⟩
  intro hV hprofile
  have h := hlim hV hprofile
  apply h.congr'
  filter_upwards [] with m
  apply integral_congr_ae
  filter_upwards [] with ξ
  rw [integral_disappearance_markedTailTest_combined]

local instance compactLimitWindowMeasurableSpace (m : ℕ) (ι : Type*) :
    MeasurableSpace (Window m ι) := ⊤

/-- Finite level sets of an actual labelled family extinction time are
measurable.  This uses the stopping-time theorem with the maximal filtration. -/
lemma measurableSet_familyDeath_le {m : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (i : ι) (n : ℕ) :
    MeasurableSet {ξ : ℕ → Window (m + 1) ι | familyDeath ξ i ≤ (n : WithTop ℕ)} := by
  let f : Filtration ℕ (inferInstance : MeasurableSpace (ℕ → Window (m + 1) ι)) := ⊤
  have hu : Adapted f (fun n (ξ : ℕ → Window (m + 1) ι) => familyCount (ξ n) i) := by
    intro n
    have hw : Measurable (fun ξ : ℕ → Window (m + 1) ι => ξ n) :=
      measurable_pi_apply _
    exact (measurable_of_countable (fun w : Window (m + 1) ι => familyCount w i)).comp hw
  have hs := Adapted.isStoppingTime_hittingAfter (f := f) (n := 0) hu
    (measurableSet_singleton 0)
  exact hs n

/-- Actual family extinction times are measurable as `WithTop ℕ` random
variables. -/
lemma measurable_familyDeath_compactLimit {m : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι] (i : ι) :
    Measurable (fun ξ : ℕ → Window (m + 1) ι => familyDeath ξ i) := by
  apply measurable_of_Iic
  intro x
  induction x using WithTop.recTopCoe with
  | top => simp
  | coe n => exact measurableSet_familyDeath_le i n

/-- Rescaling an extended natural extinction time is measurable. -/
lemma measurable_rescaledDeathTime_compactLimit (lam memory scale : ℝ) :
    Measurable (fun T : WithTop ℕ => rescaledDeathTime lam memory scale T) := by
  unfold rescaledDeathTime
  apply WithTop.measurable_of_measurable_comp_coe
  simp only [WithTop.recTopCoe_coe]
  fun_prop

/-- Extended real tail sums are measurable, including the top value. -/
lemma measurable_tailFWithTop {δ : Type*} [Fintype δ] [DecidableEq δ]
    (f : δ → ℝ) (τ : δ → ℝ) : Measurable (tailFWithTop f τ) := by
  apply WithTop.measurable_of_measurable_comp_coe
  simp only [tailFWithTop_coe]
  unfold tailF
  apply Finset.measurable_fun_sum
  intro k hk
  exact Measurable.ite (measurableSet_lt measurable_const measurable_id)
    measurable_const measurable_const

/-- The actual integral of a finite tail test is measurable on the canonical
path space; no finite-time truncation is hidden in this statement. -/
lemma measurable_integral_markedTailTest
    {m : ℕ} {δ β : Type*} [Fintype δ] [DecidableEq δ]
    [MeasurableSpace β] [MeasurableSingletonClass β]
    (f : δ → β → ℝ) (τ : δ → ℝ) (pos : Fin (m + 1) → β) (lam scale : ℝ) :
    Measurable (fun ξ : ℕ → Window (m + 1) (Fin (m + 1)) =>
      ∫ z, markedTailTest f τ z ∂disappearancePointMeasure ξ Finset.univ pos lam
        (((m + 1 : ℕ) : ℝ)) scale) := by
  have heq : (fun ξ : ℕ → Window (m + 1) (Fin (m + 1)) =>
      ∫ z, markedTailTest f τ z ∂disappearancePointMeasure ξ Finset.univ pos lam
        (((m + 1 : ℕ) : ℝ)) scale) =
      (fun ξ => ∑ i : Fin (m + 1), tailFWithTop (fun k => f k (pos i)) τ
        (rescaledDeathTime lam (((m + 1 : ℕ) : ℝ)) scale (familyDeath ξ i))) := by
    funext ξ
    exact integral_markedTailTest f τ pos lam (((m + 1 : ℕ) : ℝ)) scale ξ
  rw [heq]
  apply Finset.measurable_sum
  intro i hi
  exact (measurable_tailFWithTop (fun k => f k (pos i)) τ).comp
    ((measurable_rescaledDeathTime_compactLimit lam (((m + 1 : ℕ) : ℝ)) scale).comp
      (measurable_familyDeath_compactLimit i))

/-- Joint measurability of finitely many actual tail integrals. -/
lemma measurable_actualTailVector
    {m : ℕ} {α δ β : Type*} [Fintype α] [Fintype δ] [DecidableEq α]
    [DecidableEq δ] [MeasurableSpace β] [MeasurableSingletonClass β]
    (f : α → δ → β → ℝ) (τ : δ → ℝ) (pos : Fin (m + 1) → β) (lam scale : ℝ) :
    Measurable (fun (ξ : ℕ → Window (m + 1) (Fin (m + 1))) (r : α) =>
      ∫ z, markedTailTest (f r) τ z ∂disappearancePointMeasure ξ Finset.univ pos lam
        (((m + 1 : ℕ) : ℝ)) scale) := by
  apply measurable_pi_lambda
  intro r
  exact measurable_integral_markedTailTest (f r) τ pos lam scale

/-- Nonnegativity of a finite marked tail test with nonnegative coefficients. -/
lemma markedTailTest_nonneg {δ β : Type*} [Fintype δ] [DecidableEq δ]
    (f : δ → β → ℝ) (τ : δ → ℝ) (hf : ∀ k s, 0 ≤ f k s)
    (z : β × WithTop ℝ) : 0 ≤ markedTailTest f τ z := by
  rcases z with ⟨s, x⟩
  induction x using WithTop.recTopCoe with
  | top =>
      exact Finset.sum_nonneg fun k _ => hf k s
  | coe x =>
      change 0 ≤ tailF (fun k => f k s) τ x
      apply Finset.sum_nonneg
      intro k hk
      by_cases h : τ k < x <;> simp [tailF, h, hf k s]

/-- A tail test with coefficients bounded by `C k` is dominated by the sum of
those bounds times the strict tail indicator at any common lower threshold. -/
lemma markedTailTest_le_sum_coeff_indicator {δ β : Type*} [Fintype δ] [DecidableEq δ]
    (f : δ → β → ℝ) (τ : δ → ℝ) (C : δ → ℝ) (L : ℝ)
    (hC : ∀ k s, f k s ≤ C k) (hC0 : ∀ k, 0 ≤ C k)
    (hL : ∀ k, L ≤ τ k) (s : β) (x : WithTop ℝ) :
    markedTailTest f τ (s, x) ≤ (∑ k, C k) * strictTailIndicator L x := by
  induction x using WithTop.recTopCoe with
  | top =>
      rw [strictTailIndicator_of_lt (WithTop.coe_lt_top L), mul_one]
      exact Finset.sum_le_sum fun k _ => hC k s
  | coe x =>
      by_cases hx : L < x
      · rw [strictTailIndicator_of_lt (WithTop.coe_lt_coe.mpr hx), mul_one]
        apply Finset.sum_le_sum
        intro k hk
        by_cases hkx : τ k < x
        · simpa [markedTailTest, tailFWithTop, tailF, hkx] using hC k s
        · simp [markedTailTest, tailFWithTop, tailF, hkx, hC0 k]
      · have hxle : x ≤ L := le_of_not_gt hx
        have hzero : tailF (fun k => f k s) τ x = 0 := by
          unfold tailF
          apply Finset.sum_eq_zero
          intro k hk
          rw [if_neg]
          exact not_lt_of_ge (hxle.trans (hL k))
        rw [markedTailTest, tailFWithTop_coe, hzero]
        have hi : strictTailIndicator L (x : WithTop ℝ) = 0 := by
          apply strictTailIndicator_of_not_lt
          exact not_lt_of_ge (WithTop.coe_le_coe.mpr hxle)
        rw [hi, mul_zero]

/-- Deterministic domination of an actual tail integral by the number of actual
marked points above the common lower threshold. -/
lemma integral_markedTailTest_le_card_marksAbove
    {m : ℕ} {δ β : Type*} [Fintype δ] [DecidableEq δ]
    [MeasurableSpace β] [MeasurableSingletonClass β]
    (f : δ → β → ℝ) (τ : δ → ℝ) (C : δ → ℝ) (L : ℝ)
    (hC : ∀ k s, f k s ≤ C k) (hC0 : ∀ k, 0 ≤ C k) (hL : ∀ k, L ≤ τ k)
    (ξ : ℕ → Window (m + 1) (Fin (m + 1))) (pos : Fin (m + 1) → β)
    (lam scale : ℝ) :
    (∫ z, markedTailTest f τ z ∂disappearancePointMeasure ξ Finset.univ pos lam
        (((m + 1 : ℕ) : ℝ)) scale) ≤
      (∑ k, C k) * (marksAbove ξ Finset.univ pos lam (((m + 1 : ℕ) : ℝ)) scale L).card := by
  classical
  rw [integral_disappearancePointMeasure_any]
  have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin (m + 1))))
    (fun i _ => markedTailTest_le_sum_coeff_indicator f τ C L hC hC0 hL (pos i)
      (rescaledDeathTime lam (((m + 1 : ℕ) : ℝ)) scale (familyDeath ξ i)))
  refine hsum.trans_eq ?_
  rw [← Finset.mul_sum]
  congr 1
  simp only [marksAbove, Finset.card_filter, Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro i hi
  by_cases h : (L : WithTop ℝ) <
      rescaledDeathTime lam (((m + 1 : ℕ) : ℝ)) scale (familyDeath ξ i)
  · rw [strictTailIndicator_of_lt h, if_pos h]
    norm_num
  · rw [strictTailIndicator_of_not_lt h, if_neg h]
    norm_num

end Berw

#print axioms Berw.integral_markedTailTest_le_card_marksAbove
#print axioms Berw.markedTailTest_nonneg
#print axioms Berw.measurable_integral_markedTailTest
#print axioms Berw.measurable_actualTailVector
#print axioms Berw.measurable_familyDeath_compactLimit
#print axioms Berw.tailFWithTop_combined
#print axioms Berw.markedTailTest_combined
#print axioms Berw.integral_disappearance_markedTailTest_combined
#print axioms Berw.tendsto_joint_selectedThreshold_markedLaplace
#print axioms Berw.sum_initialPositionWeights
#print axioms Berw.initialPositionWeights_le_one_of_root
#print axioms Berw.normalizedSelectedThresholdQ_secondMoment_le_inv_scale
#print axioms Berw.tendsto_selectedThreshold_markedLaplace
