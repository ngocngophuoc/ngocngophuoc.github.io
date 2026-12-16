import Berw.Thresholds

namespace Berw

open scoped BigOperators ENNReal BoundedContinuousFunction Topology
open MeasureTheory ProbabilityTheory Set Filter

/-- Second-order Taylor residual for `x ↦ exp (-x)` on the nonnegative
half-line, with the sharp universal constant `1 / 2`. -/
lemma abs_exp_neg_taylor_residual_le {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    |Real.exp (-x) - Real.exp (-y) + (x - y) * Real.exp (-y)| ≤
      (x - y) ^ 2 / 2 := by
  let f : ℝ → ℝ := fun t => Real.exp ((-1) * t)
  have hf : ContDiff ℝ 2 f := by
    dsimp [f]
    fun_prop
  by_cases hxy : y = x
  · subst y
    simp
  obtain ⟨z, hz, hTaylor⟩ :=
    taylor_mean_remainder_lagrange_iteratedDeriv (f := f) (x := x) (x₀ := y)
      (n := 1) hxy hf.contDiffOn
  have hu : UniqueDiffOn ℝ (Set.uIcc y x) := uniqueDiffOn_uIcc hxy
  have hyu : y ∈ Set.uIcc y x := Set.left_mem_uIcc
  have hderiv : iteratedDerivWithin 1 f (Set.uIcc y x) y = -Real.exp (-y) := by
    rw [iteratedDerivWithin_one]
    have hd := (((hasDerivAt_id y).const_mul (-1 : ℝ)).exp.hasDerivWithinAt).derivWithin
      (hu y hyu)
    convert hd using 1 <;> dsimp [f] <;> ring_nf
  have hlinear : taylorWithinEval f 1 (Set.uIcc y x) y x =
      Real.exp (-y) - (x - y) * Real.exp (-y) := by
    rw [taylorWithinEval_succ]
    simp only [taylor_within_zero_eval, hderiv, Nat.factorial_zero, Nat.cast_one,
      mul_one, smul_eq_mul]
    dsimp [f]
    ring
  rw [hlinear] at hTaylor
  dsimp [f] at hTaylor
  simp only [iteratedDeriv_exp_const_mul] at hTaylor
  have hznonneg : 0 ≤ z := by
    change z ∈ Set.Ioo (min y x) (max y x) at hz
    exact (le_min hy hx).trans hz.1.le
  have hresid : Real.exp (-x) - Real.exp (-y) + (x - y) * Real.exp (-y) =
      Real.exp (-z) * (x - y) ^ 2 / 2 := by
    convert hTaylor using 1 <;> simp <;> ring_nf
  rw [hresid]
  rw [abs_div, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2)]
  rw [abs_mul, abs_of_nonneg (Real.exp_pos _).le, abs_sq]
  have hexp : Real.exp (-z) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hznonneg)
  exact div_le_div_of_nonneg_right
    (mul_le_of_le_one_left (sq_nonneg _) hexp) (by norm_num)

/-- The exponential mean is approximated by the exponential of the mean
with error at most half the variance, for a nonnegative square-integrable
random variable.  This is the probabilistic step used in both Theorem B
(for `D`) and Theorem C (for `Q_m`). -/
lemma abs_integral_exp_neg_sub_exp_neg_integral_le_variance_div_two
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Q : Ω → ℝ) (hQ : AEStronglyMeasurable Q μ) (hQ2 : MemLp Q 2 μ)
    (hQ0 : ∀ᵐ ω ∂μ, 0 ≤ Q ω) :
    |(∫ ω, Real.exp (-Q ω) ∂μ) - Real.exp (-(∫ ω, Q ω ∂μ))| ≤
      ProbabilityTheory.variance Q μ / 2 := by
  have hQi : Integrable Q μ := hQ2.integrable (by norm_num)
  have hm0 : 0 ≤ ∫ ω, Q ω ∂μ := integral_nonneg_of_ae hQ0
  have hexpQbound : ∀ᵐ ω ∂μ, Real.exp (-Q ω) ∈ Set.Icc (0 : ℝ) 1 := by
    filter_upwards [hQ0] with ω hω
    exact ⟨(Real.exp_pos _).le,
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr hω)⟩
  have hexpQ2 : MemLp (fun ω => Real.exp (-Q ω)) 2 μ := by
    apply memLp_of_bounded hexpQbound _ 2
    exact (Real.measurable_exp.comp_aemeasurable hQ.aemeasurable.neg).aestronglyMeasurable
  have hexpQi : Integrable (fun ω => Real.exp (-Q ω)) μ := by
    exact hexpQ2.integrable (by norm_num)
  let R : Ω → ℝ := fun ω =>
    Real.exp (-Q ω) - Real.exp (-(∫ ω, Q ω ∂μ)) +
      (Q ω - (∫ ω, Q ω ∂μ)) * Real.exp (-(∫ ω, Q ω ∂μ))
  have hcenterI : Integrable (fun ω => Q ω - (∫ ω, Q ω ∂μ)) μ :=
    hQi.sub (integrable_const _)
  have hlinearI : Integrable
      (fun ω => (Q ω - (∫ ω, Q ω ∂μ)) * Real.exp (-(∫ ω, Q ω ∂μ))) μ :=
    hcenterI.mul_const _
  have hRi : Integrable R μ := by
    dsimp [R]
    exact (hexpQi.sub (integrable_const _)).add hlinearI
  have hsqi : Integrable (fun ω => (Q ω - (∫ ω, Q ω ∂μ)) ^ 2) μ := by
    exact (hQ2.sub (memLp_const _)).integrable_sq
  have hmean : (∫ ω, R ω ∂μ) =
      (∫ ω, Real.exp (-Q ω) ∂μ) - Real.exp (-(∫ ω, Q ω ∂μ)) := by
    dsimp [R]
    rw [integral_add
      (f := fun ω => Real.exp (-Q ω) - Real.exp (-(∫ ω, Q ω ∂μ)))
      (g := fun ω => (Q ω - (∫ ω, Q ω ∂μ)) * Real.exp (-(∫ ω, Q ω ∂μ)))
      (hexpQi.sub (integrable_const _)) hlinearI,
      integral_sub hexpQi (integrable_const _), integral_mul_const,
      integral_sub hQi (integrable_const _)]
    simp
  calc
    |(∫ ω, Real.exp (-Q ω) ∂μ) - Real.exp (-(∫ ω, Q ω ∂μ))| =
        |∫ ω, R ω ∂μ| := congrArg abs hmean.symm
    _ ≤ ∫ ω, |R ω| ∂μ := abs_integral_le_integral_abs
    _ ≤ ∫ ω, (Q ω - (∫ ω, Q ω ∂μ)) ^ 2 / 2 ∂μ := by
      apply integral_mono_ae hRi.abs (hsqi.div_const 2)
      filter_upwards [hQ0] with ω hω
      exact abs_exp_neg_taylor_residual_le hω hm0
    _ = ProbabilityTheory.variance Q μ / 2 := by
      rw [integral_div, ← variance_eq_integral hQ.aemeasurable]

section TheoremC

variable {α ι : Type*}

/-- The random sum `Q_m` after removing the deterministic scale `1 / a`:
`Q_m = selectedThresholdQ τ (fun i => κ / a * w i)` in the manuscript. -/
noncomputable def selectedThresholdQ [Fintype α] [Fintype ι] [DecidableEq ι]
    (τ : ι → ℝ) (c : α → ℝ) (b : α → ι → Bool) : ℝ :=
  ∑ a, c a * expNegWithTop (firstSelectedThreshold τ (b a))

lemma expNegWithTop_nonneg (r : WithTop ℝ) : 0 ≤ expNegWithTop r := by
  induction r using WithTop.recTopCoe with
  | top => exact le_rfl
  | coe r => exact (Real.exp_pos _).le

/-- Nonnegativity of `Q_m`; the weights `c` are nonnegative in both uses of
this estimate in the manuscript. -/
lemma selectedThresholdQ_nonneg [Fintype α] [Fintype ι] [DecidableEq ι]
    (τ : ι → ℝ) (c : α → ℝ) (hc : ∀ a, 0 ≤ c a) (b : α → ι → Bool) :
    0 ≤ selectedThresholdQ τ c b := by
  apply Finset.sum_nonneg
  intro a ha
  exact mul_nonneg (hc a) (expNegWithTop_nonneg _)

/-- Exact weighted mean with a different position mark for every family
label.  This is the vector-position strengthening needed for `s a = i / m`
in Theorem C; the earlier library lemma uses one common `s` for all labels. -/
lemma integral_weighted_expNeg_firstSelectedThreshold_at
    [Fintype α] [Fintype ι] [DecidableEq α] [DecidableEq ι] {β : Type*}
    (f : α → ι → β → ℝ) (τ : ι → ℝ)
    (hf : ∀ a i s, 0 ≤ f a i s) (s : α → β) (c : α → ℝ) :
    (∫ b, ∑ a, c a * expNegWithTop (firstSelectedThreshold τ (b a))
      ∂labelSelectionMeasure (fun a i => selectionProbability (hf a i (s a)))) =
      ∑ a, c a * laplaceInner (f a) τ (s a) := by
  classical
  calc
    (∫ b, ∑ a, c a * expNegWithTop (firstSelectedThreshold τ (b a))
        ∂labelSelectionMeasure (fun a i => selectionProbability (hf a i (s a)))) =
        ∑ a, ∫ b, c a * expNegWithTop (firstSelectedThreshold τ (b a))
          ∂labelSelectionMeasure (fun a i => selectionProbability (hf a i (s a))) := by
      apply integral_finsetSum
      intro a ha
      apply Integrable.const_mul
      unfold labelSelectionMeasure
      exact integrable_comp_eval (X := fun _ : α => (ι → Bool))
        (μ := fun a' : α => selectionMeasure
          (fun i => selectionProbability (hf a' i (s a'))))
        (i := a) (f := fun u : ι → Bool => expNegWithTop (firstSelectedThreshold τ u))
        .of_finite
    _ = ∑ a, c a * laplaceInner (f a) τ (s a) := by
      apply Finset.sum_congr rfl
      intro a ha
      have hcoord :
          (∫ b, expNegWithTop (firstSelectedThreshold τ (b a))
            ∂labelSelectionMeasure (fun a i => selectionProbability (hf a i (s a)))) =
            laplaceInner (f a) τ (s a) := by
        unfold labelSelectionMeasure
        exact (integral_comp_eval (X := fun _ : α => (ι → Bool))
          (μ := fun a' : α => selectionMeasure
            (fun i => selectionProbability (hf a' i (s a'))))
          (i := a) (f := fun u : ι → Bool => expNegWithTop (firstSelectedThreshold τ u))
          (measurable_of_finite _).aestronglyMeasurable).trans
            (integral_expNeg_firstSelectedThreshold (f a) τ (hf a) (s a))
      rw [integral_const_mul, hcoord]

/-- Independence of labels also gives the variance bound with label-dependent
position marks. -/
lemma variance_weighted_expNeg_firstSelectedThreshold_le_at
    [Fintype α] [Fintype ι] [DecidableEq α] [DecidableEq ι] {β : Type*}
    (f : α → ι → β → ℝ) (τ : ι → ℝ)
    (hf : ∀ a i s, 0 ≤ f a i s) (s : α → β) (c : α → ℝ)
    (L : ℝ) (hL : ∀ i, L ≤ τ i) :
    ProbabilityTheory.variance
        (fun b => ∑ a, c a * expNegWithTop (firstSelectedThreshold τ (b a)))
        (labelSelectionMeasure (fun a i => selectionProbability (hf a i (s a)))) ≤
      ∑ a, c a ^ 2 * Real.exp (-2 * L) := by
  classical
  have hmem : ∀ a, MemLp
      (fun u : ι → Bool => c a * expNegWithTop (firstSelectedThreshold τ u)) 2
      (selectionMeasure (fun i => selectionProbability (hf a i (s a)))) := by
    intro a
    exact (memLp_two_iff_integrable_sq
      (measurable_of_finite _).aestronglyMeasurable).2 .of_finite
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
        (labelSelectionMeasure (fun a i => selectionProbability (hf a i (s a)))) =
        ∑ a, ProbabilityTheory.variance
          (fun u : ι → Bool => c a * expNegWithTop (firstSelectedThreshold τ u))
          (selectionMeasure (fun i => selectionProbability (hf a i (s a)))) := by
      unfold labelSelectionMeasure
      rw [hfun]
      exact variance_sum_pi (μ := fun a : α =>
        selectionMeasure (fun i => selectionProbability (hf a i (s a))))
        (X := fun a (u : ι → Bool) =>
          c a * expNegWithTop (firstSelectedThreshold τ u)) hmem
    _ ≤ ∑ a, c a ^ 2 * Real.exp (-2 * L) := by
      apply Finset.sum_le_sum
      intro a ha
      exact variance_expNeg_firstSelectedThreshold_le _ _ _ _ hL

/-- **Theorem C, Step 1, Taylor specialization.**  The Laplace expectation
for the actual independently selected thresholds differs from the negative
exponential of the exact mean by at most the displayed deterministic second
moment bound.  In particular no product-PGF estimate (`R10`) is assumed. -/
lemma abs_integral_exp_neg_selectedThresholdQ_sub_exp_mean_le
    [Fintype α] [Fintype ι] [DecidableEq α] [DecidableEq ι] {β : Type*}
    (f : α → ι → β → ℝ) (τ : ι → ℝ)
    (hf : ∀ a i s, 0 ≤ f a i s) (s : α → β) (c : α → ℝ) (hc : ∀ a, 0 ≤ c a)
    (L : ℝ) (hL : ∀ i, L ≤ τ i) :
    |(∫ b, Real.exp (-selectedThresholdQ τ c b)
        ∂labelSelectionMeasure (fun a i => selectionProbability (hf a i (s a)))) -
      Real.exp (-∑ a, c a * laplaceInner (f a) τ (s a))| ≤
      (∑ a, c a ^ 2 * Real.exp (-2 * L)) / 2 := by
  classical
  let μ := labelSelectionMeasure (fun a i => selectionProbability (hf a i (s a)))
  have hmean : (∫ b, selectedThresholdQ τ c b ∂μ) =
      ∑ a, c a * laplaceInner (f a) τ (s a) := by
    simpa only [selectedThresholdQ, μ] using
      (integral_weighted_expNeg_firstSelectedThreshold_at f τ hf s c)
  have hvar : ProbabilityTheory.variance (selectedThresholdQ τ c) μ ≤
      ∑ a, c a ^ 2 * Real.exp (-2 * L) := by
    change ProbabilityTheory.variance
      (fun b => ∑ a, c a * expNegWithTop (firstSelectedThreshold τ (b a))) μ ≤ _
    simpa only [μ] using
      (variance_weighted_expNeg_firstSelectedThreshold_le_at f τ hf s c L hL)
  have hQ2 : MemLp (selectedThresholdQ τ c) 2 μ := by
    exact (memLp_two_iff_integrable_sq
      (measurable_of_finite _).aestronglyMeasurable).2 .of_finite
  have htaylor := abs_integral_exp_neg_sub_exp_neg_integral_le_variance_div_two
    μ (selectedThresholdQ τ c) (measurable_of_finite _).aestronglyMeasurable hQ2
      (Filter.Eventually.of_forall (selectedThresholdQ_nonneg τ c hc))
  calc
    |(∫ b, Real.exp (-selectedThresholdQ τ c b) ∂μ) -
        Real.exp (-∑ a, c a * laplaceInner (f a) τ (s a))| =
      |(∫ b, Real.exp (-selectedThresholdQ τ c b) ∂μ) -
        Real.exp (-(∫ b, selectedThresholdQ τ c b ∂μ))| := by rw [hmean]
    _ ≤ ProbabilityTheory.variance (selectedThresholdQ τ c) μ / 2 := htaylor
    _ ≤ (∑ a, c a ^ 2 * Real.exp (-2 * L)) / 2 := by
      exact div_le_div_of_nonneg_right hvar (by norm_num)

/-- The same estimate with the manuscript's actual normalization
`c i = κ / a * w i`.  All occurrences of `a` are the window scale, not a
family label. -/
lemma abs_integral_exp_neg_normalizedSelectedThresholdQ_sub_exp_mean_le
    [Fintype α] [Fintype ι] [DecidableEq α] [DecidableEq ι] {β : Type*}
    (f : α → ι → β → ℝ) (τ : ι → ℝ)
    (hf : ∀ a i s, 0 ≤ f a i s) (s : α → β) (κ scale : ℝ) (w : α → ℝ)
    (hκ : 0 ≤ κ) (hscale : 0 < scale) (hw : ∀ a, 0 ≤ w a)
    (L : ℝ) (hL : ∀ i, L ≤ τ i) :
    |(∫ b, Real.exp (-selectedThresholdQ τ (fun a => κ / scale * w a) b)
        ∂labelSelectionMeasure (fun a i => selectionProbability (hf a i (s a)))) -
      Real.exp (-∑ a, (κ / scale * w a) * laplaceInner (f a) τ (s a))| ≤
      ((κ / scale) ^ 2 * ∑ a, w a ^ 2 * Real.exp (-2 * L)) / 2 := by
  have hc : ∀ a, 0 ≤ κ / scale * w a := by
    intro a
    exact mul_nonneg (div_nonneg hκ hscale.le) (hw a)
  have H := abs_integral_exp_neg_selectedThresholdQ_sub_exp_mean_le
    f τ hf s (fun a => κ / scale * w a) hc L hL
  have hsum : (∑ a, (κ / scale * w a) ^ 2 * Real.exp (-2 * L)) =
      (κ / scale) ^ 2 * ∑ a, w a ^ 2 * Real.exp (-2 * L) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a ha
    ring
  rw [hsum] at H
  exact H

/-- Weighted second-moment domination used for `Var(Q_m) = O(1 / a)`. -/
lemma sum_sq_le_mul_sum_of_nonneg [Fintype α]
    (w : α → ℝ) (W : ℝ) (hw : ∀ a, 0 ≤ w a) (hwW : ∀ a, w a ≤ W) :
    ∑ a, w a ^ 2 ≤ W * ∑ a, w a := by
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro a ha
  nlinarith [hw a, hwW a]

/-- Source-scale consequence of the normalized Taylor bound.  With bounded
weights and `Σ w ≤ M scale`, the selection error is `O(scale⁻¹)`, uniformly
in the walk and in all selection configurations. -/
lemma abs_integral_exp_neg_normalizedSelectedThresholdQ_le_inv_scale
    [Fintype α] [Fintype ι] [DecidableEq α] [DecidableEq ι] {β : Type*}
    (f : α → ι → β → ℝ) (τ : ι → ℝ)
    (hf : ∀ a i s, 0 ≤ f a i s) (s : α → β) (κ scale W M : ℝ) (w : α → ℝ)
    (hκ : 0 ≤ κ) (hscale : 0 < scale) (hw : ∀ a, 0 ≤ w a)
    (hW : 0 ≤ W) (hwW : ∀ a, w a ≤ W) (hsum : ∑ a, w a ≤ M * scale)
    (L : ℝ) (hL : ∀ i, L ≤ τ i) :
    |(∫ b, Real.exp (-selectedThresholdQ τ (fun a => κ / scale * w a) b)
        ∂labelSelectionMeasure (fun a i => selectionProbability (hf a i (s a)))) -
      Real.exp (-∑ a, (κ / scale * w a) * laplaceInner (f a) τ (s a))| ≤
      (κ ^ 2 * W * M * Real.exp (-2 * L)) / (2 * scale) := by
  have H := abs_integral_exp_neg_normalizedSelectedThresholdQ_sub_exp_mean_le
    f τ hf s κ scale w hκ hscale hw L hL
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
    |(∫ b, Real.exp (-selectedThresholdQ τ (fun a => κ / scale * w a) b)
        ∂labelSelectionMeasure (fun a i => selectionProbability (hf a i (s a)))) -
      Real.exp (-∑ a, (κ / scale * w a) * laplaceInner (f a) τ (s a))| ≤
        ((κ / scale) ^ 2 * ∑ a, w a ^ 2 * Real.exp (-2 * L)) / 2 := H
    _ ≤ ((κ / scale) ^ 2 * ((W * (M * scale)) * Real.exp (-2 * L))) / 2 :=
      div_le_div_of_nonneg_right hleft (by norm_num)
    _ = (κ ^ 2 * W * M * Real.exp (-2 * L)) / (2 * scale) := by
      field_simp [hscale.ne']

/-- The explicit inverse-scale error bound tends to zero whenever the BERW
window scale tends to infinity. -/
lemma tendsto_normalizedSelectedThresholdQ_error_bound
    {γ : Type*} {l : Filter γ} {scale : γ → ℝ}
    (hscale : Tendsto scale l atTop) (κ W M L : ℝ) :
    Tendsto (fun n => (κ ^ 2 * W * M * Real.exp (-2 * L)) / (2 * scale n)) l
      (𝓝 0) := by
  have h := hscale.const_div_atTop (κ ^ 2 * W * M * Real.exp (-2 * L) / 2)
  apply h.congr'
  filter_upwards [] with n
  rw [div_div]

section InitialProfiles

variable {α ι β : Type*}

/-- Atomic initial positional profile.  For Theorem C one takes
`p a = a / m` (after embedding in `[0,1]`) and scale `a`; the mass of an atom
is `w a / scale`. -/
noncomputable def initialProfileMeasure [Fintype α] [MeasurableSpace β]
    (scale : ℝ) (w : α → ℝ) (p : α → β) : Measure β :=
  ∑ a, ENNReal.ofReal (w a / scale) • Measure.dirac (p a)

/-- The initial profile as a finite measure, for use with Mathlib's weak
convergence topology. -/
noncomputable def initialProfileFiniteMeasure [Fintype α] [MeasurableSpace β]
    (scale : ℝ) (w : α → ℝ) (p : α → β) : FiniteMeasure β :=
  ⟨initialProfileMeasure scale w p, by
    letI : ∀ a, IsFiniteMeasure
        (ENNReal.ofReal (w a / scale) • Measure.dirac (p a)) := fun a => by
      constructor
      simp
    unfold initialProfileMeasure
    infer_instance⟩

@[simp] lemma initialProfileFiniteMeasure_coe [Fintype α] [MeasurableSpace β]
    (scale : ℝ) (w : α → ℝ) (p : α → β) :
    (initialProfileFiniteMeasure scale w p : Measure β) =
      initialProfileMeasure scale w p := rfl

/-- Integration against an atomic initial profile is the stated weighted sum. -/
lemma integral_initialProfileMeasure [Fintype α]
    [MeasurableSpace β] [TopologicalSpace β] [OpensMeasurableSpace β]
    [MeasurableSingletonClass β]
    (scale : ℝ) (w : α → ℝ) (p : α → β) (hscale : 0 < scale)
    (hw : ∀ a, 0 ≤ w a) (g : β →ᵇ ℝ) :
    (∫ s, g s ∂initialProfileMeasure scale w p) =
      ∑ a, (w a / scale) * g (p a) := by
  classical
  letI : ∀ a, IsFiniteMeasure
      (ENNReal.ofReal (w a / scale) • Measure.dirac (p a)) := fun a => by
    constructor
    simp
  unfold initialProfileMeasure
  rw [integral_finsetSum_measure]
  · apply Finset.sum_congr rfl
    intro a ha
    rw [integral_smul_measure, integral_dirac]
    simp only [smul_eq_mul]
    rw [ENNReal.toReal_ofReal (div_nonneg (hw a) hscale.le)]
  · intro a ha
    exact g.integrable _

/-- On a compact position space the inner Poisson integral is a bounded
continuous test. -/
noncomputable def laplaceInnerBCF [Fintype ι]
    [MeasurableSpace β] [TopologicalSpace β] [OpensMeasurableSpace β]
    [CompactSpace β] [FirstCountableTopology β]
    (f : ι → β → ℝ) (τ : ι → ℝ)
    (hf : ∀ i s, 0 ≤ f i s) (hfc : ∀ i, Continuous (f i))
    (L : ℝ) (hL : ∀ i, L ≤ τ i) : β →ᵇ ℝ :=
  BoundedContinuousFunction.mkOfCompact
    ⟨laplaceInner f τ, continuous_laplaceInner f τ hf hfc L hL⟩

@[simp] lemma laplaceInnerBCF_apply [Fintype ι]
    [MeasurableSpace β] [TopologicalSpace β] [OpensMeasurableSpace β]
    [CompactSpace β] [FirstCountableTopology β]
    (f : ι → β → ℝ) (τ : ι → ℝ)
    (hf : ∀ i s, 0 ≤ f i s) (hfc : ∀ i, Continuous (f i))
    (L : ℝ) (hL : ∀ i, L ≤ τ i) (s : β) :
    laplaceInnerBCF f τ hf hfc L hL s = laplaceInner f τ s := rfl

/-- Exact `E Q_m` in initial-profile integral form.  The selection for label
`a` is evaluated at its own position `p a`, not at a globally shared point. -/
lemma integral_normalizedSelectedThresholdQ_eq_initialProfile
    [Fintype α] [Fintype ι] [DecidableEq α] [DecidableEq ι]
    [MeasurableSpace β] [TopologicalSpace β] [OpensMeasurableSpace β]
    [MeasurableSingletonClass β] [CompactSpace β] [FirstCountableTopology β]
    (f : ι → β → ℝ) (τ : ι → ℝ)
    (hf : ∀ i s, 0 ≤ f i s) (hfc : ∀ i, Continuous (f i))
    (p : α → β) (κ scale : ℝ) (w : α → ℝ)
    (hscale : 0 < scale) (hw : ∀ a, 0 ≤ w a)
    (L : ℝ) (hL : ∀ i, L ≤ τ i) :
    (∫ b, selectedThresholdQ τ (fun a => κ / scale * w a) b
      ∂labelSelectionMeasure (fun a i => selectionProbability (hf i (p a)))) =
      κ * ∫ s, laplaceInner f τ s ∂initialProfileMeasure scale w p := by
  have hmean := integral_weighted_expNeg_firstSelectedThreshold_at
    (fun _ : α => f) τ (fun _ => hf) p (fun a => κ / scale * w a)
  have hprofile := integral_initialProfileMeasure scale w p hscale hw
    (laplaceInnerBCF f τ hf hfc L hL)
  simp only [laplaceInnerBCF_apply] at hprofile
  calc
    (∫ b, selectedThresholdQ τ (fun a => κ / scale * w a) b
        ∂labelSelectionMeasure (fun a i => selectionProbability (hf i (p a)))) =
        ∑ a, (κ / scale * w a) * laplaceInner f τ (p a) := by
      simpa only [selectedThresholdQ] using hmean
    _ = κ * ∑ a, (w a / scale) * laplaceInner f τ (p a) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a ha
      ring
    _ = κ * ∫ s, laplaceInner f τ s ∂initialProfileMeasure scale w p := by
      rw [hprofile]

/-- Weak convergence of finite initial profiles yields convergence of the
unscaled mean inner integral appearing in `E Q_m`. -/
lemma tendsto_integral_laplaceInner [Fintype ι]
    [MeasurableSpace β] [TopologicalSpace β] [OpensMeasurableSpace β]
    [CompactSpace β] [FirstCountableTopology β]
    {γ : Type*} {l : Filter γ} {μs : γ → FiniteMeasure β} {μ : FiniteMeasure β}
    (hμ : Tendsto μs l (𝓝 μ))
    (f : ι → β → ℝ) (τ : ι → ℝ)
    (hf : ∀ i s, 0 ≤ f i s) (hfc : ∀ i, Continuous (f i))
    (L : ℝ) (hL : ∀ i, L ≤ τ i) :
    Tendsto (fun n => ∫ s, laplaceInner f τ s ∂(μs n : Measure β)) l
      (𝓝 (∫ s, laplaceInner f τ s ∂(μ : Measure β))) := by
  simpa only [laplaceInnerBCF_apply] using
    (FiniteMeasure.tendsto_iff_forall_integral_tendsto.mp hμ
      (laplaceInnerBCF f τ hf hfc L hL))

/-- The scaled `E Q_m` limit, with the manuscript's factor `κ`. -/
lemma tendsto_scaled_integral_laplaceInner [Fintype ι]
    [MeasurableSpace β] [TopologicalSpace β] [OpensMeasurableSpace β]
    [CompactSpace β] [FirstCountableTopology β]
    {γ : Type*} {l : Filter γ} {μs : γ → FiniteMeasure β} {μ : FiniteMeasure β}
    (hμ : Tendsto μs l (𝓝 μ)) (κ : ℝ)
    (f : ι → β → ℝ) (τ : ι → ℝ)
    (hf : ∀ i s, 0 ≤ f i s) (hfc : ∀ i, Continuous (f i))
    (L : ℝ) (hL : ∀ i, L ≤ τ i) :
    Tendsto (fun n => κ * ∫ s, laplaceInner f τ s ∂(μs n : Measure β)) l
      (𝓝 (κ * ∫ s, laplaceInner f τ s ∂(μ : Measure β))) := by
  exact Tendsto.const_mul κ
    (tendsto_integral_laplaceInner hμ f τ hf hfc L hL)

end InitialProfiles

section SelectionLimits

/-- Convergence of the selection-side Laplace expectations.  The two explicit
hypotheses are exactly the deterministic input supplied by the initial-profile
step and the already proved variance bound; no R10/product-PGF approximation
is included in the statement. -/
lemma tendsto_integral_exp_neg_selectedThresholdQ
    {α ι β γ : Type*} [Fintype α] [Fintype ι] [DecidableEq α] [DecidableEq ι]
    {l : Filter γ} (f : α → ι → β → ℝ) (τ : ι → ℝ)
    (hf : ∀ a i s, 0 ≤ f a i s) (s : γ → α → β) (c : γ → α → ℝ)
    (hc : ∀ n a, 0 ≤ c n a) (L : ℝ) (hL : ∀ i, L ≤ τ i) (M : ℝ)
    (hmean : Tendsto (fun n => ∑ a, c n a * laplaceInner (f a) τ (s n a)) l (𝓝 M))
    (hvar : Tendsto (fun n => (∑ a, c n a ^ 2 * Real.exp (-2 * L)) / 2) l (𝓝 0)) :
    Tendsto
      (fun n => ∫ b, Real.exp (-selectedThresholdQ τ (c n) b)
        ∂labelSelectionMeasure (fun a i => selectionProbability (hf a i (s n a)))) l
      (𝓝 (Real.exp (-M))) := by
  let A : γ → ℝ := fun n => ∫ b, Real.exp (-selectedThresholdQ τ (c n) b)
    ∂labelSelectionMeasure (fun a i => selectionProbability (hf a i (s n a)))
  let N : γ → ℝ := fun n => ∑ a, c n a * laplaceInner (f a) τ (s n a)
  let B : γ → ℝ := fun n => (∑ a, c n a ^ 2 * Real.exp (-2 * L)) / 2
  have herr : ∀ n, |A n - Real.exp (-N n)| ≤ B n := by
    intro n
    exact abs_integral_exp_neg_selectedThresholdQ_sub_exp_mean_le
      f τ hf (s n) (c n) (hc n) L hL
  have habs : Tendsto (fun n => |A n - Real.exp (-N n)|) l (𝓝 0) := by
    exact squeeze_zero (fun n => abs_nonneg _) herr hvar
  have hdiff : Tendsto (fun n => A n - Real.exp (-N n)) l (𝓝 0) := by
    apply (tendsto_zero_iff_abs_tendsto_zero (fun n => A n - Real.exp (-N n))).2
    simpa only [Function.comp_def] using habs
  have hexp : Tendsto (fun n => Real.exp (-N n)) l (𝓝 (Real.exp (-M))) := by
    have hm : Tendsto N l (𝓝 M) := hmean
    simpa only [Function.comp_def] using
      (Real.continuous_exp.tendsto (-M)).comp hm.neg
  have hadd := hdiff.add hexp
  simpa only [sub_add_cancel, zero_add] using hadd

end SelectionLimits

end TheoremC

end Berw
