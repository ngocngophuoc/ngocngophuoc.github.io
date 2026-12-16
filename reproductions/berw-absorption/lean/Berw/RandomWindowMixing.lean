import Berw.RandomWindow

/-!
# Quantitative mixing for the random-window corollary

The deterministic window estimate is needed only for the conditional CDF on a
bounded ratio `R = V/a`.  This file proves the truncation and tightness steps
in Corollary 2.1.  It does not assume R10 or the existence of a Poisson limit.
-/

namespace Berw

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators Topology BoundedContinuousFunction

/-- `exp (-κ r exp(-x))` for nonnegative `r`, extended continuously and
boundedly by zero-clamping `r`.  This agrees with the manuscript's expression
because `V ≥ 0` and `a > 0`. -/
noncomputable def mixedGumbelCDF (kappa x r : ℝ) : ℝ :=
  Real.exp (-(kappa * max r 0 * Real.exp (-x)))

lemma mixedGumbelCDF_pos (kappa x r : ℝ) : 0 < mixedGumbelCDF kappa x r := by
  exact Real.exp_pos _

lemma mixedGumbelCDF_le_one {kappa : ℝ} (hkappa : 0 ≤ kappa) (x r : ℝ) :
    mixedGumbelCDF kappa x r ≤ 1 := by
  rw [mixedGumbelCDF, Real.exp_le_one_iff]
  have hmax : 0 ≤ max r 0 := le_max_right _ _
  have hexp : 0 ≤ Real.exp (-x) := (Real.exp_pos _).le
  exact neg_nonpos.mpr (mul_nonneg (mul_nonneg hkappa hmax) hexp)

lemma mixedGumbelCDF_mem_Icc {kappa : ℝ} (hkappa : 0 ≤ kappa) (x r : ℝ) :
    mixedGumbelCDF kappa x r ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨(mixedGumbelCDF_pos kappa x r).le, mixedGumbelCDF_le_one hkappa x r⟩

lemma continuous_mixedGumbelCDF (kappa x : ℝ) :
    Continuous (mixedGumbelCDF kappa x) := by
  unfold mixedGumbelCDF
  fun_prop

lemma mixedGumbelCDF_of_nonneg {kappa x r : ℝ} (hr : 0 ≤ r) :
    mixedGumbelCDF kappa x r = Real.exp (-(kappa * r * Real.exp (-x))) := by
  simp [mixedGumbelCDF, max_eq_left hr]

/-- Quantitative CDF truncation.  On `{R ≤ M}` the conditional CDF `C` differs
from the mixed Gumbel CDF by at most `err`.  Away from that event, boundedness
of two CDFs costs at most twice the test-function bound. -/
lemma integral_test_cdf_sub_le_truncated {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (R C : Ω → ℝ) (f : ℝ → ℝ) (hf : Continuous f)
    (err M F kappa x : ℝ) (hF : 0 ≤ F) (herr : 0 ≤ err)
    (hkappa : 0 ≤ kappa)
    (hR : Measurable R) (hC : AEStronglyMeasurable C μ)
    (hf_bound : ∀ r, |f r| ≤ F)
    (hC0 : ∀ ω, 0 ≤ C ω) (hC1 : ∀ ω, C ω ≤ 1)
    (herr_cdf : ∀ ω, R ω ≤ M →
      |C ω - mixedGumbelCDF kappa x (R ω)| ≤ err) :
    |(∫ ω, f (R ω) * C ω ∂μ) -
        ∫ ω, f (R ω) * mixedGumbelCDF kappa x (R ω) ∂μ| ≤
      F * err + 2 * F * μ.real {ω | M < R ω} := by
  let Q : Ω → ℝ := fun ω => mixedGumbelCDF kappa x (R ω)
  let bad : Set Ω := {ω | M < R ω}
  let E : Ω → ℝ := fun ω => F * err + 2 * F * bad.indicator (fun _ => (1 : ℝ)) ω
  have hbad : MeasurableSet bad := measurableSet_lt measurable_const hR
  have hfR : AEStronglyMeasurable (fun ω => f (R ω)) μ :=
    (hf.measurable.comp hR).aestronglyMeasurable
  have hQ : AEStronglyMeasurable Q μ :=
    ((continuous_mixedGumbelCDF kappa x).measurable.comp hR).aestronglyMeasurable
  have hCnorm (ω : Ω) : |C ω| ≤ 1 := by
    rw [abs_of_nonneg (hC0 ω)]
    exact hC1 ω
  have hQnorm (ω : Ω) : |Q ω| ≤ 1 := by
    rw [abs_of_nonneg (mixedGumbelCDF_pos kappa x (R ω)).le]
    exact mixedGumbelCDF_le_one hkappa x (R ω)
  have hFC (ω : Ω) : |f (R ω) * C ω| ≤ F := by
    rw [abs_mul]
    calc
      |f (R ω)| * |C ω| ≤ F * 1 :=
        mul_le_mul (hf_bound _) (hCnorm _) (abs_nonneg _) hF
      _ = F := mul_one _
  have hFQ (ω : Ω) : |f (R ω) * Q ω| ≤ F := by
    rw [abs_mul]
    calc
      |f (R ω)| * |Q ω| ≤ F * 1 :=
        mul_le_mul (hf_bound _) (hQnorm _) (abs_nonneg _) hF
      _ = F := mul_one _
  have hleft : Integrable (fun ω => f (R ω) * C ω - f (R ω) * Q ω) μ :=
    (Integrable.of_bound (hfR.mul hC) F
      (Filter.Eventually.of_forall fun ω => by simpa [Real.norm_eq_abs] using hFC ω)).sub
    (Integrable.of_bound (hfR.mul hQ) F
      (Filter.Eventually.of_forall fun ω => by simpa [Real.norm_eq_abs] using hFQ ω))
  have hEint : Integrable E μ := by
    apply Integrable.add (integrable_const _)
    apply Integrable.const_mul
    exact (integrable_const (1 : ℝ)).indicator hbad
  have hpoint (ω : Ω) : ‖f (R ω) * C ω - f (R ω) * Q ω‖ ≤ E ω := by
    rw [Real.norm_eq_abs]
    by_cases hb : M < R ω
    · have hbmem : ω ∈ bad := hb
      simp only [E, Set.indicator_of_mem hbmem]
      calc
        |f (R ω) * C ω - f (R ω) * Q ω| ≤
            |f (R ω) * C ω| + |f (R ω) * Q ω| := abs_sub _ _
        _ ≤ F + F := add_le_add (hFC ω) (hFQ ω)
        _ ≤ F * err + 2 * F * 1 := by nlinarith
    · have hle : R ω ≤ M := le_of_not_gt hb
      have hbmem : ω ∉ bad := hb
      simp only [E, Set.indicator_of_notMem hbmem]
      calc
        |f (R ω) * C ω - f (R ω) * Q ω| =
            |f (R ω)| * |C ω - Q ω| := by rw [← mul_sub, abs_mul]
        _ ≤ F * err := by
          apply mul_le_mul (hf_bound _) (herr_cdf ω hle) (abs_nonneg _) hF
        _ = F * err + 2 * F * 0 := by ring
  calc
    |(∫ ω, f (R ω) * C ω ∂μ) -
        ∫ ω, f (R ω) * mixedGumbelCDF kappa x (R ω) ∂μ| =
        ‖∫ ω, (f (R ω) * C ω - f (R ω) * Q ω) ∂μ‖ := by
      rw [integral_sub]
      · rfl
      · exact (Integrable.of_bound (hfR.mul hC) F
          (Filter.Eventually.of_forall fun ω => by simpa [Real.norm_eq_abs] using hFC ω))
      · exact (Integrable.of_bound (hfR.mul hQ) F
          (Filter.Eventually.of_forall fun ω => by simpa [Real.norm_eq_abs] using hFQ ω))
    _ ≤ ∫ ω, ‖f (R ω) * C ω - f (R ω) * Q ω‖ ∂μ :=
      norm_integral_le_integral_norm _
    _ ≤ ∫ ω, E ω ∂μ := integral_mono_ae hleft.norm hEint
      (Filter.Eventually.of_forall hpoint)
    _ = F * err + 2 * F * μ.real {ω | M < R ω} := by
      rw [integral_add (integrable_const _) (by
        apply Integrable.const_mul
        exact (integrable_const (1 : ℝ)).indicator hbad)]
      rw [integral_const, integral_const_mul, integral_indicator_const (1 : ℝ) hbad]
      simp [bad]

/-- A weakly convergent sequence of real random variables has tight laws.
The convergent sequence together with its limit is compact in
`ProbabilityMeasure ℝ`; Prokhorov's theorem then gives tightness. -/
lemma isTightMeasureSet_range_map_of_tendstoInDistribution
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (μ : Measure Ω) (ν : Measure Ω') [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {R : ℕ → Ω → ℝ} {W : Ω' → ℝ}
    (h : TendstoInDistribution R atTop W (fun _ => μ) ν) :
    IsTightMeasureSet (Set.range (fun n => μ.map (R n))) := by
  let P : ℕ → ProbabilityMeasure ℝ := fun n =>
    ⟨μ.map (R n), Measure.isProbabilityMeasure_map (h.forall_aemeasurable n)⟩
  let P0 : ProbabilityMeasure ℝ :=
    ⟨ν.map W, Measure.isProbabilityMeasure_map h.aemeasurable_limit⟩
  change IsTightMeasureSet (Set.range (fun n => (P n : Measure ℝ)))
  have hPt : Tendsto P atTop (𝓝 P0) := h.tendsto
  have hcompact : IsCompact (Set.insert P0 (Set.range P)) :=
    hPt.isCompact_insert_range
  have ht : IsTightMeasureSet
      {((Q : ProbabilityMeasure ℝ) : Measure ℝ) |
        Q ∈ Set.insert P0 (Set.range P)} := by
    apply isTightMeasureSet_of_isCompact_closure
    rwa [hcompact.isClosed.closure_eq]
  apply ht.subset
  rintro ρ ⟨n, rfl⟩
  exact ⟨P n, Set.mem_insert_of_mem P0 (Set.mem_range_self n), rfl⟩

/-- Bounded-continuous expectations for a weakly convergent sequence, written
as integrals on the original probability spaces. -/
lemma tendsto_integral_comp_of_tendstoInDistribution
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (μ : Measure Ω) (ν : Measure Ω') [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {R : ℕ → Ω → ℝ} {W : Ω' → ℝ}
    (h : TendstoInDistribution R atTop W (fun _ => μ) ν)
    (F : ℝ →ᵇ ℝ) :
    Tendsto (fun n => ∫ ω, F (R n ω) ∂μ) atTop
      (𝓝 (∫ ω, F (W ω) ∂ν)) := by
  have ht := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp h.tendsto) F
  simp only [ProbabilityMeasure.coe_mk] at ht
  have heq : (fun n => ∫ r, F r ∂(μ.map (R n))) =
      (fun n => ∫ ω, F (R n ω) ∂μ) := by
    funext n
    exact integral_map (h.forall_aemeasurable n) F.continuous.aestronglyMeasurable
  rw [heq, integral_map h.aemeasurable_limit F.continuous.aestronglyMeasurable] at ht
  exact ht

/-- Tightness of nonnegative real random variables, in the exact real-valued
tail form used in the random-window proof. -/
lemma exists_forall_real_tail_le_of_isTightMeasureSet
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (R : ℕ → Ω → ℝ) (hR : ∀ n, AEMeasurable (R n) μ)
    (hR0 : ∀ n ω, 0 ≤ R n ω)
    (htight : IsTightMeasureSet (Set.range (fun n => μ.map (R n))))
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ M : ℝ, ∀ n, μ.real {ω | M < R n ω} ≤ δ := by
  have htend := tendsto_measure_norm_gt_of_isTightMeasureSet htight
  have hevent : ∀ᶠ M : ℝ in atTop,
      (⨆ ρ ∈ Set.range (fun n => μ.map (R n)), ρ {r : ℝ | M < ‖r‖}) <
        ENNReal.ofReal δ :=
    (tendsto_order.1 htend).2 _ (ENNReal.ofReal_pos.mpr hδ)
  obtain ⟨M, hM⟩ := eventually_atTop.1 hevent
  refine ⟨M, fun n => ?_⟩
  have hle : (μ.map (R n)) {r : ℝ | M < ‖r‖} ≤
      ⨆ ρ ∈ Set.range (fun n => μ.map (R n)), ρ {r : ℝ | M < ‖r‖} := by
    apply le_iSup_of_le (μ.map (R n))
    apply le_iSup_of_le (Set.mem_range_self n)
    exact le_rfl
  have hENN : (μ.map (R n)) {r : ℝ | M < ‖r‖} ≤ ENNReal.ofReal δ :=
    hle.trans (hM M le_rfl).le
  have hreal : (μ.map (R n)).real {r : ℝ | M < ‖r‖} ≤ δ := by
    simpa [Measure.real, ENNReal.toReal_ofReal hδ.le] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top hENN
  have hset : R n ⁻¹' {r : ℝ | M < ‖r‖} = {ω | M < R n ω} := by
    ext ω
    simp [Real.norm_eq_abs, abs_of_nonneg (hR0 n ω)]
  rw [← hset]
  rw [Measure.real, ← Measure.map_apply_of_aemeasurable (hR n)
    (measurableSet_lt measurable_const measurable_norm)]
  exact hreal

/-- The tightness hypothesis needed for cutoff mixing follows from weak
convergence; this corollary combines the preceding two declarations. -/
lemma exists_forall_real_tail_le_of_tendstoInDistribution
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (μ : Measure Ω) (ν : Measure Ω') [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {R : ℕ → Ω → ℝ} {W : Ω' → ℝ}
    (h : TendstoInDistribution R atTop W (fun _ => μ) ν)
    (hR0 : ∀ n ω, 0 ≤ R n ω) {δ : ℝ} (hδ : 0 < δ) :
    ∃ M : ℝ, ∀ n, μ.real {ω | M < R n ω} ≤ δ := by
  exact exists_forall_real_tail_le_of_isTightMeasureSet μ R
    h.forall_aemeasurable hR0
    (isTightMeasureSet_range_map_of_tendstoInDistribution μ ν h) hδ

/-- **Random-window CDF mixing, core of Corollary 2.1.**
The only deterministic input is `hcdf`: the conditional absorption CDF is
uniformly close to the mixed Gumbel CDF whenever the ratio is at most `M`.
This is precisely the zero-family specialization of Theorem B, not R10. -/
lemma tendsto_mixed_cdf_tests
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (μ : Measure Ω) (ν : Measure Ω') [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (R : ℕ → Ω → ℝ) (W : Ω' → ℝ)
    (C : ℕ → Ω → ℝ) (err : ℕ → ℝ) (f : ℝ → ℝ) (hf : Continuous f)
    (F kappa x : ℝ) (hF : 0 ≤ F) (hkappa : 0 ≤ kappa)
    (hf_bound : ∀ r, |f r| ≤ F)
    (hRW : TendstoInDistribution R atTop W (fun _ => μ) ν)
    (hR : ∀ n, Measurable (R n))
    (hC : ∀ n, AEStronglyMeasurable (C n) μ)
    (hR0 : ∀ n ω, 0 ≤ R n ω)
    (hC0 : ∀ n ω, 0 ≤ C n ω) (hC1 : ∀ n ω, C n ω ≤ 1)
    (herr0 : ∀ n, 0 ≤ err n) (herr : Tendsto err atTop (𝓝 0))
    (hcdf : ∀ M n ω, R n ω ≤ M →
      |C n ω - mixedGumbelCDF kappa x (R n ω)| ≤ err n) :
    Tendsto (fun n => ∫ ω, f (R n ω) * C n ω ∂μ) atTop
      (𝓝 (∫ ω, f (W ω) * mixedGumbelCDF kappa x (W ω) ∂ν)) := by
  let Q : ℝ → ℝ := mixedGumbelCDF kappa x
  let test : ℝ →ᵇ ℝ := BoundedContinuousFunction.mkOfBound
    ⟨fun r => f r * Q r, hf.mul (continuous_mixedGumbelCDF kappa x)⟩
    (2 * F) (by
      intro r s
      have hprod (t : ℝ) : |f t * Q t| ≤ F := by
        rw [abs_mul, abs_of_nonneg (mixedGumbelCDF_pos kappa x t).le]
        calc
          |f t| * Q t ≤ |f t| * 1 :=
            mul_le_mul_of_nonneg_left (mixedGumbelCDF_le_one hkappa x t) (abs_nonneg _)
          _ ≤ F * 1 := mul_le_mul_of_nonneg_right (hf_bound t) zero_le_one
          _ = F := mul_one _
      rw [Real.dist_eq]
      calc
        |f r * Q r - f s * Q s| ≤ |f r * Q r| + |f s * Q s| := abs_sub _ _
        _ ≤ F + F := add_le_add (hprod r) (hprod s)
        _ = 2 * F := by ring)
  have hB : Tendsto
      (fun n => ∫ ω, f (R n ω) * Q (R n ω) ∂μ) atTop
      (𝓝 (∫ ω, f (W ω) * Q (W ω) ∂ν)) := by
    simpa [test, Q] using
      (tendsto_integral_comp_of_tendstoInDistribution μ ν hRW test)
  change Tendsto (fun n => ∫ ω, f (R n ω) * C n ω ∂μ) atTop
    (𝓝 (∫ ω, f (W ω) * Q (W ω) ∂ν))
  apply Metric.tendsto_nhds.mpr
  intro γ hγ
  have hFpos : 0 < F + 1 := by linarith
  let δ : ℝ := γ / (8 * (F + 1))
  have hδ : 0 < δ := by
    dsimp [δ]
    positivity
  obtain ⟨M, hM⟩ := exists_forall_real_tail_le_of_tendstoInDistribution
    μ ν hRW hR0 hδ
  have hsmall : 0 < γ / (4 * (F + 1)) := by positivity
  have he := Metric.tendsto_nhds.mp herr _ hsmall
  have hb := Metric.tendsto_nhds.mp hB (γ / 2) (by positivity)
  simp only [Real.dist_eq, sub_zero] at he hb
  filter_upwards [he, hb] with n hen hbn
  have he_small : err n < γ / (4 * (F + 1)) := by
    simpa [abs_of_nonneg (herr0 n)] using hen
  have hcut := integral_test_cdf_sub_le_truncated μ (R n) (C n) f hf
    (err n) M F kappa x hF (herr0 n) hkappa (hR n) (hC n) hf_bound
    (hC0 n) (hC1 n) (hcdf M n)
  change |(∫ ω, f (R n ω) * C n ω ∂μ) -
      ∫ ω, f (R n ω) * Q (R n ω) ∂μ| ≤
    F * err n + 2 * F * μ.real {ω | M < R n ω} at hcut
  have he1 : F * err n < γ / 4 := by
    calc
      F * err n ≤ (F + 1) * err n :=
        mul_le_mul_of_nonneg_right (by linarith) (herr0 n)
      _ < (F + 1) * (γ / (4 * (F + 1))) :=
        mul_lt_mul_of_pos_left he_small hFpos
      _ = γ / 4 := by field_simp [ne_of_gt hFpos]
  have he2 : 2 * F * μ.real {ω | M < R n ω} ≤ γ / 4 := by
    calc
      2 * F * μ.real {ω | M < R n ω} ≤ 2 * F * δ :=
        mul_le_mul_of_nonneg_left (hM n) (by positivity)
      _ ≤ 2 * (F + 1) * δ := by gcongr; linarith
      _ = γ / 4 := by
        dsimp [δ]
        field_simp [ne_of_gt hFpos]
        ring
  rw [Real.dist_eq]
  calc
    |∫ ω, f (R n ω) * C n ω ∂μ - ∫ ω, f (W ω) * Q (W ω) ∂ν| ≤
        |(∫ ω, f (R n ω) * C n ω ∂μ) -
          ∫ ω, f (R n ω) * Q (R n ω) ∂μ| +
        |(∫ ω, f (R n ω) * Q (R n ω) ∂μ) -
          ∫ ω, f (W ω) * Q (W ω) ∂ν| := abs_sub_le _ _ _
    _ ≤ (F * err n + 2 * F * μ.real {ω | M < R n ω}) +
        |(∫ ω, f (R n ω) * Q (R n ω) ∂μ) -
          ∫ ω, f (W ω) * Q (W ω) ∂ν| := add_le_add hcut le_rfl
    _ < γ := by linarith

/-- The same mixing theorem with the manuscript's unclamped formula on the
nonnegative random ratio. -/
lemma tendsto_randomWindow_gumbel_cdf_tests
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (μ : Measure Ω) (ν : Measure Ω') [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (R : ℕ → Ω → ℝ) (W : Ω' → ℝ)
    (C : ℕ → Ω → ℝ) (err : ℕ → ℝ) (f : ℝ → ℝ) (hf : Continuous f)
    (F kappa x : ℝ) (hF : 0 ≤ F) (hkappa : 0 ≤ kappa)
    (hf_bound : ∀ r, |f r| ≤ F)
    (hRW : TendstoInDistribution R atTop W (fun _ => μ) ν)
    (hR : ∀ n, Measurable (R n))
    (hC : ∀ n, AEStronglyMeasurable (C n) μ)
    (hR0 : ∀ n ω, 0 ≤ R n ω) (hW0 : ∀ ω, 0 ≤ W ω)
    (hC0 : ∀ n ω, 0 ≤ C n ω) (hC1 : ∀ n ω, C n ω ≤ 1)
    (herr0 : ∀ n, 0 ≤ err n) (herr : Tendsto err atTop (𝓝 0))
    (hcdf : ∀ M n ω, R n ω ≤ M →
      |C n ω - Real.exp (-(kappa * R n ω * Real.exp (-x)))| ≤ err n) :
    Tendsto (fun n => ∫ ω, f (R n ω) * C n ω ∂μ) atTop
      (𝓝 (∫ ω, f (W ω) * Real.exp (-(kappa * W ω * Real.exp (-x))) ∂ν)) := by
  have hcdf' : ∀ M n ω, R n ω ≤ M →
      |C n ω - mixedGumbelCDF kappa x (R n ω)| ≤ err n := by
    intro M n ω hle
    rw [mixedGumbelCDF_of_nonneg (hR0 n ω)]
    exact hcdf M n ω hle
  have hlim := tendsto_mixed_cdf_tests μ ν R W C err f hf F kappa x hF hkappa
    hf_bound hRW hR hC hR0 hC0 hC1 herr0 herr hcdf'
  have hQ (ω : Ω') : mixedGumbelCDF kappa x (W ω) =
      Real.exp (-(kappa * W ω * Real.exp (-x))) :=
    mixedGumbelCDF_of_nonneg (hW0 ω)
  simp_rw [hQ] at hlim
  exact hlim

/-- Conditional-expectation pull-out in integral form.  For an initial-history
measurable test function, this turns the `C` in the mixing theorem into an
actual conditional absorption probability without any independence premise. -/
lemma integral_mul_condExp_of_aestronglyMeasurable
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {m : MeasurableSpace Ω} (hm : m ≤ mΩ) (g X : Ω → ℝ)
    (hg : AEStronglyMeasurable[m] g μ) (hgX : Integrable (g * X) μ)
    (hX : Integrable X μ) :
    (∫ ω, g ω * (μ[X | m]) ω ∂μ) = ∫ ω, g ω * X ω ∂μ := by
  have hpull := condExp_mul_of_aestronglyMeasurable_left (m := m) hg hgX hX
  calc
    (∫ ω, g ω * (μ[X | m]) ω ∂μ) = ∫ ω, (μ[g * X | m]) ω ∂μ := by
      apply integral_congr_ae
      filter_upwards [hpull] with ω hω
      rw [hω]
      rfl
    _ = ∫ ω, g ω * X ω ∂μ := by
      rw [integral_condExp hm]
      rfl

end Berw
