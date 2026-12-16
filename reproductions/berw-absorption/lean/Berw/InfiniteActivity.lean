import Berw.Variance

set_option autoImplicit false

namespace Berw

open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators ENNReal Topology InnerProductSpace

/-- The squared norm of a real `L²` vector is the integral of its pointwise square. -/
lemma norm_sq_lp_two_real {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    (f : Lp ℝ 2 μ) : ‖f‖ ^ 2 = ∫ ω, (f ω) ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq f, L2.inner_def]
  congr 1
  funext ω
  simp [Real.norm_eq_abs, sq_abs]

/-- Conditional centering gives zero mean to each increment. -/
lemma integral_martingale_difference_eq_zero
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (ℱ : Filtration ℕ mΩ) {d : ℕ → Ω → ℝ} (i : ℕ)
    (hcond : ∀ i, μ[d i | ℱ i] =ᵐ[μ] 0) : ∫ ω, d i ω ∂μ = 0 :=
  integral_eq_zero_of_condExp_eq_zero (ℱ.le i) (hcond i)

/-- The crucial infinite-horizon step in R17: square-summable martingale increments have an
`L²`-convergent series. Its limit is centered and its variance is the sum of the increment
variances. No almost-sure absorption or optional-stopping assertion is assumed. -/
lemma exists_l2_sum_martingale_differences
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (ℱ : Filtration ℕ mΩ) (d : ℕ → Ω → ℝ)
    (hd : ∀ i, MemLp (d i) 2 μ)
    (hadapted : ∀ i, AEStronglyMeasurable[ℱ (i + 1)] (d i) μ)
    (hcond : ∀ i, μ[d i | ℱ i] =ᵐ[μ] 0)
    (hvar : Summable fun i => variance (d i) μ) :
    ∃ M : Ω → ℝ, MemLp M 2 μ ∧
      Tendsto (fun n => eLpNorm ((∑ s ∈ Finset.range n, d s) - M) 2 μ)
        atTop (𝓝 0) ∧
      (∫ ω, M ω ∂μ) = 0 ∧
      variance M μ = ∑' i, variance (d i) μ := by
  classical
  have hmean (i : ℕ) : ∫ ω, d i ω ∂μ = 0 :=
    integral_martingale_difference_eq_zero ℱ i hcond
  have hFmem (n : ℕ) : MemLp (∑ s ∈ Finset.range n, d s) 2 μ :=
    memLp_finsetSum' _ fun i _hi => hd i
  have hFmean (n : ℕ) : ∫ ω, (∑ s ∈ Finset.range n, d s) ω ∂μ = 0 := by
    simp only [Finset.sum_apply]
    rw [integral_finsetSum]
    · exact Finset.sum_eq_zero fun i _hi => hmean i
    · intro i hi
      exact (hd i).integrable (by norm_num)
  let D : ℕ → Lp ℝ 2 μ := fun i => (hd i).toLp (d i)
  have hcoe (i : ℕ) : (D i : Ω → ℝ) =ᵐ[μ] d i := (hd i).coeFn_toLp
  have hcov {i j : ℕ} (hij : i ≠ j) : covariance (d i) (d j) μ = 0 := by
    rcases lt_or_gt_of_ne hij with hij' | hji'
    · rw [covariance_comm]
      exact covariance_eq_zero_of_condExp_eq_zero (ℱ.le j) (hd j) (hd i)
        (AEStronglyMeasurable.mono (ℱ.mono (Nat.succ_le_iff.mpr hij')) (hadapted i))
        (hcond j) (hmean i)
    · exact covariance_eq_zero_of_condExp_eq_zero (ℱ.le i) (hd i) (hd j)
        (AEStronglyMeasurable.mono (ℱ.mono (Nat.succ_le_iff.mpr hji')) (hadapted j))
        (hcond i) (hmean j)
  have hinner {i j : ℕ} (hij : i ≠ j) : inner ℝ (D i) (D j) = 0 := by
    rw [L2.inner_def]
    have hcoeprod : (fun ω => inner ℝ (D i ω) (D j ω)) =ᵐ[μ] d i * d j := by
      filter_upwards [hcoe i, hcoe j] with ω hi hj
      simp only [Pi.mul_apply]
      rw [hi, hj]
      simp [RCLike.inner_apply, mul_comm]
    rw [integral_congr_ae hcoeprod]
    have h := hcov hij
    rw [covariance_eq_sub (hd i) (hd j), hmean i, hmean j] at h
    simpa using h
  have hnorm (i : ℕ) : ‖D i‖ ^ 2 = variance (d i) μ := by
    rw [norm_sq_lp_two_real]
    rw [integral_congr_ae ((hcoe i).mono fun ω hω => by rw [hω])]
    exact (variance_of_integral_eq_zero (hd i).aemeasurable (hmean i)).symm
  let V : ℕ → Submodule ℝ (Lp ℝ 2 μ) := fun i => Submodule.span ℝ {D i}
  have hV : OrthogonalFamily ℝ (fun i => ↥(V i)) (fun i => (V i).subtypeₗᵢ) := by
    intro i j hij v w
    change inner ℝ (v : Lp ℝ 2 μ) (w : Lp ℝ 2 μ) = 0
    have hv : (v : Lp ℝ 2 μ) ∈ Submodule.span ℝ {D i} := v.property
    have hw : (w : Lp ℝ 2 μ) ∈ Submodule.span ℝ {D j} := w.property
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hv
    obtain ⟨b, hb⟩ := Submodule.mem_span_singleton.mp hw
    rw [← ha, ← hb]
    simp [inner_smul_left, inner_smul_right, hinner hij]
  let f : ∀ i, ↥(V i) := fun i =>
    ⟨D i, Submodule.subset_span (Set.mem_singleton (D i))⟩
  have hvar_norm : Summable fun i => ‖f i‖ ^ 2 := by
    have heq : (fun i => ‖f i‖ ^ 2) = (fun i => variance (d i) μ) := by
      funext i
      change ‖D i‖ ^ 2 = variance (d i) μ
      exact hnorm i
    rw [heq]
    exact hvar
  have hDsum : Summable D := by
    have h := (hV.summable_iff_norm_sq_summable f).mpr hvar_norm
    exact h
  let Mlp : Lp ℝ 2 μ := ∑' i, D i
  let M : Ω → ℝ := Mlp
  have hMmem : MemLp M 2 μ := Lp.memLp Mlp
  have hLp : Tendsto (fun n => ∑ s ∈ Finset.range n, D s) atTop (𝓝 Mlp) := by
    exact hDsum.hasSum.tendsto_sum_nat
  have hcoeSum (n : ℕ) :
      ((∑ s ∈ Finset.range n, D s : Lp ℝ 2 μ) : Ω → ℝ) =ᵐ[μ]
        ∑ s ∈ Finset.range n, d s := by
    filter_upwards [Lp.coeFn_fun_finsetSum (Finset.range n) D,
      eventually_countable_forall.2 hcoe] with ω hsum hall
    rw [hsum]
    simp only [Finset.sum_apply]
    exact Finset.sum_congr rfl fun s _hs => hall s
  have hnorm_error (n : ℕ) :
      eLpNorm (((∑ s ∈ Finset.range n, D s : Lp ℝ 2 μ) : Ω → ℝ) - M) 2 μ =
        eLpNorm ((∑ s ∈ Finset.range n, d s) - M) 2 μ := by
    apply eLpNorm_congr_ae
    filter_upwards [hcoeSum n] with ω hω
    simp only [Pi.sub_apply]
    rw [hω]
  have hL2 : Tendsto (fun n => eLpNorm ((∑ s ∈ Finset.range n, d s) - M) 2 μ)
      atTop (𝓝 0) := by
    have h := (Lp.tendsto_Lp_iff_tendsto_eLpNorm'
      (fun n => ∑ s ∈ Finset.range n, D s) Mlp).mp hLp
    exact h.congr fun n => hnorm_error n
  have hMmean : (∫ ω, M ω ∂μ) = 0 := by
    have hL1 : Tendsto (fun n => eLpNorm ((∑ s ∈ Finset.range n, d s) - M) 1 μ)
        atTop (𝓝 0) := by
      apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hL2
      · intro n
        exact zero_le
      · intro n
        exact eLpNorm_le_eLpNorm_of_exponent_le (by norm_num)
          ((hFmem n).sub hMmem).1
    have hint := tendsto_integral_of_L1' M hMmem.1
      (Eventually.of_forall fun n => (hFmem n).integrable (by norm_num)) hL1
    have hzero : (fun n => ∫ ω, (∑ s ∈ Finset.range n, d s) ω ∂μ) = fun _ => 0 := by
      funext n
      exact hFmean n
    rw [hzero] at hint
    exact tendsto_nhds_unique tendsto_const_nhds hint |>.symm
  refine ⟨M, hMmem, hL2, hMmean, ?_⟩
  · have hnorm_partial (n : ℕ) :
        ‖∑ s ∈ Finset.range n, D s‖ ^ 2 = variance (∑ s ∈ Finset.range n, d s) μ := by
      calc
        ‖∑ s ∈ Finset.range n, D s‖ ^ 2 = ∑ s ∈ Finset.range n, ‖f s‖ ^ 2 := by
          exact hV.norm_sum f (Finset.range n)
        _ = ∑ s ∈ Finset.range n, variance (d s) μ := by
          apply Finset.sum_congr rfl
          intro s hs
          exact hnorm s
        _ = variance (∑ s ∈ Finset.range n, d s) μ :=
          (variance_sum_martingale_differences ℱ d hd hadapted hcond n).symm
    have hvar_limit : Tendsto (fun n => variance (∑ s ∈ Finset.range n, d s) μ)
        atTop (𝓝 (∑' i, variance (d i) μ)) := by
      exact hvar.hasSum.tendsto_sum_nat.congr fun n =>
        (variance_sum_martingale_differences ℱ d hd hadapted hcond n).symm
    have hnorm_limit : Tendsto (fun n => variance (∑ s ∈ Finset.range n, d s) μ)
        atTop (𝓝 (‖Mlp‖ ^ 2)) := by
      have h := hLp.norm.pow 2
      exact h.congr fun n => hnorm_partial n
    have hMnorm : ‖Mlp‖ ^ 2 = ∑' i, variance (d i) μ :=
      tendsto_nhds_unique hnorm_limit hvar_limit
    rw [← hMnorm, norm_sq_lp_two_real]
    exact variance_of_integral_eq_zero hMmem.aemeasurable hMmean

/-- Infinite-horizon R17 for Bernoulli increments. Summability of the expected visible birth
probabilities implies `L²` convergence of the centered series and the displayed variance bound. -/
lemma exists_l2_sum_bernoulli_sub
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (ℱ : Filtration ℕ mΩ) (X Q : ℕ → Ω → ℝ)
    (hX : ∀ i, MemLp (X i) 2 μ) (hQ : ∀ i, MemLp (Q i) 2 μ)
    (hXadapted : ∀ i, AEStronglyMeasurable[ℱ (i + 1)] (X i) μ)
    (hQadapted : ∀ i, AEStronglyMeasurable[ℱ i] (Q i) μ)
    (hcond : ∀ i, μ[X i | ℱ i] =ᵐ[μ] Q i)
    (hbernoulli : ∀ i, X i ^ 2 =ᵐ[μ] X i)
    (hQsum : Summable fun i => ∫ ω, Q i ω ∂μ) :
    ∃ M : Ω → ℝ, MemLp M 2 μ ∧
      Tendsto (fun n => eLpNorm ((∑ s ∈ Finset.range n, (X s - Q s)) - M) 2 μ)
        atTop (𝓝 0) ∧
      (∫ ω, M ω ∂μ) = 0 ∧
      variance M μ = (∑' i, variance (X i - Q i) μ) ∧
      variance M μ ≤ ∑' i, ∫ ω, Q i ω ∂μ := by
  let d : ℕ → Ω → ℝ := fun i => X i - Q i
  have hd : ∀ i, MemLp (d i) 2 μ := fun i => (hX i).sub (hQ i)
  have hadapted : ∀ i, AEStronglyMeasurable[ℱ (i + 1)] (d i) μ := fun i =>
    (hXadapted i).sub
      (AEStronglyMeasurable.mono (ℱ.mono (Nat.le_succ i)) (hQadapted i))
  have hcenter : ∀ i, μ[d i | ℱ i] =ᵐ[μ] 0 := fun i =>
    condExp_sub_eq_zero_of_condExp_eq (ℱ.le i)
      ((hX i).integrable (by norm_num)) ((hQ i).integrable (by norm_num))
      (hQadapted i) (hcond i)
  have hvarbound (i : ℕ) : variance (d i) μ ≤ ∫ ω, Q i ω ∂μ :=
    variance_sub_le_integral_of_bernoulli_condExp (ℱ.le i) (hX i) (hQ i)
      (hQadapted i) (hcond i) (hbernoulli i)
  have hvar : Summable fun i => variance (d i) μ :=
    Summable.of_nonneg_of_le (fun i => variance_nonneg (d i) μ) hvarbound hQsum
  obtain ⟨M, hMmem, hL2, hMmean, hMvar⟩ :=
    exists_l2_sum_martingale_differences ℱ d hd hadapted hcenter hvar
  refine ⟨M, hMmem, hL2, hMmean, hMvar, ?_⟩
  rw [hMvar]
  exact Summable.tsum_le_tsum hvarbound hvar hQsum

/-- R17 with the actual visible probability `Q_s = b * A_s`. The right side is `b` times the
infinite expected activity; no finite truncation appears in the conclusion. -/
lemma exists_l2_sum_bernoulli_sub_const_mul
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (ℱ : Filtration ℕ mΩ) (X A : ℕ → Ω → ℝ) (b : ℝ)
    (hX : ∀ i, MemLp (X i) 2 μ) (hA : ∀ i, MemLp (A i) 2 μ)
    (hXadapted : ∀ i, AEStronglyMeasurable[ℱ (i + 1)] (X i) μ)
    (hAadapted : ∀ i, AEStronglyMeasurable[ℱ i] (A i) μ)
    (hcond : ∀ i, μ[X i | ℱ i] =ᵐ[μ] fun ω => b * A i ω)
    (hbernoulli : ∀ i, X i ^ 2 =ᵐ[μ] X i)
    (hAsum : Summable fun i => ∫ ω, A i ω ∂μ) :
    ∃ M : Ω → ℝ, MemLp M 2 μ ∧
      Tendsto (fun n => eLpNorm
        ((∑ s ∈ Finset.range n, (X s - fun ω => b * A s ω)) - M) 2 μ) atTop (𝓝 0) ∧
      (∫ ω, M ω ∂μ) = 0 ∧
      variance M μ = (∑' i, variance (X i - fun ω => b * A i ω) μ) ∧
      variance M μ ≤ b * ∑' i, ∫ ω, A i ω ∂μ := by
  have hQsum : Summable fun i => ∫ ω, (fun ω => b * A i ω) ω ∂μ := by
    simpa only [integral_const_mul] using hAsum.mul_left b
  obtain ⟨M, hMmem, hL2, hMmean, hMvar, hMbound⟩ :=
    exists_l2_sum_bernoulli_sub ℱ X (fun i ω => b * A i ω) hX
      (fun i => (hA i).const_mul b) hXadapted
      (fun i => (hAadapted i).const_mul b) hcond hbernoulli hQsum
  refine ⟨M, hMmem, hL2, hMmean, hMvar, ?_⟩
  simpa only [integral_const_mul, tsum_mul_left] using hMbound

end Berw
