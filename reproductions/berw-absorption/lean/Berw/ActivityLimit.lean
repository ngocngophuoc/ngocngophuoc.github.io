import Berw.InfiniteActivity
import Berw.Activity

set_option autoImplicit false

namespace Berw

open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators ENNReal Topology

/-- The remaining copying weight is at most `m + 1` times the current population. -/
lemma remainingWeight_le_succ_mul_countOnes {m : ℕ} (eta : BinaryWindow m) :
    remainingWeight eta ≤ (m + 1) * countOnes eta := by
  unfold remainingWeight countOnes
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  exact Nat.mul_le_mul_right _ (by omega)

lemma remainingWeight_le_succ_mul_countOnes_real {m : ℕ} (eta : BinaryWindow m) :
    (remainingWeight eta : ℝ) ≤ (m + 1) * (countOnes eta : ℝ) := by
  exact_mod_cast remainingWeight_le_succ_mul_countOnes eta

/-- Infinite total birth count, with births indexed by the update at which they occur. -/
noncomputable def infiniteBirths (birth : ℕ → Bool) : ℝ :=
  ∑' s, ((birth s).toNat : ℝ)

/-- Infinite total activity of a binary-window path. -/
noncomputable def infiniteActivity {m : ℕ} (eta : ℕ → BinaryWindow m) : ℝ :=
  ∑' s, (countOnes (eta s) : ℝ)

/-- Finitely summable expected `L¹` norms give almost-sure summability of the random norms. -/
lemma ae_summable_norm_of_summable_integral_norm
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    {F : ℕ → Ω → ℝ} (hF_int : ∀ i, Integrable (F i) μ)
    (hF_sum : Summable fun i => ∫ ω, ‖F i ω‖ ∂μ) :
    ∀ᵐ ω ∂μ, Summable fun i => ‖F i ω‖ := by
  have hf' : ∑' i, ∫⁻ ω, ‖F i ω‖ₑ ∂μ ≠ ∞ := by
    have heq (i : ℕ) : ∫⁻ ω, ‖F i ω‖ₑ ∂μ = ‖∫ ω, ‖F i ω‖ ∂μ‖ₑ := by
      calc
        (∫⁻ ω, ‖F i ω‖ₑ ∂μ) = ENNReal.ofReal (∫ ω, ‖F i ω‖ ∂μ) := by
          simpa only [enorm_eq_nnnorm, coe_nnnorm] using
            (lintegral_coe_eq_integral (fun ω => ‖F i ω‖₊) (hF_int i).norm)
        _ = ENNReal.ofReal ‖∫ ω, ‖F i ω‖ ∂μ‖ := by
          rw [Real.norm_of_nonneg (integral_nonneg (fun a => norm_nonneg (F i a)))]
        _ = ‖∫ ω, ‖F i ω‖ ∂μ‖ₑ := ofReal_norm _
    rw [funext heq]
    exact ENNReal.tsum_coe_ne_top_iff_summable.2 <| NNReal.summable_coe.1 hF_sum.abs
  have hmeas : ∀ i, AEMeasurable (fun ω => ‖F i ω‖ₑ) μ :=
    fun i => (hF_int i).1.enorm
  rw [← lintegral_tsum hmeas] at hf'
  refine (ae_lt_top' (AEMeasurable.tsum hmeas) hf').mono ?_
  intro ω hω
  have hs : Summable fun i => (‖F i ω‖₊ : ℝ) := by
    rw [← ENNReal.tsum_coe_ne_top_iff_summable_coe]
    exact hω.ne
  simpa only [coe_nnnorm] using hs

/-- Nonnegative random series: summable expectations imply almost-sure summability and justify
interchanging the infinite sum with integration. -/
lemma ae_summable_and_integral_tsum_of_nonneg
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    {F : ℕ → Ω → ℝ} (hF_int : ∀ i, Integrable (F i) μ)
    (hF_nonneg : ∀ i ω, 0 ≤ F i ω)
    (hF_sum : Summable fun i => ∫ ω, F i ω ∂μ) :
    (∀ᵐ ω ∂μ, Summable fun i => F i ω) ∧
      (∫ ω, ∑' i, F i ω ∂μ) = ∑' i, ∫ ω, F i ω ∂μ := by
  have hnorm : Summable fun i => ∫ ω, ‖F i ω‖ ∂μ := by
    apply hF_sum.congr
    intro i
    apply integral_congr_ae
    exact Eventually.of_forall fun ω => (Real.norm_of_nonneg (hF_nonneg i ω)).symm
  constructor
  · filter_upwards [ae_summable_norm_of_summable_integral_norm hF_int hnorm] with ω hω
    have heq : (fun i => ‖F i ω‖) = (fun i => F i ω) := by
      funext i
      exact Real.norm_of_nonneg (hF_nonneg i ω)
    rw [← heq]
    exact hω
  · exact integral_tsum_of_summable_integral_norm hF_int hnorm |>.symm

/-- Summable activity forces summable births and makes the residual copying weight vanish. -/
lemma summable_births_and_remainingWeight_tendsto_zero {m : ℕ}
    (eta : ℕ → BinaryWindow m) (birth : ℕ → Bool)
    (hstep : ∀ s, eta (s + 1) = shiftWindow (eta s) (birth s))
    (hA : Summable fun s => (countOnes (eta s) : ℝ)) :
    (Summable fun s => ((birth s).toNat : ℝ)) ∧
      Tendsto (fun n => (remainingWeight (eta n) : ℝ)) atTop (𝓝 0) := by
  have hAzero : Tendsto (fun n => (countOnes (eta n) : ℝ)) atTop (𝓝 0) :=
    hA.tendsto_atTop_zero
  have hweight : Tendsto (fun n => (remainingWeight (eta n) : ℝ)) atTop (𝓝 0) := by
    have h := tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (hAzero.const_mul (m + 1 : ℝ))
      (fun n => by exact_mod_cast Nat.zero_le (remainingWeight (eta n)))
      (fun n => remainingWeight_le_succ_mul_countOnes_real (eta n))
    simpa using h
  refine ⟨?_, hweight⟩
  apply summable_of_sum_range_le (c := (m + 2 : ℝ) * infiniteActivity eta)
  · intro s
    positivity
  · intro n
    have hact := activity_eq_initialWeight_sub_final_real eta birth hstep n
    have hbirths_nonneg : 0 ≤ (births birth n : ℝ) := by positivity
    have hfactor : (1 : ℝ) ≤ (m + 1 : ℝ) := by
      linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ (m : ℝ))]
    have hbirths : (births birth n : ℝ) = ∑ s ∈ Finset.range n, ((birth s).toNat : ℝ) := by
      simp [births]
    have hpartial : (∑ s ∈ Finset.range n, (countOnes (eta s) : ℝ)) ≤ infiniteActivity eta := by
      exact hA.sum_le_tsum (Finset.range n) (fun s _ => Nat.cast_nonneg _)
    have hcurrent : (countOnes (eta n) : ℝ) ≤ infiniteActivity eta := by
      exact hA.le_tsum n (fun s _ => Nat.cast_nonneg _)
    have hinitial_nonneg : 0 ≤ (remainingWeight (eta 0) : ℝ) := by positivity
    rw [← hbirths]
    calc
      (births birth n : ℝ) ≤ (m + 1 : ℝ) * (births birth n : ℝ) := by nlinarith
      _ = (∑ s ∈ Finset.range n, (countOnes (eta s) : ℝ)) +
          (remainingWeight (eta n) : ℝ) - (remainingWeight (eta 0) : ℝ) := by
        linear_combination -hact
      _ ≤ (∑ s ∈ Finset.range n, (countOnes (eta s) : ℝ)) +
          (remainingWeight (eta n) : ℝ) := by linarith
      _ ≤ (∑ s ∈ Finset.range n, (countOnes (eta s) : ℝ)) +
          (m + 1 : ℝ) * (countOnes (eta n) : ℝ) := by
        exact add_le_add le_rfl (remainingWeight_le_succ_mul_countOnes_real (eta n))
      _ ≤ infiniteActivity eta + (m + 1 : ℝ) * infiniteActivity eta := by
        exact add_le_add hpartial (mul_le_mul_of_nonneg_left hcurrent (by positivity))
      _ = (m + 2 : ℝ) * infiniteActivity eta := by ring

/-- The exact infinite activity/birth identity, obtained without an absorption hypothesis. -/
lemma infiniteActivity_eq_of_summable {m : ℕ}
    (eta : ℕ → BinaryWindow m) (birth : ℕ → Bool)
    (hstep : ∀ s, eta (s + 1) = shiftWindow (eta s) (birth s))
    (hA : Summable fun s => (countOnes (eta s) : ℝ)) :
    infiniteActivity eta = (remainingWeight (eta 0) : ℝ) +
      (m + 1 : ℝ) * infiniteBirths birth := by
  obtain ⟨hbirth, hweight⟩ := summable_births_and_remainingWeight_tendsto_zero eta birth hstep hA
  have hleft : Tendsto (fun n => ∑ s ∈ Finset.range n, (countOnes (eta s) : ℝ))
      atTop (𝓝 (infiniteActivity eta)) := hA.hasSum.tendsto_sum_nat
  have hbirthlim : Tendsto (fun n => (births birth n : ℝ)) atTop (𝓝 (infiniteBirths birth)) := by
    have h := hbirth.hasSum.tendsto_sum_nat
    apply h.congr
    intro n
    simp [births]
  have hright : Tendsto (fun n => ∑ s ∈ Finset.range n, (countOnes (eta s) : ℝ))
      atTop (𝓝 ((remainingWeight (eta 0) : ℝ) + (m + 1 : ℝ) * infiniteBirths birth)) := by
    have hconst : Tendsto (fun _ : ℕ => (remainingWeight (eta 0) : ℝ)) atTop
        (𝓝 (remainingWeight (eta 0) : ℝ)) := tendsto_const_nhds
    have h := hconst.add ((hbirthlim.const_mul (m + 1 : ℝ)).sub hweight)
    have heq (n : ℕ) :
        (remainingWeight (eta 0) : ℝ) +
            ((m + 1 : ℝ) * (births birth n : ℝ) - (remainingWeight (eta n) : ℝ)) =
          ∑ s ∈ Finset.range n, (countOnes (eta s) : ℝ) := by
      have hact := activity_eq_initialWeight_sub_final_real eta birth hstep n
      linarith
    simpa using h.congr heq
  exact tendsto_nhds_unique hleft hright

/-- The infinite centered-birth limit in R17, on every path of summable activity. -/
lemma tendsto_centered_births_sum_of_summable {m : ℕ}
    (eta : ℕ → BinaryWindow m) (birth : ℕ → Bool)
    (hstep : ∀ s, eta (s + 1) = shiftWindow (eta s) (birth s))
    (hA : Summable fun s => (countOnes (eta s) : ℝ)) (p : ℝ) :
    Tendsto (fun n => ∑ s ∈ Finset.range n,
      (((birth s).toNat : ℝ) - p / (m + 1) * (countOnes (eta s) : ℝ))) atTop
      (𝓝 ((1 - p) * infiniteBirths birth - p / (m + 1) * (remainingWeight (eta 0) : ℝ))) := by
  obtain ⟨hbirth, hweight⟩ := summable_births_and_remainingWeight_tendsto_zero eta birth hstep hA
  have hbirthlim : Tendsto (fun n => (births birth n : ℝ)) atTop (𝓝 (infiniteBirths birth)) := by
    have h := hbirth.hasSum.tendsto_sum_nat
    apply h.congr
    intro n
    simp [births]
  have hright : Tendsto (fun n =>
      (1 - p) * (births birth n : ℝ) - p / (m + 1) *
        ((remainingWeight (eta 0) : ℝ) - (remainingWeight (eta n) : ℝ))) atTop
      (𝓝 ((1 - p) * infiniteBirths birth - p / (m + 1) * (remainingWeight (eta 0) : ℝ))) := by
    convert (hbirthlim.const_mul (1 - p)).sub
      ((tendsto_const_nhds.sub hweight).const_mul (p / (m + 1))) using 1 <;> simp
  exact hright.congr fun n => (centered_births_sum_div eta birth hstep n p).symm

/-- R17's mean and variance conclusion for a stochastic binary-window path. The finite first-moment
input is precisely summable expected activity. The infinite passage is justified by pathwise
summability; no separate absorption assertion is assumed. -/
lemma activity_mean_variance_of_summable
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (ℱ : Filtration ℕ mΩ) {m : ℕ} (eta : Ω → ℕ → BinaryWindow m)
    (birth : Ω → ℕ → Bool) (eta0 : BinaryWindow m) (p : ℝ) (hp1 : p < 1)
    (hstep : ∀ ω s, eta ω (s + 1) = shiftWindow (eta ω s) (birth ω s))
    (heta0 : ∀ ω, eta ω 0 = eta0)
    (hX : ∀ s, MemLp (fun ω => ((birth ω s).toNat : ℝ)) 2 μ)
    (hA : ∀ s, MemLp (fun ω => (countOnes (eta ω s) : ℝ)) 2 μ)
    (hXadapted : ∀ s, AEStronglyMeasurable[ℱ (s + 1)]
      (fun ω => ((birth ω s).toNat : ℝ)) μ)
    (hAadapted : ∀ s, AEStronglyMeasurable[ℱ s]
      (fun ω => (countOnes (eta ω s) : ℝ)) μ)
    (hcond : ∀ s, μ[(fun ω => ((birth ω s).toNat : ℝ)) | ℱ s] =ᵐ[μ]
      fun ω => p / (m + 1) * (countOnes (eta ω s) : ℝ))
    (hAsum : Summable fun s => ∫ ω, (countOnes (eta ω s) : ℝ) ∂μ) :
    MemLp (fun ω => infiniteBirths (birth ω)) 2 μ ∧
      (∫ ω, infiniteBirths (birth ω) ∂μ) =
        p * (remainingWeight eta0 : ℝ) / ((m + 1) * (1 - p)) ∧
      variance (fun ω => infiniteBirths (birth ω)) μ ≤
        (∫ ω, infiniteBirths (birth ω) ∂μ) / (1 - p) ^ 2 ∧
      Tendsto (fun n => eLpNorm
        ((∑ s ∈ Finset.range n,
          ((fun ω => ((birth ω s).toNat : ℝ)) -
            fun ω => p / (m + 1) * (countOnes (eta ω s) : ℝ))) -
          fun ω => (1 - p) * (infiniteBirths (birth ω) - ∫ ξ, infiniteBirths (birth ξ) ∂μ)) 2 μ)
        atTop (𝓝 0) := by
  let X : ℕ → Ω → ℝ := fun s ω => ((birth ω s).toNat : ℝ)
  let A : ℕ → Ω → ℝ := fun s ω => (countOnes (eta ω s) : ℝ)
  let N : Ω → ℝ := fun ω => infiniteBirths (birth ω)
  let b : ℝ := p / (m + 1)
  have hp : 1 - p ≠ 0 := by linarith
  have hm : (m + 1 : ℝ) ≠ 0 := by positivity
  have hbernoulli : ∀ s, X s ^ 2 =ᵐ[μ] X s := by
    intro s
    filter_upwards with ω
    cases h : birth ω s <;> simp [X, h]
  obtain ⟨M, hMmem, hL2, hMmean, hMvar, hMbound⟩ :=
    exists_l2_sum_bernoulli_sub_const_mul ℱ X A b hX hA hXadapted hAadapted
      (by simpa only [X, A, b] using hcond) hbernoulli
      (by simpa only [A] using hAsum)
  have hFmem (n : ℕ) : MemLp (∑ s ∈ Finset.range n, (X s - fun ω => b * A s ω)) 2 μ :=
    memLp_finsetSum' _ fun s _ => (hX s).sub ((hA s).const_mul b)
  have hIM : TendstoInMeasure μ
      (fun n => ∑ s ∈ Finset.range n, (X s - fun ω => b * A s ω)) atTop M :=
    tendstoInMeasure_of_tendsto_eLpNorm (by norm_num)
      (fun n => (hFmem n).1) hMmem.1 hL2
  obtain ⟨ns, hns, hsub⟩ := hIM.exists_seq_tendsto_ae
  have hAnonneg : ∀ s ω, 0 ≤ A s ω := fun s ω => by positivity
  obtain ⟨hAae, hIntAct⟩ := ae_summable_and_integral_tsum_of_nonneg
    (fun s => (hA s).integrable (by norm_num)) hAnonneg (by simpa only [A] using hAsum)
  have hMpath : M =ᵐ[μ] fun ω => (1 - p) * N ω - b * (remainingWeight eta0 : ℝ) := by
    filter_upwards [hAae, hsub] with ω hAω hsubω
    have hdet := tendsto_centered_births_sum_of_summable (eta ω) (birth ω)
      (hstep ω) (by simpa only [A] using hAω) p
    have hlim : Tendsto
        (fun i => (∑ s ∈ Finset.range (ns i), (X s - fun ξ => b * A s ξ)) ω) atTop
        (𝓝 ((1 - p) * N ω - b * (remainingWeight eta0 : ℝ))) := by
      have hcomp := hdet.comp hns.tendsto_atTop
      simpa only [X, A, N, b, heta0 ω, Finset.sum_apply, Pi.sub_apply, Pi.mul_apply,
        Function.comp_def] using hcomp
    exact tendsto_nhds_unique hsubω hlim
  have hN_eq : N =ᵐ[μ] fun ω => (1 - p)⁻¹ * (M ω + b * (remainingWeight eta0 : ℝ)) := by
    filter_upwards [hMpath] with ω hω
    field_simp [hp]
    linear_combination -hω
  have hN_mem : MemLp N 2 μ := by
    apply (memLp_congr_ae hN_eq).mpr
    exact (hMmem.add (memLp_const (b * (remainingWeight eta0 : ℝ)))).const_mul (1 - p)⁻¹
  have hNmean_b : (∫ ω, N ω ∂μ) = b * (remainingWeight eta0 : ℝ) / (1 - p) := by
    rw [integral_congr_ae hN_eq, integral_const_mul]
    rw [integral_add (hMmem.integrable (by norm_num)) (integrable_const _), hMmean]
    simp only [zero_add, integral_const, probReal_univ, one_smul]
    field_simp [hp]
  have hNmean : (∫ ω, N ω ∂μ) = p * (remainingWeight eta0 : ℝ) / ((m + 1) * (1 - p)) := by
    rw [hNmean_b]
    dsimp only [b]
    field_simp [hp, hm]
  have hMcenter : M =ᵐ[μ] fun ω => (1 - p) * (N ω - ∫ ξ, N ξ ∂μ) := by
    filter_upwards [hMpath] with ω hω
    rw [hNmean_b]
    field_simp [hp]
    linear_combination hω
  have hMvar_center : variance M μ = (1 - p) ^ 2 * variance N μ := by
    calc
      variance M μ = variance (fun ω => (1 - p) * (N ω - ∫ ξ, N ξ ∂μ)) μ :=
        variance_congr hMcenter
      _ = (1 - p) ^ 2 * variance (fun ω => N ω - ∫ ξ, N ξ ∂μ) μ :=
        variance_const_mul _ _ _
      _ = (1 - p) ^ 2 * variance N μ := by
        rw [variance_sub_const hN_mem.1]
  have hActEq : (fun ω => ∑' s, A s ω) =ᵐ[μ]
      fun ω => (remainingWeight (eta ω 0) : ℝ) + (m + 1 : ℝ) * N ω := by
    filter_upwards [hAae] with ω hω
    simpa only [A, infiniteActivity, N] using
      infiniteActivity_eq_of_summable (eta ω) (birth ω) (hstep ω) (by simpa only [A] using hω)
  have hActMean : (∑' s, ∫ ω, A s ω ∂μ) =
      (remainingWeight eta0 : ℝ) + (m + 1 : ℝ) * ∫ ω, N ω ∂μ := by
    rw [← hIntAct]
    have hActEq' : (fun ω => ∑' s, A s ω) =ᵐ[μ]
        fun ω => (remainingWeight eta0 : ℝ) + (m + 1 : ℝ) * N ω := by
      filter_upwards [hActEq] with ω hω
      simpa only [heta0 ω] using hω
    rw [integral_congr_ae hActEq', integral_add (integrable_const _)
      ((hN_mem.integrable (by norm_num)).const_mul (m + 1 : ℝ))]
    simp only [integral_const_mul, integral_const, probReal_univ, one_smul]
  have hbActivity : b * (∑' s, ∫ ω, A s ω ∂μ) = ∫ ω, N ω ∂μ := by
    rw [hActMean, hNmean_b]
    dsimp only [b]
    field_simp [hp, hm]
    <;> ring
  have hvar_scaled : (1 - p) ^ 2 * variance N μ ≤ ∫ ω, N ω ∂μ := by
    rw [← hMvar_center]
    exact hMbound.trans_eq hbActivity
  have hNvar : variance N μ ≤ (∫ ω, N ω ∂μ) / (1 - p) ^ 2 := by
    apply (le_div_iff₀ (sq_pos_of_pos (show 0 < 1 - p by linarith))).2
    simpa only [mul_comm] using hvar_scaled
  have hL2center : Tendsto (fun n => eLpNorm
      ((∑ s ∈ Finset.range n, (X s - fun ω => b * A s ω)) -
        fun ω => (1 - p) * (N ω - ∫ ξ, N ξ ∂μ)) 2 μ) atTop (𝓝 0) := by
    apply hL2.congr
    intro n
    apply eLpNorm_congr_ae
    filter_upwards [hMcenter] with ω hω
    simp only [Pi.sub_apply]
    rw [hω]
  have hNmean_final : (∫ ω, N ω ∂μ) = p * (remainingWeight eta0 : ℝ) / ((m + 1) * (1 - p)) :=
    hNmean
  have hNvar_final : variance N μ ≤ (∫ ω, N ω ∂μ) / (1 - p) ^ 2 := hNvar
  exact ⟨by simpa only [N] using hN_mem,
    by simpa only [N] using hNmean_final,
    by simpa only [N] using hNvar_final,
    by simpa only [X, A, N, b] using hL2center⟩

end Berw
