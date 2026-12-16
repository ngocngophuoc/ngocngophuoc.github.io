import Mathlib

set_option autoImplicit false

namespace Berw

open MeasureTheory ProbabilityTheory
open scoped BigOperators MeasureTheory ProbabilityTheory

/-- Conditional centering implies ordinary centering. -/
lemma integral_eq_zero_of_condExp_eq_zero
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {m : MeasurableSpace Ω} (hm : m ≤ mΩ) {X : Ω → ℝ}
    (hX : μ[X | m] =ᵐ[μ] 0) : ∫ ω, X ω ∂μ = 0 := by
  calc
    ∫ ω, X ω ∂μ = ∫ ω, (μ[X | m]) ω ∂μ := (integral_condExp hm).symm
    _ = ∫ _ω : Ω, (0 : ℝ) ∂μ := integral_congr_ae hX
    _ = 0 := by simp

/-- A conditionally centered future increment is uncorrelated with every
square-integrable past increment. This is the conditional-expectation step in
R17's orthogonality argument. -/
lemma covariance_eq_zero_of_condExp_eq_zero
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {m : MeasurableSpace Ω} (hm : m ≤ mΩ) {X Y : Ω → ℝ}
    (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ)
    (hYm : AEStronglyMeasurable[m] Y μ)
    (hcondX : μ[X | m] =ᵐ[μ] 0)
    (hYint : ∫ ω, Y ω ∂μ = 0) : covariance X Y μ = 0 := by
  have hXint : ∫ ω, X ω ∂μ = 0 := integral_eq_zero_of_condExp_eq_zero hm hcondX
  have hprod : Integrable (X * Y) μ := hX.integrable_mul hY
  have hpull := condExp_mul_of_aestronglyMeasurable_right (m := m) hYm hprod
    (hX.integrable (by norm_num))
  have hzero : μ[X * Y | m] =ᵐ[μ] 0 := by
    filter_upwards [hpull, hcondX] with ω hpullω hcondω
    rw [hpullω]
    simp only [Pi.mul_apply, Pi.zero_apply] at hcondω ⊢
    rw [hcondω, zero_mul]
  have hXYint : ∫ ω, X ω * Y ω ∂μ = 0 := by
    calc
      ∫ ω, X ω * Y ω ∂μ = ∫ ω, (μ[X * Y | m]) ω ∂μ :=
        (integral_condExp hm).symm
      _ = ∫ _ω : Ω, (0 : ℝ) ∂μ := integral_congr_ae hzero
      _ = 0 := by simp
  unfold covariance
  rw [hXint, hYint]
  simpa only [sub_zero] using hXYint

/-- Variance is additive for pairwise uncorrelated square-integrable summands.
Unlike the independence theorem, this assumes only the cross-covariances that
martingale orthogonality actually supplies. -/
lemma variance_sum_of_pairwise_covariance_eq_zero
    {Ω ι : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ]
    {s : Finset ι} {X : ι → Ω → ℝ}
    (hX : ∀ i ∈ s, MemLp (X i) 2 μ)
    (hzero : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → covariance (X i) (X j) μ = 0) :
    variance (∑ i ∈ s, X i) μ = ∑ i ∈ s, variance (X i) μ := by
  rw [variance_sum' hX]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [← covariance_self (hX i hi).aemeasurable]
  refine Finset.sum_eq_single_of_mem i hi fun j hj hji ↦ ?_
  exact hzero i hi j hj (Ne.symm hji)

/-- R17's finite-horizon martingale orthogonality theorem. The increment
`d s` is `ℱ (s+1)`-measurable and conditionally centered given `ℱ s`; no
independence assumption is made. -/
lemma variance_sum_martingale_differences
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (ℱ : Filtration ℕ mΩ) (d : ℕ → Ω → ℝ)
    (hd : ∀ i, MemLp (d i) 2 μ)
    (hadapted : ∀ i, AEStronglyMeasurable[ℱ (i + 1)] (d i) μ)
    (hcond : ∀ i, μ[d i | ℱ i] =ᵐ[μ] 0) (n : ℕ) :
    variance (∑ s ∈ Finset.range n, d s) μ =
      ∑ s ∈ Finset.range n, variance (d s) μ := by
  apply variance_sum_of_pairwise_covariance_eq_zero
  · intro i hi
    exact hd i
  · intro i hi j hj hij
    have hdi : ∫ ω, d i ω ∂μ = 0 :=
      integral_eq_zero_of_condExp_eq_zero (ℱ.le i) (hcond i)
    have hdj : ∫ ω, d j ω ∂μ = 0 :=
      integral_eq_zero_of_condExp_eq_zero (ℱ.le j) (hcond j)
    rcases lt_or_gt_of_ne hij with hij' | hji'
    · rw [covariance_comm]
      apply covariance_eq_zero_of_condExp_eq_zero (ℱ.le j) (hd j) (hd i) _ (hcond j) hdi
      exact AEStronglyMeasurable.mono (ℱ.mono (Nat.succ_le_iff.mpr hij')) (hadapted i)
    · apply covariance_eq_zero_of_condExp_eq_zero (ℱ.le i) (hd i) (hd j) _ (hcond i) hdj
      exact AEStronglyMeasurable.mono (ℱ.mono (Nat.succ_le_iff.mpr hji')) (hadapted j)

/-- Conditional centering is preserved by subtracting the measurable
conditional mean. -/
lemma condExp_sub_eq_zero_of_condExp_eq
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {m : MeasurableSpace Ω} (hm : m ≤ mΩ) {X Q : Ω → ℝ}
    (hX : Integrable X μ) (hQ : Integrable Q μ)
    (hQm : AEStronglyMeasurable[m] Q μ) (hcond : μ[X | m] =ᵐ[μ] Q) :
    μ[X - Q | m] =ᵐ[μ] 0 := by
  have hQcond : μ[Q | m] =ᵐ[μ] Q := condExp_of_aestronglyMeasurable' hm hQm hQ
  filter_upwards [condExp_sub hX hQ m, hcond, hQcond] with ω hsub hXc hQc
  simp only [Pi.sub_apply, Pi.zero_apply] at hsub ⊢
  rw [hsub, hXc, hQc, sub_self]

/-- R17's Bernoulli conditional-variance estimate in unconditional form.
The only stochastic input is `E[X | F] = Q`; `X ^ 2 = X` is the Bernoulli
property. -/
lemma variance_sub_le_integral_of_bernoulli_condExp
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {m : MeasurableSpace Ω} (hm : m ≤ mΩ) {X Q : Ω → ℝ}
    (hX : MemLp X 2 μ) (hQ : MemLp Q 2 μ)
    (hQm : AEStronglyMeasurable[m] Q μ) (hcond : μ[X | m] =ᵐ[μ] Q)
    (hbernoulli : X ^ 2 =ᵐ[μ] X) :
    variance (X - Q) μ ≤ ∫ ω, Q ω ∂μ := by
  have hXi : Integrable X μ := hX.integrable (by norm_num)
  have hQi : Integrable Q μ := hQ.integrable (by norm_num)
  have hmean : ∫ ω, X ω ∂μ = ∫ ω, Q ω ∂μ := by
    calc
      ∫ ω, X ω ∂μ = ∫ ω, (μ[X | m]) ω ∂μ := (integral_condExp hm).symm
      _ = ∫ ω, Q ω ∂μ := integral_congr_ae hcond
  have hmeanSub : ∫ ω, (X - Q) ω ∂μ = 0 := by
    simp only [Pi.sub_apply]
    rw [integral_sub hXi hQi, hmean, sub_self]
  have hprod : Integrable (X * Q) μ := hX.integrable_mul hQ
  have hpull := condExp_mul_of_aestronglyMeasurable_right (m := m) hQm hprod hXi
  have hpullzero : μ[X * Q | m] =ᵐ[μ] Q ^ 2 := by
    filter_upwards [hpull, hcond] with ω hpullω hcondω
    simp only [Pi.mul_apply, Pi.pow_apply] at hpullω ⊢
    rw [hpullω, hcondω, pow_two]
  have hprodint : ∫ ω, X ω * Q ω ∂μ = ∫ ω, Q ω ^ 2 ∂μ := by
    calc
      ∫ ω, X ω * Q ω ∂μ = ∫ ω, (μ[X * Q | m]) ω ∂μ :=
        (integral_condExp hm).symm
      _ = ∫ ω, (Q ^ 2) ω ∂μ := integral_congr_ae hpullzero
      _ = ∫ ω, Q ω ^ 2 ∂μ := by simp
  have hXsqint : ∫ ω, X ω ^ 2 ∂μ = ∫ ω, X ω ∂μ := by
    apply integral_congr_ae
    filter_upwards [hbernoulli] with ω hω
    exact hω
  have hQsq_nonneg : 0 ≤ ∫ ω, Q ω ^ 2 ∂μ :=
    integral_nonneg fun ω ↦ sq_nonneg (Q ω)
  rw [variance_eq_integral (hX.sub hQ).aemeasurable, hmeanSub]
  simp only [sub_zero]
  have htwoprod : Integrable (2 * (X * Q)) μ := hprod.const_mul 2
  calc
    ∫ ω, (X ω - Q ω) ^ 2 ∂μ =
        ∫ ω, (X ω ^ 2 - 2 * (X * Q) ω + Q ω ^ 2) ∂μ := by
      apply integral_congr_ae
      filter_upwards with ω
      simp only [Pi.mul_apply]
      ring
    _ = (∫ ω, X ω ^ 2 - 2 * (X * Q) ω ∂μ) + ∫ ω, Q ω ^ 2 ∂μ :=
      integral_add (hX.integrable_sq.sub htwoprod) hQ.integrable_sq
    _ = ((∫ ω, X ω ^ 2 ∂μ) - ∫ ω, 2 * (X * Q) ω ∂μ) +
        ∫ ω, Q ω ^ 2 ∂μ :=
      congrArg (fun t : ℝ ↦ t + ∫ ω, Q ω ^ 2 ∂μ)
        (integral_sub hX.integrable_sq htwoprod)
    _ = (∫ ω, X ω ^ 2 ∂μ) - 2 * (∫ ω, X ω * Q ω ∂μ) +
        ∫ ω, Q ω ^ 2 ∂μ := by
      rw [integral_const_mul]
      simp only [Pi.mul_apply]
    _ = (∫ ω, X ω ∂μ) - 2 * (∫ ω, Q ω ^ 2 ∂μ) + ∫ ω, Q ω ^ 2 ∂μ := by
      rw [hXsqint, hprodint]
    _ ≤ ∫ ω, Q ω ∂μ := by rw [hmean]; linarith [hQsq_nonneg]

/-- Finite-horizon R17 variance bound for Bernoulli martingale increments.
`Q s` is the visible birth probability at time `s`, and `X s` is the next
birth indicator written as a real random variable. -/
lemma variance_sum_bernoulli_sub_le
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (ℱ : Filtration ℕ mΩ) (X Q : ℕ → Ω → ℝ)
    (hX : ∀ i, MemLp (X i) 2 μ) (hQ : ∀ i, MemLp (Q i) 2 μ)
    (hXadapted : ∀ i, AEStronglyMeasurable[ℱ (i + 1)] (X i) μ)
    (hQadapted : ∀ i, AEStronglyMeasurable[ℱ i] (Q i) μ)
    (hcond : ∀ i, μ[X i | ℱ i] =ᵐ[μ] Q i)
    (hbernoulli : ∀ i, X i ^ 2 =ᵐ[μ] X i) (n : ℕ) :
    variance (∑ s ∈ Finset.range n, (X s - Q s)) μ ≤
      ∑ s ∈ Finset.range n, ∫ ω, Q s ω ∂μ := by
  have hcenter : ∀ i, μ[X i - Q i | ℱ i] =ᵐ[μ] 0 := fun i ↦
    condExp_sub_eq_zero_of_condExp_eq (ℱ.le i)
      (hX i |>.integrable (by norm_num)) (hQ i |>.integrable (by norm_num))
      (hQadapted i) (hcond i)
  have hvar := variance_sum_martingale_differences ℱ (fun i ↦ X i - Q i)
    (fun i ↦ (hX i).sub (hQ i))
    (fun i ↦ (hXadapted i).sub
      (AEStronglyMeasurable.mono (ℱ.mono (Nat.le_succ i)) (hQadapted i))) hcenter n
  rw [hvar]
  apply Finset.sum_le_sum
  intro i hi
  exact variance_sub_le_integral_of_bernoulli_condExp (ℱ.le i) (hX i) (hQ i)
    (hQadapted i) (hcond i) (hbernoulli i)

/-- Centered Bernoulli increments have zero expectation, also in sum. -/
lemma integral_sum_bernoulli_sub_eq_zero
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (ℱ : Filtration ℕ mΩ) (X Q : ℕ → Ω → ℝ)
    (hX : ∀ i, MemLp (X i) 2 μ) (hQ : ∀ i, MemLp (Q i) 2 μ)
    (hcond : ∀ i, μ[X i | ℱ i] =ᵐ[μ] Q i) (n : ℕ) :
    ∫ ω, (∑ s ∈ Finset.range n, (X s - Q s)) ω ∂μ = 0 := by
  simp only [Finset.sum_apply, Pi.sub_apply]
  rw [integral_finsetSum]
  · apply Finset.sum_eq_zero
    intro i hi
    rw [integral_sub ((hX i).integrable (by norm_num)) ((hQ i).integrable (by norm_num))]
    have hmean : ∫ ω, X i ω ∂μ = ∫ ω, Q i ω ∂μ := by
      calc
        ∫ ω, X i ω ∂μ = ∫ ω, (μ[X i | ℱ i]) ω ∂μ :=
          (integral_condExp (ℱ.le i)).symm
        _ = ∫ ω, Q i ω ∂μ := integral_congr_ae (hcond i)
    rw [hmean, sub_self]
  · intro i hi
    exact ((hX i).sub (hQ i)).integrable (by norm_num)

/-- R17's variance bound with the birth probability `Q_s = b * A_s`.
The right side is exactly `b` times the expected finite-horizon activity. -/
lemma variance_sum_bernoulli_sub_const_mul_le
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (ℱ : Filtration ℕ mΩ) (X A : ℕ → Ω → ℝ) (b : ℝ)
    (hX : ∀ i, MemLp (X i) 2 μ) (hA : ∀ i, MemLp (A i) 2 μ)
    (hXadapted : ∀ i, AEStronglyMeasurable[ℱ (i + 1)] (X i) μ)
    (hAadapted : ∀ i, AEStronglyMeasurable[ℱ i] (A i) μ)
    (hcond : ∀ i, μ[X i | ℱ i] =ᵐ[μ] fun ω ↦ b * A i ω)
    (hbernoulli : ∀ i, X i ^ 2 =ᵐ[μ] X i) (n : ℕ) :
    variance (∑ s ∈ Finset.range n, (X s - fun ω ↦ b * A s ω)) μ ≤
      b * ∑ s ∈ Finset.range n, ∫ ω, A s ω ∂μ := by
  have h := variance_sum_bernoulli_sub_le ℱ X (fun i ω ↦ b * A i ω) hX
    (fun i ↦ (hA i).const_mul b) hXadapted
    (fun i ↦ (hAadapted i).const_mul b) (fun i ↦ hcond i) hbernoulli n
  simpa only [integral_const_mul, ← Finset.mul_sum] using h

end Berw
