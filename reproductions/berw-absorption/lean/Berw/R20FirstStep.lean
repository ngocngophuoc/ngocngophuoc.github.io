import Berw.FullMGF
import Mathlib.Probability.Distributions.Bernoulli
import Mathlib.Probability.Moments.Variance

/-!
# R20: a Bernoulli first step on the actual full-history path space

The deterministic-first-step law `Berw.fullMeasure p` is mixed with the unique
all-zero path. This is the path law in the manuscript's Bernoulli-first-step
paragraph: the first step is one with probability `p`, and an initial zero
forces every later step to be zero. The results below prove the resulting
preparation limit, its exact moments and MGF, and the total-variance formula.
They do not assert the still-missing switched-window absorption limit.
-/

open scoped BigOperators ENNReal NNReal Topology unitInterval ProbabilityTheory
open Filter MeasureTheory ProbabilityTheory Preorder

namespace Berw.R20

/-- The path forced by an initial zero. -/
def zeroFullPath : FullPath := fun _ => false

@[simp] lemma zeroFullPath_apply (n : ℕ) : zeroFullPath n = false := rfl

@[simp] lemma prefixCount_zeroFullPath (n : ℕ) : prefixCount n zeroFullPath = 0 := by
  simp [prefixCount, stepBit]

/-- The actual full-history law with the R20 Bernoulli first-step convention.
On the one-branch it is exactly `fullMeasure p`; on the zero-branch it is the
all-zero path. -/
noncomputable def bernoulliFirstStepMeasure (p : I) : Measure FullPath :=
  unitInterval.toNNReal p • fullMeasure p +
    unitInterval.toNNReal (σ p) • Measure.dirac zeroFullPath

instance (p : I) : IsProbabilityMeasure (bernoulliFirstStepMeasure p) := by
  unfold bernoulliFirstStepMeasure
  infer_instance

/-- The first coordinate really has Bernoulli(`p`) law. -/
theorem map_initialStep_bernoulliFirstStepMeasure (p : I) :
    (bernoulliFirstStepMeasure p).map (fun ω => ω 0) =
      ProbabilityTheory.bernoulliMeasure true false p := by
  rw [bernoulliFirstStepMeasure,
    Measure.map_add _ _ (measurable_pi_apply 0),
    Measure.map_smul, Measure.map_smul, map_initial_step]
  simp [ProbabilityTheory.bernoulliMeasure_def, zeroFullPath]

/-- Exact zero-branch probability, as a real probability. -/
theorem probReal_initialStep_false (p : I) :
    (bernoulliFirstStepMeasure p).real {ω | ω 0 = false} = 1 - (p : ℝ) := by
  have h := congrArg (fun μ : Measure Bool => μ.real {false})
    (map_initialStep_bernoulliFirstStepMeasure p)
  rw [measureReal_def, measureReal_def,
    Measure.map_apply (measurable_pi_apply 0) (MeasurableSet.singleton false)] at h
  have hset : {ω : FullPath | ω 0 = false} =
      (fun ω : FullPath => ω 0) ⁻¹' {false} := by ext ω; simp
  rw [measureReal_def, hset]
  simpa [unitInterval.coe_symm_eq] using h

/-- Any measurable path statistic has the exact mixture law. For a real
statistic `L_m`, evaluating the pushed-forward measure on `Iic x` is precisely
R20's finite-time CDF decomposition. -/
theorem map_bernoulliFirstStepMeasure {β : Type*} [MeasurableSpace β]
    [MeasurableSingletonClass β] (p : I) (X : FullPath → β) (hmeas : Measurable X) :
    (bernoulliFirstStepMeasure p).map X =
      unitInterval.toNNReal p • (fullMeasure p).map X +
        unitInterval.toNNReal (σ p) • Measure.dirac (X zeroFullPath) := by
  rw [bernoulliFirstStepMeasure, Measure.map_add _ _ hmeas,
    Measure.map_smul, Measure.map_smul, Measure.map_dirac]

/-- Extended-line version of the exact law decomposition. If the zero path is
assigned `⊥`, the pushed-forward law has exactly weight `1-p` at `-∞`. -/
theorem map_extendedLineStatistic (p : I) (L : FullPath → EReal)
    (hmeas : Measurable L) (hzero : L zeroFullPath = ⊥) :
    (bernoulliFirstStepMeasure p).map L =
      unitInterval.toNNReal p • (fullMeasure p).map L +
        unitInterval.toNNReal (σ p) • Measure.dirac (⊥ : EReal) := by
  rw [map_bernoulliFirstStepMeasure p L hmeas, hzero]

/-- Total expectation under the Bernoulli-first-step law. -/
theorem integral_bernoulliFirstStepMeasure (p : I) (f : FullPath → ℝ)
    (hf : Integrable f (fullMeasure p)) :
    ∫ ω, f ω ∂bernoulliFirstStepMeasure p =
      (p : ℝ) * (∫ ω, f ω ∂fullMeasure p) + (1 - (p : ℝ)) * f zeroFullPath := by
  have hfi : Integrable f (Measure.dirac zeroFullPath) :=
    integrable_dirac (by simp)
  have hfs : Integrable f (unitInterval.toNNReal p • fullMeasure p) :=
    hf.smul_measure (by simp)
  have hzs : Integrable f (unitInterval.toNNReal (σ p) • Measure.dirac zeroFullPath) :=
    hfi.smul_measure (by simp)
  rw [bernoulliFirstStepMeasure, integral_add_measure hfs hzs,
    integral_smul_nnreal_measure, integral_smul_nnreal_measure, integral_dirac]
  rfl

/-- The normalized preparation count with the zero branch included. -/
noncomputable def mixedNormalizedCount (p : I) (n : ℕ) (ω : FullPath) : ℝ :=
  if ω 0 then
    (prefixCount n ω : ℝ) / ((n + 1 : ℕ) : ℝ) ^ (p : ℝ)
  else 0

/-- The preparation limit with the zero branch included. -/
noncomputable def mixedFullLimit (p : I) (ω : FullPath) : ℝ :=
  if ω 0 then fullLimit p ω else 0

@[simp] lemma mixedNormalizedCount_zeroFullPath (p : I) (n : ℕ) :
    mixedNormalizedCount p n zeroFullPath = 0 := by
  simp [mixedNormalizedCount]

@[simp] lemma mixedFullLimit_zeroFullPath (p : I) : mixedFullLimit p zeroFullPath = 0 := by
  simp [mixedFullLimit]

/-- Extended R23 convergence for the actual Bernoulli-first-step path law. -/
theorem ae_tendsto_mixedNormalizedCount {p : I}
    (hp₀ : 0 < (p : ℝ)) (hp₁ : (p : ℝ) < 1) :
    ∀ᵐ ω ∂bernoulliFirstStepMeasure p,
      Tendsto (fun n => mixedNormalizedCount p n ω) atTop
        (𝓝 (mixedFullLimit p ω)) := by
  have hone : ∀ᵐ ω ∂fullMeasure p,
      Tendsto (fun n => mixedNormalizedCount p n ω) atTop
        (𝓝 (mixedFullLimit p ω)) := by
    filter_upwards [ae_tendsto_prefixCount_div_rpow hp₀ hp₁, initial_step_ae p]
      with ω hlim hω
    simpa [mixedNormalizedCount, mixedFullLimit, hω] using hlim
  have hzero : ∀ᵐ ω ∂Measure.dirac zeroFullPath,
      Tendsto (fun n => mixedNormalizedCount p n ω) atTop
        (𝓝 (mixedFullLimit p ω)) := by
    rw [ae_dirac_eq]
    simp
  rw [bernoulliFirstStepMeasure, ae_add_measure_iff]
  exact ⟨Measure.ae_smul_measure hone _, Measure.ae_smul_measure hzero _⟩

/-- Every natural moment of the randomized preparation limit. -/
theorem integral_mixedFullLimit_pow {p : I}
    (hp₀ : 0 < (p : ℝ)) (hp₁ : (p : ℝ) < 1) (k : ℕ) :
    ∫ ω, (mixedFullLimit p ω) ^ k ∂bernoulliFirstStepMeasure p =
      (1 - (p : ℝ)) * (0 : ℝ) ^ k + (p : ℝ) * ((k.factorial : ℝ) /
        Real.Gamma (1 + (p : ℝ) * (k : ℝ))) := by
  have hi : Integrable (fun ω => (mixedFullLimit p ω) ^ k) (fullMeasure p) := by
    apply (integrable_fullLimit_pow hp₀ hp₁ k).congr
    filter_upwards [initial_step_ae p] with ω hω
    simp [mixedFullLimit, hω]
  rw [integral_bernoulliFirstStepMeasure p _ hi]
  have heq : ∫ ω, (mixedFullLimit p ω) ^ k ∂fullMeasure p =
      ∫ ω, (fullLimit p ω) ^ k ∂fullMeasure p := by
    apply integral_congr_ae
    filter_upwards [initial_step_ae p] with ω hω
    simp [mixedFullLimit, hω]
  rw [heq, integral_fullLimit_pow hp₀ hp₁]
  cases k <;> simp

/-- The all-real MGF is the atom-plus-Mittag--Leffler mixture
`1 - p + p * mld_p(t)`. -/
theorem integral_exp_mixedFullLimit {p : I}
    (hp₀ : 0 < (p : ℝ)) (hp₁ : (p : ℝ) < 1) (t : ℝ) :
    ∫ ω, Real.exp (t * mixedFullLimit p ω) ∂bernoulliFirstStepMeasure p =
      (1 - (p : ℝ)) + (p : ℝ) *
        ∑' k : ℕ, t ^ k / Real.Gamma (1 + (p : ℝ) * (k : ℝ)) := by
  have hi : Integrable (fun ω => Real.exp (t * mixedFullLimit p ω))
      (fullMeasure p) := by
    apply (integrable_exp_fullLimit hp₀ hp₁ t).congr
    filter_upwards [initial_step_ae p] with ω hω
    simp [mixedFullLimit, hω]
  rw [integral_bernoulliFirstStepMeasure p _ hi]
  have heq : ∫ ω, Real.exp (t * mixedFullLimit p ω) ∂fullMeasure p =
      ∫ ω, Real.exp (t * fullLimit p ω) ∂fullMeasure p := by
    apply integral_congr_ae
    filter_upwards [initial_step_ae p] with ω hω
    simp [mixedFullLimit, hω]
  rw [heq, integral_exp_fullLimit hp₀ hp₁]
  simp only [mixedFullLimit_zeroFullPath, mul_zero, Real.exp_zero, mul_one]
  ring

/-- Square integrability transfers from the one-branch to the actual mixture.
The all-zero branch is square integrable without any measurability assumption;
the hypothesis `Measurable X` is used for the convenient real-valued `MemLp`
characterization. -/
theorem memLp_two_bernoulliFirstStepMeasure (p : I) (X : FullPath → ℝ)
    (hX : MemLp X 2 (fullMeasure p)) (hmeas : Measurable X) :
    MemLp X 2 (bernoulliFirstStepMeasure p) := by
  apply (memLp_two_iff_integrable_sq hmeas.aestronglyMeasurable).2
  have hzero : Integrable (fun ω => X ω ^ 2) (Measure.dirac zeroFullPath) :=
    integrable_dirac (by simp)
  exact (hX.integrable_sq.smul_measure (by simp)).add_measure
    (hzero.smul_measure (by simp))

/-- **R20 total variance.** For any real statistic on the common path space,
randomizing its first step adds exactly the between-branch term
`p(1-p)(E₁X-X(0))²` to `p` times its one-branch variance. -/
theorem variance_bernoulliFirstStepMeasure (p : I) (X : FullPath → ℝ)
    (hX : MemLp X 2 (fullMeasure p)) (hmeas : Measurable X) :
    variance X (bernoulliFirstStepMeasure p) =
      (p : ℝ) * variance X (fullMeasure p) +
        (p : ℝ) * (1 - (p : ℝ)) *
          ((∫ ω, X ω ∂fullMeasure p) - X zeroFullPath) ^ 2 := by
  have hXm := memLp_two_bernoulliFirstStepMeasure p X hX hmeas
  have hXi : Integrable X (fullMeasure p) := hX.integrable (by norm_num)
  rw [variance_eq_sub hXm, variance_eq_sub hX]
  simp only [Pi.pow_apply]
  rw [integral_bernoulliFirstStepMeasure p (fun ω => X ω ^ 2) hX.integrable_sq,
    integral_bernoulliFirstStepMeasure p X hXi]
  ring

/-- The source specialization: an initial zero has absorption time `m`.
The statistic remains arbitrary on the one-branch, so this is exactly total
variance and does not presume the missing switched-window convergence. -/
theorem variance_absorption_bernoulliFirstStep (p : I) (m : ℕ)
    (τ : FullPath → ℝ) (hτ : MemLp τ 2 (fullMeasure p))
    (hmeas : Measurable τ) (hzero : τ zeroFullPath = (m : ℝ)) :
    variance τ (bernoulliFirstStepMeasure p) =
      (p : ℝ) * variance τ (fullMeasure p) +
        (p : ℝ) * (1 - (p : ℝ)) *
          ((∫ ω, τ ω ∂fullMeasure p) - (m : ℝ)) ^ 2 := by
  rw [variance_bernoulliFirstStepMeasure p τ hτ hmeas, hzero]

/-- The coefficient in the manuscript's R20 variance asymptotic. -/
theorem r20_between_branch_coefficient (p ℓ : ℝ) :
    p * (1 - p) * (p / ℓ) ^ 2 = p ^ 3 * (1 - p) / ℓ ^ 2 := by
  field_simp

/-- If the one-branch conditional mean has the deterministic-first-step R19
normalization and its conditional variance is lower order, then R20's
between-branch term has exactly the source limit. This theorem is an analytic
consequence of the proved mixture identity; it does not supply either input. -/
theorem tendsto_normalized_variance_bernoulliFirstStep {p : I} {ℓ : ℝ}
    (τ : ℕ → FullPath → ℝ)
    (hτ : ∀ m, MemLp (τ m) 2 (fullMeasure p))
    (hmeas : ∀ m, Measurable (τ m))
    (hzero : ∀ m, τ m zeroFullPath = (m : ℝ))
    (hmean : Tendsto
      (fun m : ℕ => ((∫ ω, τ m ω ∂fullMeasure p) - (m : ℝ)) /
        ((m : ℝ) * Real.log m)) atTop (𝓝 ((p : ℝ) / ℓ)))
    (hvar : Tendsto
      (fun m : ℕ => variance (τ m) (fullMeasure p) /
        ((m : ℝ) * Real.log m) ^ 2) atTop (𝓝 0)) :
    Tendsto
      (fun m : ℕ => variance (τ m) (bernoulliFirstStepMeasure p) /
        ((m : ℝ) * Real.log m) ^ 2) atTop
        (𝓝 ((p : ℝ) ^ 3 * (1 - (p : ℝ)) / ℓ ^ 2)) := by
  have hrewrite : (fun m : ℕ =>
      variance (τ m) (bernoulliFirstStepMeasure p) /
        ((m : ℝ) * Real.log m) ^ 2) =
      (fun m : ℕ =>
        (p : ℝ) * (variance (τ m) (fullMeasure p) /
          ((m : ℝ) * Real.log m) ^ 2) +
        (p : ℝ) * (1 - (p : ℝ)) *
          ((((∫ ω, τ m ω ∂fullMeasure p) - (m : ℝ)) /
            ((m : ℝ) * Real.log m)) ^ 2)) := by
    funext m
    rw [variance_absorption_bernoulliFirstStep p m (τ m) (hτ m) (hmeas m) (hzero m)]
    ring
  rw [hrewrite]
  have hparts := (hvar.const_mul (p : ℝ)).add
    ((hmean.pow 2).const_mul ((p : ℝ) * (1 - (p : ℝ))))
  simpa only [mul_zero, zero_add, r20_between_branch_coefficient] using hparts

end Berw.R20
