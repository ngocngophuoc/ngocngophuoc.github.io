import Berw.R16Cox
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.Probability.Distributions.Poisson.Basic
import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-!
# A genuine finite-dimensional Cox counting law

The scalar formulas in `Berw.R16Cox` are here realized as the vacancy
probabilities of a constructed mixed-Poisson law on the natural numbers.
The mixing variable is the actual R23 random variable `fullLimit` under
`fullMeasure`; no convergence of a post-switch disappearance process is
assumed or asserted.
-/

namespace Berw

open scoped BigOperators ENNReal NNReal Topology unitInterval
open Filter MeasureTheory ProbabilityTheory Set

set_option autoImplicit false

/-- The nonnegative random Poisson rate used for one finite-dimensional Cox
count. `Real.toNNReal` gives a total definition even away from the almost-sure
event on which `fullLimit` is nonnegative. -/
noncomputable def coxCountRate (p : I) (q x : ℝ) (ω : FullPath) : ℝ≥0 :=
  Real.toNNReal (q * fullLimit p ω * Real.exp (-x))

lemma measurable_coxCountRate (p : I) (q x : ℝ) :
    Measurable (coxCountRate p q x) := by
  have hZ : Measurable (fullLimit p) := (stronglyMeasurable_fullLimit p).measurable
  apply measurable_real_toNNReal.comp
  fun_prop

/-- A measurable family of actual Poisson laws parameterized by the R23
full-history path. -/
noncomputable def coxCountKernel (p : I) (q x : ℝ) : Kernel FullPath ℕ where
  toFun ω := poissonMeasure (coxCountRate p q x ω)
  measurable' := by
    apply Measure.measurable_measure.2
    intro s hs
    have heval : (fun ω => poissonMeasure (coxCountRate p q x ω) s) =
        fun ω => ∑' n : ℕ, s.indicator
          (fun n => poissonMeasure (coxCountRate p q x ω) {n}) n := by
      funext ω
      exact (Measure.tsum_indicator_apply_singleton _ s hs).symm
    rw [heval]
    simp_rw [poissonMeasure_singleton]
    apply Measurable.tsum
    intro n
    classical
    by_cases hn : n ∈ s
    · simp only [indicator_of_mem hn]
      have hr := measurable_coxCountRate p q x
      fun_prop
    · simp [Set.indicator, hn]

@[simp] lemma coxCountKernel_apply (p : I) (q x : ℝ) (ω : FullPath) :
    coxCountKernel p q x ω = poissonMeasure (coxCountRate p q x ω) := rfl

instance isMarkovKernel_coxCountKernel (p : I) (q x : ℝ) :
    IsMarkovKernel (coxCountKernel p q x) where
  isProbabilityMeasure ω := by
    rw [coxCountKernel_apply]
    infer_instance

/-- The unconditional Cox counting law: first sample the genuine full-history
path, then sample a Poisson count with its path-dependent intensity. -/
noncomputable def coxCountLaw (p : I) (q x : ℝ) : Measure ℕ :=
  (fullMeasure p).bind (coxCountKernel p q x)

instance isProbabilityMeasure_coxCountLaw (p : I) (q x : ℝ) :
    IsProbabilityMeasure (coxCountLaw p q x) := by
  unfold coxCountLaw
  apply isProbabilityMeasure_bind (coxCountKernel p q x).aemeasurable
  filter_upwards with ω
  infer_instance

/-- Every atom of the constructed mixture has the displayed exact
full-history integral formula. No nonnegativity assumption on `q` is needed
for this definition-level evaluation. -/
theorem coxCountLaw_singleton (p : I) (q x : ℝ) (n : ℕ) :
    coxCountLaw p q x {n} = ∫⁻ ω,
      ENNReal.ofReal (Real.exp (-(coxCountRate p q x ω : ℝ)) *
        (coxCountRate p q x ω : ℝ) ^ n / (n.factorial : ℝ)) ∂fullMeasure p := by
  rw [coxCountLaw, Measure.bind_apply (measurableSet_singleton n)
    (coxCountKernel p q x).aemeasurable]
  simp only [coxCountKernel_apply, poissonMeasure_singleton]

/-- On the positive source regime, the nonnegative rate clamp is almost
surely inert for the actual R23 limit. -/
lemma ae_coe_coxCountRate {p : I} (hp₀ : 0 < (p : ℝ)) (hp₁ : (p : ℝ) < 1)
    {q : ℝ} (hq : 0 ≤ q) (x : ℝ) :
    ∀ᵐ ω ∂fullMeasure p, (coxCountRate p q x ω : ℝ) =
      q * fullLimit p ω * Real.exp (-x) := by
  filter_upwards [fullLimit_nonneg_ae hp₀ hp₁] with ω hZ
  exact Real.coe_toNNReal _ (mul_nonneg (mul_nonneg hq hZ) (Real.exp_pos _).le)

/-- **Realized Cox vacancy identity.** The atom at zero of the constructed
probability law is exactly the scalar Cox void probability from R16. -/
theorem coxCountLaw_real_zero {p : I} (hp₀ : 0 < (p : ℝ)) (hp₁ : (p : ℝ) < 1)
    {q : ℝ} (hq : 0 ≤ q) (x : ℝ) :
    (coxCountLaw p q x).real {0} = coxVoidProbability p q x := by
  rw [Measure.real_def, coxCountLaw_singleton]
  simp only [pow_zero, Nat.cast_one, Nat.factorial_zero, div_one, mul_one]
  have hZ : Measurable (fullLimit p) := (stronglyMeasurable_fullLimit p).measurable
  have hmeas : AEStronglyMeasurable
      (fun ω => Real.exp (-(q * fullLimit p ω * Real.exp (-x)))) (fullMeasure p) := by
    fun_prop
  have hnon : 0 ≤ᵐ[fullMeasure p]
      (fun ω => Real.exp (-(q * fullLimit p ω * Real.exp (-x)))) :=
    Eventually.of_forall (fun ω => (Real.exp_pos _).le)
  have hlint : (∫⁻ ω, ENNReal.ofReal
      (Real.exp (-(coxCountRate p q x ω : ℝ))) ∂fullMeasure p) =
      ∫⁻ ω, ENNReal.ofReal
        (Real.exp (-(q * fullLimit p ω * Real.exp (-x)))) ∂fullMeasure p := by
    apply lintegral_congr_ae
    filter_upwards [ae_coe_coxCountRate hp₀ hp₁ hq x] with ω hω
    rw [hω]
  rw [hlint]
  unfold coxVoidProbability
  exact (integral_eq_lintegral_of_nonneg_ae hnon hmeas).symm

/-- The vacancy probability of the actual constructed Cox counting law is the
Mittag--Leffler series, by substitution of the proved R23 all-real MGF. -/
theorem coxCountLaw_real_zero_mittagLeffler {p : I}
    (hp₀ : 0 < (p : ℝ)) (hp₁ : (p : ℝ) < 1) {q : ℝ} (hq : 0 ≤ q) (x : ℝ) :
    (coxCountLaw p q x).real {0} =
      ∑' k : ℕ, (-q * Real.exp (-x)) ^ k /
        Real.Gamma (1 + (p : ℝ) * (k : ℝ)) := by
  rw [coxCountLaw_real_zero hp₀ hp₁ hq,
    coxVoidProbability_eq_mittagLeffler hp₀ hp₁]

/-- The genuine joint law of the full-history path and its conditionally
Poisson count. -/
noncomputable def coxHistoryCountMeasure (p : I) (q x : ℝ) : Measure (FullPath × ℕ) :=
  fullMeasure p ⊗ₘ coxCountKernel p q x

instance isProbabilityMeasure_coxHistoryCountMeasure (p : I) (q x : ℝ) :
    IsProbabilityMeasure (coxHistoryCountMeasure p q x) := by
  unfold coxHistoryCountMeasure
  infer_instance

@[simp] theorem fst_coxHistoryCountMeasure (p : I) (q x : ℝ) :
    (coxHistoryCountMeasure p q x).fst = fullMeasure p := by
  exact Measure.fst_compProd (fullMeasure p) (coxCountKernel p q x)

@[simp] theorem snd_coxHistoryCountMeasure (p : I) (q x : ℝ) :
    (coxHistoryCountMeasure p q x).snd = coxCountLaw p q x := by
  rw [coxHistoryCountMeasure, Measure.snd_compProd]
  rfl

/-- An exponential test of the actual full-history limit, restricted to the
vacancy event of the conditional Poisson count. -/
noncomputable def coxHistoryVacancyTest (p : I) (t : ℝ) : FullPath × ℕ → ℝ :=
  fun z => if z.2 = 0 then Real.exp (t * fullLimit p z.1) else 0

lemma integrable_coxHistoryVacancyTest {p : I}
    (hp₀ : 0 < (p : ℝ)) (hp₁ : (p : ℝ) < 1) (t q x : ℝ) :
    Integrable (coxHistoryVacancyTest p t) (coxHistoryCountMeasure p q x) := by
  let μ : Measure (FullPath × ℕ) := coxHistoryCountMeasure p q x
  have hZ : Measurable (fullLimit p) := (stronglyMeasurable_fullLimit p).measurable
  have hmeas' : Measurable (coxHistoryVacancyTest p t) := by
    unfold coxHistoryVacancyTest
    apply Measurable.ite (measurableSet_eq_fun measurable_snd measurable_const)
      (by fun_prop) measurable_const
  have hmeas : AEStronglyMeasurable (coxHistoryVacancyTest p t) μ :=
    hmeas'.aestronglyMeasurable
  have hgmap : Integrable (fun ω => Real.exp (t * fullLimit p ω))
      (Measure.map Prod.fst μ) := by
    rw [show Measure.map Prod.fst μ = fullMeasure p by
      exact Measure.fst_compProd (fullMeasure p) (coxCountKernel p q x)]
    exact integrable_exp_fullLimit hp₀ hp₁ t
  have hg : Integrable (fun z : FullPath × ℕ => Real.exp (t * fullLimit p z.1)) μ := by
    simpa only [Function.comp_def] using hgmap.comp_measurable measurable_fst
  apply Integrable.mono' hg hmeas
  filter_upwards with z
  by_cases hz : z.2 = 0
  · simp [coxHistoryVacancyTest, hz, Real.norm_of_nonneg (Real.exp_pos _).le]
  · simp [coxHistoryVacancyTest, hz, (Real.exp_pos _).le]

lemma integral_coxHistoryVacancyTest_kernel (p : I) (t q x : ℝ) (ω : FullPath) :
    (∫ n, coxHistoryVacancyTest p t (ω, n) ∂coxCountKernel p q x ω) =
      Real.exp (t * fullLimit p ω) * Real.exp (-(coxCountRate p q x ω : ℝ)) := by
  classical
  have hfun : (fun n => coxHistoryVacancyTest p t (ω, n)) =
      ({0} : Set ℕ).indicator (fun _ => Real.exp (t * fullLimit p ω)) := by
    funext n
    by_cases hn : n = 0 <;> simp [coxHistoryVacancyTest, Set.indicator, hn]
  rw [hfun, integral_indicator (measurableSet_singleton 0), integral_singleton]
  simp [coxCountKernel_apply, poissonMeasure_real_singleton, smul_eq_mul, mul_comm]

/-- **Joint history/Cox-count transform.** The scalar R16 joint transform is
the integral of an exponential history test times the vacancy indicator
against the constructed joint probability law. -/
theorem integral_coxHistoryVacancyTest {p : I}
    (hp₀ : 0 < (p : ℝ)) (hp₁ : (p : ℝ) < 1) {q : ℝ} (hq : 0 ≤ q) (t x : ℝ) :
    (∫ z, coxHistoryVacancyTest p t z ∂coxHistoryCountMeasure p q x) =
      coxJointCdfLaplace p t q x := by
  have hfi := integrable_coxHistoryVacancyTest hp₀ hp₁ t q x
  rw [coxHistoryCountMeasure, Measure.integral_compProd hfi]
  simp_rw [integral_coxHistoryVacancyTest_kernel]
  unfold coxJointCdfLaplace
  apply integral_congr_ae
  filter_upwards [ae_coe_coxCountRate hp₀ hp₁ hq x] with ω hω
  rw [hω]

/-- The joint history/vacancy transform of the constructed probability law is
exactly the Mittag--Leffler evaluation already obtained from the actual R23
MGF. -/
theorem integral_coxHistoryVacancyTest_mittagLeffler {p : I}
    (hp₀ : 0 < (p : ℝ)) (hp₁ : (p : ℝ) < 1) {q : ℝ} (hq : 0 ≤ q) (t x : ℝ) :
    (∫ z, coxHistoryVacancyTest p t z ∂coxHistoryCountMeasure p q x) =
      ∑' k : ℕ, (t - q * Real.exp (-x)) ^ k /
        Real.Gamma (1 + (p : ℝ) * (k : ℝ)) := by
  rw [integral_coxHistoryVacancyTest hp₀ hp₁ hq,
    coxJointCdfLaplace_eq_mittagLeffler hp₀ hp₁]

#print axioms Berw.coxCountRate
#print axioms Berw.measurable_coxCountRate
#print axioms Berw.coxCountKernel
#print axioms Berw.isMarkovKernel_coxCountKernel
#print axioms Berw.coxCountLaw
#print axioms Berw.isProbabilityMeasure_coxCountLaw
#print axioms Berw.coxCountLaw_singleton
#print axioms Berw.ae_coe_coxCountRate
#print axioms Berw.coxCountLaw_real_zero
#print axioms Berw.coxCountLaw_real_zero_mittagLeffler
#print axioms Berw.coxHistoryCountMeasure
#print axioms Berw.isProbabilityMeasure_coxHistoryCountMeasure
#print axioms Berw.fst_coxHistoryCountMeasure
#print axioms Berw.snd_coxHistoryCountMeasure
#print axioms Berw.coxHistoryVacancyTest
#print axioms Berw.integrable_coxHistoryVacancyTest
#print axioms Berw.integral_coxHistoryVacancyTest_kernel
#print axioms Berw.integral_coxHistoryVacancyTest
#print axioms Berw.integral_coxHistoryVacancyTest_mittagLeffler

end Berw
