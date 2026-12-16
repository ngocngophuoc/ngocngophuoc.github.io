import Berw.R16CoxCount
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Measure.GiryMonad
import Mathlib.Probability.Kernel.Composition.MapComap

/-!
# Finite-intensity spatial Poisson and Cox point-process laws

This file constructs an actual law on counting measures, rather than only its
finite-dimensional count marginals.  Ordered finite configurations are mixed
with the usual factorial weights.  No convergence of a BERW disappearance
process is assumed here.
-/

namespace Berw

open scoped BigOperators ENNReal NNReal Topology unitInterval
open Filter MeasureTheory ProbabilityTheory Set

set_option autoImplicit false

/-- The counting measure of an ordered finite collection of points. -/
noncomputable def finiteConfiguration {X : Type*} [MeasurableSpace X]
    {n : ℕ} (x : Fin n → X) : Measure X :=
  ∑ i, Measure.dirac (x i)

lemma measurable_finiteConfiguration {X : Type*} [MeasurableSpace X] {n : ℕ} :
    Measurable (finiteConfiguration : (Fin n → X) → Measure X) := by
  unfold finiteConfiguration
  exact Finset.measurable_sum _ (fun i _ =>
    Measure.measurable_dirac.comp (measurable_pi_apply i))

/-- The factorial weight multiplying an unnormalised `n`-fold product of the
finite intensity. -/
noncomputable def finitePoissonWeight {X : Type*} [MeasurableSpace X]
    (Λ : FiniteMeasure X) (n : ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (-(Λ.mass : ℝ)) / (n.factorial : ℝ))

/-- The ordered-`n`-point component of a finite Poisson point process. -/
noncomputable def finitePoissonComponent {X : Type*} [MeasurableSpace X]
    (Λ : FiniteMeasure X) (n : ℕ) : Measure (Measure X) :=
  finitePoissonWeight Λ n •
    (Measure.pi (fun _ : Fin n => (Λ : Measure X))).map finiteConfiguration

/-- A genuine probability law on counting measures with finite intensity `Λ`.
The factor `1/n!` accounts for ordered configurations; no normalization of
`Λ`, and hence no nonzero-mass hypothesis, is needed. -/
noncomputable def finitePoissonPointProcess {X : Type*} [MeasurableSpace X]
    (Λ : FiniteMeasure X) : Measure (Measure X) :=
  Measure.sum (finitePoissonComponent Λ)

end Berw

namespace Berw

open scoped BigOperators ENNReal NNReal Topology unitInterval
open Filter MeasureTheory ProbabilityTheory Set

set_option autoImplicit false

@[simp] lemma finitePoissonComponent_univ {X : Type*} [MeasurableSpace X]
    (Λ : FiniteMeasure X) (n : ℕ) :
    finitePoissonComponent Λ n Set.univ =
      ENNReal.ofReal (Real.exp (-(Λ.mass : ℝ)) / (n.factorial : ℝ)) *
        (Λ.mass : ℝ≥0∞) ^ n := by
  rw [finitePoissonComponent, finitePoissonWeight, Measure.smul_apply, smul_eq_mul,
    Measure.map_apply measurable_finiteConfiguration MeasurableSet.univ,
    Set.preimage_univ, Measure.pi_univ]
  simp [FiniteMeasure.ennreal_mass]

lemma finitePoissonComponent_summable_mass {X : Type*} [MeasurableSpace X]
    (Λ : FiniteMeasure X) :
    HasSum (fun n => finitePoissonComponent Λ n Set.univ) 1 := by
  rw [← ENNReal.ofReal_one]
  have h := hasSum_one_poissonMeasure Λ.mass
  rw [← h.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) h.summable]
  apply HasSum.congr_fun (ENNReal.summable.hasSum)
  intro n
  rw [finitePoissonComponent_univ]
  rw [← ENNReal.ofReal_coe_nnreal (p := Λ.mass)]
  rw [← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  ring

instance isProbabilityMeasure_finitePoissonPointProcess {X : Type*}
    [MeasurableSpace X] (Λ : FiniteMeasure X) :
    IsProbabilityMeasure (finitePoissonPointProcess Λ) where
  measure_univ := by
    rw [finitePoissonPointProcess, Measure.sum_apply _ MeasurableSet.univ]
    exact (finitePoissonComponent_summable_mass Λ).tsum_eq

end Berw

namespace Berw

open scoped BigOperators ENNReal NNReal Topology unitInterval
open Filter MeasureTheory ProbabilityTheory Set

set_option autoImplicit false

/-- The Laplace test associated to a real-valued nonnegative test function.
Writing the integral in `ℝ≥0∞` makes it measurable on the whole Giry space;
on finite configurations it is the usual finite sum. -/
noncomputable def pointLaplace {X : Type*} [MeasurableSpace X]
    (F : X → ℝ) (ρ : Measure X) : ℝ :=
  Real.exp (-(∫⁻ x, ENNReal.ofReal (F x) ∂ρ).toReal)

lemma measurable_pointLaplace {X : Type*} [MeasurableSpace X]
    {F : X → ℝ} (hF : Measurable F) : Measurable (pointLaplace F) := by
  unfold pointLaplace
  exact Real.measurable_exp.comp
    ((Measure.measurable_lintegral hF.ennreal_ofReal).ennreal_toReal.neg)

lemma pointLaplace_nonneg {X : Type*} [MeasurableSpace X]
    (F : X → ℝ) (ρ : Measure X) : 0 ≤ pointLaplace F ρ :=
  (Real.exp_pos _).le

lemma pointLaplace_le_one {X : Type*} [MeasurableSpace X]
    (F : X → ℝ) (ρ : Measure X) : pointLaplace F ρ ≤ 1 := by
  rw [pointLaplace, Real.exp_le_one_iff]
  exact neg_nonpos.mpr ENNReal.toReal_nonneg

lemma pointLaplace_finiteConfiguration {X : Type*} [MeasurableSpace X]
    {F : X → ℝ} (hF : Measurable F) (hF0 : ∀ x, 0 ≤ F x) {n : ℕ}
    (x : Fin n → X) :
    pointLaplace F (finiteConfiguration x) = ∏ i, Real.exp (-F (x i)) := by
  unfold pointLaplace finiteConfiguration
  rw [lintegral_finsetSum_measure]
  simp_rw [lintegral_dirac' _ hF.ennreal_ofReal]
  rw [ENNReal.toReal_sum (fun i _ => ENNReal.ofReal_ne_top)]
  simp only [ENNReal.toReal_ofReal (hF0 _), ← Finset.sum_neg_distrib, Real.exp_sum]

lemma integral_pointLaplace_finitePoissonComponent {X : Type*} [MeasurableSpace X]
    {F : X → ℝ} (hF : Measurable F) (hF0 : ∀ x, 0 ≤ F x)
    (Λ : FiniteMeasure X) (n : ℕ) :
    (∫ ρ, pointLaplace F ρ ∂finitePoissonComponent Λ n) =
      (Real.exp (-(Λ.mass : ℝ)) / (n.factorial : ℝ)) *
        (∫ x, Real.exp (-F x) ∂(Λ : Measure X)) ^ n := by
  rw [finitePoissonComponent, integral_smul_measure,
    integral_map measurable_finiteConfiguration.aemeasurable
      (measurable_pointLaplace hF).aestronglyMeasurable]
  simp_rw [pointLaplace_finiteConfiguration hF hF0]
  rw [smul_eq_mul, integral_fintype_prod_eq_pow (ι := Fin n)
    (μ := (Λ : Measure X)) (fun x => Real.exp (-F x))]
  rw [finitePoissonWeight, ENNReal.toReal_ofReal (by positivity)]
  simp

end Berw

namespace Berw

open scoped BigOperators ENNReal NNReal Topology unitInterval
open Filter MeasureTheory ProbabilityTheory Set

set_option autoImplicit false

instance isFiniteMeasure_finitePoissonComponent {X : Type*} [MeasurableSpace X]
    (Λ : FiniteMeasure X) (n : ℕ) :
    IsFiniteMeasure (finitePoissonComponent Λ n) where
  measure_univ_lt_top := by
    rw [finitePoissonComponent_univ]
    exact ENNReal.mul_lt_top (by simp) (by simp)

lemma integrable_pointLaplace {X : Type*} [MeasurableSpace X]
    {F : X → ℝ} (hF : Measurable F) (μ : Measure (Measure X))
    [IsFiniteMeasure μ] : Integrable (pointLaplace F) μ := by
  apply (integrable_const (1 : ℝ)).mono (measurable_pointLaplace hF).aestronglyMeasurable
  filter_upwards with ρ
  rw [Real.norm_of_nonneg (pointLaplace_nonneg F ρ)]
  simpa only [norm_one] using pointLaplace_le_one F ρ

/-- **Exact Laplace functional of the constructed spatial PPP.**  The law is
on genuine counting measures, and `pointLaplace` is the exponential of the
negative integral over each such measure. -/
theorem integral_pointLaplace_finitePoissonPointProcess {X : Type*} [MeasurableSpace X]
    {F : X → ℝ} (hF : Measurable F) (hF0 : ∀ x, 0 ≤ F x)
    (Λ : FiniteMeasure X) :
    (∫ ρ, pointLaplace F ρ ∂finitePoissonPointProcess Λ) =
      Real.exp (∫ x, (Real.exp (-F x) - 1) ∂(Λ : Measure X)) := by
  have hInt : Integrable (pointLaplace F) (finitePoissonPointProcess Λ) :=
    integrable_pointLaplace hF _
  have hExpInt : Integrable (fun x => Real.exp (-F x)) (Λ : Measure X) := by
    apply (integrable_const (1 : ℝ)).mono (hF.neg.exp.aestronglyMeasurable)
    filter_upwards with x
    simp only [Pi.neg_apply, norm_one]
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
    exact neg_nonpos.mpr (hF0 x)
  have hsum : HasSum (fun n : ℕ =>
      (Real.exp (-(Λ.mass : ℝ)) / (n.factorial : ℝ)) *
        (∫ x, Real.exp (-F x) ∂(Λ : Measure X)) ^ n)
      (Real.exp (-(Λ.mass : ℝ)) *
        Real.exp (∫ x, Real.exp (-F x) ∂(Λ : Measure X))) := by
    have h := (NormedSpace.expSeries_div_hasSum_exp
      (∫ x, Real.exp (-F x) ∂(Λ : Measure X))).mul_left
        (Real.exp (-(Λ.mass : ℝ)))
    rw [← Real.exp_eq_exp_ℝ] at h
    have heq : (fun n : ℕ =>
        (Real.exp (-(Λ.mass : ℝ)) / (n.factorial : ℝ)) *
          (∫ x, Real.exp (-F x) ∂(Λ : Measure X)) ^ n) =
        (fun n : ℕ => Real.exp (-(Λ.mass : ℝ)) *
          ((∫ x, Real.exp (-F x) ∂(Λ : Measure X)) ^ n / (n.factorial : ℝ))) := by
      funext n
      ring
    rw [heq]
    exact h
  rw [finitePoissonPointProcess, integral_sum_measure hInt]
  simp_rw [integral_pointLaplace_finitePoissonComponent hF hF0]
  rw [hsum.tsum_eq, integral_sub hExpInt (integrable_const (1 : ℝ))]
  have hmass : (∫ _ : X, (1 : ℝ) ∂(Λ : Measure X)) = (Λ.mass : ℝ) := by
    rw [integral_const, smul_eq_mul, mul_one]
    rfl
  rw [hmass, ← Real.exp_add]
  congr 1
  ring

end Berw

namespace Berw

open scoped BigOperators ENNReal NNReal Topology unitInterval
open Filter MeasureTheory ProbabilityTheory Set

set_option autoImplicit false

/-- The void event for a measurable spatial set in the Giry space. -/
def voidEvent {X : Type*} [MeasurableSpace X] (A : Set X) : Set (Measure X) :=
  {ρ | ρ A = 0}

lemma measurableSet_voidEvent {X : Type*} [MeasurableSpace X]
    {A : Set X} (hA : MeasurableSet A) : MeasurableSet (voidEvent A) := by
  exact measurableSet_eq_fun (Measure.measurable_coe hA) measurable_const

lemma finiteConfiguration_eq_zero_iff {X : Type*} [MeasurableSpace X]
    {A : Set X} (hA : MeasurableSet A) {n : ℕ} (x : Fin n → X) :
    finiteConfiguration x A = 0 ↔ ∀ i, x i ∉ A := by
  classical
  simp [finiteConfiguration, Measure.dirac_apply' _ hA, Set.indicator]

lemma finiteConfiguration_preimage_voidEvent {X : Type*} [MeasurableSpace X]
    {A : Set X} (hA : MeasurableSet A) (n : ℕ) :
    finiteConfiguration ⁻¹' voidEvent A = Set.univ.pi (fun _ : Fin n => Aᶜ) := by
  ext x
  simp only [Set.mem_preimage, voidEvent, Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ,
    true_implies, Set.mem_compl_iff]
  exact finiteConfiguration_eq_zero_iff hA x

@[simp] lemma finitePoissonComponent_voidEvent {X : Type*} [MeasurableSpace X]
    (Λ : FiniteMeasure X) {A : Set X} (hA : MeasurableSet A) (n : ℕ) :
    finitePoissonComponent Λ n (voidEvent A) =
      finitePoissonWeight Λ n * ((Λ : Measure X) Aᶜ) ^ n := by
  rw [finitePoissonComponent, Measure.smul_apply, smul_eq_mul,
    Measure.map_apply measurable_finiteConfiguration (measurableSet_voidEvent hA),
    finiteConfiguration_preimage_voidEvent hA,
    Measure.pi_pi (fun _ : Fin n => (Λ : Measure X)) (fun _ => Aᶜ)]
  simp

end Berw

namespace Berw

open scoped BigOperators ENNReal NNReal Topology unitInterval
open Filter MeasureTheory ProbabilityTheory Set

set_option autoImplicit false

lemma tsum_finitePoissonWeight_mul_pow {X : Type*} [MeasurableSpace X]
    (Λ : FiniteMeasure X) (c : ℝ≥0) :
    (∑' n : ℕ, finitePoissonWeight Λ n * (c : ℝ≥0∞) ^ n) =
      ENNReal.ofReal (Real.exp (-(Λ.mass : ℝ)) * Real.exp (c : ℝ)) := by
  have h := (NormedSpace.expSeries_div_hasSum_exp (c : ℝ)).mul_left
    (Real.exp (-(Λ.mass : ℝ)))
  rw [← Real.exp_eq_exp_ℝ] at h
  rw [← h.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) h.summable]
  apply tsum_congr
  intro n
  rw [finitePoissonWeight, ← ENNReal.ofReal_coe_nnreal (p := c)]
  rw [← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  ring

/-- **Exact void probabilities.**  This is the vacancy identity of the actual
law on counting measures, not merely of a separately defined count law. -/
theorem finitePoissonPointProcess_voidEvent {X : Type*} [MeasurableSpace X]
    (Λ : FiniteMeasure X) {A : Set X} (hA : MeasurableSet A) :
    finitePoissonPointProcess Λ (voidEvent A) =
      ENNReal.ofReal (Real.exp (-((Λ : Measure X).real A))) := by
  rw [finitePoissonPointProcess, Measure.sum_apply _ (measurableSet_voidEvent hA)]
  simp_rw [finitePoissonComponent_voidEvent Λ hA]
  rw [← FiniteMeasure.ennreal_coeFn_eq_coeFn_toMeasure Λ Aᶜ]
  rw [tsum_finitePoissonWeight_mul_pow Λ (Λ Aᶜ), ← Real.exp_add]
  congr 1
  congr 1
  have hcompl := measureReal_compl (μ := (Λ : Measure X)) hA
  have hmass : (Λ : Measure X).real Set.univ = (Λ.mass : ℝ) := by
    rw [Measure.real_def, ← FiniteMeasure.ennreal_mass, ENNReal.coe_toReal]
  have hAc : ((Λ Aᶜ : ℝ≥0) : ℝ) = (Λ : Measure X).real Aᶜ := by
    rfl
  rw [hAc, hcompl, hmass]
  ring

/-- Real-valued form of the constructed PPP vacancy probability. -/
theorem finitePoissonPointProcess_real_voidEvent {X : Type*} [MeasurableSpace X]
    (Λ : FiniteMeasure X) {A : Set X} (hA : MeasurableSet A) :
    (finitePoissonPointProcess Λ).real (voidEvent A) =
      Real.exp (-((Λ : Measure X).real A)) := by
  rw [Measure.real_def, finitePoissonPointProcess_voidEvent Λ hA,
    ENNReal.toReal_ofReal (Real.exp_pos _).le]

end Berw

namespace Berw

open scoped BigOperators ENNReal NNReal Topology unitInterval
open Filter MeasureTheory ProbabilityTheory Set

set_option autoImplicit false

lemma measurePi_const_smul {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [SigmaFinite μ] (r : ℝ≥0) (n : ℕ) :
    (Measure.pi (fun _ : Fin n => r • μ)) =
      (r : ℝ≥0∞) ^ n • Measure.pi (fun _ : Fin n => μ) := by
  apply Measure.pi_eq
  intro s hs
  simp [Measure.smul_apply, smul_eq_mul, Finset.prod_mul_distrib]

@[simp] lemma finiteMeasure_smul_mass {X : Type*} [MeasurableSpace X]
    (r : ℝ≥0) (Λ : FiniteMeasure X) : (r • Λ).mass = r * Λ.mass := by
  change (r • Λ) Set.univ = r * (Λ Set.univ)
  rw [FiniteMeasure.smul_apply]
  rfl

lemma finitePoissonComponent_smul {X : Type*} [MeasurableSpace X]
    (r : ℝ≥0) (Λ : FiniteMeasure X) (n : ℕ) :
    finitePoissonComponent (r • Λ) n =
      (ENNReal.ofReal (Real.exp (-((r * Λ.mass : ℝ≥0) : ℝ)) / (n.factorial : ℝ)) *
        (r : ℝ≥0∞) ^ n) •
        (Measure.pi (fun _ : Fin n => (Λ : Measure X))).map finiteConfiguration := by
  rw [finitePoissonComponent, finitePoissonWeight, finiteMeasure_smul_mass,
    FiniteMeasure.toMeasure_smul, measurePi_const_smul, Measure.map_smul,
    smul_smul]

lemma measurable_finitePoissonPointProcess_smul {X : Type*} [MeasurableSpace X]
    (Λ : FiniteMeasure X) :
    Measurable (fun r : ℝ≥0 => finitePoissonPointProcess (r • Λ)) := by
  rw [Measure.measurable_measure]
  intro S hS
  simp_rw [finitePoissonPointProcess, Measure.sum_apply _ hS,
    finitePoissonComponent_smul, Measure.smul_apply, smul_eq_mul]
  apply Measurable.tsum
  intro n
  fun_prop

/-- The finite PPP law as a Markov kernel in its scalar total-intensity
multiple. -/
noncomputable def finitePoissonKernel {X : Type*} [MeasurableSpace X]
    (Λ : FiniteMeasure X) : Kernel ℝ≥0 (Measure X) where
  toFun r := finitePoissonPointProcess (r • Λ)
  measurable' := measurable_finitePoissonPointProcess_smul Λ

instance isMarkovKernel_finitePoissonKernel {X : Type*} [MeasurableSpace X]
    (Λ : FiniteMeasure X) : IsMarkovKernel (finitePoissonKernel Λ) where
  isProbabilityMeasure r := by
    change IsProbabilityMeasure (finitePoissonPointProcess (r • Λ))
    infer_instance

end Berw

namespace Berw

open scoped BigOperators ENNReal NNReal Topology unitInterval
open Filter MeasureTheory ProbabilityTheory Set

set_option autoImplicit false

@[simp] lemma real_smul_finiteMeasure {X : Type*} [MeasurableSpace X]
    (r : ℝ≥0) (Λ : FiniteMeasure X) (A : Set X) :
    (((r • Λ : FiniteMeasure X) : Measure X).real A) =
      (r : ℝ) * (Λ : Measure X).real A := by
  rw [FiniteMeasure.toMeasure_smul]
  simp [Measure.real_def]

/-- The conditional spatial PPP kernel driven by the actual R16 random Cox
rate. Each fibre is a law on counting measures, not only a random count. -/
noncomputable def coxSpatialKernel {X : Type*} [MeasurableSpace X]
    (p : I) (q x : ℝ) (Λ : FiniteMeasure X) : Kernel FullPath (Measure X) :=
  Kernel.comap (finitePoissonKernel Λ) (coxCountRate p q x)
    (measurable_coxCountRate p q x)

@[simp] lemma coxSpatialKernel_apply {X : Type*} [MeasurableSpace X]
    (p : I) (q x : ℝ) (Λ : FiniteMeasure X) (ω : FullPath) :
    coxSpatialKernel p q x Λ ω =
      finitePoissonPointProcess (coxCountRate p q x ω • Λ) := rfl

instance isMarkovKernel_coxSpatialKernel {X : Type*} [MeasurableSpace X]
    (p : I) (q x : ℝ) (Λ : FiniteMeasure X) :
    IsMarkovKernel (coxSpatialKernel p q x Λ) := by
  unfold coxSpatialKernel
  infer_instance

/-- The unconditional R16 Cox point-process law obtained by mixing the
conditional spatial PPPs over the genuine full-history path measure. -/
noncomputable def coxSpatialPointLaw {X : Type*} [MeasurableSpace X]
    (p : I) (q x : ℝ) (Λ : FiniteMeasure X) : Measure (Measure X) :=
  (fullMeasure p).bind (coxSpatialKernel p q x Λ)

instance isProbabilityMeasure_coxSpatialPointLaw {X : Type*} [MeasurableSpace X]
    (p : I) (q x : ℝ) (Λ : FiniteMeasure X) :
    IsProbabilityMeasure (coxSpatialPointLaw p q x Λ) := by
  unfold coxSpatialPointLaw
  apply isProbabilityMeasure_bind (coxSpatialKernel p q x Λ).aemeasurable
  filter_upwards with ω
  infer_instance

/-- Exact mixed void formula for every measurable spatial set. -/
theorem coxSpatialPointLaw_voidEvent {X : Type*} [MeasurableSpace X]
    (p : I) (q x : ℝ) (Λ : FiniteMeasure X) {A : Set X}
    (hA : MeasurableSet A) :
    coxSpatialPointLaw p q x Λ (voidEvent A) = ∫⁻ ω,
      ENNReal.ofReal (Real.exp (-(coxCountRate p q x ω : ℝ) *
        (Λ : Measure X).real A)) ∂fullMeasure p := by
  rw [coxSpatialPointLaw, Measure.bind_apply (measurableSet_voidEvent hA)
    (coxSpatialKernel p q x Λ).aemeasurable]
  apply lintegral_congr
  intro ω
  rw [coxSpatialKernel_apply, finitePoissonPointProcess_voidEvent _ hA,
    real_smul_finiteMeasure]
  congr 2
  ring

/-- Real-integral form of every mixed spatial void probability. -/
theorem coxSpatialPointLaw_real_voidEvent {X : Type*} [MeasurableSpace X]
    (p : I) (q x : ℝ) (Λ : FiniteMeasure X) {A : Set X}
    (hA : MeasurableSet A) :
    (coxSpatialPointLaw p q x Λ).real (voidEvent A) = ∫ ω,
      Real.exp (-(coxCountRate p q x ω : ℝ) * (Λ : Measure X).real A) ∂fullMeasure p := by
  rw [Measure.real_def, coxSpatialPointLaw_voidEvent p q x Λ hA]
  have hr := measurable_coxCountRate p q x
  have hmeas : AEStronglyMeasurable (fun ω =>
      Real.exp (-(coxCountRate p q x ω : ℝ) * (Λ : Measure X).real A))
      (fullMeasure p) := by
    fun_prop
  have hnon : 0 ≤ᵐ[fullMeasure p] (fun ω =>
      Real.exp (-(coxCountRate p q x ω : ℝ) * (Λ : Measure X).real A)) :=
    Eventually.of_forall (fun ω => (Real.exp_pos _).le)
  exact (integral_eq_lintegral_of_nonneg_ae hnon hmeas).symm

/-- With a normalized spatial base, total vacancy is precisely the scalar R16
Cox void probability from the integrated files. -/
theorem coxSpatialPointLaw_real_void_univ {X : Type*} [MeasurableSpace X]
    {p : I} (hp₀ : 0 < (p : ℝ)) (hp₁ : (p : ℝ) < 1)
    {q : ℝ} (hq : 0 ≤ q) (x : ℝ) (Λ : FiniteMeasure X)
    (hmass : Λ.mass = 1) :
    (coxSpatialPointLaw p q x Λ).real (voidEvent Set.univ) =
      coxVoidProbability p q x := by
  rw [coxSpatialPointLaw_real_voidEvent p q x Λ MeasurableSet.univ]
  have huniv : (Λ : Measure X).real Set.univ = 1 := by
    rw [Measure.real_def, ← FiniteMeasure.ennreal_mass, hmass]
    simp
  unfold coxVoidProbability
  apply integral_congr_ae
  filter_upwards [ae_coe_coxCountRate hp₀ hp₁ hq x] with ω hω
  rw [huniv, hω]
  simp

end Berw

namespace Berw

open scoped BigOperators ENNReal NNReal Topology unitInterval
open Filter MeasureTheory ProbabilityTheory Set

set_option autoImplicit false

/-- The genuine spatial Cox law with the source R16 normalized positional
profile `w(s) p s^(p-1) / β_p` and the actual full-history random rate. -/
noncomputable def coxProfileSpatialPointLaw {p : I} (hp : 0 < (p : ℝ))
    (q x lambda : ℝ) : Measure (Measure I) :=
  coxSpatialPointLaw p q x (coxPositionLaw p hp lambda).toFiniteMeasure

instance isProbabilityMeasure_coxProfileSpatialPointLaw {p : I}
    (hp : 0 < (p : ℝ)) (q x lambda : ℝ) :
    IsProbabilityMeasure (coxProfileSpatialPointLaw hp q x lambda) := by
  unfold coxProfileSpatialPointLaw
  infer_instance

/-- Total vacancy of the constructed R16 profile-valued Cox point process is
exactly the previously proved Mittag--Leffler scalar void probability. -/
theorem coxProfileSpatialPointLaw_real_void_univ {p : I}
    (hp₀ : 0 < (p : ℝ)) (hp₁ : (p : ℝ) < 1)
    {q : ℝ} (hq : 0 ≤ q) (x lambda : ℝ) :
    (coxProfileSpatialPointLaw hp₀ q x lambda).real (voidEvent Set.univ) =
      coxVoidProbability p q x := by
  apply coxSpatialPointLaw_real_void_univ hp₀ hp₁ hq x _
  exact ProbabilityMeasure.mass_toFiniteMeasure _

/-- Consequently its total vacancy has the exact R16 Mittag--Leffler series. -/
theorem coxProfileSpatialPointLaw_real_void_univ_mittagLeffler {p : I}
    (hp₀ : 0 < (p : ℝ)) (hp₁ : (p : ℝ) < 1)
    {q : ℝ} (hq : 0 ≤ q) (x lambda : ℝ) :
    (coxProfileSpatialPointLaw hp₀ q x lambda).real (voidEvent Set.univ) =
      ∑' k : ℕ, (-q * Real.exp (-x)) ^ k /
        Real.Gamma (1 + (p : ℝ) * (k : ℝ)) := by
  rw [coxProfileSpatialPointLaw_real_void_univ hp₀ hp₁ hq,
    coxVoidProbability_eq_mittagLeffler hp₀ hp₁]

end Berw

#print axioms Berw.finitePoissonPointProcess
#print axioms Berw.isProbabilityMeasure_finitePoissonPointProcess
#print axioms Berw.integral_pointLaplace_finitePoissonPointProcess
#print axioms Berw.finitePoissonPointProcess_voidEvent
#print axioms Berw.finitePoissonPointProcess_real_voidEvent
#print axioms Berw.finitePoissonKernel
#print axioms Berw.coxSpatialKernel
#print axioms Berw.coxSpatialPointLaw
#print axioms Berw.coxSpatialPointLaw_voidEvent
#print axioms Berw.coxSpatialPointLaw_real_voidEvent
#print axioms Berw.coxSpatialPointLaw_real_void_univ
#print axioms Berw.coxProfileSpatialPointLaw_real_void_univ
#print axioms Berw.coxProfileSpatialPointLaw_real_void_univ_mittagLeffler
