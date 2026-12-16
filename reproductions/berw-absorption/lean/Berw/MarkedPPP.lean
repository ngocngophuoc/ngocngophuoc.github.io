import Berw.TheoremCStep2
import Mathlib.Probability.Distributions.Poisson.Basic
import Mathlib.Probability.ProductMeasure
import Mathlib.MeasureTheory.Measure.GiryMonad
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Constructions.BorelSpace.WithTop
import Mathlib.MeasureTheory.Measure.AEMeasurable

/-!
# An explicit finite marked Poisson point process

A finite marked Poisson process is realized by a Poisson number of iid marks.
The induced random counting measure is a probability law on `Measure X` with
its Giry (evaluation) measurable structure. No convergence statement is used.
-/

namespace Berw

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory Set

set_option autoImplicit false

section FiniteMarkedPPP

variable {X : Type*} [MeasurableSpace X]

/-- The canonical sample space: a Poisson count and an infinite iid sequence
of marks. Only the first `count` marks are used. -/
noncomputable def finitePPPBaseMeasure (r : ℝ≥0) (ρ : Measure X)
    [IsProbabilityMeasure ρ] : Measure (ℕ × (ℕ → X)) :=
  (poissonMeasure r).prod (Measure.infinitePi fun _ : ℕ => ρ)

instance isProbabilityMeasure_finitePPPBaseMeasure (r : ℝ≥0) (ρ : Measure X)
    [IsProbabilityMeasure ρ] : IsProbabilityMeasure (finitePPPBaseMeasure r ρ) := by
  unfold finitePPPBaseMeasure
  infer_instance

/-- The finite counting measure formed by the first `n` marks. -/
noncomputable def finitePPPConfiguration (ω : ℕ × (ℕ → X)) : Measure X :=
  ∑ i ∈ Finset.range ω.1, Measure.dirac (ω.2 i)

@[simp] lemma finitePPPConfiguration_apply (ω : ℕ × (ℕ → X))
    (A : Set X) (hA : MeasurableSet A) :
    finitePPPConfiguration ω A =
      ∑ i ∈ Finset.range ω.1, A.indicator 1 (ω.2 i) := by
  classical
  simp [finitePPPConfiguration, Measure.finsetSum_apply, Measure.dirac_apply' _ hA]

lemma measurable_finitePPPConfiguration : Measurable (@finitePPPConfiguration X _) := by
  apply Measure.measurable_of_measurable_coe
  intro A hA
  simp only [finitePPPConfiguration, Measure.finsetSum_apply, Measure.dirac_apply' _ hA]
  apply measurable_from_prod_countable_right
  intro n
  change Measurable (fun u : ℕ → X => ∑ i ∈ Finset.range n, A.indicator 1 (u i))
  exact Finset.measurable_fun_sum _ fun i _ =>
    (Measurable.indicator (measurable_const : Measurable (fun _ : X => (1 : ℝ≥0∞))) hA).comp
      (measurable_pi_apply i)

/-- The genuine probability law of the finite marked point process on the
space of counting measures. -/
noncomputable def finitePPPLaw (r : ℝ≥0) (ρ : Measure X)
    [IsProbabilityMeasure ρ] : Measure (Measure X) :=
  Measure.map finitePPPConfiguration (finitePPPBaseMeasure r ρ)

instance isProbabilityMeasure_finitePPPLaw (r : ℝ≥0) (ρ : Measure X)
    [IsProbabilityMeasure ρ] : IsProbabilityMeasure (finitePPPLaw r ρ) := by
  unfold finitePPPLaw
  exact Measure.isProbabilityMeasure_map measurable_finitePPPConfiguration.aemeasurable

/-- The product of a mark test over all points of the canonical sample. -/
noncomputable def finitePPPProduct (g : X → ℝ) (ω : ℕ × (ℕ → X)) : ℝ :=
  ∏ i ∈ Finset.range ω.1, g (ω.2 i)

lemma measurable_finitePPPProduct {g : X → ℝ} (hg : Measurable g) :
    Measurable (finitePPPProduct g) := by
  unfold finitePPPProduct
  apply measurable_from_prod_countable_right
  intro n
  change Measurable (fun u : ℕ → X => ∏ i ∈ Finset.range n, g (u i))
  exact Finset.measurable_fun_prod _ fun i _ => hg.comp (measurable_pi_apply i)

lemma finitePPPProduct_mem_Icc {g : X → ℝ} (hg0 : ∀ x, 0 ≤ g x)
    (hg1 : ∀ x, g x ≤ 1) (ω : ℕ × (ℕ → X)) :
    finitePPPProduct g ω ∈ Set.Icc (0 : ℝ) 1 := by
  exact ⟨Finset.prod_nonneg fun i _ => hg0 _,
    Finset.prod_le_one (fun i _ => hg0 _) (fun i _ => hg1 _)⟩

/-- Conditional on the count `n`, the product test is the `n`-th power of
its one-mark integral. -/
lemma integral_finitePPPProduct_fixed (ρ : Measure X) [IsProbabilityMeasure ρ]
    {g : X → ℝ} (hg : Measurable g) (n : ℕ) :
    (∫ u : ℕ → X, finitePPPProduct g (n, u) ∂Measure.infinitePi fun _ : ℕ => ρ) =
      (∫ x, g x ∂ρ) ^ n := by
  let s : Finset ℕ := Finset.range n
  have hfun : (fun u : ℕ → X => finitePPPProduct g (n, u)) =
      fun u => ∏ i : s, g (s.restrict u i) := by
    funext u
    simp only [finitePPPProduct]
    rw [← Finset.prod_attach]
    rfl
  rw [hfun]
  calc
    (∫ (u : ℕ → X), ∏ i : s, g (s.restrict u i) ∂Measure.infinitePi fun _ : ℕ => ρ) =
        ∫ y : (i : s) → X, ∏ i, g (y i) ∂Measure.pi fun _ : s => ρ := by
      exact integral_restrict_infinitePi (μ := fun _ : ℕ => ρ) (s := s)
        (f := fun y : (i : s) → X => ∏ i, g (y i))
        (Finset.measurable_fun_prod Finset.univ fun i _ =>
          hg.comp (measurable_pi_apply i)).aestronglyMeasurable
    _ = (∫ x, g x ∂ρ) ^ n := by
      simpa [s] using (integral_fintype_prod_eq_pow (ι := s) g (μ := ρ))

/-- The Poisson sum evaluates the exact marked-product transform. -/
lemma integral_poisson_power (r : ℝ≥0) (A : ℝ) :
    (∫ n : ℕ, A ^ n ∂poissonMeasure r) = Real.exp ((r : ℝ) * (A - 1)) := by
  rw [ProbabilityTheory.integral_poissonMeasure]
  simp only [smul_eq_mul]
  calc
    (∑' n : ℕ, (Real.exp (-(r : ℝ)) * (r : ℝ) ^ n / (n.factorial : ℝ)) * A ^ n) =
        Real.exp (-(r : ℝ)) * ∑' n : ℕ, ((r : ℝ) * A) ^ n / (n.factorial : ℝ) := by
      rw [← tsum_mul_left]
      apply tsum_congr
      intro n
      rw [mul_pow]
      ring
    _ = Real.exp (-(r : ℝ)) * NormedSpace.exp ((r : ℝ) * A) := by
      rw [(NormedSpace.expSeries_div_hasSum_exp ((r : ℝ) * A)).tsum_eq]
    _ = Real.exp ((r : ℝ) * (A - 1)) := by
      rw [← Real.exp_eq_exp_ℝ, ← Real.exp_add]
      congr 1
      ring

/-- Exact product/moment generating functional of the constructed law,
written on the canonical sample space. -/
theorem integral_finitePPPProduct (r : ℝ≥0) (ρ : Measure X) [IsProbabilityMeasure ρ]
    {g : X → ℝ} (hg : Measurable g) (hg0 : ∀ x, 0 ≤ g x) (hg1 : ∀ x, g x ≤ 1) :
    (∫ ω, finitePPPProduct g ω ∂finitePPPBaseMeasure r ρ) =
      Real.exp ((r : ℝ) * ((∫ x, g x ∂ρ) - 1)) := by
  have hmeas : AEStronglyMeasurable (finitePPPProduct g) (finitePPPBaseMeasure r ρ) :=
    (measurable_finitePPPProduct hg).aestronglyMeasurable
  have hint : Integrable (finitePPPProduct g) (finitePPPBaseMeasure r ρ) := by
    apply Integrable.of_bound hmeas 1
    filter_upwards with ω
    obtain ⟨h0, h1⟩ := finitePPPProduct_mem_Icc hg0 hg1 ω
    rw [Real.norm_eq_abs, abs_of_nonneg h0]
    exact h1
  rw [finitePPPBaseMeasure, integral_prod _ hint]
  simp_rw [integral_finitePPPProduct_fixed ρ hg]
  exact integral_poisson_power r _

end FiniteMarkedPPP

end Berw


namespace Berw

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory Set

section FiniteMarkedPPPLaw

variable {X : Type*} [MeasurableSpace X]

/-- The finite intensity represented by the rate and normalized mark law. -/
noncomputable def finitePPPIntensity (r : ℝ≥0) (ρ : Measure X) : Measure X :=
  (r : ℝ≥0∞) • ρ

instance isFiniteMeasure_finitePPPIntensity (r : ℝ≥0) (ρ : Measure X)
    [IsProbabilityMeasure ρ] : IsFiniteMeasure (finitePPPIntensity r ρ) := by
  constructor
  simp [finitePPPIntensity, smul_eq_mul]

@[simp] lemma finitePPPIntensity_real_univ (r : ℝ≥0) (ρ : Measure X)
    [IsProbabilityMeasure ρ] : (finitePPPIntensity r ρ).real Set.univ = (r : ℝ) := by
  simp [finitePPPIntensity, Measure.real_def, smul_eq_mul]

/-- Real integral against a canonical finite configuration. -/
lemma integral_finitePPPConfiguration [MeasurableSingletonClass X]
    (ω : ℕ × (ℕ → X)) (f : X → ℝ) :
    (∫ x, f x ∂finitePPPConfiguration ω) =
      ∑ i ∈ Finset.range ω.1, f (ω.2 i) := by
  classical
  unfold finitePPPConfiguration
  rw [integral_finsetSum_measure]
  · simp
  · intro i hi
    exact integrable_dirac (by simp)

/-- Nonnegative lintegral against a canonical finite configuration. -/
lemma lintegral_finitePPPConfiguration [MeasurableSingletonClass X]
    (ω : ℕ × (ℕ → X)) (f : X → ℝ≥0∞) :
    (∫⁻ x, f x ∂finitePPPConfiguration ω) =
      ∑ i ∈ Finset.range ω.1, f (ω.2 i) := by
  classical
  unfold finitePPPConfiguration
  rw [lintegral_finsetSum_measure]
  simp

/-- The real Laplace integrand on counting measures. -/
noncomputable def finitePPPLaplaceIntegrand (f : X → ℝ) (ξ : Measure X) : ℝ :=
  Real.exp (-(∫ x, f x ∂ξ))

/-- A globally measurable envelope of the Laplace integrand.  It agrees with
`finitePPPLaplaceIntegrand` on every finite configuration for nonnegative `f`. -/
noncomputable def finitePPPLaplaceEnvelope (f : X → ℝ) (ξ : Measure X) : ℝ :=
  Real.exp (-(∫⁻ x, ENNReal.ofReal (f x) ∂ξ).toReal)

lemma measurable_finitePPPLaplaceEnvelope {f : X → ℝ} (hf : Measurable f) :
    Measurable (finitePPPLaplaceEnvelope f) := by
  exact Real.measurable_exp.comp
    ((Measure.measurable_lintegral hf.ennreal_ofReal).ennreal_toReal.neg)

lemma finitePPPLaplaceEnvelope_eq {f : X → ℝ} (hf : Measurable f)
    (hf0 : ∀ x, 0 ≤ f x) (ξ : Measure X) :
    finitePPPLaplaceEnvelope f ξ = finitePPPLaplaceIntegrand f ξ := by
  unfold finitePPPLaplaceEnvelope finitePPPLaplaceIntegrand
  rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall hf0)
    hf.aestronglyMeasurable]

lemma finitePPPLaplaceEnvelope_configuration [MeasurableSingletonClass X]
    (ω : ℕ × (ℕ → X)) {f : X → ℝ} (hf0 : ∀ x, 0 ≤ f x) :
    finitePPPLaplaceEnvelope f (finitePPPConfiguration ω) =
      finitePPPLaplaceIntegrand f (finitePPPConfiguration ω) := by
  unfold finitePPPLaplaceEnvelope finitePPPLaplaceIntegrand
  rw [lintegral_finitePPPConfiguration, integral_finitePPPConfiguration,
    ENNReal.toReal_sum]
  · simp [ENNReal.toReal_ofReal (hf0 _)]
  · intro i hi
    exact ENNReal.ofReal_ne_top

lemma aestronglyMeasurable_finitePPPLaplaceIntegrand [MeasurableSingletonClass X]
    (r : ℝ≥0) (ρ : Measure X) [IsProbabilityMeasure ρ]
    {f : X → ℝ} (hf : Measurable f) (hf0 : ∀ x, 0 ≤ f x) :
    AEStronglyMeasurable (finitePPPLaplaceIntegrand f) (finitePPPLaw r ρ) := by
  have hframe : finitePPPLaplaceIntegrand f =ᵐ[finitePPPLaw r ρ]
      finitePPPLaplaceEnvelope f :=
    Filter.Eventually.of_forall fun ξ => (finitePPPLaplaceEnvelope_eq hf hf0 ξ).symm
  exact (measurable_finitePPPLaplaceEnvelope hf).aestronglyMeasurable.congr hframe.symm

lemma finitePPPProduct_exp_neg [MeasurableSingletonClass X]
    (ω : ℕ × (ℕ → X)) (f : X → ℝ) :
    finitePPPProduct (fun x => Real.exp (-f x)) ω =
      finitePPPLaplaceIntegrand f (finitePPPConfiguration ω) := by
  unfold finitePPPProduct finitePPPLaplaceIntegrand
  rw [integral_finitePPPConfiguration, ← Real.exp_sum, Finset.sum_neg_distrib]

/-- **Exact finite-PPP Laplace functional.**  This is an expectation against
an actual probability measure on `Measure X`, not a formula postulated for an
unconstructed limiting law. -/
theorem integral_finitePPPLaw_exp_neg [MeasurableSingletonClass X]
    (r : ℝ≥0) (ρ : Measure X) [IsProbabilityMeasure ρ]
    {f : X → ℝ} (hf : Measurable f) (hf0 : ∀ x, 0 ≤ f x) :
    (∫ ξ, finitePPPLaplaceIntegrand f ξ ∂finitePPPLaw r ρ) =
      Real.exp (-(∫ x, 1 - Real.exp (-f x) ∂finitePPPIntensity r ρ)) := by
  let g : X → ℝ := fun x => Real.exp (-f x)
  have hg : Measurable g := Real.measurable_exp.comp hf.neg
  have hg0 : ∀ x, 0 ≤ g x := fun x => (Real.exp_pos _).le
  have hg1 : ∀ x, g x ≤ 1 := fun x => Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hf0 x))
  have hmeas := aestronglyMeasurable_finitePPPLaplaceIntegrand r ρ hf hf0
  rw [finitePPPLaw, integral_map measurable_finitePPPConfiguration.aemeasurable hmeas]
  have hprod : (fun ω => finitePPPLaplaceIntegrand f (finitePPPConfiguration ω)) =
      finitePPPProduct g := by
    funext ω
    exact (finitePPPProduct_exp_neg ω f).symm
  rw [hprod, integral_finitePPPProduct r ρ hg hg0 hg1]
  have hgint : Integrable g (finitePPPIntensity r ρ) := by
    apply Integrable.of_bound hg.aestronglyMeasurable 1
    filter_upwards with x
    rw [Real.norm_eq_abs, abs_of_nonneg (hg0 x)]
    exact hg1 x
  have hmean : (∫ x, 1 - g x ∂finitePPPIntensity r ρ) =
      (r : ℝ) - (r : ℝ) * (∫ x, g x ∂ρ) := by
    rw [integral_sub (integrable_const 1) hgint, integral_const, finitePPPIntensity,
      integral_smul_measure]
    simp [finitePPPIntensity_real_univ, smul_eq_mul]
  change Real.exp ((r : ℝ) * ((∫ x, g x ∂ρ) - 1)) = _
  rw [show (fun x => 1 - Real.exp (-f x)) = fun x => 1 - g x from rfl, hmean]
  congr 1
  ring

end FiniteMarkedPPPLaw

end Berw


namespace Berw

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory Set

section FiniteMarkedPPPVoid

variable {X : Type*} [MeasurableSpace X]

/-- The zero/one mark test which records that no mark lies in `A`. -/
noncomputable def finitePPPVoidTest (A : Set X) (x : X) : ℝ := by
  classical
  exact if x ∈ A then 0 else 1

lemma measurable_finitePPPVoidTest {A : Set X} (hA : MeasurableSet A) :
    Measurable (finitePPPVoidTest A) := by
  unfold finitePPPVoidTest
  exact Measurable.ite hA measurable_const measurable_const

lemma finitePPPVoidTest_mem_Icc (A : Set X) (x : X) :
    finitePPPVoidTest A x ∈ Set.Icc (0 : ℝ) 1 := by
  simp only [finitePPPVoidTest]
  split_ifs <;> simp

lemma finitePPPVoidTest_eq_indicator (A : Set X) :
    finitePPPVoidTest A = Aᶜ.indicator (1 : X → ℝ) := by
  funext x
  by_cases hx : x ∈ A <;> simp [finitePPPVoidTest, Set.indicator, hx]

lemma finitePPPConfiguration_eq_zero_iff (ω : ℕ × (ℕ → X))
    {A : Set X} (hA : MeasurableSet A) :
    finitePPPConfiguration ω A = 0 ↔ ∀ i ∈ Finset.range ω.1, ω.2 i ∉ A := by
  classical
  rw [finitePPPConfiguration_apply ω A hA]
  constructor
  · intro h i hi hiA
    have hz := (Finset.sum_eq_zero_iff_of_nonneg
      (fun j hj => bot_le)).mp h i hi
    rw [Set.indicator_of_mem hiA] at hz
    exact one_ne_zero hz
  · intro h
    apply Finset.sum_eq_zero
    intro i hi
    exact Set.indicator_of_notMem (h i hi) _

lemma finitePPPProduct_voidTest (ω : ℕ × (ℕ → X)) {A : Set X}
    (hA : MeasurableSet A) :
    finitePPPProduct (finitePPPVoidTest A) ω =
      {ξ : Measure X | ξ A = 0}.indicator 1 (finitePPPConfiguration ω) := by
  classical
  by_cases hnull : finitePPPConfiguration ω A = 0
  · have hmem : finitePPPConfiguration ω ∈ {ξ : Measure X | ξ A = 0} := hnull
    rw [Set.indicator_of_mem hmem]
    unfold finitePPPProduct
    apply Finset.prod_eq_one
    intro i hi
    have hiA := (finitePPPConfiguration_eq_zero_iff ω hA).mp hnull i hi
    simp [finitePPPVoidTest, hiA]
  · have hmem : finitePPPConfiguration ω ∉ {ξ : Measure X | ξ A = 0} := hnull
    rw [Set.indicator_of_notMem hmem]
    have hex : ∃ i ∈ Finset.range ω.1, ω.2 i ∈ A := by
      by_contra hn
      push_neg at hn
      exact hnull ((finitePPPConfiguration_eq_zero_iff ω hA).mpr hn)
    obtain ⟨i, hi, hiA⟩ := hex
    unfold finitePPPProduct
    apply Finset.prod_eq_zero hi
    simp [finitePPPVoidTest, hiA]

@[simp] lemma finitePPPIntensity_real_apply (r : ℝ≥0) (ρ : Measure X)
    [IsProbabilityMeasure ρ] (A : Set X) :
    (finitePPPIntensity r ρ).real A = (r : ℝ) * ρ.real A := by
  simp [finitePPPIntensity, Measure.real_def]

/-- **Exact void probability of the constructed point-process law. -/
theorem finitePPPLaw_real_void (r : ℝ≥0) (ρ : Measure X) [IsProbabilityMeasure ρ]
    {A : Set X} (hA : MeasurableSet A) :
    (finitePPPLaw r ρ).real {ξ : Measure X | ξ A = 0} =
      Real.exp (-(finitePPPIntensity r ρ).real A) := by
  have hevent : MeasurableSet {ξ : Measure X | ξ A = 0} :=
    measurableSet_eq_fun (Measure.measurable_coe hA) measurable_const
  rw [finitePPPLaw, map_measureReal_apply measurable_finitePPPConfiguration hevent,
    ← integral_indicator_one (hevent.preimage measurable_finitePPPConfiguration)]
  calc
    (∫ ω, (finitePPPConfiguration ⁻¹' {ξ : Measure X | ξ A = 0}).indicator 1 ω
        ∂finitePPPBaseMeasure r ρ) =
        ∫ ω, finitePPPProduct (finitePPPVoidTest A) ω ∂finitePPPBaseMeasure r ρ := by
      apply integral_congr_ae
      filter_upwards with ω
      exact (finitePPPProduct_voidTest ω hA).symm
    _ = Real.exp ((r : ℝ) * ((∫ x, finitePPPVoidTest A x ∂ρ) - 1)) :=
      integral_finitePPPProduct r ρ (measurable_finitePPPVoidTest hA)
        (fun x => (finitePPPVoidTest_mem_Icc A x).1)
        (fun x => (finitePPPVoidTest_mem_Icc A x).2)
    _ = Real.exp (-(finitePPPIntensity r ρ).real A) := by
      rw [finitePPPVoidTest_eq_indicator, integral_indicator_one hA.compl,
        measureReal_compl hA, probReal_univ, finitePPPIntensity_real_apply]
      congr 1
      ring

end FiniteMarkedPPPVoid

end Berw


namespace Berw

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory Set

section ArbitraryFiniteIntensity

variable {X : Type*} [MeasurableSpace X] [Inhabited X]

/-- Total mass of a finite intensity as a nonnegative real rate. -/
noncomputable def finitePPPRate (μ : Measure X) : ℝ≥0 :=
  (μ Set.univ).toNNReal

@[simp] lemma coe_finitePPPRate (μ : Measure X) [IsFiniteMeasure μ] :
    (finitePPPRate μ : ℝ≥0∞) = μ Set.univ := by
  exact ENNReal.coe_toNNReal (measure_ne_top μ Set.univ)

@[simp] lemma real_finitePPPRate (μ : Measure X) :
    (finitePPPRate μ : ℝ) = μ.real Set.univ := rfl

/-- The normalized mark law.  The zero intensity uses an arbitrary reference
mark law; its Poisson rate is zero, so this choice has no effect on the point
process. -/
noncomputable def finitePPPMarkLaw (μ : Measure X) : Measure X := by
  classical
  exact if μ = 0 then Measure.dirac default else (μ Set.univ)⁻¹ • μ

instance isProbabilityMeasure_finitePPPMarkLaw (μ : Measure X) [IsFiniteMeasure μ] :
    IsProbabilityMeasure (finitePPPMarkLaw μ) := by
  by_cases hμ : μ = 0
  · simp only [finitePPPMarkLaw, if_pos hμ]
    infer_instance
  · constructor
    simp only [finitePPPMarkLaw, if_neg hμ, Measure.smul_apply, smul_eq_mul]
    exact ENNReal.inv_mul_cancel (Measure.measure_univ_ne_zero.mpr hμ)
      (measure_ne_top μ Set.univ)

/-- The finite marked Poisson point process with an arbitrary finite
intensity. -/
noncomputable def finitePPPOfIntensity (μ : Measure X) [IsFiniteMeasure μ] :
    Measure (Measure X) :=
  finitePPPLaw (finitePPPRate μ) (finitePPPMarkLaw μ)

instance isProbabilityMeasure_finitePPPOfIntensity (μ : Measure X) [IsFiniteMeasure μ] :
    IsProbabilityMeasure (finitePPPOfIntensity μ) := by
  unfold finitePPPOfIntensity
  infer_instance

/-- The rate/normalized-mark decomposition recovers the input intensity, also
when it is zero. -/
theorem finitePPPIntensity_rate_mark (μ : Measure X) [IsFiniteMeasure μ] :
    finitePPPIntensity (finitePPPRate μ) (finitePPPMarkLaw μ) = μ := by
  by_cases hμ : μ = 0
  · subst μ
    ext A hA
    simp [finitePPPIntensity, finitePPPRate]
  · ext A hA
    simp only [finitePPPIntensity, finitePPPMarkLaw, if_neg hμ,
      Measure.smul_apply, smul_eq_mul, coe_finitePPPRate]
    rw [← mul_assoc, ENNReal.mul_inv_cancel (Measure.measure_univ_ne_zero.mpr hμ)
      (measure_ne_top μ Set.univ), one_mul]

/-- Exact Laplace functional at the supplied finite intensity. -/
theorem integral_finitePPPOfIntensity_exp_neg [MeasurableSingletonClass X]
    (μ : Measure X) [IsFiniteMeasure μ] {f : X → ℝ}
    (hf : Measurable f) (hf0 : ∀ x, 0 ≤ f x) :
    (∫ ξ, finitePPPLaplaceIntegrand f ξ ∂finitePPPOfIntensity μ) =
      Real.exp (-(∫ x, 1 - Real.exp (-f x) ∂μ)) := by
  rw [finitePPPOfIntensity, integral_finitePPPLaw_exp_neg _ _ hf hf0,
    finitePPPIntensity_rate_mark]

/-- Exact void probability at the supplied finite intensity. -/
theorem finitePPPOfIntensity_real_void (μ : Measure X) [IsFiniteMeasure μ]
    {A : Set X} (hA : MeasurableSet A) :
    (finitePPPOfIntensity μ).real {ξ : Measure X | ξ A = 0} =
      Real.exp (-μ.real A) := by
  rw [finitePPPOfIntensity, finitePPPLaw_real_void _ _ hA,
    finitePPPIntensity_rate_mark]

end ArbitraryFiniteIntensity

end Berw


namespace Berw

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory Set

section TheoremCMarkedIntensity

/-- The exact height density `exp (-x) dx` on finite real heights. -/
noncomputable def theoremCRealHeightMeasure : Measure ℝ :=
  MeasureTheory.volume.withDensity (fun x : ℝ => ENNReal.ofReal (Real.exp (-x)))

instance sFinite_theoremCRealHeightMeasure : SFinite theoremCRealHeightMeasure := by
  unfold theoremCRealHeightMeasure
  infer_instance

/-- Push the real height measure forward to the one-point extension. -/
noncomputable def theoremCHeightMeasure : Measure (WithTop ℝ) :=
  Measure.map (fun x : ℝ => (x : WithTop ℝ)) theoremCRealHeightMeasure

instance sFinite_theoremCHeightMeasure : SFinite theoremCHeightMeasure := by
  unfold theoremCHeightMeasure
  infer_instance

@[simp] lemma theoremCRealHeightMeasure_Ioi (L : ℝ) :
    theoremCRealHeightMeasure (Set.Ioi L) = ENNReal.ofReal (Real.exp (-L)) := by
  calc
    theoremCRealHeightMeasure (Set.Ioi L) =
        ∫⁻ x : ℝ in Set.Ioi L, ENNReal.ofReal (Real.exp (-x)) := by
      exact withDensity_apply _ measurableSet_Ioi
    _ = ENNReal.ofReal (∫ x : ℝ in Set.Ioi L, Real.exp (-x)) := by
      symm
      exact ofReal_integral_eq_lintegral_ofReal (integrableOn_exp_neg_Ioi L)
        (Filter.Eventually.of_forall fun x => (Real.exp_pos _).le)
    _ = ENNReal.ofReal (Real.exp (-L)) := by rw [integral_exp_neg_Ioi]

@[simp] lemma theoremCHeightMeasure_Ioi (L : ℝ) :
    theoremCHeightMeasure (Set.Ioi (L : WithTop ℝ)) =
      ENNReal.ofReal (Real.exp (-L)) := by
  rw [theoremCHeightMeasure, Measure.map_apply WithTop.measurable_coe measurableSet_Ioi,
    WithTop.preimage_coe_Ioi, theoremCRealHeightMeasure_Ioi]

@[simp] lemma theoremCHeightMeasure_top : theoremCHeightMeasure {⊤} = 0 := by
  rw [theoremCHeightMeasure, Measure.map_apply WithTop.measurable_coe
    (measurableSet_singleton ⊤)]
  have hpre : (fun x : ℝ => (x : WithTop ℝ)) ⁻¹' ({⊤} : Set (WithTop ℝ)) = ∅ := by
    ext x
    simp
  rw [hpre]
  simp

/-- The finite height intensity strictly above `L`. -/
noncomputable def theoremCUpperHeightMeasure (L : ℝ) : Measure (WithTop ℝ) :=
  theoremCHeightMeasure.restrict (Set.Ioi (L : WithTop ℝ))

@[simp] lemma theoremCUpperHeightMeasure_univ (L : ℝ) :
    theoremCUpperHeightMeasure L Set.univ = ENNReal.ofReal (Real.exp (-L)) := by
  simp [theoremCUpperHeightMeasure, Measure.restrict_apply_univ]

instance isFiniteMeasure_theoremCUpperHeightMeasure (L : ℝ) :
    IsFiniteMeasure (theoremCUpperHeightMeasure L) := by
  constructor
  simp

@[simp] lemma theoremCUpperHeightMeasure_top (L : ℝ) :
    theoremCUpperHeightMeasure L {⊤} = 0 := by
  simp [theoremCUpperHeightMeasure, Measure.restrict_apply (measurableSet_singleton ⊤)]

/-- The full, generally infinite, source intensity
`κ ν(ds) exp (-x) dx`, with no mass at `+∞`. -/
noncomputable def theoremCIntensity {β : Type*} [MeasurableSpace β]
    (κ : ℝ≥0) (ν : Measure β) : Measure (β × WithTop ℝ) :=
  (κ : ℝ≥0∞) • ν.prod theoremCHeightMeasure

/-- Its finite restriction to all positions and heights strictly above `L`. -/
noncomputable def theoremCIntensityAbove {β : Type*} [MeasurableSpace β]
    (κ : ℝ≥0) (ν : Measure β) (L : ℝ) : Measure (β × WithTop ℝ) :=
  (κ : ℝ≥0∞) • ν.prod (theoremCUpperHeightMeasure L)

lemma theoremCIntensityAbove_eq_restrict {β : Type*} [MeasurableSpace β]
    (κ : ℝ≥0) (ν : Measure β) [IsFiniteMeasure ν] (L : ℝ) :
    theoremCIntensityAbove κ ν L =
      (theoremCIntensity κ ν).restrict
        (Set.univ ×ˢ Set.Ioi (L : WithTop ℝ)) := by
  unfold theoremCIntensityAbove theoremCIntensity theoremCUpperHeightMeasure
  rw [Measure.restrict_smul, ← Measure.prod_restrict, Measure.restrict_univ]

instance isFiniteMeasure_theoremCIntensityAbove {β : Type*} [MeasurableSpace β]
    (κ : ℝ≥0) (ν : Measure β) [IsFiniteMeasure ν] (L : ℝ) :
    IsFiniteMeasure (theoremCIntensityAbove κ ν L) := by
  constructor
  simp only [theoremCIntensityAbove, Measure.smul_apply, smul_eq_mul,
    ← Set.univ_prod_univ, Measure.prod_prod]
  finiteness

/-- Actual marked Poisson law on counting measures for the finite restriction
above `L`. -/
noncomputable def theoremCPointProcessAbove {β : Type*} [MeasurableSpace β]
    [Inhabited β] (κ : ℝ≥0) (ν : Measure β) [IsFiniteMeasure ν] (L : ℝ) :
    Measure (Measure (β × WithTop ℝ)) :=
  finitePPPOfIntensity (theoremCIntensityAbove κ ν L)

instance isProbabilityMeasure_theoremCPointProcessAbove {β : Type*}
    [MeasurableSpace β] [Inhabited β] (κ : ℝ≥0) (ν : Measure β)
    [IsFiniteMeasure ν] (L : ℝ) :
    IsProbabilityMeasure (theoremCPointProcessAbove κ ν L) := by
  unfold theoremCPointProcessAbove
  infer_instance

/-- The exact Laplace functional of the actual restricted Theorem C law. -/
theorem integral_theoremCPointProcessAbove_exp_neg {β : Type*}
    [MeasurableSpace β] [MeasurableSingletonClass β] [Inhabited β]
    (κ : ℝ≥0) (ν : Measure β) [IsFiniteMeasure ν] (L : ℝ)
    {f : β × WithTop ℝ → ℝ} (hf : Measurable f) (hf0 : ∀ z, 0 ≤ f z) :
    (∫ ξ, finitePPPLaplaceIntegrand f ξ ∂theoremCPointProcessAbove κ ν L) =
      Real.exp (-(∫ z, 1 - Real.exp (-f z) ∂theoremCIntensityAbove κ ν L)) := by
  exact integral_finitePPPOfIntensity_exp_neg _ hf hf0

/-- Void probabilities of all measurable regions in the restricted process. -/
theorem theoremCPointProcessAbove_real_void {β : Type*}
    [MeasurableSpace β] [Inhabited β]
    (κ : ℝ≥0) (ν : Measure β) [IsFiniteMeasure ν] (L : ℝ)
    {A : Set (β × WithTop ℝ)} (hA : MeasurableSet A) :
    (theoremCPointProcessAbove κ ν L).real {ξ : Measure _ | ξ A = 0} =
      Real.exp (-(theoremCIntensityAbove κ ν L).real A) := by
  exact finitePPPOfIntensity_real_void _ hA

end TheoremCMarkedIntensity

end Berw


namespace Berw

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory Set

section TheoremCVoidAndCompactSupport

@[simp] lemma theoremCUpperHeightMeasure_Ioi_of_lt {L x : ℝ} (hLx : L < x) :
    theoremCUpperHeightMeasure L (Set.Ioi (x : WithTop ℝ)) =
      ENNReal.ofReal (Real.exp (-x)) := by
  rw [theoremCUpperHeightMeasure, Measure.restrict_apply measurableSet_Ioi]
  have hcap : Set.Ioi (x : WithTop ℝ) ∩ Set.Ioi (L : WithTop ℝ) =
      Set.Ioi (x : WithTop ℝ) :=
    Set.inter_eq_left.mpr (Set.Ioi_subset_Ioi (WithTop.coe_lt_coe.mpr hLx).le)
  rw [hcap, theoremCHeightMeasure_Ioi]

@[simp] lemma theoremCUpperHeightMeasure_real_Ioi_of_lt {L x : ℝ} (hLx : L < x) :
    (theoremCUpperHeightMeasure L).real (Set.Ioi (x : WithTop ℝ)) = Real.exp (-x) := by
  rw [Measure.real_def, theoremCUpperHeightMeasure_Ioi_of_lt hLx,
    ENNReal.toReal_ofReal (Real.exp_pos _).le]

lemma theoremCIntensityAbove_real_prod_Ioi {β : Type*} [MeasurableSpace β]
    (κ : ℝ≥0) (ν : Measure β) [IsFiniteMeasure ν] {L x : ℝ} (hLx : L < x)
    (B : Set β) :
    (theoremCIntensityAbove κ ν L).real (B ×ˢ Set.Ioi (x : WithTop ℝ)) =
      (κ : ℝ) * ν.real B * Real.exp (-x) := by
  calc
    (theoremCIntensityAbove κ ν L).real (B ×ˢ Set.Ioi (x : WithTop ℝ)) =
        (κ : ℝ) * (ν.prod (theoremCUpperHeightMeasure L)).real
          (B ×ˢ Set.Ioi (x : WithTop ℝ)) := by
      simp [theoremCIntensityAbove, Measure.real_def, ENNReal.toReal_smul,
        NNReal.smul_def, smul_eq_mul]
    _ = (κ : ℝ) * (ν.real B *
        (theoremCUpperHeightMeasure L).real (Set.Ioi (x : WithTop ℝ))) := by
      rw [measureReal_prod_prod]
    _ = (κ : ℝ) * ν.real B * Real.exp (-x) := by
      rw [theoremCUpperHeightMeasure_real_Ioi_of_lt hLx]
      ring

lemma theoremCIntensityAbove_real_top {β : Type*} [MeasurableSpace β]
    (κ : ℝ≥0) (ν : Measure β) [IsFiniteMeasure ν] (L : ℝ) :
    (theoremCIntensityAbove κ ν L).real
      (Set.univ ×ˢ ({⊤} : Set (WithTop ℝ))) = 0 := by
  calc
    (theoremCIntensityAbove κ ν L).real (Set.univ ×ˢ ({⊤} : Set (WithTop ℝ))) =
        (κ : ℝ) * (ν.prod (theoremCUpperHeightMeasure L)).real
          (Set.univ ×ˢ ({⊤} : Set (WithTop ℝ))) := by
      simp [theoremCIntensityAbove, Measure.real_def]
    _ = 0 := by simp [measureReal_prod_prod, Measure.real_def]

/-- Source-faithful rectangular void probabilities, including the position
factor `ν(B)`. -/
theorem theoremCPointProcessAbove_real_rectangle_void {β : Type*}
    [MeasurableSpace β] [Inhabited β]
    (κ : ℝ≥0) (ν : Measure β) [IsFiniteMeasure ν] {L x : ℝ} (hLx : L < x)
    {B : Set β} (hB : MeasurableSet B) :
    (theoremCPointProcessAbove κ ν L).real
      {ξ : Measure _ | ξ (B ×ˢ Set.Ioi (x : WithTop ℝ)) = 0} =
        Real.exp (-((κ : ℝ) * ν.real B * Real.exp (-x))) := by
  rw [theoremCPointProcessAbove_real_void κ ν L (hB.prod measurableSet_Ioi),
    theoremCIntensityAbove_real_prod_Ioi κ ν hLx B]

/-- The constructed process has no point at the adjoined infinite height,
with probability one. -/
theorem theoremCPointProcessAbove_real_top_void {β : Type*}
    [MeasurableSpace β] [Inhabited β]
    (κ : ℝ≥0) (ν : Measure β) [IsFiniteMeasure ν] (L : ℝ) :
    (theoremCPointProcessAbove κ ν L).real
      {ξ : Measure _ | ξ (Set.univ ×ˢ ({⊤} : Set (WithTop ℝ))) = 0} = 1 := by
  rw [theoremCPointProcessAbove_real_void κ ν L
      (MeasurableSet.univ.prod (measurableSet_singleton ⊤)),
    theoremCIntensityAbove_real_top, neg_zero, Real.exp_zero]

/-- A nonnegative integrable-or-not real test supported on a measurable set
has the same integral for a measure and its restriction to that set. -/
lemma integral_restrict_eq_of_nonneg_of_eq_zero_outside
    {Y : Type*} [MeasurableSpace Y] (μ : Measure Y) {U : Set Y}
    (hU : MeasurableSet U) {q : Y → ℝ} (hq : Measurable q)
    (hq0 : ∀ z, 0 ≤ q z) (hqout : ∀ z, z ∉ U → q z = 0) :
    (∫ z, q z ∂μ) = ∫ z, q z ∂μ.restrict U := by
  have hqENN : (fun z => ENNReal.ofReal (q z)) =
      U.indicator (fun z => ENNReal.ofReal (q z)) := by
    funext z
    by_cases hz : z ∈ U
    · simp [Set.indicator_of_mem hz]
    · simp [Set.indicator_of_notMem hz, hqout z hz]
  calc
    (∫ z, q z ∂μ) = (∫⁻ z, ENNReal.ofReal (q z) ∂μ).toReal :=
      integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall hq0)
        hq.aestronglyMeasurable
    _ = (∫⁻ z, U.indicator (fun z => ENNReal.ofReal (q z)) z ∂μ).toReal := by
      exact congrArg (fun h : Y → ℝ≥0∞ => (∫⁻ z, h z ∂μ).toReal) hqENN
    _ = (∫⁻ z in U, ENNReal.ofReal (q z) ∂μ).toReal := by
      rw [lintegral_indicator hU]
    _ = ∫ z, q z ∂μ.restrict U := by
      symm
      exact integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall hq0)
        hq.aestronglyMeasurable

/-- The full source-intensity exponent is unchanged by the finite upper
restriction when the transformed test vanishes outside that restriction. -/
lemma integral_theoremCIntensity_eq_above {β : Type*} [MeasurableSpace β]
    (κ : ℝ≥0) (ν : Measure β) [IsFiniteMeasure ν] (L : ℝ)
    {q : β × WithTop ℝ → ℝ} (hq : Measurable q) (hq0 : ∀ z, 0 ≤ q z)
    (hqout : ∀ z, z.2 ≤ (L : WithTop ℝ) → q z = 0) :
    (∫ z, q z ∂theoremCIntensity κ ν) = ∫ z, q z ∂theoremCIntensityAbove κ ν L := by
  rw [theoremCIntensityAbove_eq_restrict]
  apply integral_restrict_eq_of_nonneg_of_eq_zero_outside
    _ (MeasurableSet.univ.prod measurableSet_Ioi) hq hq0
  intro z hz
  apply hqout z
  apply le_of_not_gt
  intro hLt
  exact hz ⟨Set.mem_univ _, hLt⟩

/-- **Compact-support Laplace formula with the full Theorem C exponent.**
The constructed probability law is the finite restriction above `L`; this is
not asserted to be a single global Poisson law on all heights. -/
theorem integral_theoremCPointProcessAbove_exp_neg_full {β : Type*}
    [MeasurableSpace β] [MeasurableSingletonClass β] [Inhabited β]
    (κ : ℝ≥0) (ν : Measure β) [IsFiniteMeasure ν] (L : ℝ)
    {f : β × WithTop ℝ → ℝ} (hf : Measurable f) (hf0 : ∀ z, 0 ≤ f z)
    (hzero : ∀ z, z.2 ≤ (L : WithTop ℝ) → f z = 0) :
    (∫ ξ, finitePPPLaplaceIntegrand f ξ ∂theoremCPointProcessAbove κ ν L) =
      Real.exp (-(∫ z, 1 - Real.exp (-f z) ∂theoremCIntensity κ ν)) := by
  rw [integral_theoremCPointProcessAbove_exp_neg κ ν L hf hf0]
  let q : β × WithTop ℝ → ℝ := fun z => 1 - Real.exp (-f z)
  have hq : Measurable q := measurable_const.sub (Real.measurable_exp.comp hf.neg)
  have hq0 : ∀ z, 0 ≤ q z := by
    intro z
    exact sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hf0 z)))
  have hqout : ∀ z, z.2 ≤ (L : WithTop ℝ) → q z = 0 := by
    intro z hz
    simp [q, hzero z hz]
  change Real.exp (-(∫ z, q z ∂theoremCIntensityAbove κ ν L)) = _
  rw [← integral_theoremCIntensity_eq_above κ ν L hq hq0 hqout]

end TheoremCVoidAndCompactSupport

end Berw


namespace Berw

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory Set

section TheoremCInterfaces

/-- Almost surely, the restricted Theorem C process has no point at `+∞`. -/
theorem ae_theoremCPointProcessAbove_top_void {β : Type*}
    [MeasurableSpace β] [Inhabited β]
    (κ : ℝ≥0) (ν : Measure β) [IsFiniteMeasure ν] (L : ℝ) :
    ∀ᵐ ξ ∂theoremCPointProcessAbove κ ν L,
      ξ (Set.univ ×ˢ ({⊤} : Set (WithTop ℝ))) = 0 := by
  let A : Set (β × WithTop ℝ) := Set.univ ×ˢ ({⊤} : Set (WithTop ℝ))
  have hA : MeasurableSet A := MeasurableSet.univ.prod (measurableSet_singleton ⊤)
  have hevent : MeasurableSet {ξ : Measure (β × WithTop ℝ) | ξ A = 0} :=
    measurableSet_eq_fun (Measure.measurable_coe hA) measurable_const
  have hreal := theoremCPointProcessAbove_real_top_void κ ν L
  change (theoremCPointProcessAbove κ ν L).real {ξ : Measure _ | ξ A = 0} = 1 at hreal
  have hone : (theoremCPointProcessAbove κ ν L) {ξ : Measure _ | ξ A = 0} = 1 := by
    rw [Measure.real_def] at hreal
    exact (ENNReal.toReal_eq_one_iff _).mp hreal
  exact (mem_ae_iff_prob_eq_one hevent).mpr hone

/-- For every compactly supported nonnegative measurable test, some canonical
finite restriction has the full source Laplace exponent. -/
theorem exists_integral_theoremCPointProcessAbove_exp_neg_full
    {β : Type*} [TopologicalSpace β] [MeasurableSpace β]
    [MeasurableSingletonClass β] [Inhabited β]
    (κ : ℝ≥0) (ν : Measure β) [IsFiniteMeasure ν]
    {f : β × WithTop ℝ → ℝ} (hcompact : HasCompactSupport f)
    (hfm : Measurable f) (hf0 : ∀ z, 0 ≤ f z) :
    ∃ L : ℝ, (∫ ξ, finitePPPLaplaceIntegrand f ξ ∂theoremCPointProcessAbove κ ν L) =
      Real.exp (-(∫ z, 1 - Real.exp (-f z) ∂theoremCIntensity κ ν)) := by
  obtain ⟨L, hL⟩ := exists_real_level_eq_zero_of_hasCompactSupport hcompact
  exact ⟨L, integral_theoremCPointProcessAbove_exp_neg_full κ ν L hfm hf0 hL⟩

end TheoremCInterfaces

end Berw
