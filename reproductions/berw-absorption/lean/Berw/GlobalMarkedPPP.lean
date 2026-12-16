import Berw.MarkedPPP

/-!
# Countable superposition of finite marked Poisson processes

Independent finite marked Poisson processes are realized on one product of
canonical Poisson-count/iid-mark sample spaces. Their countable sum is an
actual counting measure on every sample point.
-/

namespace Berw

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory Set

set_option autoImplicit false

section SigmaFiniteMarkedPPP

variable {X : Type*} [MeasurableSpace X] [Inhabited X]

/-- Independent canonical samples for a sequence of finite intensities. -/
noncomputable def sigmaFinitePPPBaseMeasure (μ : ℕ → Measure X)
    [∀ n, IsFiniteMeasure (μ n)] : Measure (ℕ → (ℕ × (ℕ → X))) :=
  Measure.infinitePi fun n =>
    finitePPPBaseMeasure (finitePPPRate (μ n)) (finitePPPMarkLaw (μ n))

instance isProbabilityMeasure_sigmaFinitePPPBaseMeasure (μ : ℕ → Measure X)
    [∀ n, IsFiniteMeasure (μ n)] :
    IsProbabilityMeasure (sigmaFinitePPPBaseMeasure μ) := by
  unfold sigmaFinitePPPBaseMeasure
  infer_instance

/-- The countable sum of the independent finite configurations. -/
noncomputable def sigmaFinitePPPConfiguration
    (ω : ℕ → (ℕ × (ℕ → X))) : Measure X :=
  Measure.sum fun n => finitePPPConfiguration (ω n)

lemma measurable_sigmaFinitePPPConfiguration :
    Measurable (@sigmaFinitePPPConfiguration X _) := by
  apply Measure.measurable_of_measurable_coe
  intro A hA
  simp only [sigmaFinitePPPConfiguration, Measure.sum_apply _ hA]
  exact Measurable.tsum fun n =>
    ((Measure.measurable_coe hA).comp measurable_finitePPPConfiguration).comp
      (measurable_pi_apply n)

/-- A genuine probability law on Giry counting measures, for an arbitrary
countable decomposition into finite intensities. -/
noncomputable def sigmaFinitePPPLaw (μ : ℕ → Measure X)
    [∀ n, IsFiniteMeasure (μ n)] : Measure (Measure X) :=
  Measure.map sigmaFinitePPPConfiguration (sigmaFinitePPPBaseMeasure μ)

instance isProbabilityMeasure_sigmaFinitePPPLaw (μ : ℕ → Measure X)
    [∀ n, IsFiniteMeasure (μ n)] :
    IsProbabilityMeasure (sigmaFinitePPPLaw μ) := by
  unfold sigmaFinitePPPLaw
  exact Measure.isProbabilityMeasure_map
    measurable_sigmaFinitePPPConfiguration.aemeasurable

/-- Product of one mark test over the points in the first `N` independent
canonical configurations. -/
noncomputable def sigmaFinitePPPProduct (g : X → ℝ) (N : ℕ)
    (ω : ℕ → (ℕ × (ℕ → X))) : ℝ :=
  ∏ n ∈ Finset.range N, finitePPPProduct g (ω n)

lemma measurable_sigmaFinitePPPProduct {g : X → ℝ} (hg : Measurable g) (N : ℕ) :
    Measurable (sigmaFinitePPPProduct g N) := by
  unfold sigmaFinitePPPProduct
  exact Finset.measurable_fun_prod _ fun n _ =>
    (measurable_finitePPPProduct hg).comp (measurable_pi_apply n)

/-- Finite-dimensional independence of the canonical slab samples. -/
theorem integral_sigmaFinitePPPProduct {g : X → ℝ} (hg : Measurable g) (N : ℕ)
    (μ : ℕ → Measure X) [∀ n, IsFiniteMeasure (μ n)] :
    (∫ ω, sigmaFinitePPPProduct g N ω ∂sigmaFinitePPPBaseMeasure μ) =
      ∏ n ∈ Finset.range N, ∫ u, finitePPPProduct g u ∂
        finitePPPBaseMeasure (finitePPPRate (μ n)) (finitePPPMarkLaw (μ n)) := by
  let s : Finset ℕ := Finset.range N
  have hfun : sigmaFinitePPPProduct g N =
      fun ω => ∏ i : s, finitePPPProduct g (s.restrict ω i) := by
    funext ω
    simp only [sigmaFinitePPPProduct]
    rw [← Finset.prod_attach]
    rfl
  rw [hfun]
  calc
    (∫ ω, ∏ i : s, finitePPPProduct g (s.restrict ω i)
        ∂sigmaFinitePPPBaseMeasure μ) =
        ∫ y : (i : s) → (ℕ × (ℕ → X)),
          ∏ i, finitePPPProduct g (y i) ∂Measure.pi (fun i : s =>
            finitePPPBaseMeasure (finitePPPRate (μ i)) (finitePPPMarkLaw (μ i))) := by
      exact integral_restrict_infinitePi
        (fun n => finitePPPBaseMeasure (finitePPPRate (μ n)) (finitePPPMarkLaw (μ n)))
        (Finset.measurable_fun_prod Finset.univ fun i _ =>
          (measurable_finitePPPProduct hg).comp (measurable_pi_apply i)).aestronglyMeasurable
    _ = ∏ i : s, ∫ u, finitePPPProduct g u ∂
        finitePPPBaseMeasure (finitePPPRate (μ i)) (finitePPPMarkLaw (μ i)) := by
      exact integral_fintype_prod_eq_prod _
    _ = ∏ n ∈ Finset.range N, ∫ u, finitePPPProduct g u ∂
        finitePPPBaseMeasure (finitePPPRate (μ n)) (finitePPPMarkLaw (μ n)) := by
      simpa [s] using (Finset.prod_attach (Finset.range N) (fun n =>
        ∫ u, finitePPPProduct g u ∂
          finitePPPBaseMeasure (finitePPPRate (μ n)) (finitePPPMarkLaw (μ n))))

/-- The one-slab product transform, expressed directly at its supplied finite
intensity. -/
theorem integral_finitePPPBaseProduct_ofIntensity (μ : Measure X)
    [IsFiniteMeasure μ] {g : X → ℝ} (hg : Measurable g)
    (hg0 : ∀ x, 0 ≤ g x) (hg1 : ∀ x, g x ≤ 1) :
    (∫ u, finitePPPProduct g u ∂
      finitePPPBaseMeasure (finitePPPRate μ) (finitePPPMarkLaw μ)) =
      Real.exp (-(∫ x, 1 - g x ∂μ)) := by
  rw [integral_finitePPPProduct _ _ hg hg0 hg1]
  have hgint : Integrable g
      (finitePPPIntensity (finitePPPRate μ) (finitePPPMarkLaw μ)) := by
    apply Integrable.of_bound hg.aestronglyMeasurable 1
    filter_upwards with x
    rw [Real.norm_eq_abs, abs_of_nonneg (hg0 x)]
    exact hg1 x
  have hmean : (∫ x, 1 - g x ∂
      finitePPPIntensity (finitePPPRate μ) (finitePPPMarkLaw μ)) =
      (finitePPPRate μ : ℝ) - (finitePPPRate μ : ℝ) * (∫ x, g x ∂finitePPPMarkLaw μ) := by
    rw [integral_sub (integrable_const 1) hgint, integral_const, finitePPPIntensity,
      integral_smul_measure]
    simp [Measure.real_def, smul_eq_mul]
  change Real.exp ((finitePPPRate μ : ℝ) * ((∫ x, g x ∂finitePPPMarkLaw μ) - 1)) = _
  calc
    Real.exp ((finitePPPRate μ : ℝ) * ((∫ x, g x ∂finitePPPMarkLaw μ) - 1)) =
        Real.exp (-(∫ x, 1 - g x ∂
          finitePPPIntensity (finitePPPRate μ) (finitePPPMarkLaw μ))) := by
      rw [hmean]
      congr 1
      ring
    _ = Real.exp (-(∫ x, 1 - g x ∂μ)) := by rw [finitePPPIntensity_rate_mark]

/-- The finite-dimensional product transforms combine the intensity
exponents by addition. -/
theorem integral_sigmaFinitePPPProduct_exp (μ : ℕ → Measure X)
    [∀ n, IsFiniteMeasure (μ n)] {g : X → ℝ} (hg : Measurable g)
    (hg0 : ∀ x, 0 ≤ g x) (hg1 : ∀ x, g x ≤ 1) (N : ℕ) :
    (∫ ω, sigmaFinitePPPProduct g N ω ∂sigmaFinitePPPBaseMeasure μ) =
      Real.exp (-(∑ n ∈ Finset.range N, ∫ x, 1 - g x ∂μ n)) := by
  rw [integral_sigmaFinitePPPProduct hg N μ]
  simp_rw [integral_finitePPPBaseProduct_ofIntensity _ hg hg0 hg1]
  rw [← Real.exp_sum, Finset.sum_neg_distrib]

end SigmaFiniteMarkedPPP

end Berw


namespace Berw

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory Set

section SigmaFiniteSupportedTests

variable {X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X] [Inhabited X]

/-- On a zero slab the count is almost surely zero.  On a nonzero slab every
mark almost surely lies in a measurable support of its intensity. -/
theorem ae_finitePPPBase_count_zero_or_marks_mem (μ : Measure X)
    [IsFiniteMeasure μ] {U : Set X} (hU : MeasurableSet U)
    (hμU : μ.restrict U = μ) :
    ∀ᵐ ω ∂finitePPPBaseMeasure (finitePPPRate μ) (finitePPPMarkLaw μ),
      ω.1 = 0 ∨ ∀ i, ω.2 i ∈ U := by
  by_cases hμ : μ = 0
  · have hr : finitePPPRate μ = 0 := by simp [hμ, finitePPPRate]
    have hone : poissonMeasure (0 : ℝ≥0) {0} = 1 := by
      rw [poissonMeasure_singleton]
      simp
    have hp : ∀ᵐ n ∂poissonMeasure (0 : ℝ≥0), n = 0 := by
      have h := (mem_ae_iff_prob_eq_one (measurableSet_singleton (0 : ℕ))).mpr hone
      filter_upwards [h] with n hn
      simpa using hn
    have hc : ∀ᵐ ω ∂finitePPPBaseMeasure (finitePPPRate μ) (finitePPPMarkLaw μ),
        ω.1 = 0 := by
      rw [hr]
      exact measurePreserving_fst.quasiMeasurePreserving.tendsto_ae hp
    filter_upwards [hc] with ω hω
    exact Or.inl hω
  · have hU0 : μ Uᶜ = 0 := by
      rw [← hμU, Measure.restrict_apply hU.compl]
      simp
    have hmark0 : finitePPPMarkLaw μ Uᶜ = 0 := by
      simp [finitePPPMarkLaw, hμ, hU0]
    have hmem : ∀ᵐ x ∂finitePPPMarkLaw μ, x ∈ U := by
      change U ∈ ae (finitePPPMarkLaw μ)
      exact mem_ae_iff.mpr hmark0
    have hall : ∀ᵐ u ∂Measure.infinitePi (fun _ : ℕ => finitePPPMarkLaw μ),
        ∀ i, u i ∈ U := by
      rw [eventually_countable_forall]
      intro i
      exact (measurePreserving_eval_infinitePi
        (fun _ : ℕ => finitePPPMarkLaw μ) i).quasiMeasurePreserving.tendsto_ae hmem
    have hbase : ∀ᵐ ω ∂finitePPPBaseMeasure (finitePPPRate μ) (finitePPPMarkLaw μ),
        ∀ i, ω.2 i ∈ U := by
      exact measurePreserving_snd.quasiMeasurePreserving.tendsto_ae hall
    filter_upwards [hbase] with ω hω
    exact Or.inr hω

/-- The support property holds simultaneously and independently for all slabs. -/
theorem ae_sigmaFinitePPPBase_count_zero_or_marks_mem (μ : ℕ → Measure X)
    [∀ n, IsFiniteMeasure (μ n)] (U : ℕ → Set X)
    (hU : ∀ n, MeasurableSet (U n))
    (hμU : ∀ n, (μ n).restrict (U n) = μ n) :
    ∀ᵐ ω ∂sigmaFinitePPPBaseMeasure μ, ∀ n,
      (ω n).1 = 0 ∨ ∀ i, (ω n).2 i ∈ U n := by
  rw [eventually_countable_forall]
  intro n
  exact (measurePreserving_eval_infinitePi (fun n =>
    finitePPPBaseMeasure (finitePPPRate (μ n)) (finitePPPMarkLaw (μ n))) n).quasiMeasurePreserving.tendsto_ae
      (ae_finitePPPBase_count_zero_or_marks_mem (μ n) (hU n) (hμU n))

lemma finitePPPProduct_eq_one_of_count_zero_or_marks_mem {g : X → ℝ} {U : Set X}
    (hgU : ∀ x ∈ U, g x = 1) (ω : ℕ × (ℕ → X))
    (hω : ω.1 = 0 ∨ ∀ i, ω.2 i ∈ U) :
    finitePPPProduct g ω = 1 := by
  cases hω with
  | inl h => simp [finitePPPProduct, h]
  | inr h =>
      unfold finitePPPProduct
      exact Finset.prod_eq_one fun i _ => hgU _ (h i)

lemma lintegral_finitePPPConfiguration_eq_zero_of_count_zero_or_marks_mem
    {q : X → ℝ≥0∞} {U : Set X} (hqU : ∀ x ∈ U, q x = 0)
    (ω : ℕ × (ℕ → X)) (hω : ω.1 = 0 ∨ ∀ i, ω.2 i ∈ U) :
    (∫⁻ x, q x ∂finitePPPConfiguration ω) = 0 := by
  rw [lintegral_finitePPPConfiguration]
  cases hω with
  | inl h => simp [h]
  | inr h => exact Finset.sum_eq_zero fun i _ => hqU _ (h i)

end SigmaFiniteSupportedTests

end Berw


namespace Berw

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory Set

section SigmaFiniteLaplace

variable {X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X] [Inhabited X]

/-- If all later slabs lie where the test vanishes, the Laplace integrand of
the full countable sum is exactly the product of the finitely many earlier
slab products. -/
theorem sigmaFinitePPPConfiguration_envelope_eq_product
    {f : X → ℝ} (hf : Measurable f) (hf0 : ∀ x, 0 ≤ f x)
    (U : ℕ → Set X) (N : ℕ)
    (hzero : ∀ n, N ≤ n → ∀ x ∈ U n, f x = 0)
    (ω : ℕ → (ℕ × (ℕ → X)))
    (hω : ∀ n, (ω n).1 = 0 ∨ ∀ i, (ω n).2 i ∈ U n) :
    finitePPPLaplaceEnvelope f (sigmaFinitePPPConfiguration ω) =
      sigmaFinitePPPProduct (fun x => Real.exp (-f x)) N ω := by
  have htail : ∀ n ∉ Finset.range N,
      (∫⁻ x, ENNReal.ofReal (f x) ∂finitePPPConfiguration (ω n)) = 0 := by
    intro n hn
    have hNn : N ≤ n := Nat.le_of_not_gt fun h => hn (Finset.mem_range.mpr h)
    apply lintegral_finitePPPConfiguration_eq_zero_of_count_zero_or_marks_mem
      (U := U n) _ (ω n) (hω n)
    intro x hx
    simp [hzero n hNn x hx]
  have hfin (n : ℕ) :
      (∫⁻ x, ENNReal.ofReal (f x) ∂finitePPPConfiguration (ω n)) ≠ ∞ := by
    rw [lintegral_finitePPPConfiguration]
    exact ENNReal.sum_ne_top.mpr fun i _ => ENNReal.ofReal_ne_top
  have hint (n : ℕ) :
      (∫⁻ x, ENNReal.ofReal (f x) ∂finitePPPConfiguration (ω n)).toReal =
        ∫ x, f x ∂finitePPPConfiguration (ω n) := by
    symm
    exact integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall hf0)
      hf.aestronglyMeasurable
  unfold finitePPPLaplaceEnvelope
  rw [sigmaFinitePPPConfiguration, lintegral_sum_measure,
    tsum_eq_sum htail, ENNReal.toReal_sum (fun n _ => hfin n)]
  simp_rw [hint]
  rw [← Finset.sum_neg_distrib, Real.exp_sum]
  unfold sigmaFinitePPPProduct
  exact Finset.prod_congr rfl fun n _ => (finitePPPProduct_exp_neg (ω n) f).symm

/-- The supported compact-marginal Laplace functional of the actual global
law.  The exponent is a finite sum of slab intensities. -/
theorem integral_sigmaFinitePPPLaw_envelope_range (μ : ℕ → Measure X)
    [∀ n, IsFiniteMeasure (μ n)] {f : X → ℝ}
    (hf : Measurable f) (hf0 : ∀ x, 0 ≤ f x)
    (U : ℕ → Set X) (hU : ∀ n, MeasurableSet (U n))
    (hμU : ∀ n, (μ n).restrict (U n) = μ n) (N : ℕ)
    (hzero : ∀ n, N ≤ n → ∀ x ∈ U n, f x = 0) :
    (∫ ξ, finitePPPLaplaceEnvelope f ξ ∂sigmaFinitePPPLaw μ) =
      Real.exp (-(∑ n ∈ Finset.range N,
        ∫ x, 1 - Real.exp (-f x) ∂μ n)) := by
  rw [sigmaFinitePPPLaw, integral_map measurable_sigmaFinitePPPConfiguration.aemeasurable
    (measurable_finitePPPLaplaceEnvelope hf).aestronglyMeasurable]
  calc
    (∫ ω, finitePPPLaplaceEnvelope f (sigmaFinitePPPConfiguration ω)
        ∂sigmaFinitePPPBaseMeasure μ) =
        ∫ ω, sigmaFinitePPPProduct (fun x => Real.exp (-f x)) N ω
          ∂sigmaFinitePPPBaseMeasure μ := by
      apply integral_congr_ae
      filter_upwards [ae_sigmaFinitePPPBase_count_zero_or_marks_mem μ U hU hμU] with ω hω
      exact sigmaFinitePPPConfiguration_envelope_eq_product hf hf0 U N hzero ω hω
    _ = Real.exp (-(∑ n ∈ Finset.range N,
        ∫ x, 1 - Real.exp (-f x) ∂μ n)) := by
      exact integral_sigmaFinitePPPProduct_exp μ (Real.measurable_exp.comp hf.neg)
        (fun x => (Real.exp_pos _).le)
        (fun x => Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hf0 x))) N

/-- The same Laplace identity with the real-integral Laplace integrand. -/
theorem integral_sigmaFinitePPPLaw_exp_neg_range (μ : ℕ → Measure X)
    [∀ n, IsFiniteMeasure (μ n)] {f : X → ℝ}
    (hf : Measurable f) (hf0 : ∀ x, 0 ≤ f x)
    (U : ℕ → Set X) (hU : ∀ n, MeasurableSet (U n))
    (hμU : ∀ n, (μ n).restrict (U n) = μ n) (N : ℕ)
    (hzero : ∀ n, N ≤ n → ∀ x ∈ U n, f x = 0) :
    (∫ ξ, finitePPPLaplaceIntegrand f ξ ∂sigmaFinitePPPLaw μ) =
      Real.exp (-(∑ n ∈ Finset.range N,
        ∫ x, 1 - Real.exp (-f x) ∂μ n)) := by
  have h := integral_sigmaFinitePPPLaw_envelope_range μ hf hf0 U hU hμU N hzero
  simpa only [finitePPPLaplaceEnvelope_eq hf hf0] using h

end SigmaFiniteLaplace

end Berw


namespace Berw

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory Set

section SigmaFiniteVoid

variable {X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X] [Inhabited X]

/-- The global void event factors over the first finitely many slabs when no
later slab support meets the tested set. -/
theorem sigmaFinitePPPConfiguration_void_indicator_eq_product
    (U : ℕ → Set X) (N : ℕ) {A : Set X} (hA : MeasurableSet A)
    (hAzero : ∀ n, N ≤ n → ∀ x ∈ A, x ∉ U n)
    (ω : ℕ → (ℕ × (ℕ → X)))
    (hω : ∀ n, (ω n).1 = 0 ∨ ∀ i, (ω n).2 i ∈ U n) :
    {ξ : Measure X | ξ A = 0}.indicator 1 (sigmaFinitePPPConfiguration ω) =
      sigmaFinitePPPProduct (finitePPPVoidTest A) N ω := by
  classical
  have htail : ∀ n, N ≤ n → finitePPPConfiguration (ω n) A = 0 := by
    intro n hn
    rw [finitePPPConfiguration_eq_zero_iff _ hA]
    intro i hi hiA
    cases hω n with
    | inl hc => simp [hc] at hi
    | inr hm => exact hAzero n hn _ hiA (hm i)
  have hiff : sigmaFinitePPPConfiguration ω A = 0 ↔
      ∀ n ∈ Finset.range N, finitePPPConfiguration (ω n) A = 0 := by
    rw [sigmaFinitePPPConfiguration, Measure.sum_apply_eq_zero' hA]
    constructor
    · intro h n _; exact h n
    · intro h n
      by_cases hn : N ≤ n
      · exact htail n hn
      · exact h n (Finset.mem_range.mpr (Nat.lt_of_not_ge hn))
  by_cases hnull : sigmaFinitePPPConfiguration ω A = 0
  · have hall := hiff.mp hnull
    have hmem : sigmaFinitePPPConfiguration ω ∈ {ξ : Measure X | ξ A = 0} := hnull
    rw [Set.indicator_of_mem hmem]
    change (1 : ℝ) = _
    symm
    unfold sigmaFinitePPPProduct
    apply Finset.prod_eq_one
    intro n hn
    have hmemn : finitePPPConfiguration (ω n) ∈ {ξ : Measure X | ξ A = 0} := hall n hn
    rw [finitePPPProduct_voidTest _ hA, Set.indicator_of_mem hmemn]
    rfl
  · have hex : ∃ n ∈ Finset.range N, finitePPPConfiguration (ω n) A ≠ 0 := by
      by_contra h
      push_neg at h
      exact hnull (hiff.mpr h)
    obtain ⟨n, hn, hne⟩ := hex
    have hmem : sigmaFinitePPPConfiguration ω ∉ {ξ : Measure X | ξ A = 0} := hnull
    rw [Set.indicator_of_notMem hmem]
    change (0 : ℝ) = _
    symm
    unfold sigmaFinitePPPProduct
    apply Finset.prod_eq_zero hn
    have hmemn : finitePPPConfiguration (ω n) ∉ {ξ : Measure X | ξ A = 0} := hne
    rw [finitePPPProduct_voidTest _ hA, Set.indicator_of_notMem hmemn]

/-- Exact void probabilities for sets meeting only a finite initial family of
slab supports. -/
theorem sigmaFinitePPPLaw_real_void_range (μ : ℕ → Measure X)
    [∀ n, IsFiniteMeasure (μ n)] (U : ℕ → Set X)
    (hU : ∀ n, MeasurableSet (U n))
    (hμU : ∀ n, (μ n).restrict (U n) = μ n)
    (N : ℕ) {A : Set X} (hA : MeasurableSet A)
    (hAzero : ∀ n, N ≤ n → ∀ x ∈ A, x ∉ U n) :
    (sigmaFinitePPPLaw μ).real {ξ : Measure X | ξ A = 0} =
      Real.exp (-(∑ n ∈ Finset.range N, (μ n).real A)) := by
  have hevent : MeasurableSet {ξ : Measure X | ξ A = 0} :=
    measurableSet_eq_fun (Measure.measurable_coe hA) measurable_const
  rw [sigmaFinitePPPLaw, map_measureReal_apply measurable_sigmaFinitePPPConfiguration hevent,
    ← integral_indicator_one (hevent.preimage measurable_sigmaFinitePPPConfiguration)]
  calc
    (∫ ω, (sigmaFinitePPPConfiguration ⁻¹' {ξ : Measure X | ξ A = 0}).indicator 1 ω
        ∂sigmaFinitePPPBaseMeasure μ) =
        ∫ ω, sigmaFinitePPPProduct (finitePPPVoidTest A) N ω
          ∂sigmaFinitePPPBaseMeasure μ := by
      apply integral_congr_ae
      filter_upwards [ae_sigmaFinitePPPBase_count_zero_or_marks_mem μ U hU hμU] with ω hω
      exact sigmaFinitePPPConfiguration_void_indicator_eq_product U N hA hAzero ω hω
    _ = Real.exp (-(∑ n ∈ Finset.range N,
        ∫ x, 1 - finitePPPVoidTest A x ∂μ n)) := by
      exact integral_sigmaFinitePPPProduct_exp μ (measurable_finitePPPVoidTest hA)
        (fun x => (finitePPPVoidTest_mem_Icc A x).1)
        (fun x => (finitePPPVoidTest_mem_Icc A x).2) N
    _ = Real.exp (-(∑ n ∈ Finset.range N, (μ n).real A)) := by
      have hq : (fun x => 1 - finitePPPVoidTest A x) = A.indicator (1 : X → ℝ) := by
        funext x
        by_cases hx : x ∈ A <;> simp [finitePPPVoidTest, Set.indicator, hx]
      simp_rw [hq, integral_indicator_one hA]

end SigmaFiniteVoid

end Berw


namespace Berw

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory Set

section SigmaFiniteIntensityIdentities

variable {X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X] [Inhabited X]

lemma ae_mem_support_of_restrict_eq_self (μ : Measure X) {U : Set X}
    (hU : MeasurableSet U) (hμU : μ.restrict U = μ) :
    ∀ᵐ x ∂μ, x ∈ U := by
  have hcompl : μ Uᶜ = 0 := by
    rw [← hμU, Measure.restrict_apply hU.compl]
    simp
  change U ∈ ae μ
  exact mem_ae_iff.mpr hcompl

/-- A nonnegative test bounded by one integrates against the total intensity
as the finite sum of its initial slab integrals. -/
lemma integral_sum_eq_sum_range (μ : ℕ → Measure X) [∀ n, IsFiniteMeasure (μ n)]
    (U : ℕ → Set X) (hU : ∀ n, MeasurableSet (U n))
    (hμU : ∀ n, (μ n).restrict (U n) = μ n)
    {q : X → ℝ} (hq : Measurable q) (hq0 : ∀ x, 0 ≤ q x) (hq1 : ∀ x, q x ≤ 1)
    (N : ℕ) (hzero : ∀ n, N ≤ n → ∀ x ∈ U n, q x = 0) :
    (∫ x, q x ∂Measure.sum μ) = ∑ n ∈ Finset.range N, ∫ x, q x ∂μ n := by
  have htail : ∀ n ∉ Finset.range N,
      (∫⁻ x, ENNReal.ofReal (q x) ∂μ n) = 0 := by
    intro n hn
    have hNn : N ≤ n := Nat.le_of_not_gt fun h => hn (Finset.mem_range.mpr h)
    apply (lintegral_eq_zero_iff hq.ennreal_ofReal).mpr
    filter_upwards [ae_mem_support_of_restrict_eq_self (μ n) (hU n) (hμU n)] with x hx
    simp [hzero n hNn x hx]
  have hfin (n : ℕ) : (∫⁻ x, ENNReal.ofReal (q x) ∂μ n) ≠ ∞ := by
    apply ne_top_of_le_ne_top (measure_ne_top (μ n) Set.univ)
    calc
      (∫⁻ x, ENNReal.ofReal (q x) ∂μ n) ≤ ∫⁻ _ : X, 1 ∂μ n := by
        apply lintegral_mono
        intro x
        simpa using ENNReal.ofReal_le_ofReal (hq1 x)
      _ = μ n Set.univ := by simp
  calc
    (∫ x, q x ∂Measure.sum μ) =
        (∫⁻ x, ENNReal.ofReal (q x) ∂Measure.sum μ).toReal :=
      integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall hq0)
        hq.aestronglyMeasurable
    _ = (∑' n, ∫⁻ x, ENNReal.ofReal (q x) ∂μ n).toReal := by
      rw [lintegral_sum_measure]
    _ = (∑ n ∈ Finset.range N, ∫⁻ x, ENNReal.ofReal (q x) ∂μ n).toReal := by
      rw [tsum_eq_sum htail]
    _ = ∑ n ∈ Finset.range N, (∫⁻ x, ENNReal.ofReal (q x) ∂μ n).toReal := by
      exact ENNReal.toReal_sum fun n _ => hfin n
    _ = ∑ n ∈ Finset.range N, ∫ x, q x ∂μ n := by
      apply Finset.sum_congr rfl
      intro n _
      exact (integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall hq0)
        hq.aestronglyMeasurable).symm

/-- **Full-intensity supported Laplace functional.**  This is the Laplace
formula for one law, not merely for separate upper restrictions. -/
theorem integral_sigmaFinitePPPLaw_exp_neg (μ : ℕ → Measure X)
    [∀ n, IsFiniteMeasure (μ n)] {f : X → ℝ}
    (hf : Measurable f) (hf0 : ∀ x, 0 ≤ f x)
    (U : ℕ → Set X) (hU : ∀ n, MeasurableSet (U n))
    (hμU : ∀ n, (μ n).restrict (U n) = μ n) (N : ℕ)
    (hzero : ∀ n, N ≤ n → ∀ x ∈ U n, f x = 0) :
    (∫ ξ, finitePPPLaplaceIntegrand f ξ ∂sigmaFinitePPPLaw μ) =
      Real.exp (-(∫ x, 1 - Real.exp (-f x) ∂Measure.sum μ)) := by
  rw [integral_sigmaFinitePPPLaw_exp_neg_range μ hf hf0 U hU hμU N hzero]
  have hq : Measurable (fun x => 1 - Real.exp (-f x)) :=
    measurable_const.sub (Real.measurable_exp.comp hf.neg)
  have hq0 : ∀ x, 0 ≤ 1 - Real.exp (-f x) := fun x =>
    sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hf0 x)))
  have hq1 : ∀ x, 1 - Real.exp (-f x) ≤ 1 := fun x => by
    have := (Real.exp_pos (-f x)).le
    linarith
  have hqzero : ∀ n, N ≤ n → ∀ x ∈ U n,
      1 - Real.exp (-f x) = 0 := by
    intro n hn x hx
    simp [hzero n hn x hx]
  rw [integral_sum_eq_sum_range μ U hU hμU hq hq0 hq1 N hqzero]

/-- Total-intensity mass of a set disjoint from all later slab supports. -/
lemma measureReal_sum_eq_sum_range (μ : ℕ → Measure X) [∀ n, IsFiniteMeasure (μ n)]
    (U : ℕ → Set X) (hU : ∀ n, MeasurableSet (U n))
    (hμU : ∀ n, (μ n).restrict (U n) = μ n)
    (N : ℕ) {A : Set X} (hA : MeasurableSet A)
    (hAzero : ∀ n, N ≤ n → ∀ x ∈ A, x ∉ U n) :
    (Measure.sum μ).real A = ∑ n ∈ Finset.range N, (μ n).real A := by
  have htail : ∀ n ∉ Finset.range N, μ n A = 0 := by
    intro n hn
    have hNn : N ≤ n := Nat.le_of_not_gt fun h => hn (Finset.mem_range.mpr h)
    have hcompl : μ n (U n)ᶜ = 0 := by
      rw [← hμU n, Measure.restrict_apply (hU n).compl]
      simp
    exact measure_mono_null (fun x hx hxU => hAzero n hNn x hx hxU) hcompl
  rw [Measure.real_def, Measure.sum_apply _ hA, tsum_eq_sum htail,
    ENNReal.toReal_sum (fun n _ => measure_ne_top (μ n) A)]
  simp only [Measure.real_def]

/-- Exact void probabilities with the total sigma-finite intensity. -/
theorem sigmaFinitePPPLaw_real_void (μ : ℕ → Measure X)
    [∀ n, IsFiniteMeasure (μ n)] (U : ℕ → Set X)
    (hU : ∀ n, MeasurableSet (U n))
    (hμU : ∀ n, (μ n).restrict (U n) = μ n)
    (N : ℕ) {A : Set X} (hA : MeasurableSet A)
    (hAzero : ∀ n, N ≤ n → ∀ x ∈ A, x ∉ U n) :
    (sigmaFinitePPPLaw μ).real {ξ : Measure X | ξ A = 0} =
      Real.exp (-(Measure.sum μ).real A) := by
  rw [sigmaFinitePPPLaw_real_void_range μ U hU hμU N hA hAzero,
    measureReal_sum_eq_sum_range μ U hU hμU N hA hAzero]

end SigmaFiniteIntensityIdentities

end Berw


namespace Berw

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory Set

section TheoremCGlobalPPP

/-- The disjoint integer-height slabs: `(0,∞]` and, for `n≥0`,
`(-(n+1),-n]`. -/
def theoremCHeightSlab : ℕ → Set (WithTop ℝ)
  | 0 => Set.Ioi ((0 : ℝ) : WithTop ℝ)
  | n + 1 => Set.Ioc (((-((n : ℝ) + 1) : ℝ) : WithTop ℝ))
      (((-(n : ℝ) : ℝ) : WithTop ℝ))

lemma measurableSet_theoremCHeightSlab (n : ℕ) : MeasurableSet (theoremCHeightSlab n) := by
  cases n with
  | zero => exact measurableSet_Ioi
  | succ n => exact measurableSet_Ioc

/-- Finite height intensity on each slab. -/
noncomputable def theoremCHeightSlabMeasure (n : ℕ) : Measure (WithTop ℝ) :=
  theoremCHeightMeasure.restrict (theoremCHeightSlab n)

instance isFiniteMeasure_theoremCHeightSlabMeasure (n : ℕ) :
    IsFiniteMeasure (theoremCHeightSlabMeasure n) := by
  constructor
  rw [theoremCHeightSlabMeasure, Measure.restrict_apply_univ]
  cases n with
  | zero =>
      change theoremCHeightMeasure (Set.Ioi ((0 : ℝ) : WithTop ℝ)) < ∞
      rw [theoremCHeightMeasure_Ioi]
      exact ENNReal.ofReal_lt_top
  | succ n =>
      calc
        theoremCHeightMeasure (theoremCHeightSlab (n + 1)) ≤
            theoremCHeightMeasure (Set.Ioi (((-((n : ℝ) + 1) : ℝ) : WithTop ℝ))) := by
          exact measure_mono Set.Ioc_subset_Ioi_self
        _ = ENNReal.ofReal (Real.exp (-(-((n : ℝ) + 1))) ) := by
          rw [theoremCHeightMeasure_Ioi]
        _ < ∞ := ENNReal.ofReal_lt_top

lemma theoremCHeightSlab_tail_le {K n : ℕ} (hn : K + 1 ≤ n)
    {x : WithTop ℝ} (hx : x ∈ theoremCHeightSlab n) :
    x ≤ (((-(K : ℝ) : ℝ) : WithTop ℝ)) := by
  cases n with
  | zero => omega
  | succ n =>
      have hKn : K ≤ n := by omega
      exact hx.2.trans (WithTop.coe_le_coe.mpr (by
        have hcast : (K : ℝ) ≤ n := by exact_mod_cast hKn
        linarith))

lemma iUnion_theoremCHeightSlab : ⋃ n, theoremCHeightSlab n = Set.univ := by
  ext x
  simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
  induction x using WithTop.recTopCoe with
  | top => exact ⟨0, by simp [theoremCHeightSlab]⟩
  | coe x =>
      by_cases hx : 0 < x
      · exact ⟨0, WithTop.coe_lt_coe.mpr hx⟩
      · have hnonneg : 0 ≤ -x := neg_nonneg.mpr (le_of_not_gt hx)
        let n : ℕ := ⌊-x⌋₊
        have hn_le : (n : ℝ) ≤ -x := Nat.floor_le hnonneg
        have hn_lt : -x < (n : ℝ) + 1 := Nat.lt_floor_add_one (-x)
        refine ⟨n + 1, ?_⟩
        exact ⟨WithTop.coe_lt_coe.mpr (by dsimp [n]; linarith),
          WithTop.coe_le_coe.mpr (by dsimp [n]; linarith)⟩

lemma pairwiseDisjoint_theoremCHeightSlab :
    Pairwise (fun m n => Disjoint (theoremCHeightSlab m) (theoremCHeightSlab n)) := by
  intro m n hmn
  cases m with
  | zero =>
      cases n with
      | zero => exact (hmn rfl).elim
      | succ n =>
          apply Disjoint.symm
          apply Set.Ioc_disjoint_Ioi
          exact WithTop.coe_le_coe.mpr (neg_nonpos.mpr (Nat.cast_nonneg _))
  | succ m =>
      cases n with
      | zero =>
          apply Set.Ioc_disjoint_Ioi
          exact WithTop.coe_le_coe.mpr (neg_nonpos.mpr (Nat.cast_nonneg _))
      | succ n =>
          have hmn' : m ≠ n := by
            intro h
            apply hmn
            rw [h]
          rcases lt_or_gt_of_ne hmn' with h | h
          · apply Disjoint.symm
            apply Set.Ioc_disjoint_Ioc_of_le
            exact WithTop.coe_le_coe.mpr (by
              have hnat : m + 1 ≤ n := h
              have hcast : (m : ℝ) + 1 ≤ n := by exact_mod_cast hnat
              push_cast
              linarith)
          · apply Set.Ioc_disjoint_Ioc_of_le
            exact WithTop.coe_le_coe.mpr (by
              have hnat : n + 1 ≤ m := h
              have hcast : (n : ℝ) + 1 ≤ m := by exact_mod_cast hnat
              push_cast
              linarith)

@[simp] lemma measureSum_theoremCHeightSlabMeasure :
    Measure.sum theoremCHeightSlabMeasure = theoremCHeightMeasure := by
  unfold theoremCHeightSlabMeasure
  rw [← Measure.restrict_iUnion pairwiseDisjoint_theoremCHeightSlab
    measurableSet_theoremCHeightSlab, iUnion_theoremCHeightSlab, Measure.restrict_univ]

/-- Finite spatial intensity on one integer-height slab. -/
noncomputable def theoremCIntensitySlab {β : Type*} [MeasurableSpace β]
    (κ : ℝ≥0) (ν : Measure β) (n : ℕ) : Measure (β × WithTop ℝ) :=
  (κ : ℝ≥0∞) • ν.prod (theoremCHeightSlabMeasure n)

instance isFiniteMeasure_theoremCIntensitySlab {β : Type*} [MeasurableSpace β]
    (κ : ℝ≥0) (ν : Measure β) [IsFiniteMeasure ν] (n : ℕ) :
    IsFiniteMeasure (theoremCIntensitySlab κ ν n) := by
  constructor
  simp only [theoremCIntensitySlab, Measure.smul_apply, smul_eq_mul,
    ← Set.univ_prod_univ, Measure.prod_prod]
  finiteness

lemma theoremCIntensitySlab_eq_restrict {β : Type*} [MeasurableSpace β]
    (κ : ℝ≥0) (ν : Measure β) [IsFiniteMeasure ν] (n : ℕ) :
    theoremCIntensitySlab κ ν n = (theoremCIntensity κ ν).restrict
      (Set.univ ×ˢ theoremCHeightSlab n) := by
  unfold theoremCIntensitySlab theoremCHeightSlabMeasure theoremCIntensity
  rw [Measure.restrict_smul, ← Measure.prod_restrict, Measure.restrict_univ]

lemma iUnion_spatialTheoremCHeightSlab {β : Type*} :
    (⋃ n, Set.univ ×ˢ theoremCHeightSlab n) = (Set.univ : Set (β × WithTop ℝ)) := by
  ext z
  simp only [Set.mem_iUnion, Set.mem_prod, Set.mem_univ, true_and, iff_true]
  have hz : z.2 ∈ ⋃ n, theoremCHeightSlab n := by rw [iUnion_theoremCHeightSlab]; trivial
  simpa only [Set.mem_iUnion] using hz

@[simp] lemma measureSum_theoremCIntensitySlab {β : Type*} [MeasurableSpace β]
    (κ : ℝ≥0) (ν : Measure β) [IsFiniteMeasure ν] :
    Measure.sum (theoremCIntensitySlab κ ν) = theoremCIntensity κ ν := by
  calc
    Measure.sum (theoremCIntensitySlab κ ν) = Measure.sum (fun n =>
        (theoremCIntensity κ ν).restrict (Set.univ ×ˢ theoremCHeightSlab n)) := by
      apply congrArg Measure.sum
      funext n
      exact theoremCIntensitySlab_eq_restrict κ ν n
    _ = theoremCIntensity κ ν := by
      rw [← Measure.restrict_iUnion]
      · rw [iUnion_spatialTheoremCHeightSlab, Measure.restrict_univ]
      · intro m n hmn
        exact Set.disjoint_prod.mpr (Or.inr (pairwiseDisjoint_theoremCHeightSlab hmn))
      · intro n
        exact MeasurableSet.univ.prod (measurableSet_theoremCHeightSlab n)

end TheoremCGlobalPPP

end Berw


namespace Berw

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory Set

section TheoremCGlobalLaw

variable {β : Type*} [MeasurableSpace β] [MeasurableSingletonClass β] [Inhabited β]

/-- The actual global Theorem C Poisson law: the independent superposition of
all integer-height slabs. -/
noncomputable def theoremCGlobalPointProcess (κ : ℝ≥0) (ν : Measure β)
    [IsFiniteMeasure ν] : Measure (Measure (β × WithTop ℝ)) :=
  sigmaFinitePPPLaw (theoremCIntensitySlab κ ν)

instance isProbabilityMeasure_theoremCGlobalPointProcess (κ : ℝ≥0)
    (ν : Measure β) [IsFiniteMeasure ν] :
    IsProbabilityMeasure (theoremCGlobalPointProcess κ ν) := by
  unfold theoremCGlobalPointProcess
  infer_instance

instance sFinite_theoremCIntensity (κ : ℝ≥0) (ν : Measure β) [IsFiniteMeasure ν] :
    SFinite (theoremCIntensity κ ν) := by
  rw [← measureSum_theoremCIntensitySlab κ ν]
  infer_instance

lemma restrict_theoremCIntensitySlab_support (κ : ℝ≥0) (ν : Measure β)
    [IsFiniteMeasure ν] (n : ℕ) :
    (theoremCIntensitySlab κ ν n).restrict (Set.univ ×ˢ theoremCHeightSlab n) =
      theoremCIntensitySlab κ ν n := by
  rw [theoremCIntensitySlab_eq_restrict, Measure.restrict_restrict
    (MeasurableSet.univ.prod (measurableSet_theoremCHeightSlab n)), Set.inter_self]

/-- **Global compact-support Laplace functional.**  Compact support selects a
finite initial family of integer-height slabs; the unused slabs contribute no
points to the test almost surely. -/
theorem integral_theoremCGlobalPointProcess_exp_neg
    [TopologicalSpace β] (κ : ℝ≥0) (ν : Measure β) [IsFiniteMeasure ν]
    {f : β × WithTop ℝ → ℝ} (hcompact : HasCompactSupport f)
    (hf : Measurable f) (hf0 : ∀ z, 0 ≤ f z) :
    (∫ ξ, finitePPPLaplaceIntegrand f ξ ∂theoremCGlobalPointProcess κ ν) =
      Real.exp (-(∫ z, 1 - Real.exp (-f z) ∂theoremCIntensity κ ν)) := by
  obtain ⟨L, hL⟩ := exists_real_level_eq_zero_of_hasCompactSupport hcompact
  obtain ⟨K, hK⟩ := exists_nat_ge (-L)
  let N : ℕ := K + 1
  have hzero : ∀ n, N ≤ n → ∀ z ∈ Set.univ ×ˢ theoremCHeightSlab n, f z = 0 := by
    intro n hn z hz
    apply hL z
    have hzle := theoremCHeightSlab_tail_le hn hz.2
    have hKL : (((-(K : ℝ) : ℝ) : WithTop ℝ)) ≤ ((L : ℝ) : WithTop ℝ) :=
      WithTop.coe_le_coe.mpr (by linarith)
    exact hzle.trans hKL
  change (∫ ξ, finitePPPLaplaceIntegrand f ξ ∂
    sigmaFinitePPPLaw (theoremCIntensitySlab κ ν)) = _
  rw [integral_sigmaFinitePPPLaw_exp_neg (theoremCIntensitySlab κ ν) hf hf0
    (fun n => Set.univ ×ˢ theoremCHeightSlab n)
    (fun n => MeasurableSet.univ.prod (measurableSet_theoremCHeightSlab n))
    (restrict_theoremCIntensitySlab_support κ ν) N hzero,
    measureSum_theoremCIntensitySlab]

/-- Void formula for every measurable set contained in a bounded-below upper
region.  No finiteness assumption on the total intensity is made. -/
theorem theoremCGlobalPointProcess_real_void_of_subset_Ioi
    (κ : ℝ≥0) (ν : Measure β) [IsFiniteMeasure ν]
    {A : Set (β × WithTop ℝ)} (hA : MeasurableSet A) {x : ℝ}
    (hAx : A ⊆ Set.univ ×ˢ Set.Ioi (x : WithTop ℝ)) :
    (theoremCGlobalPointProcess κ ν).real {ξ : Measure _ | ξ A = 0} =
      Real.exp (-(theoremCIntensity κ ν).real A) := by
  obtain ⟨K, hK⟩ := exists_nat_ge (-x)
  let N : ℕ := K + 1
  have htail : ∀ n, N ≤ n → ∀ z ∈ (Set.univ : Set β) ×ˢ Set.Ioi (x : WithTop ℝ),
      z ∉ (Set.univ : Set β) ×ˢ theoremCHeightSlab n := by
    intro n hn z hz hzslab
    have hzle := theoremCHeightSlab_tail_le hn hzslab.2
    have hKx : (((-(K : ℝ) : ℝ) : WithTop ℝ)) ≤ ((x : ℝ) : WithTop ℝ) :=
      WithTop.coe_le_coe.mpr (by linarith)
    exact (not_lt_of_ge (hzle.trans hKx)) hz.2
  have hzero : ∀ n, N ≤ n → ∀ z ∈ A,
      z ∉ (Set.univ : Set β) ×ˢ theoremCHeightSlab n := by
    intro n hn z hz
    exact htail n hn z (hAx hz)
  change (sigmaFinitePPPLaw (theoremCIntensitySlab κ ν)).real {ξ : Measure _ | ξ A = 0} = _
  rw [sigmaFinitePPPLaw_real_void (theoremCIntensitySlab κ ν)
    (fun n => Set.univ ×ˢ theoremCHeightSlab n)
    (fun n => MeasurableSet.univ.prod (measurableSet_theoremCHeightSlab n))
    (restrict_theoremCIntensitySlab_support κ ν) N hA hzero,
    measureSum_theoremCIntensitySlab]

@[simp] lemma theoremCHeightMeasure_real_Ioi (x : ℝ) :
    theoremCHeightMeasure.real (Set.Ioi (x : WithTop ℝ)) = Real.exp (-x) := by
  rw [Measure.real_def, theoremCHeightMeasure_Ioi,
    ENNReal.toReal_ofReal (Real.exp_pos _).le]

lemma theoremCIntensity_real_prod_Ioi (κ : ℝ≥0) (ν : Measure β)
    [IsFiniteMeasure ν] (B : Set β) (x : ℝ) :
    (theoremCIntensity κ ν).real (B ×ˢ Set.Ioi (x : WithTop ℝ)) =
      (κ : ℝ) * ν.real B * Real.exp (-x) := by
  calc
    (theoremCIntensity κ ν).real (B ×ˢ Set.Ioi (x : WithTop ℝ)) =
        (κ : ℝ) * (ν.prod theoremCHeightMeasure).real
          (B ×ˢ Set.Ioi (x : WithTop ℝ)) := by
      simp [theoremCIntensity, Measure.real_def, ENNReal.toReal_smul,
        NNReal.smul_def, smul_eq_mul]
    _ = (κ : ℝ) * (ν.real B * theoremCHeightMeasure.real (Set.Ioi (x : WithTop ℝ))) := by
      rw [measureReal_prod_prod]
    _ = (κ : ℝ) * ν.real B * Real.exp (-x) := by
      rw [theoremCHeightMeasure_real_Ioi]
      ring

/-- All source rectangular void probabilities for the one global law. -/
theorem theoremCGlobalPointProcess_real_rectangle_void
    (κ : ℝ≥0) (ν : Measure β) [IsFiniteMeasure ν] (B : Set β)
    (hB : MeasurableSet B) (x : ℝ) :
    (theoremCGlobalPointProcess κ ν).real
      {ξ : Measure _ | ξ (B ×ˢ Set.Ioi (x : WithTop ℝ)) = 0} =
        Real.exp (-((κ : ℝ) * ν.real B * Real.exp (-x))) := by
  rw [theoremCGlobalPointProcess_real_void_of_subset_Ioi κ ν (hB.prod measurableSet_Ioi)
    (fun z hz => ⟨Set.mem_univ _, hz.2⟩), theoremCIntensity_real_prod_Ioi]

lemma theoremCIntensity_real_top (κ : ℝ≥0) (ν : Measure β) [IsFiniteMeasure ν] :
    (theoremCIntensity κ ν).real (Set.univ ×ˢ ({⊤} : Set (WithTop ℝ))) = 0 := by
  simp [theoremCIntensity, Measure.real_def, measureReal_prod_prod]

/-- The global process has no point at the adjoined infinite height. -/
theorem theoremCGlobalPointProcess_real_top_void
    (κ : ℝ≥0) (ν : Measure β) [IsFiniteMeasure ν] :
    (theoremCGlobalPointProcess κ ν).real
      {ξ : Measure _ | ξ (Set.univ ×ˢ ({⊤} : Set (WithTop ℝ))) = 0} = 1 := by
  rw [theoremCGlobalPointProcess_real_void_of_subset_Ioi κ ν
    (MeasurableSet.univ.prod (measurableSet_singleton ⊤)) (x := 0)
    (by
      intro z hz
      refine ⟨Set.mem_univ _, ?_⟩
      rw [Set.mem_singleton_iff.mp hz.2]
      exact WithTop.coe_lt_top (0 : ℝ)), theoremCIntensity_real_top, neg_zero, Real.exp_zero]

theorem ae_theoremCGlobalPointProcess_top_void
    (κ : ℝ≥0) (ν : Measure β) [IsFiniteMeasure ν] :
    ∀ᵐ ξ ∂theoremCGlobalPointProcess κ ν,
      ξ (Set.univ ×ˢ ({⊤} : Set (WithTop ℝ))) = 0 := by
  let A : Set (β × WithTop ℝ) := Set.univ ×ˢ ({⊤} : Set (WithTop ℝ))
  have hA : MeasurableSet A := MeasurableSet.univ.prod (measurableSet_singleton ⊤)
  have hevent : MeasurableSet {ξ : Measure (β × WithTop ℝ) | ξ A = 0} :=
    measurableSet_eq_fun (Measure.measurable_coe hA) measurable_const
  have hreal := theoremCGlobalPointProcess_real_top_void κ ν
  change (theoremCGlobalPointProcess κ ν).real {ξ : Measure _ | ξ A = 0} = 1 at hreal
  have hone : (theoremCGlobalPointProcess κ ν) {ξ : Measure _ | ξ A = 0} = 1 := by
    rw [Measure.real_def] at hreal
    exact (ENNReal.toReal_eq_one_iff _).mp hreal
  exact (mem_ae_iff_prob_eq_one hevent).mpr hone

end TheoremCGlobalLaw

end Berw


namespace Berw

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory Set

section SigmaFiniteProjectiveFamily

variable {X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X] [Inhabited X]

/-- The finite initial superposition on the same canonical sample space. -/
noncomputable def sigmaFinitePPPInitialConfiguration (N : ℕ)
    (ω : ℕ → (ℕ × (ℕ → X))) : Measure X :=
  ∑ n ∈ Finset.range N, finitePPPConfiguration (ω n)

lemma measurable_sigmaFinitePPPInitialConfiguration (N : ℕ) :
    Measurable (@sigmaFinitePPPInitialConfiguration X _ N) := by
  apply Measure.measurable_of_measurable_coe
  intro A hA
  simp only [sigmaFinitePPPInitialConfiguration, Measure.finsetSum_apply]
  exact Finset.measurable_fun_sum _ fun n _ =>
    ((Measure.measurable_coe hA).comp measurable_finitePPPConfiguration).comp
      (measurable_pi_apply n)

/-- The explicit finite-marginal law of the slabwise construction. -/
noncomputable def sigmaFinitePPPInitialLaw (μ : ℕ → Measure X)
    [∀ n, IsFiniteMeasure (μ n)] (N : ℕ) : Measure (Measure X) :=
  Measure.map (sigmaFinitePPPInitialConfiguration N) (sigmaFinitePPPBaseMeasure μ)

instance isProbabilityMeasure_sigmaFinitePPPInitialLaw (μ : ℕ → Measure X)
    [∀ n, IsFiniteMeasure (μ n)] (N : ℕ) :
    IsProbabilityMeasure (sigmaFinitePPPInitialLaw μ N) := by
  unfold sigmaFinitePPPInitialLaw
  exact Measure.isProbabilityMeasure_map
    (measurable_sigmaFinitePPPInitialConfiguration N).aemeasurable

lemma measurable_measure_restrict {V : Set X} (hV : MeasurableSet V) :
    Measurable (fun ξ : Measure X => ξ.restrict V) := by
  apply Measure.measurable_of_measurable_coe
  intro A hA
  simp only [Measure.restrict_apply hA]
  exact Measure.measurable_coe (hA.inter hV)

/-- Restriction to a region containing the first `N` supports and disjoint
from all later supports is exactly the finite initial superposition. -/
theorem restrict_sigmaFinitePPPConfiguration_eq_initial
    (U : ℕ → Set X) (N : ℕ) {V : Set X} (hV : MeasurableSet V)
    (hVU : ∀ n < N, ∀ x ∈ U n, x ∈ V)
    (hVtail : ∀ n, N ≤ n → ∀ x ∈ V, x ∉ U n)
    (ω : ℕ → (ℕ × (ℕ → X)))
    (hω : ∀ n, (ω n).1 = 0 ∨ ∀ i, (ω n).2 i ∈ U n) :
    (sigmaFinitePPPConfiguration ω).restrict V = sigmaFinitePPPInitialConfiguration N ω := by
  classical
  ext A hA
  have htail : ∀ n ∉ Finset.range N, finitePPPConfiguration (ω n) (A ∩ V) = 0 := by
    intro n hn
    have hNn : N ≤ n := Nat.le_of_not_gt fun h => hn (Finset.mem_range.mpr h)
    rw [finitePPPConfiguration_eq_zero_iff _ (hA.inter hV)]
    intro i hi hx
    cases hω n with
    | inl hc => simp [hc] at hi
    | inr hm => exact hVtail n hNn _ hx.2 (hm i)
  rw [Measure.restrict_apply hA, sigmaFinitePPPConfiguration,
    Measure.sum_apply _ (hA.inter hV), tsum_eq_sum htail]
  simp only [sigmaFinitePPPInitialConfiguration, Measure.finsetSum_apply]
  apply Finset.sum_congr rfl
  intro n hn
  have hNn : n < N := Finset.mem_range.mp hn
  rw [finitePPPConfiguration_apply _ _ (hA.inter hV), finitePPPConfiguration_apply _ _ hA]
  apply Finset.sum_congr rfl
  intro i hi
  cases hω n with
  | inl hc => simp [hc] at hi
  | inr hm =>
      have hxV : (ω n).2 i ∈ V := hVU n hNn _ (hm i)
      by_cases hxA : (ω n).2 i ∈ A <;> simp [Set.indicator, hxA, hxV]

/-- Exact projective compatibility of the global law with its explicit finite
initial-marginal laws. -/
theorem map_restrict_sigmaFinitePPPLaw (μ : ℕ → Measure X)
    [∀ n, IsFiniteMeasure (μ n)] (U : ℕ → Set X)
    (hU : ∀ n, MeasurableSet (U n))
    (hμU : ∀ n, (μ n).restrict (U n) = μ n)
    (N : ℕ) {V : Set X} (hV : MeasurableSet V)
    (hVU : ∀ n < N, ∀ x ∈ U n, x ∈ V)
    (hVtail : ∀ n, N ≤ n → ∀ x ∈ V, x ∉ U n) :
    Measure.map (fun ξ => ξ.restrict V) (sigmaFinitePPPLaw μ) =
      sigmaFinitePPPInitialLaw μ N := by
  rw [sigmaFinitePPPLaw, sigmaFinitePPPInitialLaw,
    Measure.map_map (measurable_measure_restrict hV) measurable_sigmaFinitePPPConfiguration]
  apply Measure.map_congr
  filter_upwards [ae_sigmaFinitePPPBase_count_zero_or_marks_mem μ U hU hμU] with ω hω
  exact restrict_sigmaFinitePPPConfiguration_eq_initial U N hV hVU hVtail ω hω

/-- Laplace product of a finite initial configuration. -/
theorem sigmaFinitePPPInitialConfiguration_envelope_eq_product
    {f : X → ℝ} (hf : Measurable f) (hf0 : ∀ x, 0 ≤ f x) (N : ℕ)
    (ω : ℕ → (ℕ × (ℕ → X))) :
    finitePPPLaplaceEnvelope f (sigmaFinitePPPInitialConfiguration N ω) =
      sigmaFinitePPPProduct (fun x => Real.exp (-f x)) N ω := by
  have hfin (n : ℕ) :
      (∫⁻ x, ENNReal.ofReal (f x) ∂finitePPPConfiguration (ω n)) ≠ ∞ := by
    rw [lintegral_finitePPPConfiguration]
    exact ENNReal.sum_ne_top.mpr fun i _ => ENNReal.ofReal_ne_top
  have hint (n : ℕ) :
      (∫⁻ x, ENNReal.ofReal (f x) ∂finitePPPConfiguration (ω n)).toReal =
        ∫ x, f x ∂finitePPPConfiguration (ω n) := by
    symm
    exact integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall hf0)
      hf.aestronglyMeasurable
  unfold finitePPPLaplaceEnvelope
  rw [sigmaFinitePPPInitialConfiguration, lintegral_finsetSum_measure,
    ENNReal.toReal_sum (fun n _ => hfin n)]
  simp_rw [hint]
  rw [← Finset.sum_neg_distrib, Real.exp_sum]
  unfold sigmaFinitePPPProduct
  exact Finset.prod_congr rfl fun n _ => (finitePPPProduct_exp_neg (ω n) f).symm

/-- Laplace functional of the explicit finite marginal, with its finite-sum
intensity. -/
theorem integral_sigmaFinitePPPInitialLaw_exp_neg (μ : ℕ → Measure X)
    [∀ n, IsFiniteMeasure (μ n)] {f : X → ℝ}
    (hf : Measurable f) (hf0 : ∀ x, 0 ≤ f x) (N : ℕ) :
    (∫ ξ, finitePPPLaplaceIntegrand f ξ ∂sigmaFinitePPPInitialLaw μ N) =
      Real.exp (-(∫ x, 1 - Real.exp (-f x) ∂∑ n ∈ Finset.range N, μ n)) := by
  have henvelope : (∫ ξ, finitePPPLaplaceEnvelope f ξ ∂sigmaFinitePPPInitialLaw μ N) =
      Real.exp (-(∑ n ∈ Finset.range N, ∫ x, 1 - Real.exp (-f x) ∂μ n)) := by
    rw [sigmaFinitePPPInitialLaw, integral_map
      (measurable_sigmaFinitePPPInitialConfiguration N).aemeasurable
      (measurable_finitePPPLaplaceEnvelope hf).aestronglyMeasurable]
    calc
      (∫ ω, finitePPPLaplaceEnvelope f (sigmaFinitePPPInitialConfiguration N ω)
          ∂sigmaFinitePPPBaseMeasure μ) =
          ∫ ω, sigmaFinitePPPProduct (fun x => Real.exp (-f x)) N ω
            ∂sigmaFinitePPPBaseMeasure μ := by
        apply integral_congr_ae
        filter_upwards with ω
        exact sigmaFinitePPPInitialConfiguration_envelope_eq_product hf hf0 N ω
      _ = _ := integral_sigmaFinitePPPProduct_exp μ (Real.measurable_exp.comp hf.neg)
        (fun x => (Real.exp_pos _).le)
        (fun x => Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hf0 x))) N
  have hmain := henvelope
  simp only [finitePPPLaplaceEnvelope_eq hf hf0] at hmain
  rw [hmain]
  have hq : Measurable (fun x => 1 - Real.exp (-f x)) :=
    measurable_const.sub (Real.measurable_exp.comp hf.neg)
  have hq0 : ∀ x, 0 ≤ 1 - Real.exp (-f x) := fun x =>
    sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hf0 x)))
  have hq1 : ∀ x, 1 - Real.exp (-f x) ≤ 1 := fun x => by
    have := (Real.exp_pos (-f x)).le
    linarith
  congr 1
  rw [integral_finsetSum_measure]
  intro n hn
  apply Integrable.of_bound hq.aestronglyMeasurable 1
  filter_upwards with x
  rw [Real.norm_eq_abs, abs_of_nonneg (hq0 x)]
  exact hq1 x

/-- The finite initial intensity is the corresponding restriction of the
whole intensity when the support geometry is aligned with the cutoff. -/
lemma sum_range_intensity_eq_restrict_sum (μ : ℕ → Measure X)
    [∀ n, IsFiniteMeasure (μ n)] (U : ℕ → Set X)
    (hU : ∀ n, MeasurableSet (U n))
    (hμU : ∀ n, (μ n).restrict (U n) = μ n)
    (N : ℕ) {V : Set X} (hV : MeasurableSet V)
    (hVU : ∀ n < N, ∀ x ∈ U n, x ∈ V)
    (hVtail : ∀ n, N ≤ n → ∀ x ∈ V, x ∉ U n) :
    (∑ n ∈ Finset.range N, μ n) = (Measure.sum μ).restrict V := by
  ext A hA
  have htail : ∀ n ∉ Finset.range N, μ n (A ∩ V) = 0 := by
    intro n hn
    have hNn : N ≤ n := Nat.le_of_not_gt fun h => hn (Finset.mem_range.mpr h)
    have hcompl : μ n (U n)ᶜ = 0 := by
      rw [← hμU n, Measure.restrict_apply (hU n).compl]
      simp
    exact measure_mono_null (fun x hx hxU => hVtail n hNn x hx.2 hxU) hcompl
  rw [Measure.finsetSum_apply, Measure.restrict_apply hA,
    Measure.sum_apply _ (hA.inter hV), tsum_eq_sum htail]
  apply Finset.sum_congr rfl
  intro n hn
  have hNn : n < N := Finset.mem_range.mp hn
  have hμV : (μ n).restrict V = μ n := by
    apply Measure.restrict_eq_self_of_ae_mem
    filter_upwards [ae_mem_support_of_restrict_eq_self (μ n) (hU n) (hμU n)] with x hx
    exact hVU n hNn x hx
  rw [← Measure.restrict_apply hA, hμV]

end SigmaFiniteProjectiveFamily

end Berw


namespace Berw

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory Set

section TheoremCProjectiveCompatibility

variable {β : Type*} [MeasurableSpace β] [MeasurableSingletonClass β] [Inhabited β]

/-- Canonical integer upper regions, cofinal in all bounded-below regions. -/
def theoremCIntegerUpperRegion (K : ℕ) : Set (β × WithTop ℝ) :=
  Set.univ ×ˢ Set.Ioi (((-(K : ℝ) : ℝ) : WithTop ℝ))

lemma measurableSet_theoremCIntegerUpperRegion (K : ℕ) :
    MeasurableSet (theoremCIntegerUpperRegion (β := β) K) :=
  MeasurableSet.univ.prod measurableSet_Ioi

lemma theoremCIntegerUpperRegion_slabs (K : ℕ) :
    (∀ n < K + 1, ∀ z ∈ (Set.univ : Set β) ×ˢ theoremCHeightSlab n,
      z ∈ theoremCIntegerUpperRegion K) ∧
    (∀ n, K + 1 ≤ n → ∀ z ∈ theoremCIntegerUpperRegion (β := β) K,
      z ∉ (Set.univ : Set β) ×ˢ theoremCHeightSlab n) := by
  constructor
  · intro n hn z hz
    refine ⟨Set.mem_univ _, ?_⟩
    cases n with
    | zero =>
        have hK0 : (((-(K : ℝ) : ℝ) : WithTop ℝ)) ≤ ((0 : ℝ) : WithTop ℝ) :=
          WithTop.coe_le_coe.mpr (neg_nonpos.mpr (Nat.cast_nonneg _))
        exact hK0.trans_lt hz.2
    | succ n =>
        have hnK : n + 1 ≤ K := by omega
        have hbound : (((-(K : ℝ) : ℝ) : WithTop ℝ)) ≤
            (((-((n : ℝ) + 1) : ℝ) : WithTop ℝ)) := by
          apply WithTop.coe_le_coe.mpr
          have hcast : (n : ℝ) + 1 ≤ K := by exact_mod_cast hnK
          linarith
        exact hbound.trans_lt hz.2.1
  · intro n hn z hz hzslab
    exact (not_lt_of_ge (theoremCHeightSlab_tail_le hn hzslab.2)) hz.2

/-- The restriction of the actual global law to every integer upper region is
the explicit finite initial-superposition law on the same sample space. -/
theorem map_restrict_theoremCGlobalPointProcess_integer
    (κ : ℝ≥0) (ν : Measure β) [IsFiniteMeasure ν] (K : ℕ) :
    Measure.map (fun ξ => ξ.restrict (theoremCIntegerUpperRegion K))
      (theoremCGlobalPointProcess κ ν) =
        sigmaFinitePPPInitialLaw (theoremCIntensitySlab κ ν) (K + 1) := by
  obtain ⟨hfirst, htail⟩ := theoremCIntegerUpperRegion_slabs (β := β) K
  exact map_restrict_sigmaFinitePPPLaw (theoremCIntensitySlab κ ν)
    (fun n => Set.univ ×ˢ theoremCHeightSlab n)
    (fun n => MeasurableSet.univ.prod (measurableSet_theoremCHeightSlab n))
    (restrict_theoremCIntensitySlab_support κ ν) (K + 1)
    (measurableSet_theoremCIntegerUpperRegion K) hfirst htail

/-- The intensity of that finite marginal is exactly the pre-existing finite
upper intensity. -/
theorem sum_range_theoremCIntensitySlab_integer
    (κ : ℝ≥0) (ν : Measure β) [IsFiniteMeasure ν] (K : ℕ) :
    (∑ n ∈ Finset.range (K + 1), theoremCIntensitySlab κ ν n) =
      theoremCIntensityAbove κ ν (-(K : ℝ)) := by
  obtain ⟨hfirst, htail⟩ := theoremCIntegerUpperRegion_slabs (β := β) K
  calc
    (∑ n ∈ Finset.range (K + 1), theoremCIntensitySlab κ ν n) =
        (theoremCIntensity κ ν).restrict (theoremCIntegerUpperRegion K) := by
      rw [sum_range_intensity_eq_restrict_sum (theoremCIntensitySlab κ ν)
        (fun n => Set.univ ×ˢ theoremCHeightSlab n)
        (fun n => MeasurableSet.univ.prod (measurableSet_theoremCHeightSlab n))
        (restrict_theoremCIntensitySlab_support κ ν) (K + 1)
        (measurableSet_theoremCIntegerUpperRegion K) hfirst htail,
        measureSum_theoremCIntensitySlab]
    _ = theoremCIntensityAbove κ ν (-(K : ℝ)) := by
      symm
      exact theoremCIntensityAbove_eq_restrict κ ν (-(K : ℝ))

/-- Every integer compact marginal has the exact finite upper-intensity
Laplace functional, with no support condition on the test. -/
theorem integral_map_restrict_theoremCGlobalPointProcess_integer_exp_neg
    (κ : ℝ≥0) (ν : Measure β) [IsFiniteMeasure ν] (K : ℕ)
    {f : β × WithTop ℝ → ℝ} (hf : Measurable f) (hf0 : ∀ z, 0 ≤ f z) :
    (∫ ξ, finitePPPLaplaceIntegrand f ξ ∂
      Measure.map (fun ξ => ξ.restrict (theoremCIntegerUpperRegion K))
        (theoremCGlobalPointProcess κ ν)) =
      Real.exp (-(∫ z, 1 - Real.exp (-f z) ∂theoremCIntensityAbove κ ν (-(K : ℝ)))) := by
  rw [map_restrict_theoremCGlobalPointProcess_integer,
    integral_sigmaFinitePPPInitialLaw_exp_neg _ hf hf0,
    sum_range_theoremCIntensitySlab_integer]

/-- Every integer compact marginal also has all void probabilities, not only
rectangular ones. -/
theorem map_restrict_theoremCGlobalPointProcess_integer_real_void
    (κ : ℝ≥0) (ν : Measure β) [IsFiniteMeasure ν] (K : ℕ)
    {A : Set (β × WithTop ℝ)} (hA : MeasurableSet A) :
    (Measure.map (fun ξ => ξ.restrict (theoremCIntegerUpperRegion K))
      (theoremCGlobalPointProcess κ ν)).real {ξ : Measure _ | ξ A = 0} =
        Real.exp (-(theoremCIntensityAbove κ ν (-(K : ℝ))).real A) := by
  let V : Set (β × WithTop ℝ) := theoremCIntegerUpperRegion K
  have hV : MeasurableSet V := measurableSet_theoremCIntegerUpperRegion K
  have hevent : MeasurableSet {ξ : Measure (β × WithTop ℝ) | ξ A = 0} :=
    measurableSet_eq_fun (Measure.measurable_coe hA) measurable_const
  rw [map_measureReal_apply (measurable_measure_restrict hV) hevent]
  have hpre : (fun ξ : Measure (β × WithTop ℝ) => ξ.restrict V) ⁻¹' {ξ | ξ A = 0} =
      {ξ | ξ (A ∩ V) = 0} := by
    ext ξ
    simp only [Set.mem_preimage, Set.mem_setOf_eq, Measure.restrict_apply hA]
  rw [hpre]
  have hAV : MeasurableSet (A ∩ V) := hA.inter hV
  have hsub : A ∩ V ⊆ Set.univ ×ˢ Set.Ioi (((-(K : ℝ) : ℝ) : WithTop ℝ)) := by
    intro z hz
    exact hz.2
  rw [theoremCGlobalPointProcess_real_void_of_subset_Ioi κ ν hAV hsub]
  rw [theoremCIntensityAbove_eq_restrict κ ν (-(K : ℝ))]
  simp only [Measure.real_def, Measure.restrict_apply hA, V, theoremCIntegerUpperRegion]

end TheoremCProjectiveCompatibility

end Berw


namespace Berw

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory Set

section SigmaFiniteLocalFiniteness

variable {X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X] [Inhabited X]

lemma sigmaFinitePPPInitialConfiguration_univ_ne_top (N : ℕ)
    (ω : ℕ → (ℕ × (ℕ → X))) :
    sigmaFinitePPPInitialConfiguration N ω Set.univ ≠ ∞ := by
  simp only [sigmaFinitePPPInitialConfiguration, Measure.finsetSum_apply]
  apply ENNReal.sum_ne_top.mpr
  intro n hn
  rw [finitePPPConfiguration_apply _ _ MeasurableSet.univ]
  apply ENNReal.sum_ne_top.mpr
  intro i hi
  simp [Set.indicator]

/-- Almost-sure finiteness on every aligned compact marginal. -/
theorem ae_sigmaFinitePPPLaw_ne_top (μ : ℕ → Measure X)
    [∀ n, IsFiniteMeasure (μ n)] (U : ℕ → Set X)
    (hU : ∀ n, MeasurableSet (U n))
    (hμU : ∀ n, (μ n).restrict (U n) = μ n)
    (N : ℕ) {V : Set X} (hV : MeasurableSet V)
    (hVU : ∀ n < N, ∀ x ∈ U n, x ∈ V)
    (hVtail : ∀ n, N ≤ n → ∀ x ∈ V, x ∉ U n) :
    ∀ᵐ ξ ∂sigmaFinitePPPLaw μ, ξ V < ∞ := by
  have hfinite : MeasurableSet {ξ : Measure X | ξ V < ∞} :=
    measurableSet_lt (Measure.measurable_coe hV) measurable_const
  rw [sigmaFinitePPPLaw, ae_map_iff measurable_sigmaFinitePPPConfiguration.aemeasurable hfinite]
  filter_upwards [ae_sigmaFinitePPPBase_count_zero_or_marks_mem μ U hU hμU] with ω hω
  have heq := restrict_sigmaFinitePPPConfiguration_eq_initial U N hV hVU hVtail ω hω
  have huniv := congrArg (fun η : Measure X => η Set.univ) heq
  rw [Measure.restrict_apply_univ] at huniv
  rw [huniv]
  exact lt_top_iff_ne_top.mpr (sigmaFinitePPPInitialConfiguration_univ_ne_top N ω)

end SigmaFiniteLocalFiniteness

end Berw

namespace Berw

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory Set

section TheoremCLocalFiniteness

variable {β : Type*} [MeasurableSpace β] [MeasurableSingletonClass β] [Inhabited β]

theorem ae_theoremCGlobalPointProcess_integer_upper_ne_top
    (κ : ℝ≥0) (ν : Measure β) [IsFiniteMeasure ν] (K : ℕ) :
    ∀ᵐ ξ ∂theoremCGlobalPointProcess κ ν, ξ (theoremCIntegerUpperRegion K) < ∞ := by
  obtain ⟨hfirst, htail⟩ := theoremCIntegerUpperRegion_slabs (β := β) K
  exact ae_sigmaFinitePPPLaw_ne_top (theoremCIntensitySlab κ ν)
    (fun n => Set.univ ×ˢ theoremCHeightSlab n)
    (fun n => MeasurableSet.univ.prod (measurableSet_theoremCHeightSlab n))
    (restrict_theoremCIntensitySlab_support κ ν) (K + 1)
    (measurableSet_theoremCIntegerUpperRegion K) hfirst htail

/-- Almost-sure local finiteness on every measurable set bounded below in
height.  This is a property of the constructed global random measure itself. -/
theorem ae_theoremCGlobalPointProcess_ne_top_of_subset_Ioi
    (κ : ℝ≥0) (ν : Measure β) [IsFiniteMeasure ν]
    {A : Set (β × WithTop ℝ)} (hA : MeasurableSet A) {x : ℝ}
    (hAx : A ⊆ Set.univ ×ˢ Set.Ioi (x : WithTop ℝ)) :
    ∀ᵐ ξ ∂theoremCGlobalPointProcess κ ν, ξ A < ∞ := by
  obtain ⟨K, hK⟩ := exists_nat_ge (-x)
  have hsub : A ⊆ theoremCIntegerUpperRegion (β := β) K := by
    intro z hz
    refine ⟨Set.mem_univ _, ?_⟩
    have hKx : (((-(K : ℝ) : ℝ) : WithTop ℝ)) ≤ ((x : ℝ) : WithTop ℝ) :=
      WithTop.coe_le_coe.mpr (by linarith)
    exact hKx.trans_lt (hAx hz).2
  filter_upwards [ae_theoremCGlobalPointProcess_integer_upper_ne_top κ ν K] with ξ hξ
  exact lt_of_le_of_lt (measure_mono hsub) hξ

end TheoremCLocalFiniteness

end Berw
