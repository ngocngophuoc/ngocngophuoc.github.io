import Berw.R16SpatialPPP
import Berw.MarkedPPP
import Berw.R10Submission
import Mathlib.Probability.ProductMeasure
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Sigma-finite spatial Cox processes with one shared history

Countable independent finite Poisson configurations are summed. A scalar rate
multiplies every component, so the subsequent R16 mixture uses one full-history
path for all components. No convergence statement is assumed.
-/

namespace Berw

open scoped BigOperators ENNReal NNReal Topology unitInterval
open Filter MeasureTheory ProbabilityTheory Set

set_option autoImplicit false

/-- The counting measure obtained by superposing a countable family of counting
measure configurations. -/
noncomputable def configurationSum {X : Type*} [MeasurableSpace X]
    (ρ : ℕ → Measure X) : Measure X := Measure.sum ρ

lemma measurable_configurationSum {X : Type*} [MeasurableSpace X] :
    Measurable (@configurationSum X _) := by
  apply Measure.measurable_measure.2
  intro A hA
  simp only [configurationSum, Measure.sum_apply _ hA]
  exact Measurable.tsum fun n => (Measure.measurable_coe hA).comp (measurable_pi_apply n)

/-- The product law of independent finite Poisson configurations with common
scalar intensity multiple `r`. -/
noncomputable def independentPoissonConfigurations {X : Type*} [MeasurableSpace X]
    (r : ℝ≥0) (Λ : ℕ → FiniteMeasure X) : Measure (ℕ → Measure X) :=
  Measure.infinitePi (fun n => finitePoissonPointProcess (r • Λ n))

instance isProbabilityMeasure_independentPoissonConfigurations {X : Type*}
    [MeasurableSpace X] (r : ℝ≥0) (Λ : ℕ → FiniteMeasure X) :
    IsProbabilityMeasure (independentPoissonConfigurations r Λ) := by
  unfold independentPoissonConfigurations
  infer_instance

lemma measurable_independentPoissonConfigurations {X : Type*} [MeasurableSpace X]
    (Λ : ℕ → FiniteMeasure X) :
    Measurable (fun r : ℝ≥0 => independentPoissonConfigurations r Λ) := by
  apply Measurable.measure_of_isPiSystem_of_isProbabilityMeasure
    generateFrom_squareCylinders.symm
    (isPiSystem_squareCylinders (fun _ => MeasurableSpace.isPiSystem_measurableSet)
      (fun _ => MeasurableSet.univ))
  rintro S ⟨s, t, ht, rfl⟩
  simp only [Set.mem_univ_pi] at ht
  simp only [independentPoissonConfigurations]
  have ht' : ∀ i, MeasurableSet (t i) := fun i => ht i
  simp_rw [Measure.infinitePi_pi _ (fun i hi => ht' i)]
  apply Finset.measurable_prod
  intro i hi
  exact Measure.measurable_measure.1
    (measurable_finitePoissonPointProcess_smul (Λ i)) (t i) (ht' i)

/-- A genuine probability law on counting measures for the countable
superposition. -/
noncomputable def poissonSuperpositionLaw {X : Type*} [MeasurableSpace X]
    (r : ℝ≥0) (Λ : ℕ → FiniteMeasure X) : Measure (Measure X) :=
  (independentPoissonConfigurations r Λ).map configurationSum

instance isProbabilityMeasure_poissonSuperpositionLaw {X : Type*}
    [MeasurableSpace X] (r : ℝ≥0) (Λ : ℕ → FiniteMeasure X) :
    IsProbabilityMeasure (poissonSuperpositionLaw r Λ) := by
  unfold poissonSuperpositionLaw
  exact Measure.isProbabilityMeasure_map measurable_configurationSum.aemeasurable

lemma measurable_poissonSuperpositionLaw {X : Type*} [MeasurableSpace X]
    (Λ : ℕ → FiniteMeasure X) :
    Measurable (fun r : ℝ≥0 => poissonSuperpositionLaw r Λ) := by
  unfold poissonSuperpositionLaw
  exact (Measure.measurable_map configurationSum measurable_configurationSum).comp
    (measurable_independentPoissonConfigurations Λ)

/-- The common-scalar-rate sigma-finite PPP kernel. -/
noncomputable def poissonSuperpositionKernel {X : Type*} [MeasurableSpace X]
    (Λ : ℕ → FiniteMeasure X) : Kernel ℝ≥0 (Measure X) where
  toFun r := poissonSuperpositionLaw r Λ
  measurable' := measurable_poissonSuperpositionLaw Λ

instance isMarkovKernel_poissonSuperpositionKernel {X : Type*}
    [MeasurableSpace X] (Λ : ℕ → FiniteMeasure X) :
    IsMarkovKernel (poissonSuperpositionKernel Λ) where
  isProbabilityMeasure r := by
    change IsProbabilityMeasure (poissonSuperpositionLaw r Λ)
    infer_instance

@[simp] lemma poissonSuperpositionKernel_apply {X : Type*} [MeasurableSpace X]
    (Λ : ℕ → FiniteMeasure X) (r : ℝ≥0) :
    poissonSuperpositionKernel Λ r = poissonSuperpositionLaw r Λ := rfl

lemma configurationSum_mem_voidEvent {X : Type*} [MeasurableSpace X]
    (ρ : ℕ → Measure X) {A : Set X} (hA : MeasurableSet A) :
    configurationSum ρ ∈ voidEvent A ↔ ∀ n, ρ n ∈ voidEvent A := by
  simp only [voidEvent, Set.mem_ofPred_eq, configurationSum, Measure.sum_apply _ hA,
    ENNReal.tsum_eq_zero]

lemma configurationSum_preimage_voidEvent {X : Type*} [MeasurableSpace X]
    {A : Set X} (hA : MeasurableSet A) :
    configurationSum ⁻¹' voidEvent A = Set.univ.pi (fun _ : ℕ => voidEvent A) := by
  ext ρ
  simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_const]
  exact configurationSum_mem_voidEvent ρ hA

/-- Exact void law of the superposition, before evaluating a finite-mass sum. -/
theorem poissonSuperpositionLaw_voidEvent {X : Type*} [MeasurableSpace X]
    (r : ℝ≥0) (Λ : ℕ → FiniteMeasure X) {A : Set X} (hA : MeasurableSet A) :
    poissonSuperpositionLaw r Λ (voidEvent A) = ∏' n,
      ENNReal.ofReal (Real.exp (-((r : ℝ) * ((Λ n : Measure X).real A)))) := by
  rw [poissonSuperpositionLaw, Measure.map_apply measurable_configurationSum
    (measurableSet_voidEvent hA), configurationSum_preimage_voidEvent hA]
  rw [independentPoissonConfigurations, Measure.infinitePi_pi_univ _
    (fun _ => measurableSet_voidEvent hA)]
  congr 1
  funext n
  rw [finitePoissonPointProcess_voidEvent _ hA, real_smul_finiteMeasure]

/-- Exponentiation turns a convergent sum into an ENNReal infinite product. -/
lemma hasProd_ofReal_exp_neg_of_hasSum {a : ℕ → ℝ} {b : ℝ} (h : HasSum a b) :
    HasProd (fun n => ENNReal.ofReal (Real.exp (-a n)))
      (ENNReal.ofReal (Real.exp (-b))) := by
  have hp : HasProd (fun n => Real.exp (-a n)) (Real.exp (-b)) := by
    simpa only [Function.comp_def] using h.neg.rexp
  have ht := (ENNReal.continuous_ofReal.tendsto (Real.exp (-b))).comp hp
  simp only [Function.comp_def] at ht
  have heq : (fun s : Finset ℕ => ENNReal.ofReal (∏ n ∈ s, Real.exp (-a n))) =
      (fun s : Finset ℕ => ∏ n ∈ s, ENNReal.ofReal (Real.exp (-a n))) := by
    funext s
    exact ENNReal.ofReal_prod_of_nonneg (fun i _ => (Real.exp_pos _).le)
  rw [heq] at ht
  exact ht

/-- Void probabilities on a region of finite total intensity. -/
theorem poissonSuperpositionLaw_voidEvent_of_hasSum {X : Type*} [MeasurableSpace X]
    (r : ℝ≥0) (Λ : ℕ → FiniteMeasure X) {A : Set X} (hA : MeasurableSet A)
    {b : ℝ} (hb : HasSum (fun n => (r : ℝ) * ((Λ n : Measure X).real A)) b) :
    poissonSuperpositionLaw r Λ (voidEvent A) =
      ENNReal.ofReal (Real.exp (-b)) := by
  rw [poissonSuperpositionLaw_voidEvent r Λ hA]
  exact (hasProd_ofReal_exp_neg_of_hasSum hb).tprod_eq

end Berw


namespace Berw

open scoped BigOperators ENNReal NNReal Topology unitInterval
open Filter MeasureTheory ProbabilityTheory Set

set_option autoImplicit false

/-- The canonical finite components of an s-finite measure. -/
noncomputable def sFiniteComponent {X : Type*} [MeasurableSpace X]
    (Λ : Measure X) [SFinite Λ] (n : ℕ) : FiniteMeasure X :=
  ⟨sfiniteSeq Λ n, inferInstance⟩

@[simp] lemma coe_sFiniteComponent {X : Type*} [MeasurableSpace X]
    (Λ : Measure X) [SFinite Λ] (n : ℕ) :
    ((sFiniteComponent Λ n : FiniteMeasure X) : Measure X) = sfiniteSeq Λ n := rfl

lemma sum_coe_sFiniteComponent {X : Type*} [MeasurableSpace X]
    (Λ : Measure X) [SFinite Λ] :
    Measure.sum (fun n => ((sFiniteComponent Λ n : FiniteMeasure X) : Measure X)) = Λ := by
  exact sum_sfiniteSeq Λ

lemma hasSum_real_component {X : Type*} [MeasurableSpace X]
    (Λ : Measure X) [SFinite Λ] {A : Set X} (hA : MeasurableSet A)
    (hfin : Λ A ≠ ∞) :
    HasSum (fun n => ((sFiniteComponent Λ n : FiniteMeasure X) : Measure X).real A)
      (Λ.real A) := by
  have hsum : ∑' n, (sfiniteSeq Λ n) A = Λ A := by
    rw [← Measure.sum_apply _ hA, sum_sfiniteSeq]
  have htop : ∑' n, (sfiniteSeq Λ n) A ≠ ∞ := by rw [hsum]; exact hfin
  have hreal : (∑' n, ((sfiniteSeq Λ n) A).toReal) = Λ.real A := by
    rw [Measure.real_def, ← hsum, ENNReal.tsum_toReal_eq]
    exact fun n => measure_ne_top _ _
  rw [← hreal]
  exact ENNReal.hasSum_toReal htop

/-- A common-scalar PPP law attached directly to an s-finite intensity. -/
noncomputable def sigmaFinitePoissonLaw {X : Type*} [MeasurableSpace X]
    (r : ℝ≥0) (Λ : Measure X) [SFinite Λ] : Measure (Measure X) :=
  poissonSuperpositionLaw r (sFiniteComponent Λ)

instance isProbabilityMeasure_sigmaFinitePoissonLaw {X : Type*} [MeasurableSpace X]
    (r : ℝ≥0) (Λ : Measure X) [SFinite Λ] :
    IsProbabilityMeasure (sigmaFinitePoissonLaw r Λ) := by
  unfold sigmaFinitePoissonLaw
  infer_instance

lemma measurable_sigmaFinitePoissonLaw {X : Type*} [MeasurableSpace X]
    (Λ : Measure X) [SFinite Λ] :
    Measurable (fun r : ℝ≥0 => sigmaFinitePoissonLaw r Λ) := by
  exact measurable_poissonSuperpositionLaw (sFiniteComponent Λ)

/-- The exact conditional void formula on every region of finite intensity. -/
theorem sigmaFinitePoissonLaw_voidEvent {X : Type*} [MeasurableSpace X]
    (r : ℝ≥0) (Λ : Measure X) [SFinite Λ] {A : Set X} (hA : MeasurableSet A)
    (hfin : Λ A ≠ ∞) :
    sigmaFinitePoissonLaw r Λ (voidEvent A) =
      ENNReal.ofReal (Real.exp (-((r : ℝ) * Λ.real A))) := by
  apply poissonSuperpositionLaw_voidEvent_of_hasSum r _ hA
  simpa only [coe_sFiniteComponent] using
    (hasSum_real_component Λ hA hfin).mul_left (r : ℝ)

/-- Real-valued finite-mass void formula. -/
theorem sigmaFinitePoissonLaw_real_voidEvent {X : Type*} [MeasurableSpace X]
    (r : ℝ≥0) (Λ : Measure X) [SFinite Λ] {A : Set X} (hA : MeasurableSet A)
    (hfin : Λ A ≠ ∞) :
    (sigmaFinitePoissonLaw r Λ).real (voidEvent A) =
      Real.exp (-((r : ℝ) * Λ.real A)) := by
  rw [Measure.real_def, sigmaFinitePoissonLaw_voidEvent r Λ hA hfin,
    ENNReal.toReal_ofReal (Real.exp_pos _).le]

/-- A sigma-finite Poisson kernel in one scalar intensity multiple. -/
noncomputable def sigmaFinitePoissonKernel {X : Type*} [MeasurableSpace X]
    (Λ : Measure X) [SFinite Λ] : Kernel ℝ≥0 (Measure X) where
  toFun r := sigmaFinitePoissonLaw r Λ
  measurable' := measurable_sigmaFinitePoissonLaw Λ

instance isMarkovKernel_sigmaFinitePoissonKernel {X : Type*} [MeasurableSpace X]
    (Λ : Measure X) [SFinite Λ] : IsMarkovKernel (sigmaFinitePoissonKernel Λ) where
  isProbabilityMeasure r := by
    change IsProbabilityMeasure (sigmaFinitePoissonLaw r Λ)
    infer_instance

@[simp] lemma sigmaFinitePoissonKernel_apply {X : Type*} [MeasurableSpace X]
    (Λ : Measure X) [SFinite Λ] (r : ℝ≥0) :
    sigmaFinitePoissonKernel Λ r = sigmaFinitePoissonLaw r Λ := rfl

end Berw


namespace Berw

open scoped BigOperators ENNReal NNReal Topology unitInterval
open Filter MeasureTheory ProbabilityTheory Set

set_option autoImplicit false

/-- The normalized R16 positional law times the real exponential height
measure. The random total rate is supplied separately by the full history. -/
noncomputable def r16BaseIntensity {p : I} (hp : 0 < (p : ℝ)) (lambda : ℝ) :
    Measure (I × WithTop ℝ) :=
  (coxPositionLaw p hp lambda : Measure I).prod theoremCHeightMeasure

instance sFinite_r16BaseIntensity {p : I} (hp : 0 < (p : ℝ)) (lambda : ℝ) :
    SFinite (r16BaseIntensity hp lambda) := by
  unfold r16BaseIntensity
  infer_instance

@[simp] lemma r16BaseIntensity_univ_Ioi {p : I} (hp : 0 < (p : ℝ))
    (lambda x : ℝ) :
    r16BaseIntensity hp lambda (Set.univ ×ˢ Set.Ioi (x : WithTop ℝ)) =
      ENNReal.ofReal (Real.exp (-x)) := by
  simp [r16BaseIntensity, Measure.prod_prod]

@[simp] lemma r16BaseIntensity_univ_top {p : I} (hp : 0 < (p : ℝ))
    (lambda : ℝ) :
    r16BaseIntensity hp lambda (Set.univ ×ˢ ({⊤} : Set (WithTop ℝ))) = 0 := by
  simp [r16BaseIntensity, Measure.prod_prod]

lemma r16BaseIntensity_real_univ_Ioi {p : I} (hp : 0 < (p : ℝ))
    (lambda x : ℝ) :
    (r16BaseIntensity hp lambda).real (Set.univ ×ˢ Set.Ioi (x : WithTop ℝ)) =
      Real.exp (-x) := by
  rw [Measure.real_def, r16BaseIntensity_univ_Ioi,
    ENNReal.toReal_ofReal (Real.exp_pos _).le]

/-- Conditional global R16 spatial Poisson law. Every finite component uses
`coxCountRate p q 0 ω`; hence all components have the same history `ω`. -/
noncomputable def r16GlobalCoxKernel {p : I} (hp : 0 < (p : ℝ))
    (q lambda : ℝ) : Kernel FullPath (Measure (I × WithTop ℝ)) :=
  Kernel.comap (sigmaFinitePoissonKernel (r16BaseIntensity hp lambda))
    (coxCountRate p q 0) (measurable_coxCountRate p q 0)

instance isMarkovKernel_r16GlobalCoxKernel {p : I} (hp : 0 < (p : ℝ))
    (q lambda : ℝ) : IsMarkovKernel (r16GlobalCoxKernel hp q lambda) := by
  unfold r16GlobalCoxKernel
  infer_instance

@[simp] lemma r16GlobalCoxKernel_apply {p : I} (hp : 0 < (p : ℝ))
    (q lambda : ℝ) (ω : FullPath) :
    r16GlobalCoxKernel hp q lambda ω =
      sigmaFinitePoissonLaw (coxCountRate p q 0 ω) (r16BaseIntensity hp lambda) := rfl

/-- The unconditional global R16 Cox law: one full-history path is sampled,
then its single rate drives every component of the spatial superposition. -/
noncomputable def r16GlobalCoxPointLaw {p : I} (hp : 0 < (p : ℝ))
    (q lambda : ℝ) : Measure (Measure (I × WithTop ℝ)) :=
  (fullMeasure p).bind (r16GlobalCoxKernel hp q lambda)

instance isProbabilityMeasure_r16GlobalCoxPointLaw {p : I}
    (hp : 0 < (p : ℝ)) (q lambda : ℝ) :
    IsProbabilityMeasure (r16GlobalCoxPointLaw hp q lambda) := by
  unfold r16GlobalCoxPointLaw
  apply isProbabilityMeasure_bind (r16GlobalCoxKernel hp q lambda).aemeasurable
  filter_upwards with ω
  infer_instance

theorem r16GlobalCoxKernel_voidEvent {p : I} (hp : 0 < (p : ℝ))
    (q lambda : ℝ) (ω : FullPath) {A : Set (I × WithTop ℝ)}
    (hA : MeasurableSet A) (hfin : r16BaseIntensity hp lambda A ≠ ∞) :
    r16GlobalCoxKernel hp q lambda ω (voidEvent A) =
      ENNReal.ofReal (Real.exp (-((coxCountRate p q 0 ω : ℝ) *
        (r16BaseIntensity hp lambda).real A))) := by
  exact sigmaFinitePoissonLaw_voidEvent _ _ hA hfin

/-- Exact mixed void probability on every region of finite base intensity. -/
theorem r16GlobalCoxPointLaw_voidEvent {p : I} (hp : 0 < (p : ℝ))
    (q lambda : ℝ) {A : Set (I × WithTop ℝ)} (hA : MeasurableSet A)
    (hfin : r16BaseIntensity hp lambda A ≠ ∞) :
    r16GlobalCoxPointLaw hp q lambda (voidEvent A) = ∫⁻ ω,
      ENNReal.ofReal (Real.exp (-((coxCountRate p q 0 ω : ℝ) *
        (r16BaseIntensity hp lambda).real A))) ∂fullMeasure p := by
  rw [r16GlobalCoxPointLaw, Measure.bind_apply (measurableSet_voidEvent hA)
    (r16GlobalCoxKernel hp q lambda).aemeasurable]
  apply lintegral_congr
  intro ω
  exact r16GlobalCoxKernel_voidEvent hp q lambda ω hA hfin

/-- Real-integral form of the global finite-mass Cox void formula. -/
theorem r16GlobalCoxPointLaw_real_voidEvent {p : I} (hp : 0 < (p : ℝ))
    (q lambda : ℝ) {A : Set (I × WithTop ℝ)} (hA : MeasurableSet A)
    (hfin : r16BaseIntensity hp lambda A ≠ ∞) :
    (r16GlobalCoxPointLaw hp q lambda).real (voidEvent A) = ∫ ω,
      Real.exp (-((coxCountRate p q 0 ω : ℝ) *
        (r16BaseIntensity hp lambda).real A)) ∂fullMeasure p := by
  rw [Measure.real_def, r16GlobalCoxPointLaw_voidEvent hp q lambda hA hfin]
  have hr := measurable_coxCountRate p q 0
  have hmeas : AEStronglyMeasurable (fun ω =>
      Real.exp (-((coxCountRate p q 0 ω : ℝ) *
        (r16BaseIntensity hp lambda).real A))) (fullMeasure p) := by
    fun_prop
  have hnon : 0 ≤ᵐ[fullMeasure p] (fun ω =>
      Real.exp (-((coxCountRate p q 0 ω : ℝ) *
        (r16BaseIntensity hp lambda).real A))) :=
    Eventually.of_forall (fun ω => (Real.exp_pos _).le)
  exact (integral_eq_lintegral_of_nonneg_ae hnon hmeas).symm

/-- Every upper spatial rectangle has the exact scalar R16 Cox vacancy. -/
theorem r16GlobalCoxPointLaw_real_rectangle_void {p : I}
    (hp₀ : 0 < (p : ℝ)) (hp₁ : (p : ℝ) < 1) {q : ℝ} (hq : 0 ≤ q)
    (lambda x : ℝ) :
    (r16GlobalCoxPointLaw hp₀ q lambda).real
      (voidEvent (Set.univ ×ˢ Set.Ioi (x : WithTop ℝ))) =
      coxVoidProbability p q x := by
  have hA : MeasurableSet ((Set.univ : Set I) ×ˢ Set.Ioi (x : WithTop ℝ)) :=
    MeasurableSet.univ.prod measurableSet_Ioi
  have hfin : r16BaseIntensity hp₀ lambda
      (Set.univ ×ˢ Set.Ioi (x : WithTop ℝ)) ≠ ∞ := by simp
  rw [r16GlobalCoxPointLaw_real_voidEvent hp₀ q lambda hA hfin]
  unfold coxVoidProbability
  apply integral_congr_ae
  filter_upwards [ae_coe_coxCountRate hp₀ hp₁ hq 0] with ω hω
  rw [r16BaseIntensity_real_univ_Ioi, hω]
  simp only [neg_zero, Real.exp_zero, mul_one]

/-- The constructed global spatial Cox process has no point at `+∞`. -/
theorem ae_r16GlobalCoxPointLaw_top_void {p : I} (hp : 0 < (p : ℝ))
    (q lambda : ℝ) :
    ∀ᵐ ξ ∂r16GlobalCoxPointLaw hp q lambda,
      ξ (Set.univ ×ˢ ({⊤} : Set (WithTop ℝ))) = 0 := by
  let A : Set (I × WithTop ℝ) := Set.univ ×ˢ ({⊤} : Set (WithTop ℝ))
  have hA : MeasurableSet A := MeasurableSet.univ.prod (measurableSet_singleton ⊤)
  have hfin : r16BaseIntensity hp lambda A ≠ ∞ := by simp [A]
  have hreal := r16GlobalCoxPointLaw_real_voidEvent hp q lambda hA hfin
  have hzero : (r16BaseIntensity hp lambda).real A = 0 := by simp [A, Measure.real_def]
  simp [hzero] at hreal
  have hevent : MeasurableSet {ξ : Measure (I × WithTop ℝ) | ξ A = 0} :=
    measurableSet_eq_fun (Measure.measurable_coe hA) measurable_const
  change (r16GlobalCoxPointLaw hp q lambda).real {ξ : Measure _ | ξ A = 0} = 1 at hreal
  have hone : (r16GlobalCoxPointLaw hp q lambda) {ξ : Measure _ | ξ A = 0} = 1 := by
    rw [Measure.real_def] at hreal
    exact (ENNReal.toReal_eq_one_iff _).mp hreal
  exact (mem_ae_iff_prob_eq_one hevent).mpr hone

end Berw


namespace Berw

open scoped BigOperators ENNReal NNReal Topology unitInterval
open Filter MeasureTheory ProbabilityTheory Set

set_option autoImplicit false

/-- If the nonnegative component masses have divergent sum, the independent
superposition is almost surely non-void. -/
theorem poissonSuperpositionLaw_voidEvent_eq_zero_of_not_summable
    {X : Type*} [MeasurableSpace X] (r : ℝ≥0) (Λ : ℕ → FiniteMeasure X)
    {A : Set X} (hA : MeasurableSet A)
    (hdiv : ¬ Summable (fun n => (r : ℝ) * ((Λ n : Measure X).real A))) :
    poissonSuperpositionLaw r Λ (voidEvent A) = 0 := by
  let a : ℕ → ℝ := fun n => (r : ℝ) * ((Λ n : Measure X).real A)
  have ha : ∀ n, 0 ≤ a n := fun n => mul_nonneg (NNReal.coe_nonneg _) (measureReal_nonneg)
  have hsum : Tendsto (fun N : ℕ => ∑ n ∈ Finset.range N, a n) atTop atTop :=
    (not_summable_iff_tendsto_nat_atTop_of_nonneg ha).mp hdiv
  have hreal : Tendsto (fun N : ℕ => Real.exp (-∑ n ∈ Finset.range N, a n))
      atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hsum)
  have hlim : Tendsto (fun N : ℕ =>
      ∏ n ∈ Finset.range N, ENNReal.ofReal (Real.exp (-a n))) atTop (𝓝 0) := by
    have hof := (ENNReal.continuous_ofReal.tendsto (0 : ℝ)).comp hreal
    simp only [ENNReal.ofReal_zero] at hof
    apply hof.congr'
    filter_upwards with N
    simp only [Function.comp_apply]
    rw [← ENNReal.ofReal_prod_of_nonneg (fun i _ => (Real.exp_pos _).le),
      ← Real.exp_sum, Finset.sum_neg_distrib]
  have hbound : ∀ N : ℕ, poissonSuperpositionLaw r Λ (voidEvent A) ≤
      ∏ n ∈ Finset.range N, ENNReal.ofReal (Real.exp (-a n)) := by
    intro N
    rw [poissonSuperpositionLaw_voidEvent r Λ hA,
      ENNReal.tprod_eq_iInf_prod]
    · exact iInf_le _ (Finset.range N)
    · intro n
      apply ENNReal.ofReal_le_one.mpr
      exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (ha n))
  exact nonpos_iff_eq_zero.mp (ge_of_tendsto hlim (Eventually.of_forall hbound))

end Berw



namespace Berw

open scoped BigOperators ENNReal NNReal Topology unitInterval
open Filter MeasureTheory ProbabilityTheory Set

set_option autoImplicit false

lemma summable_real_sFiniteComponent_iff {X : Type*} [MeasurableSpace X]
    (Λ : Measure X) [SFinite Λ] {A : Set X} (hA : MeasurableSet A) :
    Summable (fun n => ((sFiniteComponent Λ n : FiniteMeasure X) : Measure X).real A) ↔
      Λ A ≠ ∞ := by
  constructor
  · intro hs
    have hc : Summable (fun n => (((sfiniteSeq Λ n) A).toNNReal : ℝ)) := by
      simpa only [coe_sFiniteComponent, Measure.real_def, ENNReal.toReal] using hs
    have hne : ∑' n, (((sfiniteSeq Λ n) A).toNNReal : ℝ≥0∞) ≠ ∞ :=
      ENNReal.tsum_coe_ne_top_iff_summable_coe.mpr hc
    have heq : (∑' n, (((sfiniteSeq Λ n) A).toNNReal : ℝ≥0∞)) =
        ∑' n, (sfiniteSeq Λ n) A := by
      apply tsum_congr
      intro n
      exact ENNReal.coe_toNNReal (measure_ne_top _ _)
    rw [heq] at hne
    have hsum : ∑' n, (sfiniteSeq Λ n) A = Λ A := by
      rw [← Measure.sum_apply _ hA, sum_sfiniteSeq]
    exact fun htop => hne (hsum.trans htop)
  · intro hfin
    exact (hasSum_real_component Λ hA hfin).summable

/-- At positive scalar rate, an infinite-mass measurable region is void with
probability zero under the constructed sigma-finite Poisson law. -/
theorem sigmaFinitePoissonLaw_voidEvent_of_infinite {X : Type*} [MeasurableSpace X]
    (r : ℝ≥0) (Λ : Measure X) [SFinite Λ] {A : Set X} (hA : MeasurableSet A)
    (hr : r ≠ 0) (hinf : Λ A = ∞) :
    sigmaFinitePoissonLaw r Λ (voidEvent A) = 0 := by
  unfold sigmaFinitePoissonLaw
  apply poissonSuperpositionLaw_voidEvent_eq_zero_of_not_summable r _ hA
  intro hs
  have hrR : (r : ℝ) ≠ 0 := by exact_mod_cast hr
  have hscomp := (summable_mul_left_iff hrR).mp hs
  exact (summable_real_sFiniteComponent_iff Λ hA).mp hscomp hinf

/-- The full exponential height measure is infinite on the real line. -/
theorem theoremCHeightMeasure_univ : theoremCHeightMeasure Set.univ = ∞ := by
  by_contra hfin
  let L : ℝ := -(Real.log ((theoremCHeightMeasure Set.univ).toReal + 1))
  have hmono : theoremCHeightMeasure (Set.Ioi (L : WithTop ℝ)) ≤
      theoremCHeightMeasure Set.univ := measure_mono (Set.subset_univ _)
  have hle := ENNReal.toReal_mono hfin hmono
  rw [theoremCHeightMeasure_Ioi, ENNReal.toReal_ofReal (Real.exp_pos _).le] at hle
  have hpos : 0 < (theoremCHeightMeasure Set.univ).toReal + 1 := by positivity
  have hexp : Real.exp (-L) = (theoremCHeightMeasure Set.univ).toReal + 1 := by
    rw [show -L = Real.log ((theoremCHeightMeasure Set.univ).toReal + 1) by simp [L],
      Real.exp_log hpos]
  rw [hexp] at hle
  linarith

@[simp] lemma r16BaseIntensity_univ {p : I} (hp : 0 < (p : ℝ)) (lambda : ℝ) :
    r16BaseIntensity hp lambda Set.univ = ∞ := by
  rw [show (Set.univ : Set (I × WithTop ℝ)) =
    (Set.univ : Set I) ×ˢ (Set.univ : Set (WithTop ℝ)) from Set.univ_prod_univ.symm]
  rw [r16BaseIntensity, Measure.prod_prod]
  simp [theoremCHeightMeasure_univ]

lemma ae_coxCountRate_ne_zero {p : I} (hp₀ : 0 < (p : ℝ)) (hp₁ : (p : ℝ) < 1)
    {q : ℝ} (hq : 0 < q) :
    ∀ᵐ ω ∂fullMeasure p, coxCountRate p q 0 ω ≠ 0 := by
  filter_upwards [ae_fullLimit_pos hp₀ hp₁] with ω hZ
  apply ne_of_gt
  apply Real.toNNReal_pos.mpr
  simp only [neg_zero, Real.exp_zero, mul_one]
  exact mul_pos hq hZ

/-- Conditionally on almost every full-history path, the global spatial process
has at least one point somewhere: its whole-space void probability is zero. -/
theorem ae_r16GlobalCoxKernel_void_univ {p : I} (hp₀ : 0 < (p : ℝ))
    (hp₁ : (p : ℝ) < 1) {q : ℝ} (hq : 0 < q) (lambda : ℝ) :
    ∀ᵐ ω ∂fullMeasure p,
      r16GlobalCoxKernel hp₀ q lambda ω (voidEvent Set.univ) = 0 := by
  filter_upwards [ae_coxCountRate_ne_zero hp₀ hp₁ hq] with ω hr
  exact sigmaFinitePoissonLaw_voidEvent_of_infinite _ _ MeasurableSet.univ hr
    (r16BaseIntensity_univ hp₀ lambda)

/-- The unconditional global R16 Cox law has zero whole-space vacancy whenever
its positive source intensity constant is positive. -/
theorem r16GlobalCoxPointLaw_void_univ {p : I} (hp₀ : 0 < (p : ℝ))
    (hp₁ : (p : ℝ) < 1) {q : ℝ} (hq : 0 < q) (lambda : ℝ) :
    r16GlobalCoxPointLaw hp₀ q lambda (voidEvent Set.univ) = 0 := by
  rw [r16GlobalCoxPointLaw, Measure.bind_apply (measurableSet_voidEvent MeasurableSet.univ)
    (r16GlobalCoxKernel hp₀ q lambda).aemeasurable]
  rw [← lintegral_zero]
  apply lintegral_congr_ae
  filter_upwards [ae_r16GlobalCoxKernel_void_univ hp₀ hp₁ hq lambda] with ω hω
  exact hω

theorem r16GlobalCoxPointLaw_real_void_univ {p : I} (hp₀ : 0 < (p : ℝ))
    (hp₁ : (p : ℝ) < 1) {q : ℝ} (hq : 0 < q) (lambda : ℝ) :
    (r16GlobalCoxPointLaw hp₀ q lambda).real (voidEvent Set.univ) = 0 := by
  rw [Measure.real_def, r16GlobalCoxPointLaw_void_univ hp₀ hp₁ hq lambda]
  simp

end Berw


namespace Berw

open scoped BigOperators ENNReal NNReal Topology unitInterval
open Filter MeasureTheory ProbabilityTheory Set

set_option autoImplicit false

/-- The source constant `C_p = κ β_p`. -/
noncomputable def r16Cp (p : I) (hp : 0 < (p : ℝ)) (lambda : ℝ) : ℝ :=
  kappa (p : ℝ) lambda * profileBeta p hp lambda

lemma r16Cp_pos {p : I} (hp₀ : 0 < (p : ℝ)) (hp₁ : (p : ℝ) < 1)
    {lambda : ℝ} (hlambda : 0 < lambda) : 0 < r16Cp p hp₀ lambda := by
  exact mul_pos (R10.kappa_pos_of_root hp₀ hp₁ hlambda)
    (profileBeta_pos hp₀ hlambda)

lemma coxPositionProfile_mass_eq_toNNReal_beta {p : I} (hp : 0 < (p : ℝ))
    {lambda : ℝ} (hlambda : 0 < lambda) :
    (coxPositionProfile p hp lambda).mass = Real.toNNReal (profileBeta p hp lambda) := by
  apply NNReal.eq
  rw [Real.coe_toNNReal _ (profileBeta_pos hp hlambda).le]
  exact weightedProfile_base_mass_real hp lambda

/-- The total positional mass is not discarded: multiplying the normalized
position law by `β_p` recovers exactly the source's unnormalized profile. -/
lemma beta_smul_coxPositionLaw {p : I} (hp : 0 < (p : ℝ))
    {lambda : ℝ} (hlambda : 0 < lambda) :
    (Real.toNNReal (profileBeta p hp lambda) : ℝ≥0) •
        (coxPositionLaw p hp lambda : Measure I) =
      (coxPositionProfile p hp lambda : Measure I) := by
  let μ := coxPositionProfile p hp lambda
  have h := congrArg (fun ν : FiniteMeasure I => (ν : Measure I))
    μ.self_eq_mass_smul_normalize
  rw [FiniteMeasure.toMeasure_smul] at h
  rw [← coxPositionProfile_mass_eq_toNNReal_beta hp hlambda]
  exact h.symm

/-- Exact manuscript normalization of the random intensity used by the global
R16 Cox construction. On the left is the normalized positional law with rate
`C_p Z_p`; on the right is the unnormalized source profile with rate `κ Z_p`. -/
theorem ae_r16_conditional_intensity_identity {p : I} (hp₀ : 0 < (p : ℝ))
    (hp₁ : (p : ℝ) < 1) {lambda : ℝ} (hlambda : 0 < lambda) :
    ∀ᵐ ω ∂fullMeasure p,
      (coxCountRate p (r16Cp p hp₀ lambda) 0 ω : ℝ≥0) •
          r16BaseIntensity hp₀ lambda =
        (Real.toNNReal (kappa (p : ℝ) lambda * fullLimit p ω) : ℝ≥0) •
          (coxPositionProfile p hp₀ lambda : Measure I).prod theoremCHeightMeasure := by
  have hκ : 0 < kappa (p : ℝ) lambda := R10.kappa_pos_of_root hp₀ hp₁ hlambda
  have hβ : 0 < profileBeta p hp₀ lambda := profileBeta_pos hp₀ hlambda
  have hC : 0 ≤ r16Cp p hp₀ lambda := (r16Cp_pos hp₀ hp₁ hlambda).le
  filter_upwards [fullLimit_nonneg_ae hp₀ hp₁,
    ae_coe_coxCountRate hp₀ hp₁ hC 0] with ω hZ hω
  let a : ℝ≥0 := Real.toNNReal (kappa (p : ℝ) lambda * fullLimit p ω)
  let b : ℝ≥0 := Real.toNNReal (profileBeta p hp₀ lambda)
  have hκZ : 0 ≤ kappa (p : ℝ) lambda * fullLimit p ω := mul_nonneg hκ.le hZ
  have hrate : coxCountRate p (r16Cp p hp₀ lambda) 0 ω = a * b := by
    apply NNReal.eq
    rw [NNReal.coe_mul, Real.coe_toNNReal _ hκZ, Real.coe_toNNReal _ hβ.le, hω]
    simp only [neg_zero, Real.exp_zero, mul_one, r16Cp]
    ring
  calc
    (coxCountRate p (r16Cp p hp₀ lambda) 0 ω : ℝ≥0) •
        r16BaseIntensity hp₀ lambda = (a * b) • r16BaseIntensity hp₀ lambda := by
          rw [hrate]
    _ = a • (b • r16BaseIntensity hp₀ lambda) := by rw [mul_smul]
    _ = a • ((b • (coxPositionLaw p hp₀ lambda : Measure I)).prod
        theoremCHeightMeasure) := by
      rw [Measure.prod_smul_left]
      rfl
    _ = a • (coxPositionProfile p hp₀ lambda : Measure I).prod
        theoremCHeightMeasure := by
      rw [show b • (coxPositionLaw p hp₀ lambda : Measure I) =
        (coxPositionProfile p hp₀ lambda : Measure I) from
          beta_smul_coxPositionLaw hp₀ hlambda]

end Berw


namespace Berw

open scoped BigOperators ENNReal NNReal Topology unitInterval
open Filter MeasureTheory ProbabilityTheory Set

set_option autoImplicit false

/-- Every compact subset of the marked space has a finite real lower-height
bound (the empty/bottom case is handled by a lower bound at `+∞`). -/
lemma exists_upper_rectangle_of_isCompact {K : Set (I × WithTop ℝ)}
    (hK : IsCompact K) :
    ∃ L : ℝ, K ⊆ (Set.univ : Set I) ×ˢ Set.Ioi (L : WithTop ℝ) := by
  obtain ⟨a, ha⟩ := (hK.image continuous_snd).bddBelow
  induction a using WithTop.recTopCoe with
  | top =>
      refine ⟨0, ?_⟩
      rintro ⟨s, x⟩ hz
      have htop : (⊤ : WithTop ℝ) ≤ x := ha ⟨(s, x), hz, rfl⟩
      have hx : x = ⊤ := top_unique htop
      simp [hx]
  | coe a =>
      refine ⟨a - 1, ?_⟩
      rintro ⟨s, x⟩ hz
      have hax : (a : WithTop ℝ) ≤ x := ha ⟨(s, x), hz, rfl⟩
      refine ⟨Set.mem_univ _, lt_of_lt_of_le ?_ hax⟩
      exact WithTop.coe_lt_coe.mpr (by linarith)

lemma r16BaseIntensity_ne_top_of_subset_upper {p : I} (hp : 0 < (p : ℝ))
    (lambda : ℝ) {A : Set (I × WithTop ℝ)} {L : ℝ}
    (hsub : A ⊆ (Set.univ : Set I) ×ˢ Set.Ioi (L : WithTop ℝ)) :
    r16BaseIntensity hp lambda A ≠ ∞ := by
  apply ne_of_lt
  calc
    r16BaseIntensity hp lambda A ≤ r16BaseIntensity hp lambda
      ((Set.univ : Set I) ×ˢ Set.Ioi (L : WithTop ℝ)) := measure_mono hsub
    _ < ∞ := by simp

/-- Exact mixed void probability on every compact measurable region. The
compactness itself supplies the finite-intensity bound. -/
theorem r16GlobalCoxPointLaw_real_voidEvent_isCompact {p : I}
    (hp : 0 < (p : ℝ)) (q lambda : ℝ) {K : Set (I × WithTop ℝ)}
    (hK : IsCompact K) (hKmeas : MeasurableSet K) :
    (r16GlobalCoxPointLaw hp q lambda).real (voidEvent K) = ∫ ω,
      Real.exp (-((coxCountRate p q 0 ω : ℝ) *
        (r16BaseIntensity hp lambda).real K)) ∂fullMeasure p := by
  obtain ⟨L, hL⟩ := exists_upper_rectangle_of_isCompact hK
  exact r16GlobalCoxPointLaw_real_voidEvent hp q lambda hKmeas
    (r16BaseIntensity_ne_top_of_subset_upper hp lambda hL)

end Berw


#print axioms Berw.poissonSuperpositionKernel
#print axioms Berw.poissonSuperpositionLaw_voidEvent_of_hasSum
#print axioms Berw.poissonSuperpositionLaw_voidEvent_eq_zero_of_not_summable
#print axioms Berw.sigmaFinitePoissonLaw_real_voidEvent
#print axioms Berw.sigmaFinitePoissonLaw_voidEvent_of_infinite
#print axioms Berw.isMarkovKernel_r16GlobalCoxKernel
#print axioms Berw.isProbabilityMeasure_r16GlobalCoxPointLaw
#print axioms Berw.r16GlobalCoxPointLaw_real_voidEvent
#print axioms Berw.r16GlobalCoxPointLaw_real_voidEvent_isCompact
#print axioms Berw.r16GlobalCoxPointLaw_real_rectangle_void
#print axioms Berw.ae_r16GlobalCoxPointLaw_top_void
#print axioms Berw.r16GlobalCoxPointLaw_void_univ
#print axioms Berw.r16GlobalCoxPointLaw_real_void_univ
#print axioms Berw.beta_smul_coxPositionLaw
#print axioms Berw.ae_r16_conditional_intensity_identity
