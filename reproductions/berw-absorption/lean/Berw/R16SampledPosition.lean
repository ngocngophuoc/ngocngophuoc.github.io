import Berw.R16Cox
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Canonical position samples for the normalized R16 profile

The weak convergence in `R16Cox` is equivalently convergence in distribution
of the canonical identity random variable on the unit interval. Making that
random variable explicit avoids confusing convergence of random measures with
convergence of an independently sampled position. No disappearance-process
input is used.
-/

namespace Berw

open scoped BigOperators ENNReal NNReal Topology unitInterval
open Filter MeasureTheory ProbabilityTheory Set
open BoundedContinuousFunction

set_option autoImplicit false

/-- A bounded continuous function on `ℝ × α`, restricted to one real
coordinate. -/
noncomputable def boundedContinuousSection {α : Type*} [TopologicalSpace α]
    (F : (ℝ × α) →ᵇ ℝ) (r : ℝ) : α →ᵇ ℝ :=
  F.compContinuous ⟨fun x => (r, x), continuous_const.prodMk continuous_id⟩

@[simp] lemma boundedContinuousSection_apply {α : Type*} [TopologicalSpace α]
    (F : (ℝ × α) →ᵇ ℝ) (r : ℝ) (x : α) :
    boundedContinuousSection F r x = F (r, x) := rfl

/-- Weak convergence on a compact space is preserved by inserting a convergent
real coordinate. This is the bounded-continuous-test form of Slutsky's
theorem when the probability measures themselves may vary. -/
lemma tendsto_integral_sections_of_tendsto_probability {α : Type*}
    [MeasurableSpace α] [UniformSpace α] [OpensMeasurableSpace α]
    [CompactSpace α] {μs : ℕ → ProbabilityMeasure α} {μ : ProbabilityMeasure α}
    (hμ : Tendsto μs atTop (𝓝 μ)) {r : ℕ → ℝ} {r₀ : ℝ}
    (hr : Tendsto r atTop (𝓝 r₀)) (F : (ℝ × α) →ᵇ ℝ) :
    Tendsto (fun n => ∫ x, F (r n, x) ∂(μs n : Measure α)) atTop
      (𝓝 (∫ x, F (r₀, x) ∂(μ : Measure α))) := by
  have hweak : Tendsto (fun n => ∫ x, F (r₀, x) ∂(μs n : Measure α)) atTop
      (𝓝 (∫ x, F (r₀, x) ∂(μ : Measure α))) := by
    exact ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hμ
      (boundedContinuousSection F r₀)
  have hunif : TendstoUniformly (fun t x => F (t, x)) (fun x => F (r₀, x))
      (𝓝 r₀) := by
    exact F.continuous.tendstoUniformly (fun t x => F (t, x)) r₀
  have hu : TendstoUniformly (fun n x => F (r n, x)) (fun x => F (r₀, x)) atTop := by
    intro u hu
    exact hr.eventually (hunif u hu)
  have hdiff : Tendsto (fun n =>
      (∫ x, F (r n, x) ∂(μs n : Measure α)) -
        ∫ x, F (r₀, x) ∂(μs n : Measure α)) atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [(Metric.tendstoUniformly_iff.mp hu) (ε / 2) (half_pos hε)] with n hn
    change dist ((∫ x, boundedContinuousSection F (r n) x ∂(μs n : Measure α)) -
      ∫ x, boundedContinuousSection F r₀ x ∂(μs n : Measure α)) 0 < ε
    rw [← integral_sub ((boundedContinuousSection F (r n)).integrable (μs n : Measure α))
      ((boundedContinuousSection F r₀).integrable (μs n : Measure α))]
    calc
      dist (∫ x, (F (r n, x) - F (r₀, x)) ∂(μs n : Measure α)) 0 =
          ‖∫ x, (F (r n, x) - F (r₀, x)) ∂(μs n : Measure α)‖ := by
            rw [dist_zero_right]
      _ ≤ (ε / 2) * (μs n : Measure α).real Set.univ := by
            apply norm_integral_le_of_norm_le_const
            filter_upwards with x
            rw [← dist_eq_norm, dist_comm]
            exact (hn x).le
      _ = ε / 2 := by simp
      _ < ε := by linarith
  have hsum := hdiff.add hweak
  simpa only [sub_add_cancel, zero_add] using hsum

/-- Convergence in distribution of `(r_m, X)` when `X` has the varying laws
`μs m` and the real coordinate `r_m` converges deterministically. -/
lemma tendstoInDistribution_pair_of_tendsto_probability {α : Type*}
    [MeasurableSpace α] [UniformSpace α] [OpensMeasurableSpace α]
    [CompactSpace α] {μs : ℕ → ProbabilityMeasure α} {μ : ProbabilityMeasure α}
    (hμ : Tendsto μs atTop (𝓝 μ)) {r : ℕ → ℝ} {r₀ : ℝ}
    (hr : Tendsto r atTop (𝓝 r₀)) :
    TendstoInDistribution (fun n (x : α) => (r n, x)) atTop
      (fun x : α => (r₀, x)) (fun n => (μs n : Measure α)) (μ : Measure α) := by
  have hm (t : ℝ) : Measurable (fun x : α => (t, x)) :=
    measurable_const.prodMk measurable_id
  refine ⟨fun n => (hm (r n)).aemeasurable, (hm r₀).aemeasurable, ?_⟩
  apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.2
  intro F
  change Tendsto (fun n => ∫ y, F y ∂((μs n : Measure α).map (fun x => (r n, x))))
    atTop (𝓝 (∫ y, F y ∂((μ : Measure α).map (fun x => (r₀, x)))))
  have hmap (ν : ProbabilityMeasure α) (t : ℝ) :
      (∫ y, F y ∂((ν : Measure α).map (fun x => (t, x)))) =
        ∫ x, F (t, x) ∂(ν : Measure α) := by
    exact integral_map_of_stronglyMeasurable (hm t) F.continuous.stronglyMeasurable
  simpa only [hmap] using
    tendsto_integral_sections_of_tendsto_probability hμ hr F

/-- The probability law of a position sampled from the normalized weighted
full-history profile. On a zero profile, Mathlib's normalization uses its
standard default probability measure. -/
noncomputable def sampledPositionLaw (p : I) (m : ℕ) (ω : FullPath)
    (lambda : ℝ) : ProbabilityMeasure I :=
  (weightedProfile (empiricalMeasure p m ω) (p : ℝ) lambda).normalize

@[simp] lemma sampledPositionLaw_def (p : I) (m : ℕ) (ω : FullPath)
    (lambda : ℝ) :
    sampledPositionLaw p m ω lambda =
      (weightedProfile (empiricalMeasure p m ω) (p : ℝ) lambda).normalize := rfl

/-- Weak convergence of probability measures is convergence in distribution
of their canonical identity random variables. The source probability spaces
are allowed to vary with `m`, as mathlib's `TendstoInDistribution` permits. -/
lemma tendstoInDistribution_id_of_tendsto_probability {α : Type*}
    [MeasurableSpace α] [TopologicalSpace α] [OpensMeasurableSpace α]
    {μs : ℕ → ProbabilityMeasure α} {μ : ProbabilityMeasure α}
    (h : Tendsto μs atTop (𝓝 μ)) :
    TendstoInDistribution (fun _ (x : α) => x) atTop (fun x : α => x)
      (fun m => (μs m : Measure α)) (μ : Measure α) := by
  refine ⟨fun _ => measurable_id.aemeasurable, measurable_id.aemeasurable, ?_⟩
  let f : ℕ → ProbabilityMeasure α := fun n =>
    ⟨(μs n : Measure α).map (fun x => x),
      Measure.isProbabilityMeasure_map measurable_id.aemeasurable⟩
  let P : ProbabilityMeasure α :=
    ⟨(μ : Measure α).map (fun x => x),
      Measure.isProbabilityMeasure_map measurable_id.aemeasurable⟩
  change Tendsto f atTop (𝓝 P)
  have hf : f = μs := by
    funext n
    apply ProbabilityMeasure.toMeasure_injective
    exact Measure.map_id'
  have hP : P = μ := by
    apply ProbabilityMeasure.toMeasure_injective
    exact Measure.map_id'
  rw [hf, hP]
  exact h

/-- Pathwise R16 convergence in distribution for an independently sampled
position, with its exact normalized empirical source law. -/
theorem tendstoInDistribution_sampledPositionLaw_of_tendsto {p : I}
    (hp : 0 < (p : ℝ)) {lambda : ℝ} (hlambda : 0 < lambda) {ω : FullPath}
    (hμ : Tendsto (fun m => empiricalMeasure p m ω) atTop
      (𝓝 (profileLimitMeasure hp (fullLimit p ω))))
    (hZ : 0 < fullLimit p ω) :
    TendstoInDistribution (fun _ (s : I) => s) atTop (fun s : I => s)
      (fun m => (sampledPositionLaw p m ω lambda : Measure I))
      (coxPositionLaw p hp lambda : Measure I) := by
  apply tendstoInDistribution_id_of_tendsto_probability
  exact tendsto_normalizedWeightedEmpiricalMeasure_of_tendsto hp hlambda hμ hZ

/-- Actual full-history R16 sampled-position law: almost surely, the canonical
position samples converge in distribution to the explicit `coxPositionLaw`. -/
theorem ae_tendstoInDistribution_sampledPositionLaw {p : I}
    (hp₀ : 0 < (p : ℝ)) (hp₁ : (p : ℝ) < 1) {lambda : ℝ}
    (hlambda : 0 < lambda) :
    ∀ᵐ ω ∂fullMeasure p,
      TendstoInDistribution (fun _ (s : I) => s) atTop (fun s : I => s)
        (fun m => (sampledPositionLaw p m ω lambda : Measure I))
        (coxPositionLaw p hp₀ lambda : Measure I) := by
  filter_upwards [ae_tendsto_empiricalMeasure hp₀ hp₁,
    ae_fullLimit_pos hp₀ hp₁] with ω hμ hZ
  exact tendstoInDistribution_sampledPositionLaw_of_tendsto hp₀ hlambda hμ hZ

/-- The real-valued sampled positions also converge in distribution. -/
theorem tendstoInDistribution_real_sampledPositionLaw_of_tendsto {p : I}
    (hp : 0 < (p : ℝ)) {lambda : ℝ} (hlambda : 0 < lambda) {ω : FullPath}
    (hμ : Tendsto (fun m => empiricalMeasure p m ω) atTop
      (𝓝 (profileLimitMeasure hp (fullLimit p ω))))
    (hZ : 0 < fullLimit p ω) :
    TendstoInDistribution (fun _ (s : I) => (s : ℝ)) atTop
      (fun s : I => (s : ℝ))
      (fun m => (sampledPositionLaw p m ω lambda : Measure I))
      (coxPositionLaw p hp lambda : Measure I) := by
  have h := tendstoInDistribution_sampledPositionLaw_of_tendsto hp hlambda hμ hZ
  simpa only [Function.comp_def] using
    h.continuous_comp continuous_subtype_val

/-- The actual `S_m / m^p` normalization, including `S_0 = 0`, converges
almost surely to the R23 factor. -/
lemma ae_tendsto_fullCountAt_div_rpow {p : I}
    (hp₀ : 0 < (p : ℝ)) (hp₁ : (p : ℝ) < 1) :
    ∀ᵐ ω ∂fullMeasure p, Tendsto
      (fun m => (fullCountAt m ω : ℝ) / (m : ℝ) ^ (p : ℝ)) atTop
      (𝓝 (fullLimit p ω)) := by
  filter_upwards [ae_tendsto_prefixCount_div_rpow hp₀ hp₁] with ω h
  apply (tendsto_add_atTop_iff_nat 1).mp
  simpa only [fullCountAt_succ] using h

/-- Joint pathwise convergence of the actual full-history count ratio and an
independent sample from the exact normalized weighted profile. -/
theorem tendstoInDistribution_fullCountAt_sampledPositionLaw_of_tendsto {p : I}
    (hp : 0 < (p : ℝ)) {lambda : ℝ} (hlambda : 0 < lambda) {ω : FullPath}
    (hcount : Tendsto (fun m => (fullCountAt m ω : ℝ) / (m : ℝ) ^ (p : ℝ))
      atTop (𝓝 (fullLimit p ω)))
    (hμ : Tendsto (fun m => empiricalMeasure p m ω) atTop
      (𝓝 (profileLimitMeasure hp (fullLimit p ω))))
    (hZ : 0 < fullLimit p ω) :
    TendstoInDistribution
      (fun m (s : I) => ((fullCountAt m ω : ℝ) / (m : ℝ) ^ (p : ℝ), s)) atTop
      (fun s : I => (fullLimit p ω, s))
      (fun m => (sampledPositionLaw p m ω lambda : Measure I))
      (coxPositionLaw p hp lambda : Measure I) := by
  apply tendstoInDistribution_pair_of_tendsto_probability _ hcount
  exact tendsto_normalizedWeightedEmpiricalMeasure_of_tendsto hp hlambda hμ hZ

/-- Almost-sure joint R23/R16 law assembly on the genuine full-history path,
with the second coordinate sampled from the normalized weighted empirical
profile. No disappearance-time law is asserted or used. -/
theorem ae_tendstoInDistribution_fullCountAt_sampledPositionLaw {p : I}
    (hp₀ : 0 < (p : ℝ)) (hp₁ : (p : ℝ) < 1) {lambda : ℝ}
    (hlambda : 0 < lambda) :
    ∀ᵐ ω ∂fullMeasure p,
      TendstoInDistribution
        (fun m (s : I) => ((fullCountAt m ω : ℝ) / (m : ℝ) ^ (p : ℝ), s)) atTop
        (fun s : I => (fullLimit p ω, s))
        (fun m => (sampledPositionLaw p m ω lambda : Measure I))
        (coxPositionLaw p hp₀ lambda : Measure I) := by
  filter_upwards [ae_tendsto_fullCountAt_div_rpow hp₀ hp₁,
    ae_tendsto_empiricalMeasure hp₀ hp₁, ae_fullLimit_pos hp₀ hp₁]
    with ω hcount hμ hZ
  exact tendstoInDistribution_fullCountAt_sampledPositionLaw_of_tendsto
    hp₀ hlambda hcount hμ hZ

#print axioms Berw.tendsto_integral_sections_of_tendsto_probability
#print axioms Berw.tendstoInDistribution_pair_of_tendsto_probability
#print axioms Berw.tendstoInDistribution_id_of_tendsto_probability
#print axioms Berw.tendstoInDistribution_sampledPositionLaw_of_tendsto
#print axioms Berw.ae_tendstoInDistribution_sampledPositionLaw
#print axioms Berw.tendstoInDistribution_real_sampledPositionLaw_of_tendsto
#print axioms Berw.ae_tendsto_fullCountAt_div_rpow
#print axioms Berw.tendstoInDistribution_fullCountAt_sampledPositionLaw_of_tendsto
#print axioms Berw.ae_tendstoInDistribution_fullCountAt_sampledPositionLaw

end Berw
