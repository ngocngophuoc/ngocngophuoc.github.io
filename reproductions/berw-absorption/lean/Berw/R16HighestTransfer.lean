import Berw.R16SampledPosition
import Berw.TheoremCHighestTopology
import Berw.RandomWindowGumbel
import Mathlib.MeasureTheory.Measure.Prokhorov

namespace Berw

open scoped BigOperators ENNReal NNReal Topology unitInterval
open Filter MeasureTheory ProbabilityTheory Set
open BoundedContinuousFunction

set_option autoImplicit false

/-- Laws of a weakly convergent sequence are tight even when its source
probability spaces vary. -/
lemma isTightMeasureSet_range_map_of_tendstoInDistribution_varying
    {E : Type*} [MeasurableSpace E] [PseudoMetricSpace E]
    [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E]
    {Ω : ℕ → Type*} {Ω' : Type*} [∀ n, MeasurableSpace (Ω n)]
    [MeasurableSpace Ω'] {μ : (n : ℕ) → Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (μ n)] {μ' : Measure Ω'}
    [IsProbabilityMeasure μ'] {X : (n : ℕ) → Ω n → E} {Z : Ω' → E}
    (h : TendstoInDistribution X atTop Z μ μ') :
    IsTightMeasureSet (Set.range (fun n => (μ n).map (X n))) := by
  let P : ℕ → ProbabilityMeasure E := fun n =>
    ⟨(μ n).map (X n), Measure.isProbabilityMeasure_map (h.forall_aemeasurable n)⟩
  let P0 : ProbabilityMeasure E :=
    ⟨μ'.map Z, Measure.isProbabilityMeasure_map h.aemeasurable_limit⟩
  change IsTightMeasureSet (Set.range (fun n => (P n : Measure E)))
  have hPt : Tendsto P atTop (𝓝 P0) := h.tendsto
  have hcompact : IsCompact (Set.insert P0 (Set.range P)) :=
    hPt.isCompact_insert_range
  have ht : IsTightMeasureSet
      {((Q : ProbabilityMeasure E) : Measure E) |
        Q ∈ Set.insert P0 (Set.range P)} := by
    apply isTightMeasureSet_of_isCompact_closure
    rwa [hcompact.isClosed.closure_eq]
  apply ht.subset
  rintro ρ ⟨n, rfl⟩
  exact ⟨P n, Set.mem_insert_of_mem P0 (Set.mem_range_self n), rfl⟩


/-- Bounded-continuous expectations for convergence in distribution with
varying source probability spaces. -/
lemma tendsto_integral_comp_of_tendstoInDistribution_varying
    {E : Type*} [MeasurableSpace E] [TopologicalSpace E]
    [OpensMeasurableSpace E]
    {Ω : ℕ → Type*} {Ω' : Type*} [∀ n, MeasurableSpace (Ω n)]
    [MeasurableSpace Ω'] {μ : (n : ℕ) → Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (μ n)] {μ' : Measure Ω'}
    [IsProbabilityMeasure μ'] {X : (n : ℕ) → Ω n → E} {Z : Ω' → E}
    (h : TendstoInDistribution X atTop Z μ μ') (F : E →ᵇ ℝ) :
    Tendsto (fun n => ∫ x, F (X n x) ∂μ n) atTop
      (𝓝 (∫ x, F (Z x) ∂μ')) := by
  have ht := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp h.tendsto) F
  simp only [ProbabilityMeasure.coe_mk] at ht
  have heq : (fun n => ∫ y, F y ∂((μ n).map (X n))) =
      (fun n => ∫ x, F (X n x) ∂μ n) := by
    funext n
    exact integral_map (h.forall_aemeasurable n) F.continuous.aestronglyMeasurable
  rw [heq, integral_map h.aemeasurable_limit F.continuous.aestronglyMeasurable] at ht
  exact ht

/-- Insert a deterministic convergent real coordinate into convergence in
distribution, without requiring a common source probability space.

The proof uses tightness of the convergent laws and uniform continuity of the
test on a compact set; outside that set its boundedness controls both tails. -/
lemma tendstoInDistribution_pair_of_tendstoInDistribution_varying
    {E : Type*} [MeasurableSpace E] [PseudoMetricSpace E]
    [BorelSpace E] [T2Space E] [SecondCountableTopology E] [CompleteSpace E]
    {Ω : ℕ → Type*} {Ω' : Type*} [∀ n, MeasurableSpace (Ω n)]
    [MeasurableSpace Ω'] {μ : (n : ℕ) → Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (μ n)] {μ' : Measure Ω'}
    [IsProbabilityMeasure μ'] {X : (n : ℕ) → Ω n → E} {Z : Ω' → E}
    (h : TendstoInDistribution X atTop Z μ μ')
    (hX : ∀ n, Measurable (X n)) {r : ℕ → ℝ} {r₀ : ℝ}
    (hr : Tendsto r atTop (𝓝 r₀)) :
    TendstoInDistribution (fun n x => (r n, X n x)) atTop
      (fun x => (r₀, Z x)) μ μ' := by
  have hm (n : ℕ) : Measurable (fun x => (r n, X n x)) :=
    measurable_const.prodMk (hX n)
  have hm0 : AEMeasurable (fun x => (r₀, Z x)) μ' :=
    measurable_const.aemeasurable.prodMk h.aemeasurable_limit
  refine ⟨fun n => (hm n).aemeasurable, hm0, ?_⟩
  apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.2
  intro F
  have hmap (n : ℕ) :
      (∫ y, F y ∂((μ n).map (fun x => (r n, X n x)))) =
        ∫ x, F (r n, X n x) ∂μ n :=
    integral_map (hm n).aemeasurable F.continuous.aestronglyMeasurable
  have hmap0 : (∫ y, F y ∂(μ'.map (fun x => (r₀, Z x)))) =
      ∫ x, F (r₀, Z x) ∂μ' :=
    integral_map hm0 F.continuous.aestronglyMeasurable
  simp only [ProbabilityMeasure.coe_mk, hmap, hmap0]
  have hweak := tendsto_integral_comp_of_tendstoInDistribution_varying h
    (boundedContinuousSection F r₀)
  have hdiff : Tendsto (fun n =>
      (∫ x, F (r n, X n x) ∂μ n) - ∫ x, F (r₀, X n x) ∂μ n) atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro γ hγ
    let C : ℝ := ‖F‖
    let δtail : ℝ := γ / (8 * (C + 1))
    have hC : 0 ≤ C := norm_nonneg _
    have hCp : 0 < C + 1 := by dsimp [C]; positivity
    have hδtail : 0 < δtail := by dsimp [δtail]; positivity
    have htight := isTightMeasureSet_range_map_of_tendstoInDistribution_varying h
    obtain ⟨K, hK, hKtail⟩ :=
      isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp htight
        (ENNReal.ofReal δtail) (ENNReal.ofReal_pos.mpr hδtail)
    letI : CompactSpace K := isCompact_iff_compactSpace.mp hK
    have hu0 : TendstoUniformly (fun t (x : K) => F (t, (x : E)))
        (fun x : K => F (r₀, (x : E))) (𝓝 r₀) := by
      apply Continuous.tendstoUniformly
      fun_prop
    have hu : TendstoUniformly (fun n (x : K) => F (r n, (x : E)))
        (fun x : K => F (r₀, (x : E))) atTop := by
      intro u hu'
      exact hr.eventually (hu0 u hu')
    have hunif := (Metric.tendstoUniformly_iff.mp hu) (γ / 4) (by positivity)
    filter_upwards [hunif] with n hn
    have htailENN : ((μ n).map (X n)) Kᶜ ≤ ENNReal.ofReal δtail :=
      hKtail _ ⟨n, rfl⟩
    have hbad : MeasurableSet (X n ⁻¹' Kᶜ) := (hX n) hK.measurableSet.compl
    have htail : (μ n).real (X n ⁻¹' Kᶜ) ≤ δtail := by
      rw [← map_measureReal_apply (hX n) hK.measurableSet.compl]
      simpa [Measure.real, ENNReal.toReal_ofReal hδtail.le] using
        ENNReal.toReal_mono ENNReal.ofReal_ne_top htailENN
    have hint (t : ℝ) : Integrable (fun x => F (t, X n x)) (μ n) := by
      apply Integrable.of_bound
        ((F.continuous.measurable.comp (measurable_const.prodMk (hX n))).aestronglyMeasurable)
        ‖F‖
      filter_upwards with x
      exact F.norm_coe_le_norm _
    let bad : Set (Ω n) := X n ⁻¹' Kᶜ
    let g : Ω n → ℝ := fun x => γ / 4 + bad.indicator (fun _ => 2 * ‖F‖) x
    have hbad' : MeasurableSet bad := hbad
    have hg : Integrable g (μ n) :=
      (integrable_const _).add ((integrable_const (2 * ‖F‖)).indicator hbad')
    have hbound : ∀ x, ‖F (r n, X n x) - F (r₀, X n x)‖ ≤ g x := by
      intro x
      by_cases hx : X n x ∈ K
      · have hx' : x ∉ bad := by simp [bad, hx]
        simp only [g, Set.indicator_of_notMem hx', add_zero]
        have he := (hn ⟨X n x, hx⟩).le
        simpa only [Real.norm_eq_abs, ← Real.dist_eq, dist_comm] using he
      · have hx' : x ∈ bad := by simp [bad, hx]
        simp only [g, Set.indicator_of_mem hx']
        calc
          ‖F (r n, X n x) - F (r₀, X n x)‖ ≤
              ‖F (r n, X n x)‖ + ‖F (r₀, X n x)‖ := norm_sub_le _ _
          _ ≤ ‖F‖ + ‖F‖ :=
            add_le_add (F.norm_coe_le_norm _) (F.norm_coe_le_norm _)
          _ ≤ γ / 4 + 2 * ‖F‖ := by linarith [norm_nonneg F]
    have hgval : (∫ x, g x ∂μ n) = γ / 4 + 2 * ‖F‖ * (μ n).real bad := by
      change (∫ x, γ / 4 + bad.indicator (fun _ => 2 * ‖F‖) x ∂μ n) = _
      rw [integral_add (integrable_const _)
        ((integrable_const (2 * ‖F‖)).indicator hbad'),
        integral_indicator_const (2 * ‖F‖) hbad']
      simp [smul_eq_mul, mul_comm]
    have hCsmall : 2 * ‖F‖ * δtail ≤ γ / 4 := by
      calc
        2 * ‖F‖ * δtail ≤ 2 * (C + 1) * δtail := by
          dsimp [C] at *
          have hle : ‖F‖ ≤ ‖F‖ + 1 := by linarith
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hle (by norm_num : (0 : ℝ) ≤ 2)) hδtail.le
        _ = γ / 4 := by
          dsimp [δtail]
          field_simp [ne_of_gt hCp]
          ring
    change dist ((∫ x, F (r n, X n x) ∂μ n) - ∫ x, F (r₀, X n x) ∂μ n) 0 < γ
    rw [← integral_sub (hint (r n)) (hint r₀), dist_zero_right]
    calc
      ‖∫ x, (F (r n, X n x) - F (r₀, X n x)) ∂μ n‖ ≤ ∫ x, g x ∂μ n :=
        norm_integral_le_of_norm_le hg (Filter.Eventually.of_forall hbound)
      _ = γ / 4 + 2 * ‖F‖ * (μ n).real bad := hgval
      _ ≤ γ / 4 + 2 * ‖F‖ * δtail := by
        exact add_le_add le_rfl
          (mul_le_mul_of_nonneg_left (by simpa [bad] using htail) (by positivity))
      _ < γ := by linarith
  have hsum := hdiff.add hweak
  simpa only [boundedContinuousSection_apply, sub_add_cancel, zero_add] using hsum


/-- Continuous-mapping form of the varying-source Slutsky theorem for the
R16 order `(count, position, height)`. -/
lemma tendstoInDistribution_count_highest_triple
    {Ω : ℕ → Type*} {Ω' : Type*} [∀ n, MeasurableSpace (Ω n)]
    [MeasurableSpace Ω'] {μ : (n : ℕ) → Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (μ n)] {μ' : Measure Ω'}
    [IsProbabilityMeasure μ'] {X : (n : ℕ) → Ω n → I × ℝ} {Z : Ω' → I × ℝ}
    (h : TendstoInDistribution X atTop Z μ μ')
    (hX : ∀ n, Measurable (X n)) {r : ℕ → ℝ} {r₀ : ℝ}
    (hr : Tendsto r atTop (𝓝 r₀)) :
    TendstoInDistribution (fun n x => (r n, (X n x).1, (X n x).2)) atTop
      (fun x => (r₀, (Z x).1, (Z x).2)) μ μ' := by
  have hp := tendstoInDistribution_pair_of_tendstoInDistribution_varying h hX hr
  have hc := hp.continuous_comp
    (g := fun q : ℝ × (I × ℝ) => (q.1, q.2.1, q.2.2)) (by fun_prop)
  simpa only [Function.comp_def] using hc

@[simp] lemma finiteMeasure_smul_mass_real {X : Type*} [MeasurableSpace X]
    (r : ℝ≥0) (Λ : FiniteMeasure X) :
    (((r • Λ).mass : ℝ≥0) : ℝ) = (r : ℝ) * ((Λ.mass : ℝ≥0) : ℝ) := by
  change (((r • Λ) Set.univ : ℝ≥0) : ℝ) = _
  rw [FiniteMeasure.smul_apply]
  rfl

/-- Total mass of the actual weighted R16 profile: the random factor remains
in the height rate but not in the normalized position. -/
lemma weightedProfile_fullLimit_mass_real {p : I} (hp : 0 < (p : ℝ))
    (lambda Z : ℝ) (hZ : 0 ≤ Z) :
    ((weightedProfile (profileLimitMeasure hp Z) (p : ℝ) lambda).mass : ℝ) =
      Z * profileBeta p hp lambda := by
  rw [weightedProfile_fullLimit_eq_smul, finiteMeasure_smul_mass_real,
    Real.coe_toNNReal _ hZ, coxPositionProfile, weightedProfile_base_mass_real]

/-- Conditional R16 highest law: normalized position is the fixed
`coxPositionLaw`, while the Gumbel rate is `κ Z β_p`. -/
theorem highestPointLaw_fullLimit {p : I} (hp : 0 < (p : ℝ))
    {lambda : ℝ} (hlambda : 0 < lambda) (κ Z : ℝ) (hZ : 0 < Z) :
    highestPointLaw κ
        (weightedProfile (profileLimitMeasure hp Z) (p : ℝ) lambda) =
      (coxPositionLaw p hp lambda : Measure I).prod
        (gumbelHeightMeasure (κ * (Z * profileBeta p hp lambda))) := by
  have hmass := weightedProfile_fullLimit_mass_real hp lambda Z hZ.le
  rw [highestPointLaw, weightedProfile_fullLimit_normalize hp lambda Z hZ, hmass]

/-- The same conditional highest law written with an independent standard
Gumbel variable shifted by `log (κ Z β_p)`. -/
theorem highestPointLaw_fullLimit_standard_shift {p : I} (hp : 0 < (p : ℝ))
    {lambda : ℝ} (hlambda : 0 < lambda) {κ Z : ℝ} (hκ : 0 < κ) (hZ : 0 < Z) :
    highestPointLaw κ
        (weightedProfile (profileLimitMeasure hp Z) (p : ℝ) lambda) =
      (coxPositionLaw p hp lambda : Measure I).prod
        ((gumbelHeightMeasure 1).map
          (fun g => g + Real.log (κ * (Z * profileBeta p hp lambda)))) := by
  rw [highestPointLaw_fullLimit hp hlambda κ Z hZ,
    gumbelHeightMeasure_eq_standard_shift
      (mul_pos hκ (mul_pos hZ (profileBeta_pos hp hlambda)))]

/-- Canonical realization of the conditional R16 triple.  On the explicit
product law, the three coordinates are deterministic `Z`, an independent
position with law `coxPositionLaw`, and an independent standard Gumbel shifted
by `log (κ Z β_p)`. -/
theorem map_fullLimit_r16Triple {p : I} (hp : 0 < (p : ℝ))
    {lambda : ℝ} (hlambda : 0 < lambda) {κ Z : ℝ} (hκ : 0 < κ) (hZ : 0 < Z) :
    (highestPointLaw κ
        (weightedProfile (profileLimitMeasure hp Z) (p : ℝ) lambda)).map
        (fun x : I × ℝ => (Z, x.1, x.2)) =
      (Measure.dirac Z).prod ((coxPositionLaw p hp lambda : Measure I).prod
        ((gumbelHeightMeasure 1).map
          (fun g => g + Real.log (κ * (Z * profileBeta p hp lambda))))) := by
  letI : IsProbabilityMeasure (gumbelHeightMeasure 1) :=
    isProbabilityMeasure_gumbelHeightMeasure zero_lt_one
  letI : IsProbabilityMeasure ((gumbelHeightMeasure 1).map
      (fun g => g + Real.log (κ * (Z * profileBeta p hp lambda)))) :=
    Measure.isProbabilityMeasure_map (by fun_prop)
  letI : IsProbabilityMeasure (coxPositionLaw p hp lambda : Measure I) :=
    (coxPositionLaw p hp lambda).property
  rw [highestPointLaw_fullLimit_standard_shift hp hlambda hκ hZ]
  exact (Measure.dirac_prod (ν := (coxPositionLaw p hp lambda : Measure I).prod
    ((gumbelHeightMeasure 1).map
      (fun g => g + Real.log (κ * (Z * profileBeta p hp lambda))))) Z).symm


/-- The positive-mass conditional highest law packaged as a probability
measure, so it can serve directly as the canonical target of convergence in
distribution. -/
noncomputable def r16ConditionalHighestLaw {p : I} (hp : 0 < (p : ℝ))
    {lambda : ℝ} (hlambda : 0 < lambda) {κ Z : ℝ} (hκ : 0 < κ) (hZ : 0 < Z) :
    ProbabilityMeasure (I × ℝ) := by
  let ν := weightedProfile (profileLimitMeasure hp Z) (p : ℝ) lambda
  have hmass : 0 < (ν.mass : ℝ) := by
    dsimp [ν]
    rw [weightedProfile_fullLimit_mass_real hp lambda Z hZ.le]
    exact mul_pos hZ (profileBeta_pos hp hlambda)
  have hν : ν.mass ≠ 0 := by exact_mod_cast hmass.ne'
  exact ⟨highestPointLaw κ ν, isProbabilityMeasure_highestPointLaw ν hκ hν⟩

@[simp] lemma r16ConditionalHighestLaw_toMeasure {p : I} (hp : 0 < (p : ℝ))
    {lambda : ℝ} (hlambda : 0 < lambda) {κ Z : ℝ} (hκ : 0 < κ) (hZ : 0 < Z) :
    (r16ConditionalHighestLaw hp hlambda hκ hZ : Measure (I × ℝ)) =
      highestPointLaw κ
        (weightedProfile (profileLimitMeasure hp Z) (p : ℝ) lambda) := rfl

/-- **R16 highest/triple transfer.**  If the actual real-valued highest pair
converges to the canonical conditional highest law, then inserting the actual
full-history count ratio gives the R16 triple.  The only convergence premise
is the displayed highest-pair input; no vague or PPP limit is invented here. -/
theorem tendstoInDistribution_r16Triple_of_highest {p : I} (hp : 0 < (p : ℝ))
    {lambda : ℝ} (hlambda : 0 < lambda) {κ : ℝ} (hκ : 0 < κ)
    (ω : FullPath) (hZ : 0 < fullLimit p ω)
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {μ : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (μ n)]
    {X : (n : ℕ) → Ω n → I × ℝ}
    (h : TendstoInDistribution X atTop (fun x : I × ℝ => x) μ
      (r16ConditionalHighestLaw hp hlambda hκ hZ : Measure (I × ℝ)))
    (hX : ∀ n, Measurable (X n))
    (hcount : Tendsto
      (fun m => (fullCountAt m ω : ℝ) / (m : ℝ) ^ (p : ℝ)) atTop
      (𝓝 (fullLimit p ω))) :
    TendstoInDistribution
      (fun n x => ((fullCountAt n ω : ℝ) / (n : ℝ) ^ (p : ℝ),
        (X n x).1, (X n x).2)) atTop
      (fun x : I × ℝ => (fullLimit p ω, x.1, x.2)) μ
      (r16ConditionalHighestLaw hp hlambda hκ hZ : Measure (I × ℝ)) := by
  exact tendstoInDistribution_count_highest_triple h hX hcount

/-- Exact product-law form of the canonical target appearing in
`tendstoInDistribution_r16Triple_of_highest`. -/
theorem map_r16ConditionalHighestLaw_triple {p : I} (hp : 0 < (p : ℝ))
    {lambda : ℝ} (hlambda : 0 < lambda) {κ Z : ℝ} (hκ : 0 < κ) (hZ : 0 < Z) :
    (r16ConditionalHighestLaw hp hlambda hκ hZ : Measure (I × ℝ)).map
        (fun x : I × ℝ => (Z, x.1, x.2)) =
      (Measure.dirac Z).prod ((coxPositionLaw p hp lambda : Measure I).prod
        ((gumbelHeightMeasure 1).map
          (fun g => g + Real.log (κ * (Z * profileBeta p hp lambda))))) := by
  exact map_fullLimit_r16Triple hp hlambda hκ hZ


/-- The two existing normalizations of the standard Gumbel law coincide. -/
theorem gumbelHeightMeasure_one_eq_standardGumbelMeasure :
    gumbelHeightMeasure 1 = standardGumbelMeasure := by
  letI : IsProbabilityMeasure (gumbelHeightMeasure 1) :=
    isProbabilityMeasure_gumbelHeightMeasure zero_lt_one
  apply Measure.eq_of_cdf
  apply StieltjesFunction.ext
  intro x
  rw [cdf_gumbelHeightMeasure zero_lt_one, ProbabilityTheory.cdf_eq_real,
    standardGumbelMeasure_real_Iic]
  norm_num

/-- Manuscript-form conditional R16 triple law: independent `U_p` and standard
`G`, with last coordinate `G + log (κ Z β_p)`. -/
theorem map_fullLimit_r16Triple_standardGumbel {p : I} (hp : 0 < (p : ℝ))
    {lambda : ℝ} (hlambda : 0 < lambda) {κ Z : ℝ} (hκ : 0 < κ) (hZ : 0 < Z) :
    (highestPointLaw κ
        (weightedProfile (profileLimitMeasure hp Z) (p : ℝ) lambda)).map
        (fun x : I × ℝ => (Z, x.1, x.2)) =
      (Measure.dirac Z).prod ((coxPositionLaw p hp lambda : Measure I).prod
        (standardGumbelMeasure.map
          (fun g => g + Real.log (κ * (Z * profileBeta p hp lambda))))) := by
  rw [← gumbelHeightMeasure_one_eq_standardGumbelMeasure]
  exact map_fullLimit_r16Triple hp hlambda hκ hZ

/-- Almost-sure full-history form of the R16 transfer.  The genuine R23
count-ratio and positive-limit theorems discharge all count-side hypotheses.
Only conditional highest-pair convergence on each positive-`fullLimit` path
remains as an input. -/
theorem ae_tendstoInDistribution_r16Triple_of_highest {p : I}
    (hp₀ : 0 < (p : ℝ)) (hp₁ : (p : ℝ) < 1)
    {lambda : ℝ} (hlambda : 0 < lambda) {κ : ℝ} (hκ : 0 < κ)
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {μ : FullPath → (n : ℕ) → Measure (Ω n)}
    [∀ ω n, IsProbabilityMeasure (μ ω n)]
    {X : FullPath → (n : ℕ) → Ω n → I × ℝ}
    (h : ∀ ω (hZ : 0 < fullLimit p ω),
      TendstoInDistribution (X ω) atTop (fun x : I × ℝ => x) (μ ω)
        (r16ConditionalHighestLaw hp₀ hlambda hκ hZ : Measure (I × ℝ)))
    (hX : ∀ ω n, Measurable (X ω n)) :
    ∀ᵐ ω ∂fullMeasure p, ∀ hZ : 0 < fullLimit p ω,
      TendstoInDistribution
        (fun n x => ((fullCountAt n ω : ℝ) / (n : ℝ) ^ (p : ℝ),
          (X ω n x).1, (X ω n x).2)) atTop
        (fun x : I × ℝ => (fullLimit p ω, x.1, x.2)) (μ ω)
        (r16ConditionalHighestLaw hp₀ hlambda hκ hZ : Measure (I × ℝ)) := by
  filter_upwards [ae_tendsto_fullCountAt_div_rpow hp₀ hp₁,
    ae_fullLimit_pos hp₀ hp₁] with ω hcount hZ
  intro hZ'
  exact tendstoInDistribution_r16Triple_of_highest hp₀ hlambda hκ ω hZ'
    (h ω hZ') (hX ω) hcount

/-- Real-valued selected highest disappearance pair.  The default is used only
for an empty selection; an infinite highest height is sent to zero.  The next
theorem shows that neither convention matters under finite absorption. -/
noncomputable def realHighestDisappearancePair {m : ℕ} {ι β : Type*}
    [DecidableEq ι] [MeasurableSpace β] (default : β × ℝ)
    (ξ : ℕ → Window (m + 1) ι) (J : Finset ι) (pos : ι → β)
    (lam memory scale : ℝ) : β × ℝ :=
  (selectedHighestDisappearance ξ J pos lam memory scale).elim default
    (fun q => (q.1, q.2.untopD 0))

/-- Under genuine finite BERW absorption, the real-valued selected mark is the
position and rescaled total absorption time of the unique last family. -/
theorem realHighestDisappearancePair_of_absorption {m : ℕ} {ι β : Type*}
    [DecidableEq ι] [MeasurableSpace β] [Fintype ι]
    (default : β × ℝ) {ξ : ℕ → Window (m + 1) ι} (hξ : IsBERWPath ξ)
    (N : ℕ) (hT : absorptionTime ξ = ((N + 1 : ℕ) : WithTop ℕ))
    {lam memory scale : ℝ} (hlam : 0 < lam) (hmemory : 0 < memory)
    (pos : ι → β) :
    ∃ i, realHighestDisappearancePair default ξ Finset.univ pos lam memory scale =
      (pos i, lam * ((N + 1 : ℕ) : ℝ) / memory - Real.log scale) := by
  obtain ⟨i, hi⟩ := selectedHighestDisappearance_univ_of_absorption
    hξ N hT hlam hmemory pos
  refine ⟨i, ?_⟩
  rw [realHighestDisappearancePair, hi, hT, rescaledDeathTime_nat]
  simp only [Option.elim_some, Prod.mk.injEq, true_and]
  exact WithTop.untopD_coe _ _

#print axioms Berw.isTightMeasureSet_range_map_of_tendstoInDistribution_varying
#print axioms Berw.tendsto_integral_comp_of_tendstoInDistribution_varying
#print axioms Berw.tendstoInDistribution_pair_of_tendstoInDistribution_varying
#print axioms Berw.tendstoInDistribution_count_highest_triple
#print axioms Berw.weightedProfile_fullLimit_mass_real
#print axioms Berw.highestPointLaw_fullLimit
#print axioms Berw.highestPointLaw_fullLimit_standard_shift
#print axioms Berw.map_fullLimit_r16Triple
#print axioms Berw.r16ConditionalHighestLaw
#print axioms Berw.tendstoInDistribution_r16Triple_of_highest
#print axioms Berw.map_r16ConditionalHighestLaw_triple
#print axioms Berw.gumbelHeightMeasure_one_eq_standardGumbelMeasure
#print axioms Berw.map_fullLimit_r16Triple_standardGumbel

#print axioms Berw.realHighestDisappearancePair
#print axioms Berw.realHighestDisappearancePair_of_absorption
#print axioms Berw.ae_tendstoInDistribution_r16Triple_of_highest

end Berw
