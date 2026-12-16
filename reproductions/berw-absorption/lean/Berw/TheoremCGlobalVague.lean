import Berw.TheoremCVagueTightness
import Berw.GlobalMarkedPPP

/-!
# The global Theorem C Poisson law in vague coordinates

The global PPP is a probability law on Giry measures, while the actual vague
tightness theorem uses compactified projective coordinates.  This file gives
an exact measurable transport between those two descriptions.  The temporary
zero value used when a restriction is infinite is almost surely irrelevant for
the constructed PPP by its proved local-finiteness theorem.
-/

namespace Berw

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators BoundedContinuousFunction ENNReal NNReal Topology unitInterval OnePoint

set_option autoImplicit false

section FiniteRestriction

variable {X : Type*} [MeasurableSpace X]

/-- Restrict a possibly infinite measure to a fixed set, returning zero on the
(measurable) part where that restriction is not finite. -/
noncomputable def finiteMeasureRestrict (U : Set X) (μ : Measure X) : FiniteMeasure X :=
  if h : μ U < (⊤ : ℝ≥0∞) then
    ⟨μ.restrict U, isFiniteMeasure_restrict.mpr h.ne⟩
  else 0

lemma finiteMeasureRestrict_toMeasure_of_lt_top {U : Set X} {μ : Measure X}
    (h : μ U < (⊤ : ℝ≥0∞)) :
    (finiteMeasureRestrict U μ : Measure X) = μ.restrict U := by
  simp [finiteMeasureRestrict, h]

lemma finiteMeasureRestrict_toMeasure_of_not_lt_top {U : Set X} {μ : Measure X}
    (h : ¬ μ U < (⊤ : ℝ≥0∞)) :
    (finiteMeasureRestrict U μ : Measure X) = 0 := by
  simp [finiteMeasureRestrict, h]

lemma measurable_finiteMeasureRestrict {U : Set X} (hU : MeasurableSet U) :
    Measurable (finiteMeasureRestrict U) := by
  apply Measurable.subtype_mk
  apply Measure.measurable_of_measurable_coe
  intro A hA
  have hfin : MeasurableSet {μ : Measure X | μ U < (⊤ : ℝ≥0∞)} :=
    measurableSet_lt (Measure.measurable_coe hU) measurable_const
  have hrestrict : Measurable (fun μ : Measure X => (μ.restrict U) A) := by
    simp only [Measure.restrict_apply hA]
    exact Measure.measurable_coe (hA.inter hU)
  have hzero : Measurable (fun _ : Measure X => (0 : Measure X) A) := measurable_const
  have heq : (fun μ : Measure X => (finiteMeasureRestrict U μ : Measure X) A) =
      (fun μ : Measure X => if μ U < (⊤ : ℝ≥0∞) then (μ.restrict U) A else (0 : Measure X) A) := by
    funext μ
    by_cases h : μ U < (⊤ : ℝ≥0∞)
    · simp [finiteMeasureRestrict, h]
    · simp [finiteMeasureRestrict, h]
  change Measurable (fun μ : Measure X => (finiteMeasureRestrict U μ : Measure X) A)
  rw [heq]
  exact Measurable.ite hfin hrestrict hzero

end FiniteRestriction

section MeasurableVagueIntegral

variable {Y : Type*} [TopologicalSpace Y]

/-- Cemetery-free vague evaluations are measurable for the quotient Giry
sigma-algebra, independently of any comparison with the Borel topology. -/
lemma measurable_vagueIntegral (g : OnePoint Y →ᵇ ℝ)
    (hg : g OnePoint.infty = 0) : Measurable (vagueIntegral g hg) := by
  apply measurable_from_quotient.mpr
  change Measurable (fun μ : FiniteMeasure (OnePoint Y) =>
    ∫ z, g z ∂(μ : Measure (OnePoint Y)))
  have hpos : Measurable (fun μ : FiniteMeasure (OnePoint Y) =>
      ∫⁻ z, ENNReal.ofReal (g z) ∂(μ : Measure (OnePoint Y))) :=
    (Measure.measurable_lintegral g.continuous.measurable.ennreal_ofReal).comp
      measurable_subtype_coe
  have hneg : Measurable (fun μ : FiniteMeasure (OnePoint Y) =>
      ∫⁻ z, ENNReal.ofReal (-g z) ∂(μ : Measure (OnePoint Y))) :=
    (Measure.measurable_lintegral g.continuous.measurable.neg.ennreal_ofReal).comp
      measurable_subtype_coe
  have heq : (fun μ : FiniteMeasure (OnePoint Y) => ∫ z, g z ∂(μ : Measure (OnePoint Y))) =
      (fun μ : FiniteMeasure (OnePoint Y) =>
        (∫⁻ z, ENNReal.ofReal (g z) ∂(μ : Measure (OnePoint Y))).toReal -
        (∫⁻ z, ENNReal.ofReal (-g z) ∂(μ : Measure (OnePoint Y))).toReal) := by
    funext μ
    exact integral_eq_lintegral_pos_part_sub_lintegral_neg_part (g.integrable _)
  rw [heq]
  exact hpos.ennreal_toReal.sub hneg.ennreal_toReal

lemma measurable_exp_neg_vagueIntegral (g : OnePoint Y →ᵇ ℝ)
    (hg : g OnePoint.infty = 0) :
    Measurable (fun q => Real.exp (-(vagueIntegral g hg q))) :=
  Real.continuous_exp.measurable.comp (measurable_vagueIntegral g hg).neg

lemma integral_map_exp_neg_vagueIntegral {δ : Type*} [MeasurableSpace δ]
    {φ : δ → VagueClass Y} (hφ : Measurable φ) (μ : Measure δ)
    (g : OnePoint Y →ᵇ ℝ) (hg : g OnePoint.infty = 0) :
    (∫ q, Real.exp (-(vagueIntegral g hg q)) ∂Measure.map φ μ) =
      ∫ x, Real.exp (-(vagueIntegral g hg (φ x))) ∂μ := by
  exact integral_map hφ.aemeasurable (measurable_exp_neg_vagueIntegral g hg).aestronglyMeasurable

end MeasurableVagueIntegral

section GlobalCoordinates

variable {β : Type*} [TopologicalSpace β] [MeasurableSpace β] [BorelSpace β]
  [T2Space β] [MeasurableSingletonClass β] [CompactSpace β] [Inhabited β]

/-- The global configuration in the same projective coordinates used for the
actual disappearance process. -/
noncomputable def globalVagueCoordinates (ξ : Measure (β × WithTop ℝ)) :
    VagueCoordinates (theoremCVagueRegion (β := β)) := fun k =>
  vagueOfFiniteMeasure (theoremCVagueRegion k)
    (finiteMeasureRestrict (theoremCVagueRegion k) ξ)

lemma measurable_globalVagueCoordinates :
    Measurable (globalVagueCoordinates (β := β)) := by
  unfold globalVagueCoordinates
  apply measurable_pi_lambda
  intro k
  exact (measurable_vagueOfFiniteMeasure (isOpen_theoremCVagueRegion k)).comp
    (measurable_finiteMeasureRestrict (isOpen_theoremCVagueRegion k).measurableSet)

/-- Probability law of the constructed global PPP in vague coordinates. -/
noncomputable def theoremCGlobalVagueLaw (κ : ℝ≥0) (ν : Measure β) [IsFiniteMeasure ν] :
    ProbabilityMeasure (VagueCoordinates (theoremCVagueRegion (β := β))) :=
  ⟨Measure.map globalVagueCoordinates (theoremCGlobalPointProcess κ ν),
    Measure.isProbabilityMeasure_map measurable_globalVagueCoordinates.aemeasurable⟩

/-- Coordinate of an arbitrary Giry measure after taking its finite part;
the fallback is irrelevant under an almost-sure finiteness hypothesis. -/
noncomputable def finiteMeasureVagueOfMeasure (U : Set (β × WithTop ℝ))
    (ξ : Measure (β × WithTop ℝ)) : VagueClass U :=
  vagueOfFiniteMeasure U (finiteMeasureRestrict Set.univ ξ)

lemma measurable_finiteMeasureVagueOfMeasure {U : Set (β × WithTop ℝ)}
    (hU : IsOpen U) : Measurable (finiteMeasureVagueOfMeasure U) :=
  (measurable_vagueOfFiniteMeasure hU).comp
    (measurable_finiteMeasureRestrict MeasurableSet.univ)

lemma globalVagueCoordinates_eq_finiteMeasureVagueOfMeasure
    (ξ : Measure (β × WithTop ℝ)) (k : ℕ)
    (hξ : ξ (theoremCVagueRegion (β := β) k) < (⊤ : ℝ≥0∞)) :
    globalVagueCoordinates ξ k =
      finiteMeasureVagueOfMeasure (theoremCVagueRegion (β := β) k)
        (ξ.restrict (theoremCVagueRegion (β := β) k)) := by
  unfold globalVagueCoordinates finiteMeasureVagueOfMeasure
  congr 1
  apply FiniteMeasure.toMeasure_injective
  rw [finiteMeasureRestrict_toMeasure_of_lt_top hξ]
  have hfin : (ξ.restrict (theoremCVagueRegion (β := β) k)) Set.univ < (⊤ : ℝ≥0∞) := by
    rwa [Measure.restrict_apply_univ]
  rw [finiteMeasureRestrict_toMeasure_of_lt_top hfin, Measure.restrict_univ]

@[simp] lemma theoremCGlobalVagueLaw_toMeasure (κ : ℝ≥0) (ν : Measure β)
    [IsFiniteMeasure ν] :
    (theoremCGlobalVagueLaw κ ν : Measure (VagueCoordinates (theoremCVagueRegion (β := β)))) =
      Measure.map globalVagueCoordinates (theoremCGlobalPointProcess κ ν) := rfl

lemma vagueIntegral_vagueOfFiniteMeasure_comp_openOnePoint
    {X : Type*} [TopologicalSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]
    {U : Set X} (hU : IsOpen U) (g : OnePoint U →ᵇ ℝ)
    (hg : g OnePoint.infty = 0) (μ : FiniteMeasure X) :
    vagueIntegral g hg (vagueOfFiniteMeasure U μ) =
      ∫ x, g (openOnePoint U x) ∂(μ : Measure X) := by
  rw [vagueOfFiniteMeasure, vagueIntegral_mk]
  change (∫ z, g z ∂Measure.map (openOnePoint U) (μ : Measure X)) = _
  exact integral_map (continuous_openOnePoint hU).aemeasurable
    g.continuous.aestronglyMeasurable

/-- Every integer upper marginal of the target coordinate law is precisely
the existing initial-superposition marginal of the global PPP. -/
theorem map_eval_theoremCGlobalVagueLaw_integer
    (κ : ℝ≥0) (ν : Measure β) [IsFiniteMeasure ν] (k : ℕ) :
    Measure.map (fun v : VagueCoordinates (theoremCVagueRegion (β := β)) => v k)
      (theoremCGlobalVagueLaw κ ν : Measure _) =
      Measure.map (finiteMeasureVagueOfMeasure (theoremCIntegerUpperRegion (β := β) k))
        (sigmaFinitePPPInitialLaw (theoremCIntensitySlab κ ν) (k + 1)) := by
  rw [← map_restrict_theoremCGlobalPointProcess_integer κ ν k]
  change Measure.map (fun v : VagueCoordinates (theoremCVagueRegion (β := β)) => v k)
    (Measure.map globalVagueCoordinates (theoremCGlobalPointProcess κ ν)) = _
  rw [Measure.map_map (measurable_pi_apply k) measurable_globalVagueCoordinates]
  rw [Measure.map_map
    (measurable_finiteMeasureVagueOfMeasure
      (by simpa [theoremCIntegerUpperRegion, theoremCVagueRegion] using
        (isOpen_theoremCVagueRegion (β := β) k)))
    (measurable_measure_restrict (measurableSet_theoremCIntegerUpperRegion k))]
  apply Measure.map_congr
  have hfin : ∀ᵐ ξ ∂theoremCGlobalPointProcess κ ν,
      ξ (theoremCVagueRegion (β := β) k) < (⊤ : ℝ≥0∞) := by
    simpa only [theoremCVagueRegion, theoremCIntegerUpperRegion] using
      ae_theoremCGlobalPointProcess_integer_upper_ne_top κ ν k
  filter_upwards [hfin] with ξ hξ
  change globalVagueCoordinates ξ k =
    finiteMeasureVagueOfMeasure (theoremCIntegerUpperRegion (β := β) k)
      (ξ.restrict (theoremCIntegerUpperRegion (β := β) k))
  simpa only [theoremCVagueRegion, theoremCIntegerUpperRegion] using
    globalVagueCoordinates_eq_finiteMeasureVagueOfMeasure ξ k hξ

/-- **All cemetery-free continuous Laplace tests on an integer marginal.**
No compact-support approximation is needed: the marginal itself is finite. -/
theorem integral_eval_theoremCGlobalVagueLaw_integer_exp_neg
    (κ : ℝ≥0) (ν : Measure β) [IsFiniteMeasure ν] (k : ℕ)
    (g : OnePoint (theoremCVagueRegion (β := β) k) →ᵇ ℝ)
    (hg : g OnePoint.infty = 0) (hg0 : ∀ z, 0 ≤ g z) :
    (∫ v : VagueCoordinates (theoremCVagueRegion (β := β)),
        Real.exp (-(vagueIntegral g hg (v k)))
        ∂(theoremCGlobalVagueLaw κ ν : Measure _)) =
      Real.exp (-(∫ z, 1 - Real.exp (-g (openOnePoint (theoremCVagueRegion (β := β) k) z))
        ∂theoremCIntensityAbove κ ν (-(k : ℝ)))) := by
  let U := theoremCVagueRegion (β := β) k
  have hUopen : IsOpen U := by
    simpa only [U] using (isOpen_theoremCVagueRegion (β := β) k)
  let F : (β × WithTop ℝ) →ᵇ ℝ :=
    g.compContinuous ⟨openOnePoint U, continuous_openOnePoint hUopen⟩
  have hF0 : ∀ z, 0 ≤ F z := fun z => hg0 _
  have hfin : ∀ᵐ ξ ∂sigmaFinitePPPInitialLaw (theoremCIntensitySlab κ ν) (k + 1),
      ξ Set.univ < (⊤ : ℝ≥0∞) := by
    rw [sigmaFinitePPPInitialLaw, ae_map_iff
      (measurable_sigmaFinitePPPInitialConfiguration (k + 1)).aemeasurable
      (measurableSet_lt (Measure.measurable_coe MeasurableSet.univ) measurable_const)]
    exact Filter.Eventually.of_forall fun ω =>
      lt_top_iff_ne_top.mpr (sigmaFinitePPPInitialConfiguration_univ_ne_top (k + 1) ω)
  calc
    (∫ v : VagueCoordinates (theoremCVagueRegion (β := β)),
        Real.exp (-(vagueIntegral g hg (v k)))
        ∂(theoremCGlobalVagueLaw κ ν : Measure _)) =
      ∫ q : VagueClass U, Real.exp (-(vagueIntegral g hg q)) ∂
        Measure.map (fun v : VagueCoordinates (theoremCVagueRegion (β := β)) => v k)
          (theoremCGlobalVagueLaw κ ν : Measure _) := by
      symm
      exact integral_map_exp_neg_vagueIntegral
        (φ := fun v : VagueCoordinates (theoremCVagueRegion (β := β)) => v k)
        (measurable_pi_apply k) (theoremCGlobalVagueLaw κ ν : Measure _) g hg
    _ = ∫ q : VagueClass U, Real.exp (-(vagueIntegral g hg q)) ∂
        Measure.map (finiteMeasureVagueOfMeasure U)
          (sigmaFinitePPPInitialLaw (theoremCIntensitySlab κ ν) (k + 1)) := by
      rw [map_eval_theoremCGlobalVagueLaw_integer κ ν k]
      rfl
    _ = ∫ ξ, Real.exp (-(vagueIntegral g hg (finiteMeasureVagueOfMeasure U ξ))) ∂
        sigmaFinitePPPInitialLaw (theoremCIntensitySlab κ ν) (k + 1) := by
      exact integral_map_exp_neg_vagueIntegral
        (measurable_finiteMeasureVagueOfMeasure hUopen)
        (sigmaFinitePPPInitialLaw (theoremCIntensitySlab κ ν) (k + 1)) g hg
    _ = ∫ ξ, finitePPPLaplaceIntegrand F ξ ∂
        sigmaFinitePPPInitialLaw (theoremCIntensitySlab κ ν) (k + 1) := by
      apply integral_congr_ae
      filter_upwards [hfin] with ξ hξ
      change Real.exp (-(vagueIntegral g hg (finiteMeasureVagueOfMeasure U ξ))) =
        Real.exp (-(∫ z, F z ∂ξ))
      congr 1
      rw [finiteMeasureVagueOfMeasure,
        vagueIntegral_vagueOfFiniteMeasure_comp_openOnePoint hUopen g hg]
      rw [finiteMeasureRestrict_toMeasure_of_lt_top hξ, Measure.restrict_univ]
      rfl
    _ = _ := by
      rw [integral_sigmaFinitePPPInitialLaw_exp_neg (theoremCIntensitySlab κ ν)
        F.continuous.measurable hF0 (k + 1), sum_range_theoremCIntensitySlab_integer κ ν k]
      rfl

lemma integral_theoremCGlobalVagueLaw_exp_neg_eq_global
    (κ : ℝ≥0) (ν : Measure β) [IsFiniteMeasure ν]
    (f : (β × WithTop ℝ) →ᵇ ℝ) (hf : HasCompactSupport f) :
    ∃ k : ℕ, ∃ (g : OnePoint (theoremCVagueRegion (β := β) k) →ᵇ ℝ)
      (hg : g OnePoint.infty = 0),
      (∫ v : VagueCoordinates (theoremCVagueRegion (β := β)), Real.exp (-(vagueIntegral g hg (v k)))
        ∂(theoremCGlobalVagueLaw κ ν : Measure _)) =
      ∫ ξ, Real.exp (-(∫ z, f z ∂ξ)) ∂theoremCGlobalPointProcess κ ν := by
  obtain ⟨k, hk⟩ := exists_theoremCVagueRegion_tsupport hf
  have hfK : ∀ z, z ∉ tsupport (f : β × WithTop ℝ → ℝ) → f z = 0 :=
    fun _ hz => image_eq_zero_of_notMem_tsupport hz
  let g := zeroExtendedBoundedTest (U := theoremCVagueRegion (β := β) k)
    hf.isCompact hk f hfK
  have hg : g OnePoint.infty = 0 :=
    zeroExtendedBoundedTest_infty hf.isCompact hk f hfK
  refine ⟨k, g, hg, ?_⟩
  change (∫ v : VagueCoordinates (theoremCVagueRegion (β := β)), Real.exp (-(vagueIntegral g hg (v k))) ∂
    Measure.map globalVagueCoordinates (theoremCGlobalPointProcess κ ν)) = _
  have htest : AEStronglyMeasurable
      (fun v : VagueCoordinates (theoremCVagueRegion (β := β)) =>
        Real.exp (-(vagueIntegral g hg (v k))))
      (Measure.map globalVagueCoordinates (theoremCGlobalPointProcess κ ν)) :=
    (Real.continuous_exp.measurable.comp
      (((measurable_vagueIntegral g hg).comp (measurable_pi_apply k)).neg)).aestronglyMeasurable
  rw [integral_map measurable_globalVagueCoordinates.aemeasurable htest]
  apply integral_congr_ae
  have hfin : ∀ᵐ ξ ∂theoremCGlobalPointProcess κ ν,
      ξ (theoremCVagueRegion (β := β) k) < (⊤ : ℝ≥0∞) :=
    ae_theoremCGlobalPointProcess_ne_top_of_subset_Ioi κ ν
      (isOpen_theoremCVagueRegion k).measurableSet
      (x := -(k : ℝ)) (fun _ hz => hz)
  filter_upwards [hfin] with ξ hξ
  have hrestrict : (finiteMeasureRestrict (theoremCVagueRegion (β := β) k) ξ :
      Measure (β × WithTop ℝ)) = ξ.restrict (theoremCVagueRegion (β := β) k) :=
    finiteMeasureRestrict_toMeasure_of_lt_top hξ
  calc
    Real.exp (-(vagueIntegral g hg (globalVagueCoordinates ξ k))) =
        Real.exp (-(∫ z, f z ∂(finiteMeasureRestrict (theoremCVagueRegion k) ξ :
          Measure (β × WithTop ℝ)))) := by
      rw [show globalVagueCoordinates ξ k = vagueOfFiniteMeasure
        (theoremCVagueRegion (β := β) k)
          (finiteMeasureRestrict (theoremCVagueRegion (β := β) k) ξ) from rfl]
      rw [vagueIntegral_vagueOfFiniteMeasure (isOpen_theoremCVagueRegion k)
        hf.isCompact hk f hfK]
    _ = Real.exp (-(∫ z, f z ∂ξ.restrict (theoremCVagueRegion (β := β) k))) := by
      rw [hrestrict]
    _ = Real.exp (-(∫ z, f z ∂ξ)) := by
      rw [← integral_indicator (isOpen_theoremCVagueRegion k).measurableSet]
      congr 2
      apply integral_congr_ae
      filter_upwards [] with z
      by_cases hz : z ∈ theoremCVagueRegion (β := β) k
      · simp [Set.indicator_of_mem hz]
      · have hzK : z ∉ tsupport (f : β × WithTop ℝ → ℝ) := fun h => hz (hk h)
        simp [Set.indicator_of_notMem hz, hfK z hzK]

/-- **Exact global target transform in vague coordinates.**  The coordinate
law constructed above has precisely the compact-support Laplace functional of
the global Theorem C PPP. -/
theorem integral_theoremCGlobalVagueLaw_exp_neg
    (κ : ℝ≥0) (ν : Measure β) [IsFiniteMeasure ν]
    (f : (β × WithTop ℝ) →ᵇ ℝ) (hf : HasCompactSupport f)
    (hf0 : ∀ z, 0 ≤ f z) :
    ∃ k : ℕ, ∃ (g : OnePoint (theoremCVagueRegion (β := β) k) →ᵇ ℝ)
      (hg : g OnePoint.infty = 0),
      (∫ v : VagueCoordinates (theoremCVagueRegion (β := β)), Real.exp (-(vagueIntegral g hg (v k)))
        ∂(theoremCGlobalVagueLaw κ ν : Measure _)) =
      Real.exp (-(∫ z, 1 - Real.exp (-f z) ∂theoremCIntensity κ ν)) := by
  obtain ⟨k, g, hg, h⟩ := integral_theoremCGlobalVagueLaw_exp_neg_eq_global κ ν f hf
  refine ⟨k, g, hg, ?_⟩
  rw [h]
  change (∫ ξ, finitePPPLaplaceIntegrand f ξ ∂theoremCGlobalPointProcess κ ν) = _
  exact integral_theoremCGlobalPointProcess_exp_neg κ ν hf f.continuous.measurable hf0

end GlobalCoordinates

#print axioms Berw.finiteMeasureRestrict
#print axioms Berw.measurable_finiteMeasureRestrict
#print axioms Berw.measurable_vagueIntegral
#print axioms Berw.measurable_exp_neg_vagueIntegral
#print axioms Berw.integral_map_exp_neg_vagueIntegral
#print axioms Berw.globalVagueCoordinates
#print axioms Berw.measurable_globalVagueCoordinates
#print axioms Berw.theoremCGlobalVagueLaw
#print axioms Berw.vagueIntegral_vagueOfFiniteMeasure_comp_openOnePoint
#print axioms Berw.map_eval_theoremCGlobalVagueLaw_integer
#print axioms Berw.integral_eval_theoremCGlobalVagueLaw_integer_exp_neg
#print axioms Berw.integral_theoremCGlobalVagueLaw_exp_neg_eq_global
#print axioms Berw.integral_theoremCGlobalVagueLaw_exp_neg
