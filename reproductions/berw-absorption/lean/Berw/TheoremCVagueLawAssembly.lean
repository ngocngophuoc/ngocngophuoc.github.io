import Berw.FiniteVagueTests
import Berw.GlobalTargetTightness
import Berw.AlternativeLaplace
import Berw.TheoremCCompactSupportLimit
import Berw.TheoremCLaplaceTopology

/-!
# Phase 8.3 direct assembly components

The convergence theorem here is test-by-test Laplace convergence for the exact
actual projective laws.  It is not yet the final weak-convergence assertion.
No new convergence premise or topological hypothesis on `β` is introduced.
-/

namespace Berw.Phase83

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators BoundedContinuousFunction Topology ENNReal NNReal OnePoint

set_option autoImplicit false
set_option maxHeartbeats 800000

open Berw
open VagueCoordinateTest

/-- Continuous cemetery-free evaluations make the exact projective state
Hausdorff as soon as each compactified coordinate has outer approximation. -/
theorem t2Space_vagueCoordinates_of_outer_onePoint
    {X : Type*} [TopologicalSpace X] {U : ℕ → Set X}
    [∀ k, HasOuterApproxClosed (OnePoint (U k))] :
    T2Space (VagueCoordinates U) := by
  constructor
  intro v w hvw
  obtain ⟨L, hL⟩ : ∃ L : Family U, evalFamily L v ≠ evalFamily L w := by
    by_contra! hall
    exact hvw (VagueCoordinateTest.evalFamily_separatesPoints v w hall)
  obtain ⟨s, t, hs, ht, hLs, hLt, hst⟩ := t2_separation hL
  exact ⟨evalFamily L ⁻¹' s, evalFamily L ⁻¹' t,
    hs.preimage (continuous_evalFamily L), ht.preimage (continuous_evalFamily L),
    hLs, hLt, hst.preimage (evalFamily L)⟩

section ActualLaplace

local instance phase83WindowMeasurableSpace (m : ℕ) (ι : Type*) :
    MeasurableSpace (Window m ι) := ⊤

variable {β : Type*} [TopologicalSpace β] [MeasurableSpace β] [BorelSpace β]
  [T2Space β] [MeasurableSingletonClass β] [CompactSpace β] [Inhabited β]

/-- The exact actual disappearance law, packaged as a probability law. -/
noncomputable def actualVagueLaw {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (m : ℕ) (J : Finset ℕ) (pos : Fin (m + 1) → β) (lam memory scale : ℝ) :
    ProbabilityMeasure (VagueCoordinates (theoremCVagueRegion (β := β))) :=
  ⟨Measure.map (fun ξ : ℕ → Window (m + 1) (Fin (m + 1)) =>
      disappearanceVagueCoordinates ξ pos lam memory scale)
      (selectedBerwPathMeasure hp0 hp1 m J),
    Measure.isProbabilityMeasure_map
      (measurable_disappearanceVagueCoordinates pos lam memory scale).aemeasurable⟩

@[simp] lemma actualVagueLaw_toMeasure {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (m : ℕ) (J : Finset ℕ) (pos : Fin (m + 1) → β) (lam memory scale : ℝ) :
    (actualVagueLaw hp0 hp1 m J pos lam memory scale :
      Measure (VagueCoordinates (theoremCVagueRegion (β := β)))) =
    Measure.map (fun ξ : ℕ → Window (m + 1) (Fin (m + 1)) =>
      disappearanceVagueCoordinates ξ pos lam memory scale)
      (selectedBerwPathMeasure hp0 hp1 m J) := rfl

/-- On the global PPP's full-measure local-finiteness event, every finite
formal coordinate sum is integration of its common raw compact-support test. -/
theorem evalFamily_globalVagueCoordinates_of_forall_ne_top
    (L : Family (theoremCVagueRegion (β := β)))
    (ξ : Measure (β × WithTop ℝ))
    (hξ : ∀ k, ξ (theoremCVagueRegion (β := β) k) < ⊤) :
    evalFamily L (globalVagueCoordinates ξ) =
      ∫ z, rawFamily isOpen_theoremCVagueRegion L z ∂ξ := by
  letI := isFiniteMeasureOnCompacts_of_forall_vagueRegion_ne_top ξ hξ
  induction L with
  | nil => simp
  | cons t L ih =>
      simp only [evalFamily_cons, eval, rawFamily_cons,
        BoundedContinuousFunction.add_apply]
      rw [integral_add]
      · rw [← ih]
        congr 1
        exact t.eval_globalVagueCoordinates_of_ne_top ξ (hξ t.cutoff)
      · exact (t.rawTest isOpen_theoremCVagueRegion).continuous.integrable_of_hasCompactSupport
          t.hasCompactSupport_rawTest
      · exact (rawFamily isOpen_theoremCVagueRegion L).continuous.integrable_of_hasCompactSupport
          (hasCompactSupport_rawFamily L)

/-- Exact source expectation for an arbitrary finite formal coordinate sum. -/
theorem integral_actualVagueLaw_exp_neg_evalFamily {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (m : ℕ) (J : Finset ℕ)
    (pos : Fin (m + 1) → β) (lam memory scale : ℝ)
    (L : Family (theoremCVagueRegion (β := β))) :
    (∫ v, Real.exp (-(evalFamily L v))
      ∂(actualVagueLaw hp0 hp1 m J pos lam memory scale : Measure _)) =
    ∫ ξ, Real.exp (-(∫ z, rawFamily isOpen_theoremCVagueRegion L z
      ∂disappearancePointMeasure ξ Finset.univ pos lam memory scale))
      ∂selectedBerwPathMeasure hp0 hp1 m J := by
  rw [actualVagueLaw_toMeasure]
  have htest : AEStronglyMeasurable (fun v => Real.exp (-(evalFamily L v)))
      (Measure.map (fun ξ : ℕ → Window (m + 1) (Fin (m + 1)) =>
        disappearanceVagueCoordinates ξ pos lam memory scale)
        (selectedBerwPathMeasure hp0 hp1 m J)) :=
    (Real.continuous_exp.measurable.comp
      (measurable_evalFamily L).neg).aestronglyMeasurable
  rw [integral_map
    (measurable_disappearanceVagueCoordinates pos lam memory scale).aemeasurable htest]
  apply integral_congr_ae
  filter_upwards [] with ξ
  rw [evalFamily_disappearanceVagueCoordinates]

/-- Exact target expectation for the same finite formal coordinate sum. -/
theorem integral_globalVagueLaw_exp_neg_evalFamily
    (κ : ℝ≥0) (ν : Measure β) [IsFiniteMeasure ν]
    (L : Family (theoremCVagueRegion (β := β))) :
    (∫ v, Real.exp (-(evalFamily L v))
      ∂(theoremCGlobalVagueLaw κ ν : Measure _)) =
    ∫ ξ, finitePPPLaplaceIntegrand
      (rawFamily isOpen_theoremCVagueRegion L) ξ ∂theoremCGlobalPointProcess κ ν := by
  change (∫ v, Real.exp (-(evalFamily L v)) ∂
    Measure.map globalVagueCoordinates (theoremCGlobalPointProcess κ ν)) = _
  have htest : AEStronglyMeasurable (fun v => Real.exp (-(evalFamily L v)))
      (Measure.map globalVagueCoordinates (theoremCGlobalPointProcess κ ν)) :=
    (Real.continuous_exp.measurable.comp
      (measurable_evalFamily L).neg).aestronglyMeasurable
  rw [integral_map measurable_globalVagueCoordinates.aemeasurable htest]
  apply integral_congr_ae
  have hfin : ∀ᵐ ξ ∂theoremCGlobalPointProcess κ ν,
      ∀ k, ξ (theoremCVagueRegion (β := β) k) < ⊤ := by
    rw [ae_all_iff]
    intro k
    exact ae_theoremCGlobalPointProcess_ne_top_of_subset_Ioi κ ν
      (isOpen_theoremCVagueRegion k).measurableSet (x := -(k : ℝ)) (fun _ hz => hz)
  filter_upwards [hfin] with ξ hξ
  rw [evalFamily_globalVagueCoordinates_of_forall_ne_top L ξ hξ]
  rfl

/-- **Fixed-root test-by-test actual Laplace convergence.**  The additive
index is a finite list, its raw sum has compact support, and the target is the
constructed global law on the identical projective coordinate type. -/
theorem tendsto_evalFamily_actualVagueLaw_of_root
    {p B M : ℝ} [OpensMeasurableSpace β] [FirstCountableTopology β]
    (hp : 0 < p) (hp1 : p < 1) (hB : 0 < B) (hM : 0 < M)
    (lam : ℝ) (hlam : 0 < lam) (hlamroot : p * (Real.exp lam - 1) = lam)
    (a : ℕ → ℝ) (ha : Tendsto a atTop atTop)
    (ha_le : ∀ m, a m ≤ (((m + 1 : ℕ) : ℝ)))
    (J : ℕ → Finset ℕ) (hJ : ∀ m, ∀ j ∈ J m, 1 ≤ j ∧ j ≤ m + 1)
    (pos : (m : ℕ) → Fin (m + 1) → β) (ν : FiniteMeasure β)
    (L : Family (theoremCVagueRegion (β := β)))
    (hV : ∀ m, ∑ j ∈ J m, weight p lam ((j : ℝ) / (((m + 1 : ℕ) : ℝ))) ≤ M * a m)
    (hprofile : Tendsto (fun m => initialProfileFiniteMeasure (a m)
      (initialPositionWeights p lam (J m)) (pos m)) atTop (𝓝 ν)) :
    Tendsto (fun m => ∫ v, Real.exp (-(evalFamily L v))
      ∂(actualVagueLaw hp.le hp1.le m (J m) (pos m) lam
        (((m + 1 : ℕ) : ℝ)) (a m) : Measure _)) atTop
    (𝓝 (∫ v, Real.exp (-(evalFamily L v))
      ∂(theoremCGlobalVagueLaw
        ⟨kappa p lam, (R10.kappa_pos_of_root hp hp1 hlam).le⟩
        (ν : Measure β) : Measure _))) := by
  simp_rw [integral_actualVagueLaw_exp_neg_evalFamily]
  have htarget := integral_globalVagueLaw_exp_neg_evalFamily (β := β)
    (⟨kappa p lam, (R10.kappa_pos_of_root hp hp1 hlam).le⟩ : ℝ≥0)
    (ν : Measure β) L
  rw [htarget]
  exact tendsto_compactSupport_selectedThreshold_global_of_root
    hp hp1 hB hM lam hlam hlamroot a ha ha_le J hJ pos ν
    (rawFamily isOpen_theoremCVagueRegion L).continuous
    (hasCompactSupport_rawFamily L) (rawFamily_nonneg isOpen_theoremCVagueRegion L)
    hV hprofile

/-- Existential-root form, with the root supplied by `exists_unique_lambda`. -/
theorem exists_tendsto_evalFamily_actualVagueLaw
    {p B M : ℝ} [OpensMeasurableSpace β] [FirstCountableTopology β]
    (hp : 0 < p) (hp1 : p < 1) (hB : 0 < B) (hM : 0 < M)
    (a : ℕ → ℝ) (ha : Tendsto a atTop atTop)
    (ha_le : ∀ m, a m ≤ (((m + 1 : ℕ) : ℝ)))
    (J : ℕ → Finset ℕ) (hJ : ∀ m, ∀ j ∈ J m, 1 ≤ j ∧ j ≤ m + 1)
    (pos : (m : ℕ) → Fin (m + 1) → β) (ν : FiniteMeasure β)
    (L : Family (theoremCVagueRegion (β := β))) :
    ∃ lam : ℝ, ∃ hlam : 0 < lam, p * (Real.exp lam - 1) = lam ∧
      ((∀ m, ∑ j ∈ J m, weight p lam ((j : ℝ) / (((m + 1 : ℕ) : ℝ))) ≤ M * a m) →
        Tendsto (fun m => initialProfileFiniteMeasure (a m)
          (initialPositionWeights p lam (J m)) (pos m)) atTop (𝓝 ν) →
        Tendsto (fun m => ∫ v, Real.exp (-(evalFamily L v))
          ∂(actualVagueLaw hp.le hp1.le m (J m) (pos m) lam
            (((m + 1 : ℕ) : ℝ)) (a m) : Measure _)) atTop
        (𝓝 (∫ v, Real.exp (-(evalFamily L v))
          ∂(theoremCGlobalVagueLaw
            ⟨kappa p lam, (R10.kappa_pos_of_root hp hp1 hlam).le⟩
            (ν : Measure β) : Measure _)))) := by
  obtain ⟨lam, hlam, hroot⟩ := (exists_unique_lambda hp hp1).exists
  refine ⟨lam, hlam, hroot, ?_⟩
  intro hV hprofile
  exact tendsto_evalFamily_actualVagueLaw_of_root hp hp1 hB hM
    lam hlam hroot a ha ha_le J hJ pos ν L hV hprofile

/-- Supporting assembly, deliberately suffixed `of_interfaces`: this is not the
unconditional public theorem.  Only whole-state Borel compatibility and outer
approximation on the individual one-point compactifications remain explicit.
The latter gives separation and hence Hausdorffness of the whole state. -/
theorem tendsto_actualVagueLaw_of_root_of_interfaces
    {p B M : ℝ} [OpensMeasurableSpace β] [FirstCountableTopology β]
    [BorelSpace (VagueCoordinates (theoremCVagueRegion (β := β)))]
    [∀ k, HasOuterApproxClosed (OnePoint (theoremCVagueRegion (β := β) k))]
    (hp : 0 < p) (hp1 : p < 1) (hB : 0 < B) (hM : 0 < M)
    (lam : ℝ) (hlam : 0 < lam) (hlamroot : p * (Real.exp lam - 1) = lam)
    (a : ℕ → ℝ) (ha : Tendsto a atTop atTop)
    (ha_le : ∀ m, a m ≤ (((m + 1 : ℕ) : ℝ)))
    (J : ℕ → Finset ℕ) (hJ : ∀ m, ∀ j ∈ J m, 1 ≤ j ∧ j ≤ m + 1)
    (pos : (m : ℕ) → Fin (m + 1) → β) (ν : FiniteMeasure β)
    (hV : ∀ m, ∑ j ∈ J m, weight p lam ((j : ℝ) / (((m + 1 : ℕ) : ℝ))) ≤ M * a m)
    (hprofile : Tendsto (fun m => initialProfileFiniteMeasure (a m)
      (initialPositionWeights p lam (J m)) (pos m)) atTop (𝓝 ν)) :
    Tendsto (fun m => actualVagueLaw hp.le hp1.le m (J m) (pos m) lam
      (((m + 1 : ℕ) : ℝ)) (a m)) atTop
    (𝓝 (theoremCGlobalVagueLaw
      ⟨kappa p lam, (R10.kappa_pos_of_root hp hp1 hlam).le⟩ (ν : Measure β))) := by
  letI := t2Space_vagueCoordinates_of_outer_onePoint
    (U := theoremCVagueRegion (β := β))
  have hsource : IsTightMeasureSet {(actualVagueLaw hp.le hp1.le m (J m) (pos m) lam
      (((m + 1 : ℕ) : ℝ)) (a m) : Measure
        (VagueCoordinates (theoremCVagueRegion (β := β)))) | m} := by
    change IsTightMeasureSet (Set.range (fun m =>
      Measure.map (fun ξ : ℕ → Window (m + 1) (Fin (m + 1)) =>
        disappearanceVagueCoordinates ξ (pos m) lam (((m + 1 : ℕ) : ℝ)) (a m))
        (selectedBerwPathMeasure hp.le hp1.le m (J m))))
    exact isTightMeasureSet_disappearanceVagueCoordinates
      hp hp1 hM hlam hlamroot a ha ha_le J hJ pos hV
  have htarget := isTightMeasureSet_theoremCGlobalVagueLaw (β := β)
    (⟨kappa p lam, (R10.kappa_pos_of_root hp hp1 hlam).le⟩ : ℝ≥0) (ν : Measure β)
  apply ProbabilityMeasure.tendsto_of_tight_of_laplace_of_tight_noOuter hsource htarget
    (fun L : Family (theoremCVagueRegion (β := β)) => evalFamily L)
    continuous_evalFamily evalFamily_nonneg
  · intro L₁ L₂
    exact ⟨L₁ ++ L₂, evalFamily_append L₁ L₂⟩
  · exact VagueCoordinateTest.evalFamily_separatesPoints
  · intro L
    exact tendsto_evalFamily_actualVagueLaw_of_root hp hp1 hB hM
      lam hlam hlamroot a ha ha_le J hJ pos ν L hV hprofile

/-- Existential-root form of the explicitly conditional supporting assembly. -/
theorem exists_tendsto_actualVagueLaw_of_interfaces
    {p B M : ℝ} [OpensMeasurableSpace β] [FirstCountableTopology β]
    [BorelSpace (VagueCoordinates (theoremCVagueRegion (β := β)))]
    [∀ k, HasOuterApproxClosed (OnePoint (theoremCVagueRegion (β := β) k))]
    (hp : 0 < p) (hp1 : p < 1) (hB : 0 < B) (hM : 0 < M)
    (a : ℕ → ℝ) (ha : Tendsto a atTop atTop)
    (ha_le : ∀ m, a m ≤ (((m + 1 : ℕ) : ℝ)))
    (J : ℕ → Finset ℕ) (hJ : ∀ m, ∀ j ∈ J m, 1 ≤ j ∧ j ≤ m + 1)
    (pos : (m : ℕ) → Fin (m + 1) → β) (ν : FiniteMeasure β) :
    ∃ lam : ℝ, ∃ hlam : 0 < lam, p * (Real.exp lam - 1) = lam ∧
      ((∀ m, ∑ j ∈ J m, weight p lam ((j : ℝ) / (((m + 1 : ℕ) : ℝ))) ≤ M * a m) →
        Tendsto (fun m => initialProfileFiniteMeasure (a m)
          (initialPositionWeights p lam (J m)) (pos m)) atTop (𝓝 ν) →
        Tendsto (fun m => actualVagueLaw hp.le hp1.le m (J m) (pos m) lam
          (((m + 1 : ℕ) : ℝ)) (a m)) atTop
        (𝓝 (theoremCGlobalVagueLaw
          ⟨kappa p lam, (R10.kappa_pos_of_root hp hp1 hlam).le⟩ (ν : Measure β)))) := by
  obtain ⟨lam, hlam, hroot⟩ := (exists_unique_lambda hp hp1).exists
  refine ⟨lam, hlam, hroot, ?_⟩
  intro hV hprofile
  exact tendsto_actualVagueLaw_of_root_of_interfaces hp hp1 hB hM
    lam hlam hroot a ha ha_le J hJ pos ν hV hprofile

end ActualLaplace
end Berw.Phase83

#print axioms Berw.Phase83.t2Space_vagueCoordinates_of_outer_onePoint
#print axioms Berw.Phase83.actualVagueLaw
#print axioms Berw.Phase83.evalFamily_globalVagueCoordinates_of_forall_ne_top
#print axioms Berw.Phase83.integral_actualVagueLaw_exp_neg_evalFamily
#print axioms Berw.Phase83.integral_globalVagueLaw_exp_neg_evalFamily
#print axioms Berw.Phase83.tendsto_evalFamily_actualVagueLaw_of_root
#print axioms Berw.Phase83.exists_tendsto_evalFamily_actualVagueLaw
#print axioms Berw.Phase83.tendsto_actualVagueLaw_of_root_of_interfaces
#print axioms Berw.Phase83.exists_tendsto_actualVagueLaw_of_interfaces
