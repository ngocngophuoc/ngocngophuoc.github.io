import Berw.Phase85Network
import Berw.ReducedAssembly

/-!
# Phase 8.5 assembly on the paper's concrete metric host

The spatial host is `Set.Icc (0 : ℝ) 1`.  Every remaining analytic interface is
an input; the two analytic inputs `hV` and `hprofile` are exactly those of the
Phase 8.3 assembly.  Borel compatibility and Hausdorff separation are proved,
not added as hypotheses.
-/

namespace Berw.Phase85

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators BoundedContinuousFunction Topology ENNReal NNReal OnePoint unitInterval
set_option autoImplicit false
set_option maxHeartbeats 800000
open Berw Berw.Phase83 VagueCoordinateTest

abbrev MetricUnitInterval : Type := Set.Icc (0 : ℝ) 1

local instance phase85WindowMeasurableSpace (m : ℕ) (ι : Type*) :
    MeasurableSpace (Window m ι) := ⊤

local instance metricUnitIntervalInhabited : Inhabited MetricUnitInterval :=
  ⟨⟨0, by norm_num, by norm_num⟩⟩

local instance metricRegionLocallyCompact (k : ℕ) : LocallyCompactSpace
    (theoremCVagueRegion (β := MetricUnitInterval) k) :=
  locallyCompactSpace_theoremCVagueRegion k

local instance metricRegionOnePointSecondCountable (k : ℕ) : SecondCountableTopology
    (OnePoint (theoremCVagueRegion (β := MetricUnitInterval) k)) :=
  Phase84Host.secondCountableTopology_onePoint

local instance metricRegionOnePointPseudoMetrizable (k : ℕ) :
    TopologicalSpace.PseudoMetrizableSpace
      (OnePoint (theoremCVagueRegion (β := MetricUnitInterval) k)) :=
  Phase84Host.pseudoMetrizableSpace_onePoint

local instance metricRegionOnePointHasOuter (k : ℕ) : HasOuterApproxClosed
    (OnePoint (theoremCVagueRegion (β := MetricUnitInterval) k)) := inferInstance

local instance metricCoordinatesBorel : BorelSpace (VagueCoordinates
    (theoremCVagueRegion (β := MetricUnitInterval))) :=
  borelSpace_vagueCoordinates (theoremCVagueRegion (β := MetricUnitInterval))

/-- Fixed-root actual projective-vague convergence on the concrete `[0,1]`
spatial host. -/
theorem tendsto_metricUnitInterval_actualVagueLaw_of_root
    {p B M : ℝ}
    (hp : 0 < p) (hp1 : p < 1) (hB : 0 < B) (hM : 0 < M)
    (lam : ℝ) (hlam : 0 < lam) (hlamroot : p * (Real.exp lam - 1) = lam)
    (a : ℕ → ℝ) (ha : Tendsto a atTop atTop)
    (ha_le : ∀ m, a m ≤ (((m + 1 : ℕ) : ℝ)))
    (J : ℕ → Finset ℕ) (hJ : ∀ m, ∀ j ∈ J m, 1 ≤ j ∧ j ≤ m + 1)
    (pos : (m : ℕ) → Fin (m + 1) → MetricUnitInterval) (ν : FiniteMeasure MetricUnitInterval)
    (hV : ∀ m, ∑ j ∈ J m, weight p lam ((j : ℝ) / (((m + 1 : ℕ) : ℝ))) ≤ M * a m)
    (hprofile : Tendsto (fun m => initialProfileFiniteMeasure (a m)
      (initialPositionWeights p lam (J m)) (pos m)) atTop (𝓝 ν)) :
    Tendsto (fun m => actualVagueLaw hp.le hp1.le m (J m) (pos m) lam
      (((m + 1 : ℕ) : ℝ)) (a m)) atTop
    (𝓝 (theoremCGlobalVagueLaw
      ⟨kappa p lam, (R10.kappa_pos_of_root hp hp1 hlam).le⟩ (ν : Measure MetricUnitInterval))) := by
  have hsep : ∀ v w : VagueCoordinates (theoremCVagueRegion (β := MetricUnitInterval)),
      (∀ L : Family (theoremCVagueRegion (β := MetricUnitInterval)),
        evalFamily L v = evalFamily L w) → v = w :=
    evalFamily_separatesPoints
  exact Phase84.tendsto_actualVagueLaw_of_root_of_borel_separation
    hsep hp hp1 hB hM lam hlam hlamroot a ha ha_le J hJ pos ν hV hprofile

/-- Existential-root form.  The root is selected by the existing
`exists_unique_lambda`; no additional convergence premise is introduced. -/
theorem exists_tendsto_metricUnitInterval_actualVagueLaw
    {p B M : ℝ} (hp : 0 < p) (hp1 : p < 1) (hB : 0 < B) (hM : 0 < M)
    (a : ℕ → ℝ) (ha : Tendsto a atTop atTop)
    (ha_le : ∀ m, a m ≤ (((m + 1 : ℕ) : ℝ)))
    (J : ℕ → Finset ℕ) (hJ : ∀ m, ∀ j ∈ J m, 1 ≤ j ∧ j ≤ m + 1)
    (pos : (m : ℕ) → Fin (m + 1) → MetricUnitInterval) (ν : FiniteMeasure MetricUnitInterval) :
    ∃ lam : ℝ, ∃ hlam : 0 < lam, p * (Real.exp lam - 1) = lam ∧
      ((∀ m, ∑ j ∈ J m, weight p lam ((j : ℝ) / (((m + 1 : ℕ) : ℝ))) ≤ M * a m) →
        Tendsto (fun m => initialProfileFiniteMeasure (a m)
          (initialPositionWeights p lam (J m)) (pos m)) atTop (𝓝 ν) →
        Tendsto (fun m => actualVagueLaw hp.le hp1.le m (J m) (pos m) lam
          (((m + 1 : ℕ) : ℝ)) (a m)) atTop
        (𝓝 (theoremCGlobalVagueLaw
          ⟨kappa p lam, (R10.kappa_pos_of_root hp hp1 hlam).le⟩
            (ν : Measure MetricUnitInterval)))) := by
  have hsep : ∀ v w : VagueCoordinates (theoremCVagueRegion (β := MetricUnitInterval)),
      (∀ L : Family (theoremCVagueRegion (β := MetricUnitInterval)),
        evalFamily L v = evalFamily L w) → v = w :=
    evalFamily_separatesPoints
  exact Phase84.exists_tendsto_actualVagueLaw_of_borel_separation
    hsep hp hp1 hB hM a ha ha_le J hJ pos ν

#print axioms Berw.Phase85.tendsto_metricUnitInterval_actualVagueLaw_of_root
#print axioms Berw.Phase85.exists_tendsto_metricUnitInterval_actualVagueLaw

end Berw.Phase85
