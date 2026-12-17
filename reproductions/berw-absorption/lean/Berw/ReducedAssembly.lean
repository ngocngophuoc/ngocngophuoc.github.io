import Berw.TheoremCVagueLawAssembly

/-!
# Phase 8.4 exact reduced-interface assembly

This file does not assert either remaining interface. It records the precise
replacement needed by the no-outer Laplace criterion: Borel compatibility and
Hausdorff separation and the exact cemetery-free test separation on the full,
original `VagueCoordinates` state. There is no `HasOuterApproxClosed` assumption
and no new hypothesis on `β`.
-/

namespace Berw.Phase84

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators BoundedContinuousFunction Topology ENNReal NNReal OnePoint
set_option autoImplicit false
set_option maxHeartbeats 800000
open Berw Berw.Phase83 VagueCoordinateTest

/-- Continuous finite-test evaluation makes the exact coordinate state
Hausdorff whenever those evaluations separate its points. -/
theorem t2Space_vagueCoordinates_of_evalFamily_separating
    {X : Type*} [TopologicalSpace X] {U : ℕ → Set X}
    (hsep : ∀ v w : VagueCoordinates U,
      (∀ L : Family U, evalFamily L v = evalFamily L w) → v = w) :
    T2Space (VagueCoordinates U) := by
  constructor
  intro v w hvw
  obtain ⟨L, hL⟩ : ∃ L : Family U, evalFamily L v ≠ evalFamily L w := by
    by_contra! hall
    exact hvw (hsep v w hall)
  obtain ⟨s, t, hs, ht, hLs, hLt, hst⟩ := t2_separation hL
  exact ⟨evalFamily L ⁻¹' s, evalFamily L ⁻¹' t,
    hs.preimage (continuous_evalFamily L), ht.preimage (continuous_evalFamily L),
    hLs, hLt, hst.preimage (evalFamily L)⟩

section ActualLaplace
local instance phase84WindowMeasurableSpace (m : ℕ) (ι : Type*) :
    MeasurableSpace (Window m ι) := ⊤

variable {β : Type*} [TopologicalSpace β] [MeasurableSpace β] [BorelSpace β]
  [T2Space β] [MeasurableSingletonClass β] [CompactSpace β] [Inhabited β]

theorem tendsto_actualVagueLaw_of_root_of_borel_separation
    {p B M : ℝ} [OpensMeasurableSpace β] [FirstCountableTopology β]
    [BorelSpace (VagueCoordinates (theoremCVagueRegion (β := β)))]
    (hsep : ∀ v w : VagueCoordinates (theoremCVagueRegion (β := β)),
      (∀ L : Family (theoremCVagueRegion (β := β)), evalFamily L v = evalFamily L w) → v = w)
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
  letI := t2Space_vagueCoordinates_of_evalFamily_separating hsep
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
  · exact hsep
  · intro L
    exact tendsto_evalFamily_actualVagueLaw_of_root hp hp1 hB hM
      lam hlam hlamroot a ha ha_le J hJ pos ν L hV hprofile

theorem exists_tendsto_actualVagueLaw_of_borel_separation
    {p B M : ℝ} [OpensMeasurableSpace β] [FirstCountableTopology β]
    [BorelSpace (VagueCoordinates (theoremCVagueRegion (β := β)))]
    (hsep : ∀ v w : VagueCoordinates (theoremCVagueRegion (β := β)),
      (∀ L : Family (theoremCVagueRegion (β := β)), evalFamily L v = evalFamily L w) → v = w)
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
  exact tendsto_actualVagueLaw_of_root_of_borel_separation hsep hp hp1 hB hM
    lam hlam hroot a ha ha_le J hJ pos ν hV hprofile

end ActualLaplace
end Berw.Phase84

#print axioms Berw.Phase84.t2Space_vagueCoordinates_of_evalFamily_separating
#print axioms Berw.Phase84.tendsto_actualVagueLaw_of_root_of_borel_separation
#print axioms Berw.Phase84.exists_tendsto_actualVagueLaw_of_borel_separation
