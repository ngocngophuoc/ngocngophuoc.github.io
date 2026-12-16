import Berw.TheoremCHeightIntegral
import Berw.TheoremCCompactTailPPP

/-!
# Unconditional adapter from the actual finite-tail limit to the global PPP

The height/intensity identity is supplied by `TheoremCHeightIntegral` (member
m1, direction d1).  The PPP specialization and limit transport are supplied by
`TheoremCCompactTailPPP`.  No height-density argument is repeated here.
-/

namespace Berw

open scoped BigOperators ENNReal NNReal Topology
open MeasureTheory ProbabilityTheory Set Filter

set_option autoImplicit false
set_option maxHeartbeats 800000

/-- Full-intensity integer projective joint transform, with the height
integral discharged by the verified d1 theorem. -/
theorem integral_map_restrict_theoremCGlobalPointProcess_integer_joint_tail_actual
    {α δ β : Type*} [Fintype α] [DecidableEq α] [Fintype δ] [DecidableEq δ]
    [MeasurableSpace β] [MeasurableSingletonClass β] [Inhabited β]
    [TopologicalSpace β] [BorelSpace β]
    (κ : ℝ≥0) (ν : Measure β) [IsFiniteMeasure ν] (K : ℕ) (L : ℝ)
    (u : α → ℝ) (f : α → δ → β → ℝ) (τ : δ → ℝ)
    (hu : ∀ r, 0 ≤ u r) (hf : ∀ r k s, 0 ≤ f r k s)
    (hfm : ∀ r k, Measurable (f r k)) (hL : ∀ k, L ≤ τ k)
    (hcut : -(K : ℝ) ≤ L) :
    (∫ ξ, Real.exp (-∑ r, u r * markedTailLintegralPPP (markedTailTest (f r) τ) ξ)
      ∂Measure.map (fun ξ => ξ.restrict (theoremCIntegerUpperRegion K))
        (theoremCGlobalPointProcess κ ν)) =
      Real.exp (-((κ : ℝ) * ∫ s, laplaceInner
        (combinedTailCoefficients u f) (combinedTailThresholds τ) s ∂ν)) := by
  apply integral_map_restrict_theoremCGlobalPointProcess_integer_joint_tail_full
    κ ν K L u f τ hu hf hfm hL hcut
  exact integral_theoremCIntensity_markedTailTest κ (ν : Measure β) L
    (combinedTailCoefficients u f) (combinedTailThresholds τ)
    (fun q => measurable_const.mul (hfm q.1 q.2))
    (fun q s => mul_nonneg (hu q.1) (hf q.1 q.2 s)) (fun q => hL q.2)

/-- **Actual joint finite-tail limit to the genuine global marked PPP.**  This
is the pointwise transform limit for every finite family of nonnegative
continuous tail coefficients.  It is not a claim of vague convergence. -/
theorem exists_tendsto_joint_selectedThreshold_markedLaplace_global
    {p B M : ℝ} {α δ β : Type*} [Fintype α] [DecidableEq α]
    [Fintype δ] [DecidableEq δ]
    [MeasurableSpace β] [MeasurableSingletonClass β] [Inhabited β]
    [TopologicalSpace β] [OpensMeasurableSpace β] [BorelSpace β]
    [CompactSpace β] [FirstCountableTopology β]
    (hp : 0 < p) (hp1 : p < 1) (hB : 0 < B) (hM : 0 < M)
    (a : ℕ → ℝ) (ha : Tendsto a atTop atTop)
    (ha_le : ∀ m, a m ≤ (((m + 1 : ℕ) : ℝ)))
    (J : ℕ → Finset ℕ)
    (hJ : ∀ m, ∀ j ∈ J m, 1 ≤ j ∧ j ≤ m + 1)
    (pos : (m : ℕ) → Fin (m + 1) → β)
    (ν : FiniteMeasure β) (u : α → ℝ) (f : α → δ → β → ℝ) (τ : δ → ℝ) (L : ℝ)
    (hu : ∀ r, 0 ≤ u r) (hτB : ∀ k, |τ k| ≤ B)
    (hfc : ∀ r k, Continuous (f r k)) (hf : ∀ r k s, 0 ≤ f r k s)
    (hL : ∀ k, L ≤ τ k) :
    ∃ lam : ℝ, ∃ hlam : 0 < lam, p * (Real.exp lam - 1) = lam ∧
      ((∀ m, ∑ j ∈ J m, weight p lam ((j : ℝ) / (((m + 1 : ℕ) : ℝ))) ≤
          M * a m) →
        Tendsto (fun m => initialProfileFiniteMeasure (a m)
          (initialPositionWeights p lam (J m)) (pos m)) atTop (𝓝 ν) →
        Tendsto (fun m => ∫ ξ, Real.exp (-∑ r, u r * (∫ z, markedTailTest (f r) τ z
            ∂disappearancePointMeasure ξ Finset.univ (pos m) lam
              (((m + 1 : ℕ) : ℝ)) (a m)))
          ∂selectedBerwPathMeasure hp.le hp1.le m (J m)) atTop
          (𝓝 (∫ ξ, finitePPPLaplaceIntegrand
            (markedTailTest (combinedTailCoefficients u f) (combinedTailThresholds τ)) ξ
            ∂theoremCGlobalPointProcess
              ⟨kappa p lam, (R10.kappa_pos_of_root hp hp1 hlam).le⟩ (ν : Measure β)))) := by
  apply exists_tendsto_joint_selectedThreshold_markedLaplace_to_global
    hp hp1 hB hM a ha ha_le J hJ pos ν u f τ L hu hτB hfc hf hL
  intro κ
  exact integral_theoremCIntensity_markedTailTest κ (ν : Measure β) L
    (combinedTailCoefficients u f) (combinedTailThresholds τ)
    (fun q => measurable_const.mul (hfc q.1 q.2).measurable)
    (fun q s => mul_nonneg (hu q.1) (hf q.1 q.2 s)) (fun q => hL q.2)

end Berw

#print axioms Berw.integral_map_restrict_theoremCGlobalPointProcess_integer_joint_tail_actual
#print axioms Berw.exists_tendsto_joint_selectedThreshold_markedLaplace_global
