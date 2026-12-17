import Berw.TheoremCActualGlobalLimit
import Berw.TheoremCSequenceApprox

/-!
# Actual finite-tail vectors against the genuine global PPP

This module removes the arbitrary target probability space and target Laplace
premise from `tendstoInDistribution_actualTailVector_sequence`.  The target is
an integer upper restriction of `theoremCGlobalPointProcess`; its transform is
proved by the integrated height/intensity identity.
-/

namespace Berw

open scoped BigOperators BoundedContinuousFunction Topology NNReal ENNReal
open MeasureTheory ProbabilityTheory Set Filter Preorder

set_option autoImplicit false
set_option maxHeartbeats 800000

/-- The law of an integer upper restriction of the genuine global marked PPP. -/
noncomputable def theoremCGlobalPointProcessIntegerRestriction
    {β : Type*} [MeasurableSpace β] [MeasurableSingletonClass β] [Inhabited β]
    (κ : ℝ≥0) (ν : Measure β) [IsFiniteMeasure ν] (K : ℕ) :
    Measure (Measure (β × WithTop ℝ)) :=
  Measure.map (fun ξ => ξ.restrict (theoremCIntegerUpperRegion K))
    (theoremCGlobalPointProcess κ ν)

instance isProbabilityMeasure_theoremCGlobalPointProcessIntegerRestriction
    {β : Type*} [MeasurableSpace β] [MeasurableSingletonClass β] [Inhabited β]
    (κ : ℝ≥0) (ν : Measure β) [IsFiniteMeasure ν] (K : ℕ) :
    IsProbabilityMeasure (theoremCGlobalPointProcessIntegerRestriction κ ν K) := by
  unfold theoremCGlobalPointProcessIntegerRestriction
  exact Measure.isProbabilityMeasure_map
    (measurable_measure_restrict (measurableSet_theoremCIntegerUpperRegion K)).aemeasurable

/-- Actual selected-window finite-tail vectors converge in distribution to the
corresponding integrals under a bounded-below restriction of the genuine
global marked PPP.  Unlike the generic sequence theorem, this statement has no
arbitrary target random vector, no target-law premise, and no `hZlap` premise.
All source indices, including the early ones, are covered by the tightness
theorem used in the proof. -/
theorem tendstoInDistribution_actualTailVector_global_sequence
    {p B M : ℝ} {α δ β : Type*} [Fintype α] [DecidableEq α]
    [Fintype δ] [DecidableEq δ] [MeasurableSpace β] [MeasurableSingletonClass β]
    [Inhabited β] [TopologicalSpace β] [OpensMeasurableSpace β] [BorelSpace β]
    [CompactSpace β] [FirstCountableTopology β]
    (hp : 0 < p) (hp1 : p < 1) (hB : 0 < B) (hM : 0 < M)
    (lam : ℝ) (hlam : 0 < lam) (hlamroot : p * (Real.exp lam - 1) = lam)
    (a : ℕ → ℝ) (ha : Tendsto a atTop atTop)
    (ha_le : ∀ m, a m ≤ (((m + 1 : ℕ) : ℝ)))
    (J : ℕ → Finset ℕ)
    (hJ : ∀ m, ∀ j ∈ J m, 1 ≤ j ∧ j ≤ m + 1)
    (pos : (m : ℕ) → Fin (m + 1) → β) (ν : FiniteMeasure β)
    (f : α → δ → β → ℝ) (τ : δ → ℝ) (C : α → δ → ℝ) (L : ℝ)
    (K : ℕ) (hcut : -(K : ℝ) ≤ L)
    (hfc : ∀ r k, Continuous (f r k)) (hf : ∀ r k s, 0 ≤ f r k s)
    (hC : ∀ r k s, f r k s ≤ C r k) (hC0 : ∀ r k, 0 ≤ C r k)
    (hτB : ∀ k, |τ k| ≤ B) (hL : ∀ k, L ≤ τ k)
    (hV : ∀ m, ∑ j ∈ J m, weight p lam ((j : ℝ) / (((m + 1 : ℕ) : ℝ))) ≤
      M * a m)
    (hprofile : Tendsto (fun m => initialProfileFiniteMeasure (a m)
      (initialPositionWeights p lam (J m)) (pos m)) atTop (𝓝 ν)) :
    TendstoInDistribution
      (fun (m : ℕ) (ξ : ℕ → Window (m + 1) (Fin (m + 1))) (r : α) =>
        ∫ z, markedTailTest (f r) τ z ∂disappearancePointMeasure ξ
          Finset.univ (pos m) lam (((m + 1 : ℕ) : ℝ)) (a m))
      atTop
      (fun ξ (r : α) => markedTailLintegralPPP (markedTailTest (f r) τ) ξ)
      (fun m => selectedBerwPathMeasure hp.le hp1.le m (J m))
      (theoremCGlobalPointProcessIntegerRestriction
        (Real.toNNReal (kappa p lam)) (ν : Measure β) K) := by
  let κ : ℝ≥0 := Real.toNNReal (kappa p lam)
  let Pt : Measure (Measure (β × WithTop ℝ)) :=
    theoremCGlobalPointProcessIntegerRestriction κ (ν : Measure β) K
  let Z : Measure (β × WithTop ℝ) → α → ℝ := fun ξ r =>
    markedTailLintegralPPP (markedTailTest (f r) τ) ξ
  haveI : IsProbabilityMeasure Pt := by
    dsimp [Pt]
    infer_instance
  have hZm : Measurable Z := by
    apply measurable_pi_lambda
    intro r
    exact measurable_markedTailLintegralPPP
      (measurable_markedTailTest_for_ppp (f r) τ (fun k => (hfc r k).measurable))
  have hZ0 : ∀ ξ r, 0 ≤ Z ξ r := by
    intro ξ r
    exact ENNReal.toReal_nonneg
  have hκ : (κ : ℝ) = kappa p lam := by
    exact Real.coe_toNNReal _ (R10.kappa_pos_of_root hp hp1 hlam).le
  have hZlap : ∀ u : α → ℝ, (∀ r, 0 ≤ u r) →
      (∫ ξ, Real.exp (-∑ r, u r * Z ξ r) ∂Pt) =
        Real.exp (-kappa p lam * ∫ s, laplaceInner
          (combinedTailCoefficients u f) (combinedTailThresholds τ) s
            ∂(ν : Measure β)) := by
    intro u hu
    rw [← hκ, neg_mul]
    simpa only [Z, Pt, theoremCGlobalPointProcessIntegerRestriction] using
      (integral_map_restrict_theoremCGlobalPointProcess_integer_joint_tail_actual
        κ (ν : Measure β) K L u f τ hu hf
        (fun r k => (hfc r k).measurable) hL hcut)
  simpa only [Z, Pt, κ] using
    (tendstoInDistribution_actualTailVector_sequence Pt hp hp1 hB hM lam hlam
      hlamroot a ha ha_le J hJ pos ν f τ C L Z hZm.aemeasurable hZ0 hfc hf hC hC0
      hτB hL hV hprofile hZlap)

/-- Existential-root form of `tendstoInDistribution_actualTailVector_global_sequence`.
The positive root is obtained from `exists_unique_lambda`; the only convergence
inputs left in the conclusion are the actual initial-weight bound and the weak
initial-profile limit.  This is a finite-tail vector theorem, not the arbitrary
compact-support Laplace theorem or a vague-convergence claim. -/
theorem exists_tendstoInDistribution_actualTailVector_global_sequence
    {p B M : ℝ} {α δ β : Type*} [Fintype α] [DecidableEq α]
    [Fintype δ] [DecidableEq δ] [MeasurableSpace β] [MeasurableSingletonClass β]
    [Inhabited β] [TopologicalSpace β] [OpensMeasurableSpace β] [BorelSpace β]
    [CompactSpace β] [FirstCountableTopology β]
    (hp : 0 < p) (hp1 : p < 1) (hB : 0 < B) (hM : 0 < M)
    (a : ℕ → ℝ) (ha : Tendsto a atTop atTop)
    (ha_le : ∀ m, a m ≤ (((m + 1 : ℕ) : ℝ)))
    (J : ℕ → Finset ℕ)
    (hJ : ∀ m, ∀ j ∈ J m, 1 ≤ j ∧ j ≤ m + 1)
    (pos : (m : ℕ) → Fin (m + 1) → β) (ν : FiniteMeasure β)
    (f : α → δ → β → ℝ) (τ : δ → ℝ) (C : α → δ → ℝ) (L : ℝ)
    (K : ℕ) (hcut : -(K : ℝ) ≤ L)
    (hfc : ∀ r k, Continuous (f r k)) (hf : ∀ r k s, 0 ≤ f r k s)
    (hC : ∀ r k s, f r k s ≤ C r k) (hC0 : ∀ r k, 0 ≤ C r k)
    (hτB : ∀ k, |τ k| ≤ B) (hL : ∀ k, L ≤ τ k) :
    ∃ lam : ℝ, ∃ hlam : 0 < lam, p * (Real.exp lam - 1) = lam ∧
      ((∀ m, ∑ j ∈ J m, weight p lam ((j : ℝ) / (((m + 1 : ℕ) : ℝ))) ≤
          M * a m) →
        Tendsto (fun m => initialProfileFiniteMeasure (a m)
          (initialPositionWeights p lam (J m)) (pos m)) atTop (𝓝 ν) →
        TendstoInDistribution
          (fun (m : ℕ) (ξ : ℕ → Window (m + 1) (Fin (m + 1))) (r : α) =>
            ∫ z, markedTailTest (f r) τ z ∂disappearancePointMeasure ξ
              Finset.univ (pos m) lam (((m + 1 : ℕ) : ℝ)) (a m))
          atTop
          (fun ξ (r : α) => markedTailLintegralPPP (markedTailTest (f r) τ) ξ)
          (fun m => selectedBerwPathMeasure hp.le hp1.le m (J m))
          (theoremCGlobalPointProcessIntegerRestriction
            (Real.toNNReal (kappa p lam)) (ν : Measure β) K)) := by
  obtain ⟨lam, ⟨hlam, hlamroot⟩, _hunique⟩ := exists_unique_lambda hp hp1
  refine ⟨lam, hlam, hlamroot, ?_⟩
  intro hV hprofile
  exact tendstoInDistribution_actualTailVector_global_sequence
    hp hp1 hB hM lam hlam hlamroot a ha ha_le J hJ pos ν f τ C L K hcut
    hfc hf hC hC0 hτB hL hV hprofile

end Berw

#print axioms Berw.theoremCGlobalPointProcessIntegerRestriction
#print axioms Berw.isProbabilityMeasure_theoremCGlobalPointProcessIntegerRestriction
#print axioms Berw.tendstoInDistribution_actualTailVector_global_sequence
#print axioms Berw.exists_tendstoInDistribution_actualTailVector_global_sequence
