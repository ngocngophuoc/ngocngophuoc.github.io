import Berw.R16FiniteTailLimit
import Berw.R16VagueTightness

/-!
# Common pathwise conditional inputs for the R16 Cox limit

Tightness and the joint finite-tail transform are supplied with one global
root and one almost-sure preparation event.  The remaining work is precisely
compact-test/staircase assembly and identification of the target law.
-/

namespace Berw

open scoped BigOperators ENNReal NNReal Topology unitInterval
open Filter MeasureTheory ProbabilityTheory Set
open BoundedContinuousFunction

set_option autoImplicit false
set_option maxHeartbeats 800000

local instance conditionalOptionFinMeasurableSpace (m : ℕ) :
    MeasurableSpace (Option (Fin m)) := ⊤

local instance conditionalWindowMeasurableSpace (m : ℕ) (ι : Type*) :
    MeasurableSpace (Window m ι) := ⊤

/-- One common almost-sure pathwise package for the actual R16 disappearance
sequence: genuine vague-coordinate tightness and the joint finite-tail
Laplace limit, with the same global BERW root. -/
theorem exists_lambda_ae_switched_tightness_and_joint_tail
    {p : I} (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    {B : ℝ} (hB : 0 < B) {α δ : Type*} [Fintype α] [DecidableEq α]
    [Fintype δ] [DecidableEq δ] (u : α → ℝ) (f : α → δ → I → ℝ)
    (τ : δ → ℝ) (L : ℝ) (hu : ∀ r, 0 ≤ u r)
    (hτB : ∀ k, |τ k| ≤ B) (hfc : ∀ r k, Continuous (f r k))
    (hf : ∀ r k s, 0 ≤ f r k s) (hL : ∀ k, L ≤ τ k) :
    ∃ lam : ℝ, 0 < lam ∧ (p : ℝ) * (Real.exp lam - 1) = lam ∧
      ∀ᵐ ω ∂fullMeasure p,
        IsTightMeasureSet (Set.range (fun m =>
          Measure.map (fun ξ : ℕ → Window (m + 1) (Fin (m + 1)) =>
            disappearanceVagueCoordinates ξ (fun i => empiricalPoint i) lam
              (((m + 1 : ℕ) : ℝ)) (((m + 1 : ℕ) : ℝ) ^ (p : ℝ)))
            (switchedWindowKernel p m ω))) ∧
        Tendsto (fun m => ∫ ξ, Real.exp (-∑ r, u r *
          (∫ z, markedTailTest (f r) τ z
            ∂disappearancePointMeasure ξ Finset.univ
              (fun i : Fin (m + 1) => empiricalPoint i) lam ((m + 1 : ℕ) : ℝ)
              (((m + 1 : ℕ) : ℝ) ^ (p : ℝ))))
          ∂switchedWindowKernel p m ω) atTop
        (𝓝 (Real.exp (-kappa (p : ℝ) lam *
          ∫ s, laplaceInner (combinedTailCoefficients u f)
            (combinedTailThresholds τ) s ∂(weightedProfile
              (profileLimitMeasure hp0 (fullLimit p ω)) (p : ℝ) lam : Measure I)))) := by
  obtain ⟨lamT, hlamT, hrootT, hT⟩ :=
    exists_lambda_ae_isTightMeasureSet_switchedDisappearanceVagueCoordinates hp0 hp1
  obtain ⟨lamL, hlamL, hrootL, hL⟩ :=
    exists_lambda_ae_tendsto_switched_joint_selectedThreshold_markedLaplace
      hp0 hp1 hB u f τ L hu hτB hfc hf hL
  have heq : lamL = lamT := (exists_unique_lambda hp0 hp1).unique
    ⟨hlamL, hrootL⟩ ⟨hlamT, hrootT⟩
  subst lamL
  refine ⟨lamT, hlamT, hrootT, ?_⟩
  filter_upwards [hT, hL] with ω ht hl
  exact ⟨ht, hl⟩

end Berw

#print axioms Berw.exists_lambda_ae_switched_tightness_and_joint_tail
