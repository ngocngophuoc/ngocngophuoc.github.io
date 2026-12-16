import Berw.R16SwitchedProfile
import Berw.TheoremCVagueTightness

/-!
# Pathwise vague tightness of the actual R16 disappearance configurations

The deterministic all-index tightness theorem is evaluated at the active
indices from each genuine full-history path.  The required profile mass
cutoff is derived, not assumed.
-/

namespace Berw

open scoped BigOperators ENNReal NNReal Topology unitInterval
open Filter MeasureTheory ProbabilityTheory Set
open BoundedContinuousFunction

set_option autoImplicit false
set_option maxHeartbeats 800000

local instance switchedTightOptionFinMeasurableSpace (m : ℕ) :
    MeasurableSpace (Option (Fin m)) := ⊤

local instance switchedTightWindowMeasurableSpace (m : ℕ) (ι : Type*) :
    MeasurableSpace (Window m ι) := ⊤

/-- **Actual R16 pathwise vague tightness.**  With one global BERW root,
almost every full-history preparation yields a genuinely tight family of
laws of its actual switched disappearance configurations in the compactified
projective vague coordinates. -/
theorem exists_lambda_ae_isTightMeasureSet_switchedDisappearanceVagueCoordinates
    {p : I} (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) :
    ∃ lam : ℝ, 0 < lam ∧ (p : ℝ) * (Real.exp lam - 1) = lam ∧
      ∀ᵐ ω ∂fullMeasure p,
        IsTightMeasureSet (Set.range (fun m =>
          Measure.map (fun ξ : ℕ → Window (m + 1) (Fin (m + 1)) =>
            disappearanceVagueCoordinates ξ (fun i => empiricalPoint i) lam
              (((m + 1 : ℕ) : ℝ)) (((m + 1 : ℕ) : ℝ) ^ (p : ℝ)))
            (switchedWindowKernel p m ω))) := by
  obtain ⟨lam, ⟨hlam, hroot⟩, _hunique⟩ := exists_unique_lambda hp0 hp1
  refine ⟨lam, hlam, hroot, ?_⟩
  filter_upwards [ae_tendsto_initialProfile_switchedActiveIndices hp0 hp1 hlam]
    with ω hprofile
  let a : ℕ → ℝ := fun m => (((m + 1 : ℕ) : ℝ) ^ (p : ℝ))
  have ha : Tendsto a atTop atTop := by
    exact (tendsto_rpow_atTop hp0).comp
      (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
  have ha_pos : ∀ m, 0 < a m := fun m => Real.rpow_pos_of_pos (by positivity) _
  have ha_le : ∀ m, a m ≤ (((m + 1 : ℕ) : ℝ)) := by
    intro m
    have hx : (1 : ℝ) ≤ (((m + 1 : ℕ) : ℝ)) := by
      exact_mod_cast (Nat.succ_le_succ (Nat.zero_le m))
    simpa only [a, Real.rpow_one] using
      (Real.rpow_le_rpow_of_exponent_le hx hp1.le)
  obtain ⟨M, hM, hV⟩ := exists_positive_scale_weight_bound_of_initialProfile_tendsto
    hp0 hlam a ha_pos (fun m => switchedActiveIndices m ω)
    (fun m => switchedActiveIndices_valid m ω)
    (fun _ i => empiricalPoint i)
    (weightedProfile (profileLimitMeasure hp0 (fullLimit p ω)) (p : ℝ) lam)
    hprofile
  have htight := isTightMeasureSet_disappearanceVagueCoordinates
    hp0 hp1 hM hlam hroot a ha ha_le (fun m => switchedActiveIndices m ω)
    (fun m => switchedActiveIndices_valid m ω) (fun _ i => empiricalPoint i) hV
  simpa only [a, selectedBerwPathMeasure_switchedActiveIndices] using htight

end Berw

#print axioms Berw.exists_lambda_ae_isTightMeasureSet_switchedDisappearanceVagueCoordinates
