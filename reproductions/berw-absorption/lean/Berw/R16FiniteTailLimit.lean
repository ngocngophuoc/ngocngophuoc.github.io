import Berw.R16SwitchedProfile
import Berw.TheoremCCompactLimit

/-!
# Actual full-history finite-tail disappearance limits

This file specializes the deterministic selected-threshold Laplace limit to
the genuine full-history R16 switch.  The preparation profile and its mass
cutoff are supplied by the exact interfaces proved in `R16SwitchedProfile`.
-/

namespace Berw

open scoped BigOperators ENNReal NNReal Topology unitInterval
open Filter MeasureTheory ProbabilityTheory Set
open BoundedContinuousFunction

set_option autoImplicit false
set_option maxHeartbeats 800000

/-- **Actual R16 pathwise finite-tail Laplace limit.**  There is one global
BERW root `lam` such that, for almost every preparation path, the actual fresh
switched continuation has the Theorem C finite-tail transform limit with the
random weighted positional profile. -/
theorem exists_lambda_ae_tendsto_switched_selectedThreshold_markedLaplace
    {p : I} (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    {B : ℝ} (hB : 0 < B) {δ : Type*} [Fintype δ] [DecidableEq δ]
    (f : δ → I → ℝ) (τ : δ → ℝ) (L : ℝ)
    (hτB : ∀ k, |τ k| ≤ B) (hfc : ∀ k, Continuous (f k))
    (hf : ∀ k s, 0 ≤ f k s) (hL : ∀ k, L ≤ τ k) :
    ∃ lam : ℝ, 0 < lam ∧ (p : ℝ) * (Real.exp lam - 1) = lam ∧
      ∀ᵐ ω ∂fullMeasure p,
        Tendsto (fun m => ∫ ξ, Real.exp (-(∫ z, markedTailTest f τ z
          ∂disappearancePointMeasure ξ Finset.univ
            (fun i : Fin (m + 1) => empiricalPoint i) lam ((m + 1 : ℕ) : ℝ)
            (((m + 1 : ℕ) : ℝ) ^ (p : ℝ))))
          ∂switchedWindowKernel p m ω) atTop
        (𝓝 (Real.exp (-kappa (p : ℝ) lam *
          ∫ s, laplaceInner f τ s ∂(weightedProfile
            (profileLimitMeasure hp0 (fullLimit p ω)) (p : ℝ) lam : Measure I)))) := by
  obtain ⟨lam, ⟨hlam, hroot⟩, hunique⟩ := exists_unique_lambda hp0 hp1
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
  obtain ⟨lam', hlam', hroot', hlim⟩ :=
    tendsto_selectedThreshold_markedLaplace
      (p := (p : ℝ)) (B := B) (M := M) hp0 hp1 hB hM a ha ha_le
      (fun m => switchedActiveIndices m ω)
      (fun m => switchedActiveIndices_valid m ω)
      (fun _ i => empiricalPoint i)
      (weightedProfile (profileLimitMeasure hp0 (fullLimit p ω)) (p : ℝ) lam)
      f τ L hτB hfc hf hL
  have heq : lam' = lam := hunique lam' ⟨hlam', hroot'⟩
  subst lam'
  have hfinal := hlim hV hprofile
  simpa only [a, selectedBerwPathMeasure_switchedActiveIndices] using hfinal

/-- Joint finite-family form of the actual pathwise theorem, for every fixed
choice of nonnegative multipliers.  The exponent remains the Laplace exponent
of the combined test, as required by the Poisson functional. -/
theorem exists_lambda_ae_tendsto_switched_joint_selectedThreshold_markedLaplace
    {p : I} (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    {B : ℝ} (hB : 0 < B) {α δ : Type*} [Fintype α] [DecidableEq α]
    [Fintype δ] [DecidableEq δ] (u : α → ℝ) (f : α → δ → I → ℝ)
    (τ : δ → ℝ) (L : ℝ) (hu : ∀ r, 0 ≤ u r)
    (hτB : ∀ k, |τ k| ≤ B) (hfc : ∀ r k, Continuous (f r k))
    (hf : ∀ r k s, 0 ≤ f r k s) (hL : ∀ k, L ≤ τ k) :
    ∃ lam : ℝ, 0 < lam ∧ (p : ℝ) * (Real.exp lam - 1) = lam ∧
      ∀ᵐ ω ∂fullMeasure p,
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
  have hTB : ∀ q : α × δ, |combinedTailThresholds τ q| ≤ B := fun q => hτB q.2
  have hFc : ∀ q : α × δ, Continuous (combinedTailCoefficients u f q) := by
    intro q
    exact continuous_const.mul (hfc q.1 q.2)
  have hF0 : ∀ (q : α × δ) s, 0 ≤ combinedTailCoefficients u f q s := by
    intro q s
    exact (mul_nonneg (hu q.1) (hf q.1 q.2 s))
  have hTL : ∀ q : α × δ, L ≤ combinedTailThresholds τ q := fun q => hL q.2
  obtain ⟨lam, hlam, hroot, h⟩ :=
    exists_lambda_ae_tendsto_switched_selectedThreshold_markedLaplace
      hp0 hp1 hB (combinedTailCoefficients u f) (combinedTailThresholds τ)
      L hTB hFc hF0 hTL
  refine ⟨lam, hlam, hroot, ?_⟩
  filter_upwards [h] with ω hω
  simpa only [integral_disappearance_markedTailTest_combined] using hω

end Berw

#print axioms Berw.exists_lambda_ae_tendsto_switched_selectedThreshold_markedLaplace
#print axioms Berw.exists_lambda_ae_tendsto_switched_joint_selectedThreshold_markedLaplace
