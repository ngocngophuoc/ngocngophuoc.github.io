import Berw.TheoremCActualGlobalLimit
import Berw.TheoremCVagueTightness

/-!
# Measurability of the actual disappearance Laplace integrand

These are source-side well-definedness results.  They use the actual finite
Dirac configuration and the actual selected BERW path law.  No convergence,
compact-support, staircase, or target-law hypothesis is introduced.
-/

namespace Berw

open scoped BigOperators BoundedContinuousFunction ENNReal NNReal Topology
open MeasureTheory ProbabilityTheory Set Filter

set_option autoImplicit false

section ActualFiniteConfiguration

variable {m : ℕ} {β : Type*} [TopologicalSpace β] [MeasurableSpace β]
  [OpensMeasurableSpace β] [MeasurableSingletonClass β]

local instance sourceOptionFinMeasurableSpace (m : ℕ) :
    MeasurableSpace (Option (Fin m)) := ⊤

local instance sourceWindowMeasurableSpace (m : ℕ) :
    MeasurableSpace (Window m (Fin m)) := ⊤

/-- The actual disappearance integral is measurable in the infinite path for
every fixed finite label set and every continuous test. -/
theorem measurable_integral_disappearancePointMeasure
    (I : Finset (Fin (m + 1))) (pos : Fin (m + 1) → β)
    (lam memory scale : ℝ) {g : β × WithTop ℝ → ℝ} (hg : Continuous g) :
    Measurable (fun ξ : ℕ → Window (m + 1) (Fin (m + 1)) =>
      ∫ z, g z ∂disappearancePointMeasure ξ I pos lam memory scale) := by
  simp_rw [integral_disappearancePointMeasure_any]
  apply Finset.measurable_fun_sum
  intro i hi
  exact hg.measurable.comp <| measurable_const.prodMk <|
    measurable_rescaledDeathTime_comp (measurable_familyDeath i) lam memory scale

/-- The arbitrary continuous actual disappearance Laplace integrand is
measurable.  In particular no step-test measurability hypothesis is needed. -/
theorem measurable_exp_neg_integral_disappearancePointMeasure
    (I : Finset (Fin (m + 1))) (pos : Fin (m + 1) → β)
    (lam memory scale : ℝ) {g : β × WithTop ℝ → ℝ} (hg : Continuous g) :
    Measurable (fun ξ : ℕ → Window (m + 1) (Fin (m + 1)) =>
      Real.exp (-(∫ z, g z ∂disappearancePointMeasure ξ I pos lam memory scale))) := by
  exact Real.continuous_exp.measurable.comp
    (measurable_integral_disappearancePointMeasure I pos lam memory scale hg).neg

omit [TopologicalSpace β] [OpensMeasurableSpace β] in
/-- For a nonnegative continuous test the actual disappearance Laplace
integrand takes values in `(0,1]`, for every path and every finite label set. -/
theorem exp_neg_integral_disappearancePointMeasure_mem_Ioc
    (ξ : ℕ → Window (m + 1) (Fin (m + 1)))
    (I : Finset (Fin (m + 1))) (pos : Fin (m + 1) → β)
    (lam memory scale : ℝ) {g : β × WithTop ℝ → ℝ}
    (hg0 : ∀ z, 0 ≤ g z) :
    Real.exp (-(∫ z, g z ∂disappearancePointMeasure ξ I pos lam memory scale)) ∈
      Set.Ioc (0 : ℝ) 1 := by
  have hint : 0 ≤ ∫ z, g z ∂disappearancePointMeasure ξ I pos lam memory scale := by
    rw [integral_disappearancePointMeasure_any]
    exact Finset.sum_nonneg fun i hi => hg0 _
  exact ⟨Real.exp_pos _, Real.exp_le_one_iff.mpr (neg_nonpos.mpr hint)⟩

end ActualFiniteConfiguration

section ActualSelectedLaw

variable {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {m : ℕ}
  (J : Finset ℕ) {β : Type*} [TopologicalSpace β] [MeasurableSpace β]
  [OpensMeasurableSpace β] [MeasurableSingletonClass β]

local instance selectedSourceOptionFinMeasurableSpace (m : ℕ) :
    MeasurableSpace (Option (Fin m)) := ⊤

local instance selectedSourceWindowMeasurableSpace (m : ℕ) :
    MeasurableSpace (Window m (Fin m)) := ⊤

/-- The arbitrary nonnegative continuous disappearance Laplace integrand is
integrable under the actual selected BERW path law, with the explicit uniform
bound `1`. -/
theorem integrable_exp_neg_integral_disappearancePointMeasure_selected
    (pos : Fin (m + 1) → β) (lam scale : ℝ)
    {g : β × WithTop ℝ → ℝ} (hg : Continuous g) (hg0 : ∀ z, 0 ≤ g z) :
    Integrable (fun ξ => Real.exp (-(∫ z, g z ∂disappearancePointMeasure
      ξ Finset.univ pos lam (((m + 1 : ℕ) : ℝ)) scale)))
      (selectedBerwPathMeasure hp0 hp1 m J) := by
  apply Integrable.of_bound
    (measurable_exp_neg_integral_disappearancePointMeasure
      Finset.univ pos lam (((m + 1 : ℕ) : ℝ)) scale hg).aestronglyMeasurable 1
  filter_upwards [] with ξ
  obtain ⟨hpos, hle⟩ := exp_neg_integral_disappearancePointMeasure_mem_Ioc
    ξ Finset.univ pos lam (((m + 1 : ℕ) : ℝ)) scale hg0
  rw [Real.norm_eq_abs, abs_of_pos hpos]
  exact hle

omit [TopologicalSpace β] [OpensMeasurableSpace β] in
/-- The source expectation is literally the expectation of the exponential
of the finite actual selected-label sum. -/
theorem integral_exp_neg_integral_disappearancePointMeasure_selected_eq_sum
    (pos : Fin (m + 1) → β) (lam scale : ℝ) (g : β × WithTop ℝ → ℝ) :
    (∫ ξ, Real.exp (-(∫ z, g z ∂disappearancePointMeasure
      ξ Finset.univ pos lam (((m + 1 : ℕ) : ℝ)) scale))
      ∂selectedBerwPathMeasure hp0 hp1 m J) =
    ∫ ξ, Real.exp (-∑ i : Fin (m + 1),
      g (pos i, rescaledDeathTime lam (((m + 1 : ℕ) : ℝ)) scale
        (familyDeath ξ i))) ∂selectedBerwPathMeasure hp0 hp1 m J := by
  apply integral_congr_ae
  filter_upwards [] with ξ
  rw [integral_disappearancePointMeasure_any]

/-- The actual selected-path Laplace expectation lies between zero and one
for every nonnegative continuous test and every index, including early ones. -/
theorem integral_exp_neg_integral_disappearancePointMeasure_selected_mem_Icc
    (pos : Fin (m + 1) → β) (lam scale : ℝ)
    {g : β × WithTop ℝ → ℝ} (hg : Continuous g) (hg0 : ∀ z, 0 ≤ g z) :
    (∫ ξ, Real.exp (-(∫ z, g z ∂disappearancePointMeasure
      ξ Finset.univ pos lam (((m + 1 : ℕ) : ℝ)) scale))
      ∂selectedBerwPathMeasure hp0 hp1 m J) ∈ Set.Icc (0 : ℝ) 1 := by
  let μ := selectedBerwPathMeasure hp0 hp1 m J
  let F := fun ξ : ℕ → Window (m + 1) (Fin (m + 1)) =>
    Real.exp (-(∫ z, g z ∂disappearancePointMeasure
      ξ Finset.univ pos lam (((m + 1 : ℕ) : ℝ)) scale))
  have hF : Integrable F μ :=
    integrable_exp_neg_integral_disappearancePointMeasure_selected
      hp0 hp1 J pos lam scale hg hg0
  have hF0 : 0 ≤ᵐ[μ] F := Filter.Eventually.of_forall fun ξ =>
    (exp_neg_integral_disappearancePointMeasure_mem_Ioc
      ξ Finset.univ pos lam (((m + 1 : ℕ) : ℝ)) scale hg0).1.le
  have hF1 : F ≤ᵐ[μ] fun _ => 1 := Filter.Eventually.of_forall fun ξ =>
    (exp_neg_integral_disappearancePointMeasure_mem_Ioc
      ξ Finset.univ pos lam (((m + 1 : ℕ) : ℝ)) scale hg0).2
  exact ⟨integral_nonneg_of_ae hF0, by
    simpa only [integral_const, probReal_univ, one_smul] using
      integral_mono_ae hF (integrable_const 1) hF1⟩

end ActualSelectedLaw

end Berw

#print axioms Berw.measurable_integral_disappearancePointMeasure
#print axioms Berw.measurable_exp_neg_integral_disappearancePointMeasure
#print axioms Berw.exp_neg_integral_disappearancePointMeasure_mem_Ioc
#print axioms Berw.integrable_exp_neg_integral_disappearancePointMeasure_selected
#print axioms Berw.integral_exp_neg_integral_disappearancePointMeasure_selected_eq_sum
#print axioms Berw.integral_exp_neg_integral_disappearancePointMeasure_selected_mem_Icc
