import Berw.R16DisappearanceTransport
import Berw.TheoremCSelectedAverage
import Berw.TheoremCTightness
import Berw.SwitchedRightTail

/-!
# Deterministic selected-window inputs read from the actual R16 history

The full-history prefix determines both the selected initial window and the
atomic positional profile used by Theorem C.  This file proves those exact
interface identities; it does not assert a disappearance limit.
-/

namespace Berw

open scoped BigOperators ENNReal NNReal Topology unitInterval
open Filter MeasureTheory ProbabilityTheory Set
open BoundedContinuousFunction

set_option autoImplicit false

local instance profileOptionFinMeasurableSpace (m : ℕ) :
    MeasurableSpace (Option (Fin m)) := ⊤

local instance profileWindowMeasurableSpace (m : ℕ) (ι : Type*) :
    MeasurableSpace (Window m ι) := ⊤

/-- The one-based indices of initially active labels in the genuine switched
prefix. -/
noncomputable def switchedActiveIndices (m : ℕ) (ω : FullPath) : Finset ℕ :=
  (initialActiveLabels (switchedInitialBits m ω)).image
    (fun i : Fin (m + 1) => i.val + 1)

lemma mem_switchedActiveIndices_add_one {m : ℕ} (ω : FullPath)
    (i : Fin (m + 1)) :
    i.val + 1 ∈ switchedActiveIndices m ω ↔ switchedInitialBits m ω i := by
  classical
  simp only [switchedActiveIndices, Finset.mem_image, initialActiveLabels,
    Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨j, hj, hji⟩
    have hji' : j = i := Fin.ext (Nat.add_right_cancel hji)
    simpa only [hji'] using hj
  · intro hi
    exact ⟨i, hi, rfl⟩

/-- R10's selected window read from these indices is exactly the initial
window used by the full-history/fresh-continuation coupling. -/
theorem selectedInitialWindow_switchedActiveIndices (m : ℕ) (ω : FullPath) :
    (R10.selectedInitialWindow (m := m + 1) (switchedActiveIndices m ω) :
      Window (m + 1) (Fin (m + 1))) = switchedInitialWindow m ω := by
  apply congrArg initialWindow
  funext i
  simp [mem_switchedActiveIndices_add_one]

lemma switchedActiveIndices_valid (m : ℕ) (ω : FullPath) :
    ∀ j ∈ switchedActiveIndices m ω, 1 ≤ j ∧ j ≤ m + 1 := by
  classical
  intro j hj
  obtain ⟨i, _hi, rfl⟩ := Finset.mem_image.mp hj
  exact ⟨Nat.succ_pos _, Nat.succ_le_of_lt i.isLt⟩

/-- The deterministic selected-window law and the actual conditional
continuation law are definitionally the same BERW model after the window
identification. -/
theorem selectedBerwPathMeasure_switchedActiveIndices {p : I}
    (hp0 : 0 ≤ (p : ℝ)) (hp1 : (p : ℝ) ≤ 1) (m : ℕ) (ω : FullPath) :
    selectedBerwPathMeasure hp0 hp1 m (switchedActiveIndices m ω) =
      switchedWindowKernel p m ω := by
  rw [switchedWindowKernel_apply]
  unfold selectedBerwPathMeasure
  rw [selectedInitialWindow_switchedActiveIndices]
  rfl

/-- The selected positional weights are precisely the full-history bits times
the continuous positional weight. -/
lemma initialPositionWeights_switchedActiveIndices {p : I} (lam : ℝ)
    (m : ℕ) (ω : FullPath) (i : Fin (m + 1)) :
    initialPositionWeights (p : ℝ) lam (switchedActiveIndices m ω) i =
      (stepBit (ω i.val) : ℝ) * weight (p : ℝ) lam
        ((i.val + 1 : ℕ) / ((m + 1 : ℕ) : ℝ)) := by
  unfold initialPositionWeights
  simp only [mem_switchedActiveIndices_add_one]
  cases h : ω i.val <;> simp [switchedInitialBits, stepBit, h]

/-- Exact bounded-continuous integration formula for the actual unweighted
full-history empirical measure. -/
lemma integral_empiricalMeasure_bcf (p : I) (m : ℕ) (ω : FullPath)
    (f : I →ᵇ ℝ) :
    (∫ s, f s ∂(empiricalMeasure p m ω : Measure I)) =
      ∑ j : Fin m, ((stepBit (ω j.val) : ℝ) *
        (((m : ℝ) ^ (p : ℝ))⁻¹)) * f (empiricalPoint j) := by
  classical
  change (∫ s, f s ∂(∑ j : Fin m,
    (((stepBit (ω j.val) : ℕ) : ℝ≥0) * empiricalWeight p m) •
      Measure.dirac (empiricalPoint j))) = _
  rw [integral_finsetSum_measure
    (fun j _hj => BoundedContinuousFunction.integrable _ f)]
  simp only [integral_smul_nnreal_measure, integral_dirac, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro j _hj
  change (((((stepBit (ω j.val) : ℕ) : ℝ≥0) * empiricalWeight p m : ℝ≥0) : ℝ) *
    f (empiricalPoint j)) = _
  norm_cast

/-- Total atomic weight is the scale times the finite-profile mass. -/
lemma scale_mul_mass_initialProfileFiniteMeasure {β : Type*} [MeasurableSpace β]
    [TopologicalSpace β] [OpensMeasurableSpace β] [MeasurableSingletonClass β]
    {α : Type*} [Fintype α] {scale : ℝ} (hscale : 0 < scale)
    (w : α → ℝ) (hw : ∀ a, 0 ≤ w a) (pos : α → β) :
    scale * ((initialProfileFiniteMeasure scale w pos).mass : ℝ) = ∑ a, w a := by
  let μ := initialProfileFiniteMeasure scale w pos
  have hi := integral_initialProfileMeasure scale w pos hscale hw
    (1 : β →ᵇ ℝ)
  have hmass_univ : (μ.mass : ℝ) = (μ : Measure β).real Set.univ := by
    rw [Measure.real_def, ← FiniteMeasure.ennreal_mass, ENNReal.coe_toReal]
  have hmass : (μ.mass : ℝ) = (∑ a, w a) / scale := by
    rw [hmass_univ]
    simpa [μ, Finset.sum_div] using hi
  change scale * (μ.mass : ℝ) = _
  rw [hmass]
  field_simp [hscale.ne']

/-- Weak convergence of the exact selected profiles supplies the uniform
mass-cutoff premise of the Theorem C limit theorem automatically. -/
theorem exists_positive_scale_weight_bound_of_initialProfile_tendsto
    {p lam : ℝ} {β : Type*} [MeasurableSpace β] [TopologicalSpace β]
    [OpensMeasurableSpace β] [MeasurableSingletonClass β]
    (hp : 0 < p) (hlam : 0 < lam) (a : ℕ → ℝ) (ha : ∀ m, 0 < a m)
    (J : ℕ → Finset ℕ)
    (hJ : ∀ m, ∀ j ∈ J m, 1 ≤ j ∧ j ≤ m + 1)
    (pos : (m : ℕ) → Fin (m + 1) → β) (ν : FiniteMeasure β)
    (hprofile : Tendsto (fun m => initialProfileFiniteMeasure (a m)
      (initialPositionWeights p lam (J m)) (pos m)) atTop (𝓝 ν)) :
    ∃ M : ℝ, 0 < M ∧ ∀ m,
      (∑ j ∈ J m, weight p lam ((j : ℝ) / (((m + 1 : ℕ) : ℝ)))) ≤ M * a m := by
  let μs : ℕ → FiniteMeasure β := fun m =>
    initialProfileFiniteMeasure (a m) (initialPositionWeights p lam (J m)) (pos m)
  have hmass : Tendsto (fun m => ((μs m).mass : ℝ)) atTop (𝓝 (ν.mass : ℝ)) := by
    exact (NNReal.continuous_coe.tendsto ν.mass).comp hprofile.mass
  obtain ⟨B, hB⟩ := hmass.bddAbove_range
  refine ⟨max B 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun m => ?_⟩
  have hsum : (∑ i : Fin (m + 1), initialPositionWeights p lam (J m) i) =
      ∑ j ∈ J m, weight p lam ((j : ℝ) / (((m + 1 : ℕ) : ℝ))) :=
    R10.sum_fin_positions (J m) (hJ m)
      (fun j => weight p lam ((j : ℝ) / (((m + 1 : ℕ) : ℝ))))
  rw [← hsum]
  rw [← scale_mul_mass_initialProfileFiniteMeasure (ha m) _
    (initialPositionWeights_nonneg hp hlam (J m)) (pos m)]
  calc
    a m * ((initialProfileFiniteMeasure (a m)
      (initialPositionWeights p lam (J m)) (pos m)).mass : ℝ) ≤
        a m * max B 1 := mul_le_mul_of_nonneg_left
          ((hB (Set.mem_range_self m)).trans (le_max_left _ _)) (ha m).le
    _ = max B 1 * a m := mul_comm _ _

/-- **The actual R16 initial profile.**  R10's selected atomic profile agrees
exactly with the weighted full-history empirical measure, including its
`m^p` normalization and all inactive positions. -/
theorem initialProfileFiniteMeasure_switchedActiveIndices {p : I}
    (hp : 0 < (p : ℝ)) {lambda : ℝ} (hlambda : 0 < lambda)
    (m : ℕ) (ω : FullPath) :
    initialProfileFiniteMeasure ((((m + 1 : ℕ) : ℝ) ^ (p : ℝ)))
      (initialPositionWeights (p : ℝ) lambda (switchedActiveIndices m ω))
      (fun i : Fin (m + 1) => empiricalPoint i) =
    weightedProfile (empiricalMeasure p (m + 1) ω) (p : ℝ) lambda := by
  apply FiniteMeasure.ext_of_forall_integral_eq
  intro f
  have hscale : 0 < (((m + 1 : ℕ) : ℝ) ^ (p : ℝ)) :=
    Real.rpow_pos_of_pos (by positivity) _
  have hEmp := integral_empiricalMeasure_bcf p (m + 1) ω
    ((unitWeightBCF (p : ℝ) lambda) * f)
  simp only [BoundedContinuousFunction.mul_apply, unitWeightBCF_apply] at hEmp
  rw [initialProfileFiniteMeasure_coe,
    integral_initialProfileMeasure _ _ _ hscale
      (initialPositionWeights_nonneg hp hlambda _) f]
  rw [integral_weightedProfile, hEmp]
  simp_rw [initialPositionWeights_switchedActiveIndices]
  apply Finset.sum_congr rfl
  intro i _hi
  rw [unitWeight_eq_weight hp hlambda]
  have hpoint : ((empiricalPoint i : I) : ℝ) =
      ((i.val + 1 : ℕ) / ((m + 1 : ℕ) : ℝ)) := by
    simp only [empiricalPoint]
    norm_cast
  rw [hpoint]
  change ((stepBit (ω i.val) : ℝ) * weight (p : ℝ) lambda
      ((i.val + 1 : ℕ) / ((m + 1 : ℕ) : ℝ))) /
      (((m + 1 : ℕ) : ℝ) ^ (p : ℝ)) * f (empiricalPoint i) = _
  ring

/-- Almost surely, the exact selected-window initial profiles converge to the
random R16 intensity profile.  This is a direct transport of the existing
full-history empirical limit, not a new weak-convergence assumption. -/
theorem ae_tendsto_initialProfile_switchedActiveIndices {p : I}
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) {lambda : ℝ}
    (hlambda : 0 < lambda) :
    ∀ᵐ ω ∂fullMeasure p, Tendsto (fun m =>
      initialProfileFiniteMeasure ((((m + 1 : ℕ) : ℝ) ^ (p : ℝ)))
        (initialPositionWeights (p : ℝ) lambda (switchedActiveIndices m ω))
        (fun i : Fin (m + 1) => empiricalPoint i)) atTop
      (𝓝 (weightedProfile (profileLimitMeasure hp0 (fullLimit p ω))
        (p : ℝ) lambda)) := by
  filter_upwards [ae_tendsto_empiricalMeasure hp0 hp1] with ω hμ
  have hμ' : Tendsto (fun m => empiricalMeasure p (m + 1) ω) atTop
      (𝓝 (profileLimitMeasure hp0 (fullLimit p ω))) :=
    (tendsto_add_atTop_iff_nat 1).mpr hμ
  have hweighted := tendsto_weightedProfile (p : ℝ) lambda hμ'
  apply hweighted.congr'
  filter_upwards [] with m
  exact (initialProfileFiniteMeasure_switchedActiveIndices hp0 hlambda m ω).symm

end Berw

#print axioms Berw.switchedActiveIndices
#print axioms Berw.mem_switchedActiveIndices_add_one
#print axioms Berw.selectedInitialWindow_switchedActiveIndices
#print axioms Berw.switchedActiveIndices_valid
#print axioms Berw.selectedBerwPathMeasure_switchedActiveIndices
#print axioms Berw.initialPositionWeights_switchedActiveIndices
#print axioms Berw.integral_empiricalMeasure_bcf
#print axioms Berw.initialProfileFiniteMeasure_switchedActiveIndices
#print axioms Berw.scale_mul_mass_initialProfileFiniteMeasure
#print axioms Berw.exists_positive_scale_weight_bound_of_initialProfile_tendsto
#print axioms Berw.ae_tendsto_initialProfile_switchedActiveIndices
