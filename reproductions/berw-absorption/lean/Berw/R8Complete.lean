import Berw.EarlyActivity
import Berw.R8ActualLateMain
import Berw.TheoremCObservations
import Berw.Dsharp

/-!
# Complete R8 / Proposition 4.2

The early and late activity bounds are assembled on the canonical parent-choice
process and then fed into the actual distinct-time comparison theorem.  The
constants below depend only on `p`.
-/

namespace Berw

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal Topology

set_option autoImplicit false

/-- Early-block constant in the complete R8 estimate. -/
noncomputable def R8EarlyConst (p : ℝ) : ℝ :=
  (p * DupperUpperConst p * Real.exp (2 / p)) ^ 2 *
    Real.exp (2 * (2 / p)) * (p * (1 - p))⁻¹

/-- Coefficient of the late `H * V^2 / m^2 * r^(2h)` term. -/
noncomputable def R8LateFirstConst (p : ℝ) : ℝ :=
  (p * observationTailConst p) ^ 2 * DupperUpperConst p ^ 2

/-- Coefficient of the late `V / m * r^(2h) * r^(-H)` term.  The root lower
bound `t ≥ -log p` is used to keep this constant independent of the window. -/
noncomputable def R8LateSecondConst (p : ℝ) : ℝ :=
  (p * observationTailConst p) ^ 2 * (2 * (1 - p)⁻¹ - 1) *
    DupperUpperConst p / (-Real.log p)

local instance parentChoiceMeasurableSpaceR8Complete (m : ℕ) :
    MeasurableSpace (ParentChoice m) := ⊤

local instance windowMeasurableSpaceR8Complete (m : ℕ) (ι : Type*) :
    MeasurableSpace (Window m ι) := ⊤

/-- Complete early-plus-late activity estimate in the actual model. -/
theorem actual_R8_activity_sum {p : NNReal} {t lam : ℝ} {m h H : ℕ}
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hp₀ : 0 < p) (hp₁ : p < 1) (hm : 1 ≤ m)
    (ht : 0 < t)
    (hroot : tiltSum ((p : ℝ) / ((m + 1 : ℕ) : ℝ)) (m + 1) t = 1)
    (hlam : 0 < lam) (hlamroot : (p : ℝ) * (Real.exp lam - 1) = lam)
    (η : Window (m + 1) ι) (n : ι → ℕ) (z : ι → ℝ)
    (hz₀ : ∀ i, 0 ≤ z i) (hz₁ : ∀ i, z i ≤ 1)
    (hh : 2 * (m + 1) ≤ h) (hn : ∀ i, h ≤ n i) (hmH : m + 1 ≤ H) :
    (∑ s ∈ Finset.range H, ∫ c,
      observationActivity
        ((p / ((m + 1 : ℕ) : NNReal) : NNReal) : ℝ) n z s (pathWindow η c s) ^ 2
      ∂(choiceTrajectoryMeasure η (p / ((m + 1 : ℕ) : NNReal))
        (birthParam_mul_le p hp₁.le))) ≤
      R8EarlyConst (p : ℝ) * windowWeight (p : ℝ) lam η *
          (Real.exp (-t / ((m + 1 : ℕ) : ℝ))) ^ (2 * h) +
        R8LateFirstConst (p : ℝ) * windowWeight (p : ℝ) lam η ^ 2 /
          (((m + 1 : ℕ) : ℝ) ^ 2) * (H : ℝ) *
          (Real.exp (-t / ((m + 1 : ℕ) : ℝ))) ^ (2 * h) +
        R8LateSecondConst (p : ℝ) * windowWeight (p : ℝ) lam η /
          ((m + 1 : ℕ) : ℝ) *
          (Real.exp (-t / ((m + 1 : ℕ) : ℝ))) ^ (2 * h) *
            ((Real.exp (-t / ((m + 1 : ℕ) : ℝ)))⁻¹) ^ H := by
  let b : NNReal := p / ((m + 1 : ℕ) : NNReal)
  let hb : ((m + 1 : ℕ) : NNReal) * b ≤ 1 := birthParam_mul_le p hp₁.le
  let μ := choiceTrajectoryMeasure η b hb
  let r : ℝ := Real.exp (-t / ((m + 1 : ℕ) : ℝ))
  let V : ℝ := windowWeight (p : ℝ) lam η
  let M : ℕ := m + 1
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp₀
  have hp1R : (p : ℝ) < 1 := by exact_mod_cast hp₁
  have hδ : 0 < -Real.log (p : ℝ) := neg_pos.mpr (Real.log_neg hpR hp1R)
  have hδt : -Real.log (p : ℝ) ≤ t :=
    neg_log_p_le_tiltRoot hpR ht (by omega) hroot
  have he := actual_early_sum_observationActivity_sq hp₀ hp₁ hm ht hroot hlam
    hlamroot η n z hz₀ hz₁ hh hn
  have hl := actual_late_sum_observationActivity_sq hp₀ hp₁ hm ht hroot hlam
    hlamroot hδ hδt η n z hz₀ hz₁ hn hh hmH
  change (∑ s ∈ Finset.range H, ∫ c,
      observationActivity (b : ℝ) n z s (pathWindow η c s) ^ 2 ∂μ) ≤ _
  rw [← Finset.sum_range_add_sum_Ico _ hmH]
  calc
    (∑ s ∈ Finset.range (m + 1), ∫ c,
        observationActivity (b : ℝ) n z s (pathWindow η c s) ^ 2 ∂μ) +
        ∑ s ∈ Finset.Ico (m + 1) H, ∫ c,
          observationActivity (b : ℝ) n z s (pathWindow η c s) ^ 2 ∂μ ≤
      ((p : ℝ) * DupperUpperConst (p : ℝ) * Real.exp (2 / (p : ℝ))) ^ 2 *
          Real.exp (2 * (2 / (p : ℝ))) * ((p : ℝ) * (1 - (p : ℝ)))⁻¹ * V *
            r ^ (2 * h) +
        ((((p : ℝ) * observationTailConst (p : ℝ)) ^ 2 *
            DupperUpperConst (p : ℝ) ^ 2 * V ^ 2 / (M : ℝ) ^ 2) * (H : ℝ) *
              r ^ (2 * h) +
          (((p : ℝ) * observationTailConst (p : ℝ)) ^ 2 *
            (2 * (1 - (p : ℝ))⁻¹ - 1) * DupperUpperConst (p : ℝ) * V /
              ((-Real.log (p : ℝ)) * (M : ℝ))) * r ^ (2 * h) * r⁻¹ ^ H) :=
      add_le_add he hl
    _ = R8EarlyConst (p : ℝ) * V * r ^ (2 * h) +
        R8LateFirstConst (p : ℝ) * V ^ 2 / (M : ℝ) ^ 2 * (H : ℝ) * r ^ (2 * h) +
        R8LateSecondConst (p : ℝ) * V / (M : ℝ) * r ^ (2 * h) * r⁻¹ ^ H := by
      dsimp [R8EarlyConst, R8LateFirstConst, R8LateSecondConst]
      ring

/-- **R8 / Proposition 4.2, complete actual-process form.**  The independent
family product differs from the genuine joint observation product by at most
the proved early and late quadratic-activity estimates. -/
theorem actual_R8_dependence_cost {p : NNReal} {t lam : ℝ} {m h H : ℕ}
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hp₀ : 0 < p) (hp₁ : p < 1) (hm : 1 ≤ m)
    (ht : 0 < t)
    (hroot : tiltSum ((p : ℝ) / ((m + 1 : ℕ) : ℝ)) (m + 1) t = 1)
    (hlam : 0 < lam) (hlamroot : (p : ℝ) * (Real.exp lam - 1) = lam)
    (η : Window (m + 1) ι) (n : ι → ℕ) (z : ι → ℝ)
    (hz₀ : ∀ i, 0 ≤ z i) (hz₁ : ∀ i, z i ≤ 1)
    (hh : 2 * (m + 1) ≤ h) (hn : ∀ i, h ≤ n i) (hmH : m + 1 ≤ H)
    (hnH : ∀ i, n i ≤ H) :
    let b : NNReal := p / ((m + 1 : ℕ) : NNReal)
    let hb : ((m + 1 : ℕ) : NNReal) * b ≤ 1 := birthParam_mul_le p hp₁.le
    0 ≤ independentRemaining (b : ℝ) n z 0 η -
        (∫ ξ, ∏ i, z i ^ familyCount (ξ (n i)) i ∂berwPathMeasure η b hb) ∧
      independentRemaining (b : ℝ) n z 0 η -
        (∫ ξ, ∏ i, z i ^ familyCount (ξ (n i)) i ∂berwPathMeasure η b hb) ≤
      R8EarlyConst (p : ℝ) * windowWeight (p : ℝ) lam η *
          (Real.exp (-t / ((m + 1 : ℕ) : ℝ))) ^ (2 * h) +
        R8LateFirstConst (p : ℝ) * windowWeight (p : ℝ) lam η ^ 2 /
          (((m + 1 : ℕ) : ℝ) ^ 2) * (H : ℝ) *
          (Real.exp (-t / ((m + 1 : ℕ) : ℝ))) ^ (2 * h) +
        R8LateSecondConst (p : ℝ) * windowWeight (p : ℝ) lam η /
          ((m + 1 : ℕ) : ℝ) *
          (Real.exp (-t / ((m + 1 : ℕ) : ℝ))) ^ (2 * h) *
            ((Real.exp (-t / ((m + 1 : ℕ) : ℝ)))⁻¹) ^ H := by
  let b : NNReal := p / ((m + 1 : ℕ) : NNReal)
  let hb : ((m + 1 : ℕ) : NNReal) * b ≤ 1 := birthParam_mul_le p hp₁.le
  have hcomp := berwPathMeasure_multivariate_pgf_comparison η b hb n hz₀ hz₁ H hnH
  have htransfer :
      (∑ s ∈ Finset.range H, ∫ ξ,
        observationActivity (b : ℝ) n z s ξ ^ 2 ∂(trajectory η b hb s).toMeasure) =
      ∑ s ∈ Finset.range H, ∫ c,
        observationActivity (b : ℝ) n z s (pathWindow η c s) ^ 2
          ∂(choiceTrajectoryMeasure η b hb) := by
    apply Finset.sum_congr rfl
    intro s _hs
    exact (integral_pathWindow_test η b hb s
      (fun ξ => observationActivity (b : ℝ) n z s ξ ^ 2)).symm
  rw [htransfer] at hcomp
  exact ⟨hcomp.1, hcomp.2.trans
    (actual_R8_activity_sum hp₀ hp₁ hm ht hroot hlam hlamroot η n z hz₀ hz₁ hh hn
      hmH)⟩

end Berw
