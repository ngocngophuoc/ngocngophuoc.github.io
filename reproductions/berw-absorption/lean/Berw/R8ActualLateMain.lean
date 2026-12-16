import Berw.R8ActualLate

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace Berw

open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators ENNReal Topology

local instance parentChoiceMeasurableSpaceMain (m : ℕ) :
    MeasurableSpace (ParentChoice m) := ⊤

local instance windowMeasurableSpaceActualMain (m : ℕ) (ι : Type*) :
    MeasurableSpace (Window m ι) := ⊤

/-- Actual late-time R8 bound on the canonical parent-choice trajectory.
The memory length is `M = m+1`; all stochastic moment inputs are proved from
the exact finite-time marginals, not assumed as fields of a bridge. -/
theorem actual_late_sum_observationActivity_sq
    {p : NNReal} {t lam δ : ℝ} {m h H : ℕ}
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hp₀ : 0 < p) (hp₁ : p < 1) (hm : 1 ≤ m)
    (ht : 0 < t)
    (hroot : tiltSum ((p : ℝ) / ((m + 1 : ℕ) : ℝ)) (m + 1) t = 1)
    (hlam : 0 < lam) (hlamroot : (p : ℝ) * (Real.exp lam - 1) = lam)
    (hδ : 0 < δ) (hδt : δ ≤ t)
    (η : Window (m + 1) ι) (n : ι → ℕ) (z : ι → ℝ)
    (hz₀ : ∀ i, 0 ≤ z i) (hz₁ : ∀ i, z i ≤ 1)
    (hh : ∀ i, h ≤ n i) (_hh : 2 * (m + 1) ≤ h) (_hmH : m + 1 ≤ H) :
    (∑ s ∈ Finset.Ico (m + 1) H, ∫ c,
      observationActivity
        ((p / ((m + 1 : ℕ) : NNReal) : NNReal) : ℝ) n z s (pathWindow η c s) ^ 2
      ∂(choiceTrajectoryMeasure η (p / ((m + 1 : ℕ) : NNReal))
        (birthParam_mul_le p hp₁.le))) ≤
      (((p : ℝ) * observationTailConst (p : ℝ)) ^ 2 *
          DupperUpperConst (p : ℝ) ^ 2 * windowWeight (p : ℝ) lam η ^ 2 /
            ((m + 1 : ℕ) : ℝ) ^ 2) * (H : ℝ) *
          (Real.exp (-t / ((m + 1 : ℕ) : ℝ))) ^ (2 * h) +
        (((p : ℝ) * observationTailConst (p : ℝ)) ^ 2 *
          (2 * (1 - (p : ℝ))⁻¹ - 1) * DupperUpperConst (p : ℝ) *
            windowWeight (p : ℝ) lam η / (δ * ((m + 1 : ℕ) : ℝ))) *
          (Real.exp (-t / ((m + 1 : ℕ) : ℝ))) ^ (2 * h) *
            ((Real.exp (-t / ((m + 1 : ℕ) : ℝ)))⁻¹) ^ H := by
  let M : ℕ := m + 1
  let b : NNReal := p / (M : NNReal)
  let hb : ((m + 1 : ℕ) : NNReal) * b ≤ 1 := by
    dsimp [b, M]
    exact birthParam_mul_le p hp₁.le
  let μ : Measure (ℕ → ParentChoice m) := choiceTrajectoryMeasure η b hb
  let r : ℝ := Real.exp (-t / (M : ℝ))
  let c : ℝ := (p : ℝ) * observationTailConst (p : ℝ)
  let c1 : ℝ := DupperUpperConst (p : ℝ)
  let K : ℝ := 2 * (1 - (p : ℝ))⁻¹ - 1
  let V : ℝ := windowWeight (p : ℝ) lam η
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp₀
  have hp1R : (p : ℝ) < 1 := by exact_mod_cast hp₁
  have hM : 0 < M := Nat.succ_pos m
  have hMreal : (0 : ℝ) < M := by exact_mod_cast hM
  have hbR : (0 : ℝ) ≤ b := b.property
  have hr : 0 < r := Real.exp_pos _
  have hc : 0 ≤ c := mul_nonneg hpR.le (observationTailConst_pos hpR).le
  have hc1 : 0 ≤ c1 := (DupperUpperConst_pos (p : ℝ)).le
  have hK : 0 ≤ K := by
    have hinv : 1 ≤ (1 - (p : ℝ))⁻¹ :=
      (one_le_inv₀ (sub_pos.mpr hp1R)).2 (by linarith)
    dsimp [K]
    linarith
  have hV : 0 ≤ V := by
    dsimp [V, windowWeight]
    apply Finset.sum_nonneg
    intro j _hj
    by_cases hjsome : (η j).isSome
    · simp only [hjsome, ↓reduceIte]
      have hs : 0 ≤ (((j.val + 1 : ℕ) : ℝ) / (M : ℝ)) := by positivity
      simpa [M] using (mul_nonneg hpR.le hs).trans (weight_ge_mul hpR.le hlam hs)
    · simp [hjsome]
  have hgap : δ / (M : ℝ) ≤ r⁻¹ - 1 := by
    dsimp [r]
    exact exp_tilt_gap (lam := t) (δ := δ) (m := M) hM hδt
  have hU0 : ∀ s (ξ : Window (m + 1) ι),
      0 ≤ observationActivity (b : ℝ) n z s ξ := by
    intro s ξ
    exact observationActivity_nonneg hbR n hz₀ hz₁ s ξ
  have hU : ∀ s (ξ : Window (m + 1) ι), observationActivity (b : ℝ) n z s ξ ≤
      c / (M : ℝ) * (occupancy ξ : ℝ) * r ^ h * r⁻¹ ^ s := by
    intro s ξ
    have h := observationActivity_le_shifted_exp
      (p := (p : ℝ)) (t := t) (lam := lam) (m := m) (s := s) (h := h)
      hpR hp1R (by omega) ht (by simpa [M] using hroot) hlam hlamroot
      n z hz₀ hz₁ hh ξ
    simpa [b, c, r, M] using h
  have hUi : ∀ s, Integrable
      (fun c => observationActivity (b : ℝ) n z s (pathWindow η c s) ^ 2) μ := by
    intro s
    exact (memLp_pathWindow_test η b hb s
      (fun ξ => observationActivity (b : ℝ) n z s ξ) 2).integrable_sq
  have hAi : ∀ s, Integrable
      (fun c => (occupancy (pathWindow η c s) : ℝ)) μ := by
    intro s
    exact (memLp_pathWindow_test η b hb s
      (fun ξ => (occupancy ξ : ℝ)) 2).integrable (by norm_num)
  have hAsqi : ∀ s, Integrable
      (fun c => (occupancy (pathWindow η c s) : ℝ) ^ 2) μ := by
    intro s
    exact (memLp_pathWindow_test η b hb s
      (fun ξ => (occupancy ξ : ℝ)) 2).integrable_sq
  have hmean_formula (s : ℕ) :
      (∫ c, (occupancy (pathWindow η c s) : ℝ) ∂μ) =
        remainingMean ((p : ℝ) / (M : ℝ)) s η := by
    calc
      (∫ c, (occupancy (pathWindow η c s) : ℝ) ∂μ) =
          ∫ ξ, (occupancy ξ : ℝ) ∂(trajectory η b hb s).toMeasure :=
        integral_pathWindow_test η b hb s (fun ξ => (occupancy ξ : ℝ))
      _ = remainingMean (b : ℝ) s η := trajectory_mean η b hb s
      _ = remainingMean ((p : ℝ) / (M : ℝ)) s η := by simp [b]
  have hmean0 : ∀ s ∈ Finset.Ico M H,
      0 ≤ ∫ c, (occupancy (pathWindow η c s) : ℝ) ∂μ := by
    intro s _hs
    rw [hmean_formula]
    exact remainingMean_nonneg (by positivity) s η
  have hmean : ∀ s ∈ Finset.Ico M H,
      (∫ c, (occupancy (pathWindow η c s) : ℝ) ∂μ) ≤ c1 * V * r ^ s := by
    intro s hs
    rw [hmean_formula]
    have hMs : M ≤ s := (Finset.mem_Ico.mp hs).1
    have hbound := remainingMean_le_R9
      (p := (p : ℝ)) (t := t) (lam := lam) (m := m) (n := s)
      hpR hp1R hm ht (by simpa [M] using hroot) hlam hlamroot
      (by simpa [M] using hMs) η
    simpa [c1, V, r, M] using hbound
  have hsecond : ∀ s ∈ Finset.Ico M H,
      (∫ c, (occupancy (pathWindow η c s) : ℝ) ^ 2 ∂μ) ≤
        (∫ c, (occupancy (pathWindow η c s) : ℝ) ∂μ) ^ 2 +
          K * ∫ c, (occupancy (pathWindow η c s) : ℝ) ∂μ := by
    intro s _hs
    have hsec := trajectory_second_moment_subcritical (m := m) hp₀ hp₁ η s
    have hmean_path :
        (∫ c, (occupancy (pathWindow η c s) : ℝ) ∂μ) =
          ∫ ξ, (occupancy ξ : ℝ) ∂(trajectory η b hb s).toMeasure :=
      integral_pathWindow_test η b hb s (fun ξ => (occupancy ξ : ℝ))
    have hsq_path :
        (∫ c, (occupancy (pathWindow η c s) : ℝ) ^ 2 ∂μ) =
          ∫ ξ, (occupancy ξ : ℝ) ^ 2 ∂(trajectory η b hb s).toMeasure :=
      integral_pathWindow_test η b hb s (fun ξ => (occupancy ξ : ℝ) ^ 2)
    rw [hsq_path, hmean_path]
    simpa [b, hb, K, M] using hsec
  have hU0path : ∀ s c,
      0 ≤ observationActivity (b : ℝ) n z s (pathWindow η c s) := by
    intro s c
    exact hU0 s _
  have hUpath : ∀ s ω, observationActivity (b : ℝ) n z s (pathWindow η ω s) ≤
      c / (M : ℝ) * (occupancy (pathWindow η ω s) : ℝ) * r ^ h * r⁻¹ ^ s := by
    intro s ω
    exact hU s _
  have hmain := late_sum_integral_sq_le
    (μ := μ)
    (A := fun s c => (occupancy (pathWindow η c s) : ℝ))
    (U := fun s c => observationActivity (b : ℝ) n z s (pathWindow η c s))
    (m := M) (h := h) (H := H) (c := c) (r := r) (c1 := c1) (K := K) (V := V)
    (δ := δ) hM hc hr hc1 hK hV hδ hgap hU0path hUpath hUi hAi hAsqi
    hmean0 hmean hsecond
  simpa [M, b, hb, μ, c, c1, K, V, r] using hmain

end Berw
