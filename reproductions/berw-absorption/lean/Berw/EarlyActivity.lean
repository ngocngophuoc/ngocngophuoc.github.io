import Berw.MultivariateObservation
import Berw.R8ActualLate
import Berw.R8Activity
import Berw.GlobalAbsorption
import Berw.ActualActivity

/-!
# The early R8 activity block on the actual BERW trajectory

The window has `m + 1` physical slots.  Thus the early block in the
source, for a memory of length `M`, is instantiated here with `M = m + 1`.
No independence hypothesis is used: the activity is the one defined by
`observationActivity`, and the occupancy expectations are evaluated by
`trajectory_mean`.
-/

namespace Berw

open Filter MeasureTheory
open scoped BigOperators Topology

set_option autoImplicit false

/-! The common `one_sub_Phi_le_D` used below is imported from
`Berw.R8ActualLate`; it is not redeclared here. -/

/-- The potential-newborn weight is bounded by `b` times the exact mean. -/
lemma newbornWeight_le_mul_D {m : ℕ} {b : ℝ} (hb : 0 ≤ b) (n : ℕ)
    {z : ℝ} (hz₀ : 0 ≤ z) (hz₁ : z ≤ 1) :
    newbornWeight (m := m) b n z ≤ b * D b (m + 1) n (m + 1) := by
  unfold newbornWeight
  exact mul_le_mul_of_nonneg_left (one_sub_Phi_le_D hb (m + 1) n (m + 1) hz₀ hz₁) hb

end Berw

namespace Berw

/-- The reciprocal exponential tilt is bounded uniformly in the memory
length, using only the finite-window root equation. -/
lemma exp_tilt_inv_le_exp_two_div {p t : ℝ} {m : ℕ}
    (hp : 0 < p) (hm : 1 ≤ m) (ht : 0 < t)
    (hroot : tiltSum (p / (m : ℝ)) m t = 1) :
    (Real.exp (-t / (m : ℝ)))⁻¹ ≤ Real.exp (2 / p) := by
  have hmpos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hmone : (1 : ℝ) ≤ m := by exact_mod_cast hm
  rw [inv_exp_neg_div]
  apply Real.exp_le_exp.mpr
  calc
    t / (m : ℝ) ≤ t := by
      apply (div_le_iff₀ hmpos).2
      nlinarith [mul_nonneg ht.le (sub_nonneg.mpr hmone)]
    _ ≤ 2 / p := tiltRoot_le_two_div_of_prob hp hm ht.le hroot

/-- Natural-number subtraction in the exponent, written without truncated
integer exponents. -/
lemma pow_sub_eq_mul_inv_pow {r : ℝ} (hr : 0 < r) {n s : ℕ}
    (hs : s ≤ n) : r ^ (n - s) = r ^ n * (r⁻¹) ^ s := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hs
  simp only [Nat.add_sub_cancel_left, pow_add]
  calc
    r ^ k = r ^ k * (r * r⁻¹) ^ s := by simp [hr.ne']
    _ = r ^ k * (r ^ s * r⁻¹ ^ s) := by rw [mul_pow]
    _ = r ^ s * (r ^ k * r⁻¹ ^ s) := mul_left_comm _ _ _
    _ = r ^ s * r ^ k * r⁻¹ ^ s := (mul_assoc _ _ _).symm

/-- The shifted newborn weight in the early block.  The factor `exp (2/p)`
absorbs the single extra reciprocal tilt caused by `n - s - 1`. -/
lemma newbornWeight_le_early_factor {p t lam b : ℝ} {m n s h : ℕ} {z : ℝ}
    (hp : 0 < p) (hp1 : p < 1) (hm : 1 ≤ m) (ht : 0 < t)
    (hroot : tiltSum (p / ((m + 1 : ℕ) : ℝ)) (m + 1) t = 1)
    (hlam : 0 < lam) (hlamroot : p * (Real.exp lam - 1) = lam)
    (hb : 0 ≤ b) (hbc : b = p / ((m + 1 : ℕ) : ℝ))
    (hz₀ : 0 ≤ z) (hz₁ : z ≤ 1)
    (hsn : s < n) (hhn : h ≤ n) (hsh : s ≤ h)
    (hmn : m + 1 ≤ n - s - 1) :
    newbornWeight (m := m) b (n - s - 1) z ≤
      (p * DupperUpperConst p * Real.exp (2 / p) /
          ((m + 1 : ℕ) : ℝ)) *
        (Real.exp (-t / ((m + 1 : ℕ) : ℝ))) ^ h *
          ((Real.exp (-t / ((m + 1 : ℕ) : ℝ)))⁻¹) ^ s := by
  let r : ℝ := Real.exp (-t / ((m + 1 : ℕ) : ℝ))
  have hN : 1 ≤ m + 1 := by omega
  have hNpos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by
    exact_mod_cast (by omega : 0 < m + 1)
  have hr : 0 < r := Real.exp_pos _
  have hr1 : r ≤ 1 := by
    apply Real.exp_le_one_iff.mpr
    exact div_nonpos_of_nonpos_of_nonneg (by linarith) hNpos.le
  have hD := (Dupper_explicit (m := m + 1) (n := n - s - 1) (j := m + 1)
    hp hp1 (by omega) ht hroot hlam hlamroot (by omega) (by omega) hmn).2
  have hw : weight p lam ((((m + 1 : ℕ) : ℝ)) / ((m + 1 : ℕ) : ℝ)) = 1 := by
    rw [div_self hNpos.ne']
    exact weight_one hlam.ne' hlamroot
  rw [hw, mul_one] at hD
  have hD' : D b (m + 1) ((n - s - 1 : ℕ) : ℤ) (m + 1) ≤
      DupperUpperConst p * r ^ (n - s - 1) := by
    rw [hbc]
    exact hD
  have hmean : newbornWeight (m := m) b (n - s - 1) z ≤
      b * (DupperUpperConst p * r ^ (n - s - 1)) := by
    exact (newbornWeight_le_mul_D hb (n - s - 1) hz₀ hz₁).trans
      (mul_le_mul_of_nonneg_left hD' hb)
  have hk : n - s - 1 + 1 = n - s := by omega
  have hpowmono : r ^ (n - s) ≤ r ^ (h - s) := by
    exact pow_le_pow_of_le_one hr.le hr1 (by omega)
  have hshift : r ^ (n - s - 1) =
      r ^ (n - s) * r⁻¹ := by
    have heq := congrArg (fun k : ℕ => r ^ k * r⁻¹) hk
    simpa [pow_add, mul_assoc, hr.ne'] using heq
  have hpow : r ^ (n - s - 1) ≤
      Real.exp (2 / p) * (r ^ h * (r⁻¹) ^ s) := by
    calc
      r ^ (n - s - 1) = r ^ (n - s) * r⁻¹ := hshift
      _ ≤ r ^ (h - s) * r⁻¹ :=
        mul_le_mul_of_nonneg_right hpowmono (inv_nonneg.mpr hr.le)
      _ = (r ^ h * (r⁻¹) ^ s) * r⁻¹ := by
        rw [pow_sub_eq_mul_inv_pow hr hsh]
      _ ≤ (r ^ h * (r⁻¹) ^ s) * Real.exp (2 / p) := by
        apply mul_le_mul_of_nonneg_left _
          (mul_nonneg (pow_nonneg hr.le h) (pow_nonneg (inv_nonneg.mpr hr.le) s))
        exact exp_tilt_inv_le_exp_two_div hp hN ht hroot
      _ = Real.exp (2 / p) * (r ^ h * (r⁻¹) ^ s) := by ring
  have hfactor : 0 ≤ b * DupperUpperConst p :=
    mul_nonneg hb (DupperUpperConst_pos p).le
  calc
    newbornWeight (m := m) b (n - s - 1) z ≤
        b * (DupperUpperConst p * r ^ (n - s - 1)) := hmean
    _ = (b * DupperUpperConst p) * r ^ (n - s - 1) := by ring
    _ ≤ (b * DupperUpperConst p) *
        (Real.exp (2 / p) * (r ^ h * (r⁻¹) ^ s)) :=
      mul_le_mul_of_nonneg_left hpow hfactor
    _ = (p * DupperUpperConst p * Real.exp (2 / p) /
        ((m + 1 : ℕ) : ℝ)) * (r ^ h * (r⁻¹) ^ s) := by
      rw [hbc]
      field_simp [hNpos.ne']
    _ = (p * DupperUpperConst p * Real.exp (2 / p) /
        ((m + 1 : ℕ) : ℝ)) *
        (Real.exp (-t / ((m + 1 : ℕ) : ℝ))) ^ h *
          ((Real.exp (-t / ((m + 1 : ℕ) : ℝ)))⁻¹) ^ s := by
      dsimp [r]
      ring

end Berw

namespace Berw

/-- Pointwise early activity bound for the actual labelled window.  All
observation times are at least `h`; the range `s < m + 1` and the hypothesis
`2 * (m + 1) ≤ h` ensure that the shifted newborn time satisfies the exact
`Dupper_explicit` hypothesis `m + 1 ≤ n i - s - 1`. -/
lemma observationActivity_le_early {p t lam b : ℝ} {m s h : ℕ}
    {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ι → ℕ} {z : ι → ℝ}
    (hp : 0 < p) (hp1 : p < 1) (hm : 1 ≤ m) (ht : 0 < t)
    (hroot : tiltSum (p / ((m + 1 : ℕ) : ℝ)) (m + 1) t = 1)
    (hlam : 0 < lam) (hlamroot : p * (Real.exp lam - 1) = lam)
    (hb : 0 ≤ b) (hbc : b = p / ((m + 1 : ℕ) : ℝ))
    (hz₀ : ∀ i, 0 ≤ z i) (hz₁ : ∀ i, z i ≤ 1)
    (hsm : s < m + 1) (hh : 2 * (m + 1) ≤ h) (hn : ∀ i, h ≤ n i)
    (ξ : Window (m + 1) ι) :
    observationActivity b n z s ξ ≤
      (p * DupperUpperConst p * Real.exp (2 / p) /
          ((m + 1 : ℕ) : ℝ)) * (occupancy ξ : ℝ) *
        (Real.exp (-t / ((m + 1 : ℕ) : ℝ))) ^ h *
          ((Real.exp (-t / ((m + 1 : ℕ) : ℝ)))⁻¹) ^ s := by
  classical
  let r : ℝ := Real.exp (-t / ((m + 1 : ℕ) : ℝ))
  let c : ℝ := p * DupperUpperConst p * Real.exp (2 / p)
  let q : ℝ := c / ((m + 1 : ℕ) : ℝ) * r ^ h * (r⁻¹) ^ s
  have hc : 0 ≤ c := by
    exact mul_nonneg (mul_nonneg hp.le (DupperUpperConst_pos p).le)
      (Real.exp_pos _).le
  have hr : 0 ≤ r := (Real.exp_pos _).le
  have hq : 0 ≤ q := by
    exact mul_nonneg
      (mul_nonneg (div_nonneg hc (Nat.cast_nonneg _)) (pow_nonneg hr h))
      (pow_nonneg (inv_nonneg.mpr hr) s)
  have hterm (i : ι) :
      (familyCount ξ i : ℝ) *
          (if s < n i then newbornWeight (m := m) b (n i - s - 1) (z i) else 0) ≤
        (familyCount ξ i : ℝ) * q := by
    by_cases hi : s < n i
    · have hni : h ≤ n i := hn i
      simp only [hi, ↓reduceIte]
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      dsimp [q, c, r]
      exact newbornWeight_le_early_factor hp hp1 hm ht hroot hlam hlamroot hb hbc
        (hz₀ i) (hz₁ i) hi hni (by omega) (by omega)
    · simp only [hi, ↓reduceIte, mul_zero]
      exact mul_nonneg (Nat.cast_nonneg _) hq
  calc
    observationActivity b n z s ξ =
        ∑ i, (familyCount ξ i : ℝ) *
          (if s < n i then newbornWeight (m := m) b (n i - s - 1) (z i) else 0) :=
      observationActivity_eq_label_sum b n z s ξ
    _ ≤ ∑ i, (familyCount ξ i : ℝ) * q := by
      exact Finset.sum_le_sum (fun i _hi => hterm i)
    _ = (∑ i, (familyCount ξ i : ℝ)) * q := by rw [Finset.sum_mul]
    _ = (occupancy ξ : ℝ) * q := by rw [← Nat.cast_sum, sum_familyCount]
    _ = (p * DupperUpperConst p * Real.exp (2 / p) /
          ((m + 1 : ℕ) : ℝ)) * (occupancy ξ : ℝ) *
        (Real.exp (-t / ((m + 1 : ℕ) : ℝ))) ^ h *
          ((Real.exp (-t / ((m + 1 : ℕ) : ℝ)))⁻¹) ^ s := by
      dsimp [q, c, r]
      ring

end Berw

namespace Berw

open Filter MeasureTheory
open scoped BigOperators Topology

/-- Early R8 sum with its pointwise activity hypothesis required only on the
early range, rather than at irrelevant later times. -/
lemma early_sum_integral_sq_le_restricted {Ω : Type*} [MeasurableSpace Ω]
    {μ : ℕ → Measure Ω} {A U : ℕ → Ω → ℝ} {c r C K V : ℝ} {m h : ℕ}
    (hm : 0 < m) (hc : 0 ≤ c) (hr : 0 < r) (hr1 : r ≤ 1) (hC : 0 ≤ C)
    (hCpow : (r⁻¹) ^ (2 * m) ≤ C)
    (hA0 : ∀ s ω, 0 ≤ A s ω) (hAm : ∀ s ω, A s ω ≤ (m : ℝ))
    (hU0 : ∀ s ω, 0 ≤ U s ω)
    (hU : ∀ s, s < m → ∀ ω,
      U s ω ≤ c / (m : ℝ) * A s ω * r ^ h * (r⁻¹) ^ s)
    (hUi : ∀ s, Integrable (fun ω => U s ω ^ 2) (μ s))
    (hAi : ∀ s, Integrable (A s) (μ s))
    (hmean : (∑ s ∈ Finset.range m, ∫ ω, A s ω ∂μ s) ≤ (m : ℝ) * K * V) :
    (∑ s ∈ Finset.range m, ∫ ω, U s ω ^ 2 ∂μ s) ≤
      c ^ 2 * C * K * V * r ^ (2 * h) := by
  have hmreal : (0 : ℝ) < m := by exact_mod_cast hm
  have hq : 1 ≤ r⁻¹ := (one_le_inv₀ hr).2 hr1
  have hstep (s : ℕ) (hs : s < m) :
      (∫ ω, U s ω ^ 2 ∂μ s) ≤
        (c ^ 2 * C / (m : ℝ)) * r ^ (2 * h) * ∫ ω, A s ω ∂μ s := by
    apply integral_sq_early_of_activity_bound hm hc hr hC
      (hA0 s) (hAm s) (hU0 s) (hU s hs) _ (hUi s) (hAi s)
    exact (pow_le_pow_right₀ hq (Nat.mul_le_mul_left 2 (Nat.le_of_lt hs))).trans hCpow
  have hfac : 0 ≤ (c ^ 2 * C / (m : ℝ)) * r ^ (2 * h) := by positivity
  calc
    (∑ s ∈ Finset.range m, ∫ ω, U s ω ^ 2 ∂μ s) ≤
        ∑ s ∈ Finset.range m,
          (c ^ 2 * C / (m : ℝ)) * r ^ (2 * h) * ∫ ω, A s ω ∂μ s := by
      apply Finset.sum_le_sum
      intro s hs
      exact hstep s (Finset.mem_range.mp hs)
    _ = ((c ^ 2 * C / (m : ℝ)) * r ^ (2 * h)) *
        ∑ s ∈ Finset.range m, ∫ ω, A s ω ∂μ s := by rw [Finset.mul_sum]
    _ ≤ ((c ^ 2 * C / (m : ℝ)) * r ^ (2 * h)) * ((m : ℝ) * K * V) :=
      mul_le_mul_of_nonneg_left hmean hfac
    _ = c ^ 2 * C * K * V * r ^ (2 * h) := by
      field_simp [ne_of_gt hmreal]

/-- Early R8 with the mean budget computed from the initial lifetimes, and
with the activity bound restricted to the early range. -/
lemma early_sum_integral_sq_le_of_D_restricted {Ω : Type*} [MeasurableSpace Ω]
    {μ : ℕ → Measure Ω} {A U : ℕ → Ω → ℝ} {c r C p lambda : ℝ} {m h : ℕ}
    {ι : Type*} (initial : Finset ι) (lifetime : ι → ℕ)
    (hp : 0 < p) (hp1 : p < 1) (hlambda : 0 < lambda)
    (hlifetime : ∀ i ∈ initial, lifetime i ≤ m)
    (hm : 0 < m) (hc : 0 ≤ c) (hr : 0 < r) (hr1 : r ≤ 1) (hC : 0 ≤ C)
    (hCpow : (r⁻¹) ^ (2 * m) ≤ C)
    (hA0 : ∀ s ω, 0 ≤ A s ω) (hAm : ∀ s ω, A s ω ≤ (m : ℝ))
    (hU0 : ∀ s ω, 0 ≤ U s ω)
    (hU : ∀ s, s < m → ∀ ω,
      U s ω ≤ c / (m : ℝ) * A s ω * r ^ h * (r⁻¹) ^ s)
    (hUi : ∀ s, Integrable (fun ω => U s ω ^ 2) (μ s))
    (hAi : ∀ s, Integrable (A s) (μ s))
    (hmeanD : ∀ s, (∫ ω, A s ω ∂μ s) =
      ∑ i ∈ initial, D (p / (m : ℝ)) m s (lifetime i)) :
    (∑ s ∈ Finset.range m, ∫ ω, U s ω ^ 2 ∂μ s) ≤
      c ^ 2 * C * (p * (1 - p))⁻¹ *
        (∑ i ∈ initial, weight p lambda ((lifetime i : ℝ) / m)) * r ^ (2 * h) := by
  have hp10 : 0 < 1 - p := sub_pos.mpr hp1
  have hmean : (∑ s ∈ Finset.range m, ∫ ω, A s ω ∂μ s) ≤
      (m : ℝ) * (p * (1 - p))⁻¹ *
        (∑ i ∈ initial, weight p lambda ((lifetime i : ℝ) / m)) := by
    calc
      (∑ s ∈ Finset.range m, ∫ ω, A s ω ∂μ s) =
          ∑ s ∈ Finset.range m, ∑ i ∈ initial,
            D (p / (m : ℝ)) m s (lifetime i) := by
        apply Finset.sum_congr rfl
        intro s _hs
        exact hmeanD s
      _ ≤ (m : ℝ) *
          (∑ i ∈ initial, weight p lambda ((lifetime i : ℝ) / m)) /
            (p * (1 - p)) :=
        window_mean_partial_sum_le hp hp1 hlambda hm initial lifetime hlifetime m
      _ = (m : ℝ) * (p * (1 - p))⁻¹ *
          (∑ i ∈ initial, weight p lambda ((lifetime i : ℝ) / m)) := by
        field_simp [hp.ne', hp10.ne']
  exact early_sum_integral_sq_le_restricted hm hc hr hr1 hC hCpow hA0 hAm hU0 hU
    hUi hAi hmean

end Berw

namespace Berw

open Filter MeasureTheory
open scoped BigOperators Topology

local instance windowMeasurableSpaceEarlySum (m : ℕ) (ι : Type*) :
    MeasurableSpace (Window m ι) := ⊤

/-- **Early half of R8 on the actual BERW trajectory.**  The memory length is
`m + 1`, all observation times are at least `h`, and `2 * (m + 1) ≤ h`.
The constant depends only on `p`; `windowWeight` is the source's `V` summed
over the occupied physical slots of the initial window. -/
theorem trajectory_early_observationActivity_sq_sum_of_birthParam
    {p t lam : ℝ} {m h : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hp : 0 < p) (hp1 : p < 1) (hm : 1 ≤ m) (ht : 0 < t)
    (hroot : tiltSum (p / ((m + 1 : ℕ) : ℝ)) (m + 1) t = 1)
    (hlam : 0 < lam) (hlamroot : p * (Real.exp lam - 1) = lam)
    (η : Window (m + 1) ι) (b : NNReal)
    (hb : ((m + 1 : ℕ) : NNReal) * b ≤ 1)
    (hbc : (b : ℝ) = p / ((m + 1 : ℕ) : ℝ))
    (n : ι → ℕ) {z : ι → ℝ}
    (hz₀ : ∀ i, 0 ≤ z i) (hz₁ : ∀ i, z i ≤ 1)
    (hh : 2 * (m + 1) ≤ h) (hn : ∀ i, h ≤ n i) :
    (∑ s ∈ Finset.range (m + 1),
        ∫ ξ, observationActivity (b : ℝ) n z s ξ ^ 2
          ∂(trajectory η b hb s).toMeasure) ≤
      (p * DupperUpperConst p * Real.exp (2 / p)) ^ 2 *
        Real.exp (2 * (2 / p)) * (p * (1 - p))⁻¹ *
          windowWeight p lam η *
            (Real.exp (-t / ((m + 1 : ℕ) : ℝ))) ^ (2 * h) := by
  classical
  let c : ℝ := p * DupperUpperConst p * Real.exp (2 / p)
  let r : ℝ := Real.exp (-t / ((m + 1 : ℕ) : ℝ))
  let initial : Finset (Fin (m + 1)) :=
    Finset.univ.filter (fun j => (η j).isSome)
  let lifetime : Fin (m + 1) → ℕ := fun j => j.val + 1
  have hlifetime : ∀ j ∈ initial, lifetime j ≤ m + 1 := by
    intro j _hj
    simpa [lifetime] using j.isLt
  have hmeanD (s : ℕ) :
      (∫ ξ, (occupancy ξ : ℝ) ∂(trajectory η b hb s).toMeasure) =
        ∑ j ∈ initial, D (p / ((m + 1 : ℕ) : ℝ)) (m + 1) s (lifetime j) := by
    rw [trajectory_mean η b hb s, hbc]
    simp [remainingMean, initial, lifetime, Finset.sum_filter]
  have hweight :
      (∑ j ∈ initial,
        weight p lam ((lifetime j : ℝ) / ((m + 1 : ℕ) : ℝ))) =
        windowWeight p lam η := by
    simp [windowWeight, initial, lifetime, Finset.sum_filter]
  have hc : 0 ≤ c := by
    exact mul_nonneg (mul_nonneg hp.le (DupperUpperConst_pos p).le)
      (Real.exp_pos _).le
  have hr1 : r ≤ 1 := by
    exact exp_neg_div_le_one (by omega) ht.le
  have hCpow : (r⁻¹) ^ (2 * (m + 1)) ≤ Real.exp (2 * (2 / p)) := by
    exact exp_tilt_early_factor (by omega) ht.le
      (tiltRoot_le_two_div_of_prob hp (by omega) ht.le hroot)
  have hU : ∀ s, s < m + 1 → ∀ (ξ : Window (m + 1) ι),
      observationActivity (b : ℝ) n z s ξ ≤
        c / ((m + 1 : ℕ) : ℝ) * (occupancy ξ : ℝ) * r ^ h * (r⁻¹) ^ s := by
    intro s hs ξ
    exact observationActivity_le_early hp hp1 hm ht hroot hlam hlamroot
      b.property hbc hz₀ hz₁ hs hh hn ξ
  have hres := early_sum_integral_sq_le_of_D_restricted
    (μ := fun s => (trajectory η b hb s).toMeasure)
    (A := fun _s (ξ : Window (m + 1) ι) => (occupancy ξ : ℝ))
    (U := fun s (ξ : Window (m + 1) ι) => observationActivity (b : ℝ) n z s ξ)
    (c := c) (r := r) (C := Real.exp (2 * (2 / p)))
    (m := m + 1) (h := h) initial lifetime hp hp1 hlam hlifetime
    (by omega) hc (Real.exp_pos _) hr1 (Real.exp_pos _).le hCpow
    (fun _s ξ => Nat.cast_nonneg _)
    (fun _s ξ => by exact_mod_cast occupancy_le ξ)
    (fun s ξ => observationActivity_nonneg b.property n hz₀ hz₁ s ξ)
    hU (fun _s => .of_finite) (fun _s => .of_finite) hmeanD
  rw [hweight] at hres
  simpa [c, r] using hres

end Berw

namespace Berw

open Filter MeasureTheory
open scoped BigOperators Topology

local instance windowMeasurableSpaceEarlyNormalized (m : ℕ) (ι : Type*) :
    MeasurableSpace (Window m ι) := ⊤

/-- Source-normalized form `b = p / (m + 1)` of the actual early R8 bound. -/
theorem trajectory_early_observationActivity_sq_sum
    {p : NNReal} {t lam : ℝ} {m h : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hp₀ : 0 < p) (hp₁ : p < 1) (hm : 1 ≤ m) (ht : 0 < t)
    (hroot : tiltSum ((p : ℝ) / ((m + 1 : ℕ) : ℝ)) (m + 1) t = 1)
    (hlam : 0 < lam) (hlamroot : (p : ℝ) * (Real.exp lam - 1) = lam)
    (η : Window (m + 1) ι) (n : ι → ℕ) {z : ι → ℝ}
    (hz₀ : ∀ i, 0 ≤ z i) (hz₁ : ∀ i, z i ≤ 1)
    (hh : 2 * (m + 1) ≤ h) (hn : ∀ i, h ≤ n i) :
    let b : NNReal := p / ((m + 1 : ℕ) : NNReal)
    let hb := birthParam_mul_le p hp₁.le (m := m)
    (∑ s ∈ Finset.range (m + 1),
        ∫ ξ, observationActivity (b : ℝ) n z s ξ ^ 2
          ∂(trajectory η b hb s).toMeasure) ≤
      ((p : ℝ) * DupperUpperConst (p : ℝ) * Real.exp (2 / (p : ℝ))) ^ 2 *
        Real.exp (2 * (2 / (p : ℝ))) * ((p : ℝ) * (1 - (p : ℝ)))⁻¹ *
          windowWeight (p : ℝ) lam η *
            (Real.exp (-t / ((m + 1 : ℕ) : ℝ))) ^ (2 * h) := by
  let b : NNReal := p / ((m + 1 : ℕ) : NNReal)
  let hb := birthParam_mul_le p hp₁.le (m := m)
  have hp₀R : (0 : ℝ) < p := by exact_mod_cast hp₀
  have hp₁R : (p : ℝ) < 1 := by exact_mod_cast hp₁
  have hbc : (b : ℝ) = (p : ℝ) / ((m + 1 : ℕ) : ℝ) := by
    simp [b]
  exact trajectory_early_observationActivity_sq_sum_of_birthParam
    hp₀R hp₁R hm ht hroot hlam hlamroot η b hb hbc n hz₀ hz₁ hh hn

end Berw

namespace Berw

open Filter MeasureTheory
open scoped BigOperators Topology

local instance windowMeasurableSpaceActualEarly (m : ℕ) (ι : Type*) :
    MeasurableSpace (Window m ι) := ⊤

/-- Early R8 on the canonical parent-choice process, in exactly the form used
by the distinct canonical late-time statement. -/
theorem actual_early_sum_observationActivity_sq
    {p : NNReal} {t lam : ℝ} {m h : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hp₀ : 0 < p) (hp₁ : p < 1) (hm : 1 ≤ m) (ht : 0 < t)
    (hroot : tiltSum ((p : ℝ) / ((m + 1 : ℕ) : ℝ)) (m + 1) t = 1)
    (hlam : 0 < lam) (hlamroot : (p : ℝ) * (Real.exp lam - 1) = lam)
    (η : Window (m + 1) ι) (n : ι → ℕ) (z : ι → ℝ)
    (hz₀ : ∀ i, 0 ≤ z i) (hz₁ : ∀ i, z i ≤ 1)
    (hh : 2 * (m + 1) ≤ h) (hn : ∀ i, h ≤ n i) :
    (∑ s ∈ Finset.range (m + 1), ∫ c,
      observationActivity
        ((p / ((m + 1 : ℕ) : NNReal) : NNReal) : ℝ) n z s (pathWindow η c s) ^ 2
      ∂(choiceTrajectoryMeasure η (p / ((m + 1 : ℕ) : NNReal))
        (birthParam_mul_le p hp₁.le))) ≤
      (((p : ℝ) * DupperUpperConst (p : ℝ) * Real.exp (2 / (p : ℝ))) ^ 2 *
        Real.exp (2 * (2 / (p : ℝ))) * ((p : ℝ) * (1 - (p : ℝ)))⁻¹ *
          windowWeight (p : ℝ) lam η *
            (Real.exp (-t / ((m + 1 : ℕ) : ℝ))) ^ (2 * h)) := by
  classical
  calc
    (∑ s ∈ Finset.range (m + 1), ∫ c,
      observationActivity
        ((p / ((m + 1 : ℕ) : NNReal) : NNReal) : ℝ) n z s (pathWindow η c s) ^ 2
      ∂(choiceTrajectoryMeasure η (p / ((m + 1 : ℕ) : NNReal))
        (birthParam_mul_le p hp₁.le))) =
        ∑ s ∈ Finset.range (m + 1),
          ∫ ξ, observationActivity
            ((p / ((m + 1 : ℕ) : NNReal) : NNReal) : ℝ) n z s ξ ^ 2
          ∂(trajectory η (p / ((m + 1 : ℕ) : NNReal))
            (birthParam_mul_le p hp₁.le) s).toMeasure := by
      apply Finset.sum_congr rfl
      intro s _hs
      exact integral_pathWindow_test η (p / ((m + 1 : ℕ) : NNReal))
        (birthParam_mul_le p hp₁.le) s
        (fun ξ => observationActivity
          ((p / ((m + 1 : ℕ) : NNReal) : NNReal) : ℝ) n z s ξ ^ 2)
    _ ≤ (((p : ℝ) * DupperUpperConst (p : ℝ) * Real.exp (2 / (p : ℝ))) ^ 2 *
        Real.exp (2 * (2 / (p : ℝ))) * ((p : ℝ) * (1 - (p : ℝ)))⁻¹ *
          windowWeight (p : ℝ) lam η *
            (Real.exp (-t / ((m + 1 : ℕ) : ℝ))) ^ (2 * h)) :=
      trajectory_early_observationActivity_sq_sum hp₀ hp₁ hm ht hroot hlam hlamroot
        η n hz₀ hz₁ hh hn

end Berw
