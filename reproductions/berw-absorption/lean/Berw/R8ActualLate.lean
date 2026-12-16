import Berw.ActualActivity
import Berw.MultivariateObservation
import Berw.GlobalAbsorption

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace Berw

open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators ENNReal Topology

/-- The exact family PGF loss is bounded by its expected family size. -/
lemma one_sub_Phi_le_D {b : ℝ} (hb : 0 ≤ b) (m n j : ℕ)
    {z : ℝ} (hz₀ : 0 ≤ z) (hz₁ : z ≤ 1) :
    1 - Phi b m n j z ≤ D b m n j := by
  have hH : 1 ≤ 1 + (1 - z) * (B b m n - 1) := by
    have h := one_le_H hb m n hz₀ hz₁
    unfold H at h
    convert h using 1 <;> ring
  have hden : 0 < 1 + (1 - z) * (B b m n - 1) := by linarith
  have hD : 0 ≤ D b m n j := D_nonneg hb m n j
  have hq : 1 - z ≤ 1 := by linarith
  rw [show 1 - Phi b m n j z =
    (1 - z) * D b m n j / (1 + (1 - z) * (B b m n - 1)) by
      unfold Phi
      ring]
  calc
    (1 - z) * D b m n j / (1 + (1 - z) * (B b m n - 1)) =
        D b m n j * ((1 - z) / (1 + (1 - z) * (B b m n - 1))) := by ring
    _ ≤ D b m n j * 1 := by
      apply mul_le_mul_of_nonneg_left _ hD
      exact (div_le_one hden).2 (hq.trans hH)
    _ = D b m n j := mul_one _

/-- An explicit constant for the shifted exponential tail used by R8. -/
noncomputable def observationTailConst (p : ℝ) : ℝ :=
  Real.exp (2 / p) * (1 + DupperUpperConst p)

lemma observationTailConst_pos {p : ℝ} (hp : 0 < p) : 0 < observationTailConst p := by
  have hC := DupperUpperConst_pos p
  unfold observationTailConst
  positivity

lemma one_le_observationTailConst {p : ℝ} (hp : 0 < p) :
    1 ≤ observationTailConst p := by
  have hE : 1 ≤ Real.exp (2 / p) := by
    rw [← Real.exp_zero]
    apply Real.exp_le_exp.mpr
    positivity
  have hC : 0 ≤ DupperUpperConst p := (DupperUpperConst_pos p).le
  unfold observationTailConst
  calc
    (1 : ℝ) = 1 * 1 := by ring
    _ ≤ Real.exp (2 / p) * (1 + DupperUpperConst p) :=
      mul_le_mul hE (by linarith) (by norm_num) (Real.exp_pos _).le

lemma inv_exp_tilt_le {p t : ℝ} {m : ℕ} (hm : 1 ≤ m) (ht : 0 < t)
    (htbound : t ≤ 2 / p) :
    (Real.exp (-t / (m : ℝ)))⁻¹ ≤ Real.exp (2 / p) := by
  rw [inv_exp_neg_div]
  apply Real.exp_le_exp.mpr
  have hmreal : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hdiv : t / (m : ℝ) ≤ t := by
    apply (div_le_iff₀ (by linarith : (0 : ℝ) < m)).2
    nlinarith
  linarith

/-- Uniform shifted tail, including offsets below the range of `Dupper_explicit`.
The extra `+1` is the actual offset occurring in `observationActivity`. -/
theorem one_sub_Phi_le_shifted_exp {p t lam z : ℝ} {m k : ℕ}
    (hp : 0 < p) (hp1 : p < 1) (hm : 2 ≤ m)
    (ht : 0 < t) (hroot : tiltSum (p / (m : ℝ)) m t = 1)
    (hlam : 0 < lam) (hlamroot : p * (Real.exp lam - 1) = lam)
    (hz₀ : 0 ≤ z) (hz₁ : z ≤ 1) :
    1 - Phi (p / (m : ℝ)) m k m z ≤
      observationTailConst p * (Real.exp (-t / (m : ℝ))) ^ (k + 1) := by
  let r : ℝ := Real.exp (-t / (m : ℝ))
  let E : ℝ := Real.exp (2 / p)
  let C : ℝ := DupperUpperConst p
  have hb : 0 ≤ p / (m : ℝ) := by positivity
  have hm1 : 1 ≤ m := by omega
  have hmreal : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hr : 0 < r := Real.exp_pos _
  have hr1 : r ≤ 1 := by
    apply Real.exp_le_one_iff.mpr
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht.le) hmreal.le
  have htbound : t ≤ 2 / p := tiltRoot_le_two_div_of_prob hp hm1 ht.le hroot
  have hE : 1 ≤ E := by
    dsimp [E]
    rw [← Real.exp_zero]
    apply Real.exp_le_exp.mpr
    positivity
  have hC : 0 ≤ C := (DupperUpperConst_pos p).le
  have hEC : E ≤ observationTailConst p := by
    unfold observationTailConst
    dsimp [E, C]
    nlinarith [Real.exp_pos (2 / p)]
  have hrm : r ^ m = Real.exp (-t) := by
    dsimp [r]
    rw [← Real.exp_nat_mul]
    congr 1
    field_simp [ne_of_gt hmreal]
    <;> ring
  by_cases hkm : k < m
  · have hpow : Real.exp (-t) ≤ r ^ (k + 1) := by
      calc
        Real.exp (-t) = r ^ m := hrm.symm
        _ ≤ r ^ (k + 1) := pow_le_pow_of_le_one hr.le hr1 (by omega)
    have hloss : 1 - Phi (p / (m : ℝ)) m k m z ≤ 1 := by
      have h := (Phi_mem_Icc (m := m) hb (by omega) k m hz₀ hz₁).1
      linarith
    calc
      1 - Phi (p / (m : ℝ)) m k m z ≤ 1 := hloss
      _ = E * Real.exp (-(2 / p)) := by
        dsimp [E]
        rw [← Real.exp_add]
        simp
      _ ≤ observationTailConst p * r ^ (k + 1) := by
        apply mul_le_mul hEC _ (Real.exp_pos _).le (observationTailConst_pos hp).le
        exact (Real.exp_le_exp.mpr (by linarith)).trans hpow
  · have hmn : m ≤ k := by omega
    have hD := (Dupper_explicit (p := p) (t := t) (lam := lam)
      (m := m) (n := k) (j := m) hp hp1 hm ht hroot hlam hlamroot
      hm1 le_rfl hmn).2
    have hmm : (m : ℝ) / (m : ℝ) = 1 := div_self (ne_of_gt hmreal)
    rw [hmm, weight_one hlam.ne' hlamroot, mul_one] at hD
    have hloss := one_sub_Phi_le_D hb m k m hz₀ hz₁
    have hinv : r⁻¹ ≤ E := by
      dsimp [r, E]
      exact inv_exp_tilt_le hm1 ht htbound
    have hcancel : r⁻¹ * r ^ (k + 1) = r ^ k := by
      rw [pow_succ]
      field_simp [hr.ne']
      <;> ring
    have hfactor : C * r⁻¹ ≤ observationTailConst p := by
      have hmul : C * r⁻¹ ≤ C * E := mul_le_mul_of_nonneg_left hinv hC
      have hCE : C * E ≤ observationTailConst p := by
        unfold observationTailConst
        dsimp [E, C]
        nlinarith [Real.exp_pos (2 / p)]
      exact hmul.trans hCE
    calc
      1 - Phi (p / (m : ℝ)) m k m z ≤ D (p / (m : ℝ)) m k m := hloss
      _ ≤ C * r ^ k := hD
      _ = (C * r⁻¹) * r ^ (k + 1) := by rw [← hcancel]; ring
      _ ≤ observationTailConst p * r ^ (k + 1) :=
        mul_le_mul_of_nonneg_right hfactor (pow_nonneg hr.le _)

/-- Pointwise R8 activity estimate for the actual distinct-time activity.
Every deadline is at least `h`; the offset arithmetic is the non-truncated
identity `n_i - s - 1 + 1 = n_i - s` under `s < n_i`. -/
theorem observationActivity_le_shifted_exp_of_lt {p t lam : ℝ} {m s h : ℕ}
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hp : 0 < p) (hp1 : p < 1) (hm : 2 ≤ m + 1)
    (ht : 0 < t)
    (hroot : tiltSum (p / ((m + 1 : ℕ) : ℝ)) (m + 1) t = 1)
    (hlam : 0 < lam) (hlamroot : p * (Real.exp lam - 1) = lam)
    (n : ι → ℕ) (z : ι → ℝ) (hz₀ : ∀ i, 0 ≤ z i) (hz₁ : ∀ i, z i ≤ 1)
    (hh : ∀ i, h ≤ n i) (hsh : s < h) (ξ : Window (m + 1) ι) :
    observationActivity (p / ((m + 1 : ℕ) : ℝ)) n z s ξ ≤
      (p * observationTailConst p / ((m + 1 : ℕ) : ℝ)) * (occupancy ξ : ℝ) *
        (Real.exp (-t / ((m + 1 : ℕ) : ℝ))) ^ h *
          ((Real.exp (-t / ((m + 1 : ℕ) : ℝ)))⁻¹) ^ s := by
  classical
  let M : ℕ := m + 1
  let r : ℝ := Real.exp (-t / (M : ℝ))
  let C : ℝ := observationTailConst p
  have hM : 0 < M := Nat.succ_pos m
  have hMreal : (0 : ℝ) < M := by exact_mod_cast hM
  have hb : 0 ≤ p / (M : ℝ) := by positivity
  have hr : 0 < r := Real.exp_pos _
  have hr1 : r ≤ 1 := by
    apply Real.exp_le_one_iff.mpr
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht.le) hMreal.le
  have hC : 0 ≤ C := (observationTailConst_pos hp).le
  have hpow : r ^ (h - s) = r ^ h * r⁻¹ ^ s := by
    rw [pow_sub₀ r hr.ne' (Nat.le_of_lt hsh), ← inv_pow]
  have hdeadline (i : ι) : s < n i := lt_of_lt_of_le hsh (hh i)
  rw [observationActivity_eq_label_sum]
  simp only [hdeadline, ↓reduceIte]
  calc
    (∑ i, (familyCount ξ i : ℝ) *
        newbornWeight (m := m) (p / (M : ℝ)) (n i - s - 1) (z i)) ≤
        ∑ i, (familyCount ξ i : ℝ) *
          ((p / (M : ℝ) * C) * r ^ (h - s)) := by
      apply Finset.sum_le_sum
      intro i _hi
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      have htail := one_sub_Phi_le_shifted_exp
        (p := p) (t := t) (lam := lam) (z := z i) (m := M) (k := n i - s - 1)
        hp hp1 hm ht hroot hlam hlamroot (hz₀ i) (hz₁ i)
      have hsi : s < n i := hdeadline i
      have hhi : h ≤ n i := hh i
      have hidx : n i - s - 1 + 1 = n i - s := by omega
      rw [hidx] at htail
      have hsub : h - s ≤ n i - s := by omega
      have hpowi : r ^ (n i - s) ≤ r ^ (h - s) :=
        pow_le_pow_of_le_one hr.le hr1 hsub
      have htail' : 1 - Phi (p / (M : ℝ)) M ((n i - s - 1 : ℕ) : ℤ) M (z i) ≤
          C * r ^ (h - s) := by
        exact htail.trans (mul_le_mul_of_nonneg_left hpowi hC)
      change (p / (M : ℝ)) *
        (1 - Phi (p / (M : ℝ)) M ((n i - s - 1 : ℕ) : ℤ) M (z i)) ≤
          ((p / (M : ℝ)) * C) * r ^ (h - s)
      calc
        (p / (M : ℝ)) *
            (1 - Phi (p / (M : ℝ)) M ((n i - s - 1 : ℕ) : ℤ) M (z i)) ≤
            (p / (M : ℝ)) * (C * r ^ (h - s)) :=
          mul_le_mul_of_nonneg_left htail' hb
        _ = ((p / (M : ℝ)) * C) * r ^ (h - s) := by ring
    _ = (occupancy ξ : ℝ) * ((p / (M : ℝ) * C) * r ^ (h - s)) := by
      rw [← Finset.sum_mul, ← Nat.cast_sum, sum_familyCount]
    _ = (p * C / (M : ℝ)) * (occupancy ξ : ℝ) * r ^ (h - s) := by
      field_simp [ne_of_gt hMreal]
      <;> ring
    _ = (p * C / (M : ℝ)) * (occupancy ξ : ℝ) * r ^ h * r⁻¹ ^ s := by
      rw [hpow]
      ring

/-- The elementary all-times activity bound, using only `0 ≤ Phi ≤ 1`. -/
lemma observationActivity_le_mul_occupancy {b : ℝ} {m s : ℕ}
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hb : 0 ≤ b) (n : ι → ℕ) (z : ι → ℝ)
    (hz₀ : ∀ i, 0 ≤ z i) (hz₁ : ∀ i, z i ≤ 1)
    (ξ : Window (m + 1) ι) :
    observationActivity b n z s ξ ≤ b * (occupancy ξ : ℝ) := by
 classical
  rw [observationActivity_eq_label_sum]
  calc
    (∑ i, (familyCount ξ i : ℝ) *
        (if s < n i then newbornWeight (m := m) b (n i - s - 1) (z i) else 0)) ≤
        ∑ i, (familyCount ξ i : ℝ) * b := by
      apply Finset.sum_le_sum
      intro i _hi
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      by_cases hsi : s < n i
      · simp only [hsi, ↓reduceIte]
        have hloss : 1 - Phi b (m + 1) ((n i - s - 1 : ℕ) : ℤ) (m + 1) (z i) ≤ 1 := by
          have h := (Phi_mem_Icc (m := m + 1) hb (Nat.succ_pos m)
            (n i - s - 1) (m + 1) (hz₀ i) (hz₁ i)).1
          linarith
        change b * (1 - Phi b (m + 1) ((n i - s - 1 : ℕ) : ℤ) (m + 1) (z i)) ≤ b
        simpa using mul_le_mul_of_nonneg_left hloss hb
      · simp [hsi, hb]
    _ = b * (occupancy ξ : ℝ) := by
      rw [← Finset.sum_mul, ← Nat.cast_sum, sum_familyCount]
      ring

/-- Pointwise R8 estimate at every update time.  After the minimum deadline,
the growing inverse-power factor makes the elementary bound sufficient. -/
theorem observationActivity_le_shifted_exp {p t lam : ℝ} {m s h : ℕ}
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hp : 0 < p) (hp1 : p < 1) (hm : 2 ≤ m + 1)
    (ht : 0 < t)
    (hroot : tiltSum (p / ((m + 1 : ℕ) : ℝ)) (m + 1) t = 1)
    (hlam : 0 < lam) (hlamroot : p * (Real.exp lam - 1) = lam)
    (n : ι → ℕ) (z : ι → ℝ) (hz₀ : ∀ i, 0 ≤ z i) (hz₁ : ∀ i, z i ≤ 1)
    (hh : ∀ i, h ≤ n i) (ξ : Window (m + 1) ι) :
    observationActivity (p / ((m + 1 : ℕ) : ℝ)) n z s ξ ≤
      (p * observationTailConst p / ((m + 1 : ℕ) : ℝ)) * (occupancy ξ : ℝ) *
        (Real.exp (-t / ((m + 1 : ℕ) : ℝ))) ^ h *
          ((Real.exp (-t / ((m + 1 : ℕ) : ℝ)))⁻¹) ^ s := by
  classical
  by_cases hsh : s < h
  · exact observationActivity_le_shifted_exp_of_lt hp hp1 hm ht hroot hlam
      hlamroot n z hz₀ hz₁ hh hsh ξ
  · have hhs : h ≤ s := by omega
    let M : ℕ := m + 1
    let r : ℝ := Real.exp (-t / (M : ℝ))
    let C : ℝ := observationTailConst p
    have hMreal : (0 : ℝ) < M := by exact_mod_cast Nat.succ_pos m
    have hb : 0 ≤ p / (M : ℝ) := by positivity
    have hr : 0 < r := Real.exp_pos _
    have hr1 : r ≤ 1 := by
      apply Real.exp_le_one_iff.mpr
      exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht.le) hMreal.le
    have hrinv : 1 ≤ r⁻¹ := (one_le_inv₀ hr).2 hr1
    have hqeq : r ^ h * r⁻¹ ^ s = r⁻¹ ^ (s - h) := by
      rw [pow_sub₀ r⁻¹ (inv_ne_zero hr.ne') hhs, ← inv_pow, inv_inv]
      ring
    have hq : 1 ≤ r ^ h * r⁻¹ ^ s := by
      rw [hqeq]
      exact one_le_pow₀ hrinv
    have hC : 1 ≤ C := one_le_observationTailConst hp
    have hCq : 1 ≤ C * (r ^ h * r⁻¹ ^ s) := by
      calc
        (1 : ℝ) ≤ C := hC
        _ = C * 1 := by ring
        _ ≤ C * (r ^ h * r⁻¹ ^ s) :=
          mul_le_mul_of_nonneg_left hq (by linarith)
    have helem := observationActivity_le_mul_occupancy (m := m) (s := s) hb n z hz₀ hz₁ ξ
    calc
      observationActivity (p / (M : ℝ)) n z s ξ ≤
          (p / (M : ℝ)) * (occupancy ξ : ℝ) := helem
      _ = ((p / (M : ℝ)) * (occupancy ξ : ℝ)) * 1 := by ring
      _ ≤ ((p / (M : ℝ)) * (occupancy ξ : ℝ)) * (C * (r ^ h * r⁻¹ ^ s)) := by
        apply mul_le_mul_of_nonneg_left hCq
        exact mul_nonneg hb (Nat.cast_nonneg _)
      _ = (p * C / (M : ℝ)) * (occupancy ξ : ℝ) * r ^ h * r⁻¹ ^ s := by
        field_simp [ne_of_gt hMreal]
        <;> ring

/-- The late R8 sum with the activity bound localized to its actual domain.
The upstream lemma quantifies `hU` over all times although its proof only
uses it on `Ico m H`; this variant makes that precise. -/
lemma late_sum_integral_sq_le_on {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {A U : ℕ → Ω → ℝ} {c r c1 K V δ : ℝ} {m h H : ℕ}
    (hm : 0 < m) (hc : 0 ≤ c) (hr : 0 < r) (hc1 : 0 ≤ c1)
    (hK : 0 ≤ K) (hV : 0 ≤ V) (hδ : 0 < δ)
    (hgap : δ / (m : ℝ) ≤ r⁻¹ - 1)
    (hU0 : ∀ s ω, 0 ≤ U s ω)
    (hU : ∀ s ∈ Finset.Ico m H, ∀ ω,
      U s ω ≤ c / (m : ℝ) * A s ω * r ^ h * r⁻¹ ^ s)
    (hUi : ∀ s, Integrable (fun ω => U s ω ^ 2) μ)
    (hAi : ∀ s, Integrable (A s) μ)
    (hAsqi : ∀ s, Integrable (fun ω => A s ω ^ 2) μ)
    (hmean0 : ∀ s ∈ Finset.Ico m H, 0 ≤ ∫ ω, A s ω ∂μ)
    (hmean : ∀ s ∈ Finset.Ico m H, (∫ ω, A s ω ∂μ) ≤ c1 * V * r ^ s)
    (hsecond : ∀ s ∈ Finset.Ico m H, (∫ ω, A s ω ^ 2 ∂μ) ≤
      (∫ ω, A s ω ∂μ) ^ 2 + K * ∫ ω, A s ω ∂μ) :
    (∑ s ∈ Finset.Ico m H, ∫ ω, U s ω ^ 2 ∂μ) ≤
      (c ^ 2 * c1 ^ 2 * V ^ 2 / (m : ℝ) ^ 2) * (H : ℝ) * r ^ (2 * h) +
        (c ^ 2 * K * c1 * V / (δ * (m : ℝ))) * r ^ (2 * h) * r⁻¹ ^ H := by
  have hmreal : (0 : ℝ) < m := by exact_mod_cast hm
  have hδm : 0 < δ / (m : ℝ) := div_pos hδ hmreal
  have hq : 1 < r⁻¹ := by linarith
  let a : ℝ := (c ^ 2 * c1 ^ 2 * V ^ 2 / (m : ℝ) ^ 2) * r ^ (2 * h)
  let b : ℝ := (c ^ 2 * K * c1 * V / (m : ℝ) ^ 2) * r ^ (2 * h)
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hb : 0 ≤ b := by dsimp [b]; positivity
  have hstep (s : ℕ) (hs : s ∈ Finset.Ico m H) :
      (∫ ω, U s ω ^ 2 ∂μ) ≤ a + b * r⁻¹ ^ s := by
    dsimp [a, b]
    exact integral_sq_late_of_activity_bound hm hc hr hc1 hK hV
      (hU0 s) (hU s hs) (hUi s) (hAi s) (hAsqi s)
      (hmean0 s hs) (hmean s hs) (hsecond s hs)
  have hcard : ((H - m : ℕ) : ℝ) * a ≤ (H : ℝ) * a := by
    apply mul_le_mul_of_nonneg_right _ ha
    exact_mod_cast Nat.sub_le H m
  have hgeom := geom_sum_Ico_le_mul hq hδ hm hgap H
  calc
    (∑ s ∈ Finset.Ico m H, ∫ ω, U s ω ^ 2 ∂μ) ≤
        ∑ s ∈ Finset.Ico m H, (a + b * r⁻¹ ^ s) := by
      apply Finset.sum_le_sum
      intro s hs
      exact hstep s hs
    _ = ((H - m : ℕ) : ℝ) * a + b * ∑ s ∈ Finset.Ico m H, r⁻¹ ^ s := by
      simp only [Finset.sum_add_distrib, Finset.sum_const, Nat.card_Ico,
        nsmul_eq_mul, Finset.mul_sum]
    _ ≤ (H : ℝ) * a + b * (((m : ℝ) / δ) * r⁻¹ ^ H) := by
      exact add_le_add hcard (mul_le_mul_of_nonneg_left hgeom hb)
    _ = (c ^ 2 * c1 ^ 2 * V ^ 2 / (m : ℝ) ^ 2) * (H : ℝ) * r ^ (2 * h) +
        (c ^ 2 * K * c1 * V / (δ * (m : ℝ))) * r ^ (2 * h) * r⁻¹ ^ H := by
      dsimp [a, b]
      field_simp [hδ.ne', ne_of_gt hmreal]
      <;> ring

end Berw
