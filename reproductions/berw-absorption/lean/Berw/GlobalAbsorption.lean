import Berw.ObservationPGF
import Berw.TrajectoryMean
import Berw.Dupper

/-!
# Global absorption bounds for the actual BERW trajectory (R9)

The memory length is `m + 1`, so the source's `m ≥ 2` is `1 ≤ m` here.
No multi-time comparison or packaged product-approximation hypothesis is used.
-/

namespace Berw

open MeasureTheory Set
open scoped BigOperators

local instance optionFinMeasurableSpaceR9 (m : ℕ) :
    MeasurableSpace (Option (Fin m)) := ⊤

local instance windowMeasurableSpaceR9 (m : ℕ) (ι : Type*) :
    MeasurableSpace (Window m ι) := ⊤

/-- The positional weight `V` of all physical entries in a labelled window. -/
noncomputable def windowWeight {m : ℕ} {ι : Type*} (p lam : ℝ)
    (η : Window (m + 1) ι) : ℝ :=
  ∑ j, if (η j).isSome then
    weight p lam (((j.val + 1 : ℕ) : ℝ) / (m + 1)) else 0

/-- A family cannot be empty before its initial parent has had its last
opportunity to be copied. -/
lemma Phi_zero_of_time_lt_lifetime {b : ℝ} (hb : 0 ≤ b) (m n j : ℕ)
    (hnj : n < j) : Phi b m n j 0 = 0 := by
  have hneg : (n : ℤ) - j < 0 := by omega
  have hB : B b m (n : ℤ) ≠ 0 := by
    have h := one_le_B hb m n
    linarith
  rw [Phi_at_zero hb m n j]
  unfold D
  rw [B_neg b m hneg]
  simp [hB]

/-- The lower half of `eq:Dupper` already holds as soon as every renewal
index in the last-`j` sum is positive.  Thus the exact hypothesis is `j ≤ n`,
not `m ≤ n`; this is the early-time bound needed in R9. -/
lemma Dlower_of_lifetime_le_time {p t lam : ℝ} {m n j : ℕ}
    (hp : 0 < p) (hm : 1 ≤ m) (ht : 0 < t)
    (hroot : tiltSum (p / (m : ℝ)) m t = 1)
    (hlam : 0 < lam) (hlamroot : p * (Real.exp lam - 1) = lam)
    (hjm : j ≤ m) (hjn : j ≤ n) :
    DupperLowerConst p * weight p lam ((j : ℝ) / m) *
        (Real.exp (-t / (m : ℝ))) ^ n ≤ D (p / (m : ℝ)) m n j := by
  have hmreal : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hb : 0 ≤ p / (m : ℝ) := div_nonneg hp.le (Nat.cast_nonneg m)
  obtain ⟨hr, hr1, hnorm⟩ := tiltedRenewal_norm_of_root
    (b := p / (m : ℝ)) ht hm hroot
  let r : ℝ := Real.exp (-t / (m : ℝ))
  let S : ℝ := ∑ l ∈ Finset.range j, ((Real.exp (-t / (m : ℝ))) ^ l)⁻¹
  have hD : r ^ n * ((p / (m : ℝ)) * S) ≤ D (p / (m : ℝ)) m n j := by
    dsimp [r, S]
    simpa only [zpow_natCast] using
      (D_lower_of_tilted_lower (b := p / (m : ℝ)) hr m n j (by
        intro l hl
        have hlj : l < j := Finset.mem_range.mp hl
        have hidx : (n : ℤ) - l = ((n - l : ℕ) : ℤ) := by omega
        rw [hidx]
        exact tiltedRenewal_lower_bound hb hr hnorm
          (fun k _hk _hkm ↦ b_le_tiltedMass hb hr hr1 k) (n - l) (by omega)))
  have hSlower : (j : ℝ) ≤ S := by
    dsimp [S]
    exact tilted_inverse_sum_lower ht.le hm j
  have hs0 : 0 ≤ (j : ℝ) / m := div_nonneg (Nat.cast_nonneg j) hmreal.le
  have hs1 : (j : ℝ) / m ≤ 1 :=
    (div_le_one hmreal).2 (by exact_mod_cast hjm)
  have hlbound : lam ≤ 2 / p :=
    lambda_le_two_div_of_root_simple hp hlam hlamroot
  let K : ℝ := Real.exp (2 / p)
  have hKpos : 0 < K := Real.exp_pos _
  have hls : lam * ((j : ℝ) / m) ≤ 2 / p := by
    calc
      lam * ((j : ℝ) / m) ≤ lam * 1 :=
        mul_le_mul_of_nonneg_left hs1 hlam.le
      _ = lam := mul_one lam
      _ ≤ 2 / p := hlbound
  have hwUpper : weight p lam ((j : ℝ) / m) ≤
      p * ((j : ℝ) / m) * K := by
    calc
      weight p lam ((j : ℝ) / m) ≤
          p * ((j : ℝ) / m) * Real.exp (lam * ((j : ℝ) / m)) :=
        weight_le_mul_exp_of_nonneg hp.le hlam.le hs0
      _ ≤ p * ((j : ℝ) / m) * K :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hls)
          (mul_nonneg hp.le hs0)
  have hcoefLower : K⁻¹ * weight p lam ((j : ℝ) / m) ≤
      (p / (m : ℝ)) * S := by
    have hfirst : K⁻¹ * weight p lam ((j : ℝ) / m) ≤
        p * ((j : ℝ) / m) := by
      rw [inv_mul_eq_div]
      exact (div_le_iff₀ hKpos).2 hwUpper
    have hsecond : p * ((j : ℝ) / m) ≤ (p / (m : ℝ)) * S := by
      calc
        p * ((j : ℝ) / m) = (p / (m : ℝ)) * (j : ℝ) := by ring
        _ ≤ (p / (m : ℝ)) * S := mul_le_mul_of_nonneg_left hSlower hb
    exact hfirst.trans hsecond
  change K⁻¹ * weight p lam ((j : ℝ) / m) * r ^ n ≤ _
  calc
    K⁻¹ * weight p lam ((j : ℝ) / m) * r ^ n =
        r ^ n * (K⁻¹ * weight p lam ((j : ℝ) / m)) := by ring
    _ ≤ r ^ n * ((p / (m : ℝ)) * S) :=
      mul_le_mul_of_nonneg_left hcoefLower (by dsimp [r]; positivity)
    _ ≤ D (p / (m : ℝ)) m n j := hD

/-- The explicit positive constant in the first bound of `eq:global`. -/
noncomputable def R9LowerConst (p : ℝ) : ℝ :=
  (1 - p) * DupperLowerConst p

lemma R9LowerConst_pos {p : ℝ} (_hp : 0 < p) (hp1 : p < 1) :
    0 < R9LowerConst p := by
  unfold R9LowerConst
  exact mul_pos (sub_pos.mpr hp1) (DupperLowerConst_pos p)

/-- The empty-family factor is bounded by the required exponential at every
observation time.  If `n < j`, the left side is exactly zero; otherwise the
strengthened lower mean estimate applies. -/
lemma Phi_zero_le_exp_R9 {p t lam : ℝ} {m n j : ℕ}
    (hp : 0 < p) (hp1 : p < 1) (hm : 1 ≤ m)
    (ht : 0 < t) (hroot : tiltSum (p / (m : ℝ)) m t = 1)
    (hlam : 0 < lam) (hlamroot : p * (Real.exp lam - 1) = lam)
    (hjm : j ≤ m) :
    Phi (p / (m : ℝ)) m n j 0 ≤
      Real.exp (-(R9LowerConst p * weight p lam ((j : ℝ) / m) *
        (Real.exp (-t / (m : ℝ))) ^ n)) := by
  have hmpos : 0 < m := by omega
  have hb : 0 ≤ p / (m : ℝ) := div_nonneg hp.le (Nat.cast_nonneg m)
  have hs0 : 0 ≤ (j : ℝ) / m := by positivity
  have hw0 : 0 ≤ weight p lam ((j : ℝ) / m) := by
    exact (mul_nonneg hp.le hs0).trans
      (mul_le_weight_of_nonneg hp.le hlam.le hs0)
  have hr0 : 0 ≤ (Real.exp (-t / (m : ℝ))) ^ n := by positivity
  by_cases hjn : j ≤ n
  · have hD := Dlower_of_lifetime_le_time hp hm ht hroot hlam hlamroot hjm hjn
    have hBpos : 0 < B (p / (m : ℝ)) m (n : ℤ) := by
      have h := one_le_B hb m n
      linarith
    have hBupper := B_le_inv_one_sub_prob hp hp1 m hmpos n
    have hBp : (1 - p) * B (p / (m : ℝ)) m (n : ℤ) ≤ 1 := by
      calc
        (1 - p) * B (p / (m : ℝ)) m (n : ℤ) ≤ (1 - p) * (1 - p)⁻¹ :=
          mul_le_mul_of_nonneg_left hBupper (sub_nonneg.mpr hp1.le)
        _ = 1 := by field_simp [ne_of_gt (sub_pos.mpr hp1)]
    have hDB : R9LowerConst p * weight p lam ((j : ℝ) / m) *
        (Real.exp (-t / (m : ℝ))) ^ n * B (p / (m : ℝ)) m (n : ℤ) ≤
          D (p / (m : ℝ)) m n j := by
      have hfactor0 : 0 ≤ DupperLowerConst p * weight p lam ((j : ℝ) / m) *
          (Real.exp (-t / (m : ℝ))) ^ n :=
        mul_nonneg (mul_nonneg (DupperLowerConst_pos p).le hw0) hr0
      calc
        R9LowerConst p * weight p lam ((j : ℝ) / m) *
            (Real.exp (-t / (m : ℝ))) ^ n * B (p / (m : ℝ)) m (n : ℤ) =
            (DupperLowerConst p * weight p lam ((j : ℝ) / m) *
              (Real.exp (-t / (m : ℝ))) ^ n) *
                ((1 - p) * B (p / (m : ℝ)) m (n : ℤ)) := by
                  simp only [R9LowerConst]
                  ring
        _ ≤ (DupperLowerConst p * weight p lam ((j : ℝ) / m) *
            (Real.exp (-t / (m : ℝ))) ^ n) * 1 :=
          mul_le_mul_of_nonneg_left hBp hfactor0
        _ = DupperLowerConst p * weight p lam ((j : ℝ) / m) *
            (Real.exp (-t / (m : ℝ))) ^ n := by ring
        _ ≤ D (p / (m : ℝ)) m n j := hD
    rw [Phi_at_zero hb m n j]
    calc
      1 - D (p / (m : ℝ)) m n j / B (p / (m : ℝ)) m (n : ℤ) ≤
          1 - (R9LowerConst p * weight p lam ((j : ℝ) / m) *
            (Real.exp (-t / (m : ℝ))) ^ n) := by
        apply sub_le_sub_left
        exact (le_div_iff₀ hBpos).2 hDB
      _ ≤ Real.exp (-(R9LowerConst p * weight p lam ((j : ℝ) / m) *
          (Real.exp (-t / (m : ℝ))) ^ n)) := Real.one_sub_le_exp_neg _
  · rw [Phi_zero_of_time_lt_lifetime hb m n j (by omega)]
    positivity

/-- The independent-family zero PGF is dominated by `exp (-c V r^n)`. -/
lemma remainingProduct_zero_le_exp_R9 {p t lam : ℝ} {m n : ℕ} {ι : Type*}
    (hp : 0 < p) (hp1 : p < 1)
    (ht : 0 < t) (hroot : tiltSum (p / ((m + 1 : ℕ) : ℝ)) (m + 1) t = 1)
    (hlam : 0 < lam) (hlamroot : p * (Real.exp lam - 1) = lam)
    (η : Window (m + 1) ι) :
    remainingProduct (p / ((m + 1 : ℕ) : ℝ)) n 0 η ≤
      Real.exp (-(R9LowerConst p * windowWeight p lam η *
        (Real.exp (-t / ((m + 1 : ℕ) : ℝ))) ^ n)) := by
  classical
  have hb : 0 ≤ p / ((m + 1 : ℕ) : ℝ) := by positivity
  calc
    remainingProduct (p / ((m + 1 : ℕ) : ℝ)) n 0 η ≤
        ∏ j : Fin (m + 1), Real.exp (-(if (η j).isSome then
          R9LowerConst p * weight p lam (((j.val + 1 : ℕ) : ℝ) / (m + 1)) *
            (Real.exp (-t / ((m + 1 : ℕ) : ℝ))) ^ n else 0)) := by
      unfold remainingProduct
      apply Finset.prod_le_prod
      · intro j _hj
        by_cases h : (η j).isSome
        · simp only [h, ↓reduceIte]
          exact (Phi_mem_Icc hb (Nat.succ_pos m) n (j.val + 1)
            (by norm_num) (by norm_num)).1
        · simp [h]
      · intro j _hj
        by_cases h : (η j).isSome
        · simp only [h, ↓reduceIte]
          simpa only [Nat.cast_add, Nat.cast_one] using
            (Phi_zero_le_exp_R9 (m := m + 1) (n := n) (j := j.val + 1)
              hp hp1 (by omega) ht hroot hlam hlamroot
              (by omega : j.val + 1 ≤ m + 1))
        · simp [h]
    _ = Real.exp (∑ j : Fin (m + 1), -(if (η j).isSome then
          R9LowerConst p * weight p lam (((j.val + 1 : ℕ) : ℝ) / (m + 1)) *
            (Real.exp (-t / ((m + 1 : ℕ) : ℝ))) ^ n else 0)) := by
      rw [Real.exp_sum]
    _ = Real.exp (-(R9LowerConst p * windowWeight p lam η *
        (Real.exp (-t / ((m + 1 : ℕ) : ℝ))) ^ n)) := by
      congr 1
      simp only [← Finset.sum_neg_distrib, windowWeight,
        Finset.mul_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro j _hj
      by_cases h : (η j).isSome <;> simp [h]

/-- `0 ^ A_n` is the indicator of absorption by time `n`. -/
lemma integral_zero_pow_occupancy {m : ℕ} {ι : Type*} [Fintype ι]
    [DecidableEq ι] (η : Window (m + 1) ι) (b : NNReal)
    (hb : ((m + 1 : ℕ) : NNReal) * b ≤ 1) (n : ℕ) :
    (∫ ξ, (0 : ℝ) ^ occupancy ξ ∂(trajectory η b hb n).toMeasure) =
      (trajectory η b hb n).toMeasure.real {ξ | occupancy ξ = 0} := by
  classical
  let μ := (trajectory η b hb n).toMeasure
  let S : Set (Window (m + 1) ι) := {ξ | occupancy ξ = 0}
  have hS : MeasurableSet S := MeasurableSet.of_discrete
  have hpoint (ξ : Window (m + 1) ι) :
      (0 : ℝ) ^ occupancy ξ = S.indicator (fun _ => (1 : ℝ)) ξ := by
    by_cases h : occupancy ξ = 0 <;> simp [S, h]
  calc
    (∫ ξ, (0 : ℝ) ^ occupancy ξ ∂μ) =
        ∫ ξ, S.indicator (fun _ => (1 : ℝ)) ξ ∂μ := by
      exact integral_congr_ae (Filter.Eventually.of_forall hpoint)
    _ = μ.real S := by simpa using integral_indicator_one (μ := μ) hS

/-- Markov's inequality in the exact indicator form needed for the second
bound in `eq:global`. -/
lemma survival_real_le_integral_occupancy {m : ℕ} {ι : Type*} [Fintype ι]
    [DecidableEq ι] (η : Window (m + 1) ι) (b : NNReal)
    (hb : ((m + 1 : ℕ) : NNReal) * b ≤ 1) (n : ℕ) :
    (trajectory η b hb n).toMeasure.real {ξ | 0 < occupancy ξ} ≤
      ∫ ξ, (occupancy ξ : ℝ) ∂(trajectory η b hb n).toMeasure := by
  classical
  let μ := (trajectory η b hb n).toMeasure
  let S : Set (Window (m + 1) ι) := {ξ | 0 < occupancy ξ}
  have hS : MeasurableSet S := by
    exact measurableSet_lt measurable_const (measurable_of_finite _)
  have hpoint (ξ : Window (m + 1) ι) :
      S.indicator (fun _ => (1 : ℝ)) ξ ≤ (occupancy ξ : ℝ) := by
    by_cases h : 0 < occupancy ξ
    · simp only [S, Set.mem_ofPred_eq, h, Set.indicator_of_mem]
      exact_mod_cast h
    · simp [S, h]
  calc
    μ.real S = ∫ ξ, S.indicator (fun _ => (1 : ℝ)) ξ ∂μ := by
      symm
      simpa using integral_indicator_one (μ := μ) hS
    _ ≤ ∫ ξ, (occupancy ξ : ℝ) ∂μ := by
      exact integral_mono_ae .of_finite .of_finite
        (Filter.Eventually.of_forall hpoint)

/-- The upper `eq:Dupper` bound summed over the actual initial entries. -/
lemma remainingMean_le_R9 {p t lam : ℝ} {m n : ℕ} {ι : Type*}
    (hp : 0 < p) (hp1 : p < 1) (hm : 1 ≤ m)
    (ht : 0 < t) (hroot : tiltSum (p / ((m + 1 : ℕ) : ℝ)) (m + 1) t = 1)
    (hlam : 0 < lam) (hlamroot : p * (Real.exp lam - 1) = lam)
    (hmn : m + 1 ≤ n) (η : Window (m + 1) ι) :
    remainingMean (p / ((m + 1 : ℕ) : ℝ)) n η ≤
      DupperUpperConst p * windowWeight p lam η *
        (Real.exp (-t / ((m + 1 : ℕ) : ℝ))) ^ n := by
  classical
  calc
    remainingMean (p / ((m + 1 : ℕ) : ℝ)) n η ≤
        ∑ j : Fin (m + 1), if (η j).isSome then
          DupperUpperConst p * weight p lam (((j.val + 1 : ℕ) : ℝ) / (m + 1)) *
            (Real.exp (-t / ((m + 1 : ℕ) : ℝ))) ^ n else 0 := by
      unfold remainingMean
      apply Finset.sum_le_sum
      intro j _hj
      by_cases h : (η j).isSome
      · simp only [h, ↓reduceIte]
        simpa only [Nat.cast_add, Nat.cast_one] using
          (Dupper_explicit (m := m + 1) (n := n) (j := j.val + 1)
            hp hp1 (by omega) ht hroot hlam hlamroot (by omega) (by omega) hmn).2
      · simp [h]
    _ = DupperUpperConst p * windowWeight p lam η *
        (Real.exp (-t / ((m + 1 : ℕ) : ℝ))) ^ n := by
      simp only [windowWeight, Finset.mul_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro j _hj
      by_cases h : (η j).isSome <;> simp [h]

/-- R9's first probability bound for the actual finite BERW trajectory.
The parameter identity `hbc` is discharged in the source-normalized theorem
below; it is not a product-approximation or independence assumption. -/
theorem R9_absorption_bound_of_birthParam {p t lam : ℝ} {m n : ℕ}
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hp : 0 < p) (hp1 : p < 1)
    (ht : 0 < t) (hroot : tiltSum (p / ((m + 1 : ℕ) : ℝ)) (m + 1) t = 1)
    (hlam : 0 < lam) (hlamroot : p * (Real.exp lam - 1) = lam)
    (η : Window (m + 1) ι) (b : NNReal)
    (hb : ((m + 1 : ℕ) : NNReal) * b ≤ 1)
    (hbc : (b : ℝ) = p / ((m + 1 : ℕ) : ℝ)) :
    (trajectory η b hb n).toMeasure.real {ξ | occupancy ξ = 0} ≤
      Real.exp (-(R9LowerConst p * windowWeight p lam η *
        (Real.exp (-t / ((m + 1 : ℕ) : ℝ))) ^ n)) := by
  rw [← integral_zero_pow_occupancy η b hb n]
  have hcomp := (trajectory_pgf_comparison η b hb n (z := 0)
    (by norm_num) (by norm_num)).1
  rw [hbc] at hcomp
  exact (by linarith : (∫ ξ, (0 : ℝ) ^ occupancy ξ
      ∂(trajectory η b hb n).toMeasure) ≤
        remainingProduct (p / ((m + 1 : ℕ) : ℝ)) n 0 η).trans
    (remainingProduct_zero_le_exp_R9 hp hp1 ht hroot hlam hlamroot η)

/-- R9's second probability bound for the actual finite BERW trajectory. -/
theorem R9_survival_bound_of_birthParam {p t lam : ℝ} {m n : ℕ}
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hp : 0 < p) (hp1 : p < 1) (hm : 1 ≤ m)
    (ht : 0 < t) (hroot : tiltSum (p / ((m + 1 : ℕ) : ℝ)) (m + 1) t = 1)
    (hlam : 0 < lam) (hlamroot : p * (Real.exp lam - 1) = lam)
    (hmn : m + 1 ≤ n) (η : Window (m + 1) ι) (b : NNReal)
    (hb : ((m + 1 : ℕ) : NNReal) * b ≤ 1)
    (hbc : (b : ℝ) = p / ((m + 1 : ℕ) : ℝ)) :
    (trajectory η b hb n).toMeasure.real {ξ | 0 < occupancy ξ} ≤
      DupperUpperConst p * windowWeight p lam η *
        (Real.exp (-t / ((m + 1 : ℕ) : ℝ))) ^ n := by
  calc
    (trajectory η b hb n).toMeasure.real {ξ | 0 < occupancy ξ} ≤
        ∫ ξ, (occupancy ξ : ℝ) ∂(trajectory η b hb n).toMeasure :=
      survival_real_le_integral_occupancy η b hb n
    _ = remainingMean (b : ℝ) n η := trajectory_mean η b hb n
    _ = remainingMean (p / ((m + 1 : ℕ) : ℝ)) n η := by rw [hbc]
    _ ≤ DupperUpperConst p * windowWeight p lam η *
        (Real.exp (-t / ((m + 1 : ℕ) : ℝ))) ^ n :=
      remainingMean_le_R9 hp hp1 hm ht hroot hlam hlamroot hmn η

/-- **R9, first bound (`eq:global`), in the manuscript's normalization.**
For every deterministic labelled initial window and every `n`, the mass of
paths absorbed by time `n` is at most `exp (-c V r^n)`. -/
theorem R9_absorption_bound {p : NNReal} {t lam : ℝ} {m n : ℕ}
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hp₀ : 0 < p) (hp₁ : p < 1)
    (ht : 0 < t) (hroot : tiltSum ((p : ℝ) / ((m + 1 : ℕ) : ℝ)) (m + 1) t = 1)
    (hlam : 0 < lam) (hlamroot : (p : ℝ) * (Real.exp lam - 1) = lam)
    (η : Window (m + 1) ι) :
    (trajectory η (p / ((m + 1 : ℕ) : NNReal))
      (birthParam_mul_le p hp₁.le) n).toMeasure.real {ξ | occupancy ξ = 0} ≤
        Real.exp (-(R9LowerConst (p : ℝ) * windowWeight (p : ℝ) lam η *
          (Real.exp (-t / ((m + 1 : ℕ) : ℝ))) ^ n)) := by
  have hp₀R : (0 : ℝ) < p := by exact_mod_cast hp₀
  have hp₁R : (p : ℝ) < 1 := by exact_mod_cast hp₁
  exact R9_absorption_bound_of_birthParam hp₀R hp₁R ht hroot hlam hlamroot
    η (p / ((m + 1 : ℕ) : NNReal)) (birthParam_mul_le p hp₁.le) (by simp)

/-- **R9, second bound (`eq:global`), in the manuscript's normalization.**
For memory length at least two (`1 ≤ m` in this zero-based presentation) and
`m + 1 ≤ n`, the survival mass is at most `C V r^n`. -/
theorem R9_survival_bound {p : NNReal} {t lam : ℝ} {m n : ℕ}
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hp₀ : 0 < p) (hp₁ : p < 1) (hm : 1 ≤ m)
    (ht : 0 < t) (hroot : tiltSum ((p : ℝ) / ((m + 1 : ℕ) : ℝ)) (m + 1) t = 1)
    (hlam : 0 < lam) (hlamroot : (p : ℝ) * (Real.exp lam - 1) = lam)
    (hmn : m + 1 ≤ n) (η : Window (m + 1) ι) :
    (trajectory η (p / ((m + 1 : ℕ) : NNReal))
      (birthParam_mul_le p hp₁.le) n).toMeasure.real {ξ | 0 < occupancy ξ} ≤
        DupperUpperConst (p : ℝ) * windowWeight (p : ℝ) lam η *
          (Real.exp (-t / ((m + 1 : ℕ) : ℝ))) ^ n := by
  have hp₀R : (0 : ℝ) < p := by exact_mod_cast hp₀
  have hp₁R : (p : ℝ) < 1 := by exact_mod_cast hp₁
  exact R9_survival_bound_of_birthParam hp₀R hp₁R hm ht hroot hlam hlamroot
    hmn η (p / ((m + 1 : ℕ) : NNReal)) (birthParam_mul_le p hp₁.le) (by simp)

end Berw
