import Berw.TrajectoryMean

/-!
# R6 for the actual BERW trajectory

The independent comparison families have rational (not polynomial) PGFs.
We clear their common affine denominator and apply the checked polynomial
second-derivative comparison to the resulting exact polynomial inequality.
-/

namespace Berw

open MeasureTheory Set
open scoped BigOperators

local instance windowMeasurableSpaceSecond (m : ℕ) (ι : Type*) :
    MeasurableSpace (Window m ι) := ⊤

/-- Numerator of `Phi` after multiplying by its common denominator. -/
noncomputable def familyNumerator (b : ℝ) (m n j : ℕ) : Polynomial ℝ :=
  Polynomial.C (B b m n - D b m n j) +
    Polynomial.C (D b m n j - (B b m n - 1)) * Polynomial.X

/-- The common denominator `B_n - (B_n - 1) z`. -/
noncomputable def familyDenominator (b : ℝ) (m n : ℕ) : Polynomial ℝ :=
  Polynomial.C (B b m n) + Polynomial.C (1 - B b m n) * Polynomial.X

/-- Product of numerators over the active physical entries. -/
noncomputable def remainingNumerator {m : ℕ} {ι : Type*} (b : ℝ) (n : ℕ)
    (η : Window (m + 1) ι) : Polynomial ℝ :=
  ∏ j, if (η j).isSome then familyNumerator b (m + 1) n (j.val + 1) else 1

lemma familyNumerator_eval (b : ℝ) (m n j : ℕ) (z : ℝ) :
    (familyNumerator b m n j).eval z =
      B b m n - D b m n j + (D b m n j - (B b m n - 1)) * z := by
  simp [familyNumerator]

lemma familyDenominator_eval (b : ℝ) (m n : ℕ) (z : ℝ) :
    (familyDenominator b m n).eval z = B b m n + (1 - B b m n) * z := by
  simp [familyDenominator]

lemma familyDenominator_eval_eq_H (b : ℝ) (m n : ℕ) (z : ℝ) :
    (familyDenominator b m n).eval z = H b m n z := by
  rw [familyDenominator_eval]
  unfold H
  ring

lemma familyNumerator_eval_one (b : ℝ) (m n j : ℕ) :
    (familyNumerator b m n j).eval 1 = 1 := by
  rw [familyNumerator_eval]
  ring

lemma familyDenominator_eval_one (b : ℝ) (m n : ℕ) :
    (familyDenominator b m n).eval 1 = 1 := by
  rw [familyDenominator_eval]
  ring

lemma familyNumerator_derivative_eval_one (b : ℝ) (m n j : ℕ) :
    (familyNumerator b m n j).derivative.eval 1 =
      D b m n j - (B b m n - 1) := by
  simp [familyNumerator, Polynomial.derivative_add]

lemma familyDenominator_derivative_eval_one (b : ℝ) (m n : ℕ) :
    (familyDenominator b m n).derivative.eval 1 = 1 - B b m n := by
  simp [familyDenominator, Polynomial.derivative_add]

lemma familyNumerator_second_derivative_eval_one (b : ℝ) (m n j : ℕ) :
    (familyNumerator b m n j).derivative.derivative.eval 1 = 0 := by
  simp [familyNumerator, Polynomial.derivative_add]

lemma Phi_eq_familyNumerator_div {b : ℝ} (hb : 0 ≤ b) (m n j : ℕ)
    {z : ℝ} (hz₀ : 0 ≤ z) (hz₁ : z ≤ 1) :
    Phi b m n j z = (familyNumerator b m n j).eval z /
      (familyDenominator b m n).eval z := by
  have hd : (familyDenominator b m n).eval z ≠ 0 := by
    rw [familyDenominator_eval_eq_H]
    exact H_ne_zero hb m n hz₀ hz₁
  rw [eq_div_iff hd]
  unfold Phi
  rw [show 1 + (1 - z) * (B b m n - 1) = (familyDenominator b m n).eval z by
    rw [familyDenominator_eval]
    ring]
  field_simp [hd]
  rw [familyNumerator_eval, familyDenominator_eval]
  ring

lemma prod_active_const {m : ℕ} {ι : Type*} (η : Window (m + 1) ι) (x : ℝ) :
    (∏ j, if (η j).isSome then x else 1) = x ^ occupancy η := by
  classical
  unfold occupancy
  rw [← Finset.prod_pow_eq_pow_sum Finset.univ
    (fun j => if (η j).isSome then 1 else 0) x]
  apply Finset.prod_congr rfl
  intro j _hj
  by_cases h : (η j).isSome <;> simp [h]

lemma remainingProduct_eq_numerator_div {m : ℕ} {ι : Type*} {b : ℝ}
    (hb : 0 ≤ b) (n : ℕ) {z : ℝ} (hz₀ : 0 ≤ z) (hz₁ : z ≤ 1)
    (η : Window (m + 1) ι) :
    remainingProduct b n z η = (remainingNumerator b n η).eval z /
      (familyDenominator b (m + 1) n).eval z ^ occupancy η := by
  classical
  unfold remainingProduct remainingNumerator
  rw [Polynomial.eval_prod,
    ← prod_active_const η ((familyDenominator b (m + 1) n).eval z),
    ← Finset.prod_div_distrib]
  apply Finset.prod_congr rfl
  intro j _hj
  by_cases h : (η j).isSome
  · simp only [h, ↓reduceIte]
    rw [Phi_eq_familyNumerator_div hb (m + 1) n (j.val + 1) hz₀ hz₁]
  · simp [h]

lemma remainingNumerator_eval_one {m : ℕ} {ι : Type*} (b : ℝ) (n : ℕ)
    (η : Window (m + 1) ι) : (remainingNumerator b n η).eval 1 = 1 := by
  classical
  unfold remainingNumerator
  rw [Polynomial.eval_prod]
  apply Finset.prod_eq_one
  intro j _hj
  by_cases h : (η j).isSome
  · simp [h, familyNumerator_eval_one]
  · simp [h]

lemma sum_active_familyNumerator_derivative {m : ℕ} {ι : Type*} (b : ℝ)
    (n : ℕ) (η : Window (m + 1) ι) :
    (∑ j, if (η j).isSome then
        D b (m + 1) n (j.val + 1) - (B b (m + 1) n - 1) else 0) =
      remainingMean b n η + (occupancy η : ℝ) * (1 - B b (m + 1) n) := by
  classical
  have hk : (∑ j, if (η j).isSome then 1 - B b (m + 1) n else 0) =
      (occupancy η : ℝ) * (1 - B b (m + 1) n) := by
    unfold occupancy
    simp only [Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero,
      Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _hj
    by_cases h : (η j).isSome <;> simp [h]
  rw [← hk]
  unfold remainingMean
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _hj
  by_cases h : (η j).isSome <;> simp [h] <;> ring

lemma remainingNumerator_derivative_eval_one {m : ℕ} {ι : Type*} (b : ℝ)
    (n : ℕ) (η : Window (m + 1) ι) :
    (remainingNumerator b n η).derivative.eval 1 =
      remainingMean b n η + (occupancy η : ℝ) * (1 - B b (m + 1) n) := by
  classical
  rw [← sum_active_familyNumerator_derivative]
  exact polynomial_deriv_prod_one Finset.univ
    (fun j => if (η j).isSome then familyNumerator b (m + 1) n (j.val + 1) else 1)
    (fun j => if (η j).isSome then
      D b (m + 1) n (j.val + 1) - (B b (m + 1) n - 1) else 0)
    (by intro j _hj; by_cases h : (η j).isSome <;>
      simp [h, familyNumerator_eval_one])
    (by intro j _hj; by_cases h : (η j).isSome <;>
      simp [h, familyNumerator_derivative_eval_one])

lemma remainingNumerator_second_derivative_eval_one {m : ℕ} {ι : Type*}
    (b : ℝ) (n : ℕ) (η : Window (m + 1) ι) :
    (remainingNumerator b n η).derivative.derivative.eval 1 =
      (∑ j, if (η j).isSome then
        D b (m + 1) n (j.val + 1) - (B b (m + 1) n - 1) else 0) ^ 2 -
      ∑ j, if (η j).isSome then
        (D b (m + 1) n (j.val + 1) - (B b (m + 1) n - 1)) ^ 2 else 0 := by
  classical
  have h := polynomial_second_deriv_prod_one Finset.univ
    (fun j => if (η j).isSome then familyNumerator b (m + 1) n (j.val + 1) else 1)
    (fun j => if (η j).isSome then
      D b (m + 1) n (j.val + 1) - (B b (m + 1) n - 1) else 0)
    (fun _j => 0)
    (by intro j _hj; by_cases h : (η j).isSome <;>
      simp [h, familyNumerator_eval_one])
    (by intro j _hj; by_cases h : (η j).isSome <;>
      simp [h, familyNumerator_derivative_eval_one])
    (by intro j _hj; by_cases h : (η j).isSome <;>
      simp [h, familyNumerator_second_derivative_eval_one])
  simpa [remainingNumerator, ite_pow] using h

lemma familyDenominator_pow_derivative_eval_one (b : ℝ) (m n k : ℕ) :
    ((familyDenominator b m n) ^ k).derivative.eval 1 =
      (k : ℝ) * (1 - B b m n) := by
  simp [Polynomial.derivative_pow, familyDenominator_derivative_eval_one,
    familyDenominator_eval_one]

lemma familyDenominator_pow_second_derivative_eval_one (b : ℝ) (m n k : ℕ) :
    ((familyDenominator b m n) ^ k).derivative.derivative.eval 1 =
      (k : ℝ) * ((k : ℝ) - 1) * (1 - B b m n) ^ 2 := by
  cases k with
  | zero => simp
  | succ k =>
      simp [Polynomial.derivative_pow, Polynomial.derivative_mul,
        familyDenominator_derivative_eval_one, familyDenominator_eval_one,
        Polynomial.derivative_add, familyDenominator]
      ring

lemma D_nonneg_of_mono {b : ℝ} (hb : 0 ≤ b) {m : ℕ} (hm : 0 < m) (n j : ℕ) :
    0 ≤ D b m n j := by
  unfold D
  by_cases hn : 0 ≤ (n : ℤ) - j
  · exact sub_nonneg.mpr (B_int_mono hb hm (by omega))
  · rw [B_neg b m (n := (n : ℤ) - j) (by omega)]
    have h := one_le_B hb m n
    linarith

lemma remainingMean_nonneg {m : ℕ} {ι : Type*} {b : ℝ} (hb : 0 ≤ b)
    (n : ℕ) (η : Window (m + 1) ι) : 0 ≤ remainingMean b n η := by
  classical
  unfold remainingMean
  apply Finset.sum_nonneg
  intro j _hj
  by_cases h : (η j).isSome
  · simp only [h, ↓reduceIte]
    exact D_nonneg_of_mono hb (Nat.succ_pos m) n (j.val + 1)
  · simp [h]

lemma sum_active_familyNumerator_sq {m : ℕ} {ι : Type*} (b : ℝ)
    (n : ℕ) (η : Window (m + 1) ι) :
    (∑ j, if (η j).isSome then
        (D b (m + 1) n (j.val + 1) - (B b (m + 1) n - 1)) ^ 2 else 0) =
      (∑ j, if (η j).isSome then D b (m + 1) n (j.val + 1) ^ 2 else 0) -
        2 * (B b (m + 1) n - 1) * remainingMean b n η +
          (occupancy η : ℝ) * (B b (m + 1) n - 1) ^ 2 := by
  classical
  have hk : (∑ j, if (η j).isSome then (B b (m + 1) n - 1) ^ 2 else 0) =
      (occupancy η : ℝ) * (B b (m + 1) n - 1) ^ 2 := by
    unfold occupancy
    simp only [Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero,
      Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _hj
    by_cases h : (η j).isSome <;> simp [h]
  unfold remainingMean
  rw [Finset.mul_sum, ← hk, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _hj
  by_cases h : (η j).isSome <;> simp [h] <;> ring

/-- R6 for the actual BERW trajectory.  The independent-family comparison is
proved by `trajectory_pgf_comparison`, and the equal first derivatives by
`trajectory_mean`.  `C` is any verified upper bound for `B_N - 1`; the
subcritical choice `B_∞ - 1` gives the manuscript's displayed bound. -/
lemma trajectory_second_moment_bound {m : ℕ} {ι : Type*} [Fintype ι]
    [DecidableEq ι] (η : Window (m + 1) ι) (b : NNReal)
    (hb : ((m + 1 : ℕ) : NNReal) * b ≤ 1) (N : ℕ) (C : ℝ)
    (hC : B (b : ℝ) (m + 1) N - 1 ≤ C) :
    (countingPGF (trajectory η b hb N) occupancy).derivative.derivative.eval 1 +
        (countingPGF (trajectory η b hb N) occupancy).derivative.eval 1 ≤
      (remainingMean (b : ℝ) N η) ^ 2 +
        (2 * C + 1) * remainingMean (b : ℝ) N η := by
  classical
  let Q := countingPGF (trajectory η b hb N) occupancy
  let S := (familyDenominator (b : ℝ) (m + 1) N) ^ occupancy η
  let P := remainingNumerator (b : ℝ) N η
  have hbR : 0 ≤ (b : ℝ) := b.property
  have hQ1 : Q.eval 1 = 1 := by
    exact eval_countingPGF_one _ _
  have hQder : Q.derivative.eval 1 = remainingMean (b : ℝ) N η := by
    dsimp [Q]
    rw [derivative_countingPGF_one]
    exact trajectory_mean η b hb N
  have hS1 : S.eval 1 = 1 := by
    simp [S, familyDenominator_eval_one]
  have hSder : S.derivative.eval 1 =
      (occupancy η : ℝ) * (1 - B (b : ℝ) (m + 1) N) := by
    exact familyDenominator_pow_derivative_eval_one (b : ℝ) (m + 1) N (occupancy η)
  have hSsecond : S.derivative.derivative.eval 1 =
      (occupancy η : ℝ) * ((occupancy η : ℝ) - 1) *
        (1 - B (b : ℝ) (m + 1) N) ^ 2 := by
    exact familyDenominator_pow_second_derivative_eval_one
      (b : ℝ) (m + 1) N (occupancy η)
  have hP1 : P.eval 1 = 1 := remainingNumerator_eval_one (b : ℝ) N η
  have hPder : P.derivative.eval 1 =
      remainingMean (b : ℝ) N η +
        (occupancy η : ℝ) * (1 - B (b : ℝ) (m + 1) N) := by
    exact remainingNumerator_derivative_eval_one (b : ℝ) N η
  have hcleared : ∀ z ∈ Icc (0 : ℝ) 1, (Q * S).eval z ≤ P.eval z := by
    intro z hz
    have hd1 : 1 ≤ (familyDenominator (b : ℝ) (m + 1) N).eval z := by
      rw [familyDenominator_eval_eq_H]
      exact one_le_H hbR (m + 1) N hz.1 hz.2
    have hden : 0 < (familyDenominator (b : ℝ) (m + 1) N).eval z ^ occupancy η :=
      pow_pos (by linarith) _
    have hcomp := trajectory_pgf_comparison η b hb N hz.1 hz.2
    have hQR : Q.eval z ≤ P.eval z /
        (familyDenominator (b : ℝ) (m + 1) N).eval z ^ occupancy η := by
      change (countingPGF (trajectory η b hb N) occupancy).eval z ≤ _
      rw [eval_countingPGF,
        ← remainingProduct_eq_numerator_div hbR N hz.1 hz.2 η]
      linarith [hcomp.1]
    simp only [Polynomial.eval_mul, S, Polynomial.eval_pow]
    exact (le_div_iff₀ hden).1 hQR
  have hvalue : (Q * S).eval 1 = P.eval 1 := by
    rw [Polynomial.eval_mul, hQ1, hS1, hP1]
    norm_num
  have hfirst : (Q * S).derivative.eval 1 = P.derivative.eval 1 := by
    simp only [Polynomial.derivative_mul, Polynomial.eval_add, Polynomial.eval_mul,
      hQ1, hS1, hQder, hSder, hPder]
    ring
  have hcompare := polynomial_second_deriv_le_of_eval_le (Q * S) P
    hcleared hvalue hfirst
  rw [polynomial_second_deriv_mul_one, hQ1, hS1, hQder, hSder, hSsecond,
    remainingNumerator_second_derivative_eval_one,
    sum_active_familyNumerator_derivative,
    sum_active_familyNumerator_sq] at hcompare
  have hDsq : 0 ≤ ∑ j, if (η j).isSome then
      D (b : ℝ) (m + 1) N (j.val + 1) ^ 2 else 0 := by
    apply Finset.sum_nonneg
    intro j _hj
    split_ifs <;> positivity
  have hf : 0 ≤ remainingMean (b : ℝ) N η := remainingMean_nonneg hbR N η
  have hCf : (B (b : ℝ) (m + 1) N - 1) * remainingMean (b : ℝ) N η ≤
      C * remainingMean (b : ℝ) N η := mul_le_mul_of_nonneg_right hC hf
  change Q.derivative.derivative.eval 1 + Q.derivative.eval 1 ≤ _
  rw [hQder]
  nlinarith [hDsq, hCf]

/-- R6 stated directly as an ordinary second-moment estimate. -/
lemma trajectory_second_moment_expectation_bound {m : ℕ} {ι : Type*} [Fintype ι]
    [DecidableEq ι] (η : Window (m + 1) ι) (b : NNReal)
    (hb : ((m + 1 : ℕ) : NNReal) * b ≤ 1) (N : ℕ) (C : ℝ)
    (hC : B (b : ℝ) (m + 1) N - 1 ≤ C) :
    (∫ ξ, (occupancy ξ : ℝ) ^ 2 ∂(trajectory η b hb N).toMeasure) ≤
      (remainingMean (b : ℝ) N η) ^ 2 +
        (2 * C + 1) * remainingMean (b : ℝ) N η := by
  rw [← moments_countingPGF_one]
  exact trajectory_second_moment_bound η b hb N C hC

/-- Manuscript equation (3.7), with the source normalization `b = p / (m+1)`
and `B_∞ = (1-p)⁻¹`.  Here `m+1` is the positive memory length. -/
lemma trajectory_second_moment_subcritical {m : ℕ} {ι : Type*} [Fintype ι]
    [DecidableEq ι] {p : NNReal} (hp₀ : 0 < p) (hp₁ : p < 1)
    (η : Window (m + 1) ι) (N : ℕ) :
    let b : NNReal := p / ((m + 1 : ℕ) : NNReal)
    let hb := birthParam_mul_le p hp₁.le (m := m)
    (∫ ξ, (occupancy ξ : ℝ) ^ 2 ∂(trajectory η b hb N).toMeasure) ≤
      (∫ ξ, (occupancy ξ : ℝ) ∂(trajectory η b hb N).toMeasure) ^ 2 +
        (2 * (1 - (p : ℝ))⁻¹ - 1) *
          ∫ ξ, (occupancy ξ : ℝ) ∂(trajectory η b hb N).toMeasure := by
  let b : NNReal := p / ((m + 1 : ℕ) : NNReal)
  let hb := birthParam_mul_le p hp₁.le (m := m)
  have hp₀R : (0 : ℝ) < p := by exact_mod_cast hp₀
  have hp₁R : (p : ℝ) < 1 := by exact_mod_cast hp₁
  have hB := B_le_inv_one_sub_prob hp₀R hp₁R (m + 1) (Nat.succ_pos m) N
  have hbc : (b : ℝ) = (p : ℝ) / ((m + 1 : ℕ) : ℝ) := by
    simp [b]
  have hC : B (b : ℝ) (m + 1) N - 1 ≤ (1 - (p : ℝ))⁻¹ - 1 := by
    rw [hbc]
    exact sub_le_sub_right hB 1
  have h := trajectory_second_moment_expectation_bound η b hb N
    ((1 - (p : ℝ))⁻¹ - 1) hC
  rw [← trajectory_mean η b hb N] at h
  change (∫ ξ, (occupancy ξ : ℝ) ^ 2 ∂(trajectory η b hb N).toMeasure) ≤ _
  convert h using 1 <;> ring

end Berw
