import Berw.ObservationPGF

/-! Polynomial generating functions of finite PMF counting variables. -/

namespace Berw

open MeasureTheory
open scoped BigOperators

/-- The (ordinary, polynomial) PGF of a natural-valued function on a finite
probability space. -/
noncomputable def countingPGF {α : Type*} [Fintype α] (p : PMF α) (A : α → ℕ) :
    Polynomial ℝ :=
  ∑ a, Polynomial.C (p a).toReal * Polynomial.X ^ A a

lemma eval_countingPGF {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (p : PMF α) (A : α → ℕ) (z : ℝ) :
    (countingPGF p A).eval z = ∫ a, z ^ A a ∂p.toMeasure := by
  classical
  rw [PMF.integral_eq_sum]
  simp [countingPGF, Polynomial.eval_finset_sum]

lemma eval_countingPGF_one {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (p : PMF α) (A : α → ℕ) :
    (countingPGF p A).eval 1 = 1 := by
  rw [eval_countingPGF]
  simp

lemma derivative_countingPGF_one {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (p : PMF α) (A : α → ℕ) :
    (countingPGF p A).derivative.eval 1 = ∫ a, (A a : ℝ) ∂p.toMeasure := by
  classical
  rw [PMF.integral_eq_sum]
  simp [countingPGF, Polynomial.derivative_sum,
    Polynomial.derivative_C_mul_X_pow, Polynomial.derivative_X_pow,
    Polynomial.eval_finset_sum]

lemma second_derivative_countingPGF_one {α : Type*} [Fintype α]
    [MeasurableSpace α] [MeasurableSingletonClass α] (p : PMF α) (A : α → ℕ) :
    (countingPGF p A).derivative.derivative.eval 1 =
      ∫ a, (A a : ℝ) * ((A a : ℝ) - 1) ∂p.toMeasure := by
  classical
  rw [PMF.integral_eq_sum]
  simp only [countingPGF, Polynomial.derivative_sum,
    Polynomial.derivative_C_mul_X_pow, Polynomial.eval_finset_sum,
    Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
    Polynomial.eval_X, one_pow, mul_one]
  apply Finset.sum_congr rfl
  intro a _ha
  cases h : A a with
  | zero => simp
  | succ n =>
      simp only [h, Nat.cast_succ, Nat.add_sub_cancel]
      ring

lemma moments_countingPGF_one {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (p : PMF α) (A : α → ℕ) :
    (countingPGF p A).derivative.derivative.eval 1 +
        (countingPGF p A).derivative.eval 1 = ∫ a, (A a : ℝ) ^ 2 ∂p.toMeasure := by
  rw [second_derivative_countingPGF_one, derivative_countingPGF_one,
    ← integral_add .of_finite .of_finite]
  apply integral_congr_ae
  filter_upwards [] with a
  have h : (A a : ℝ) * ((A a : ℝ) - 1) + (A a : ℝ) = (A a : ℝ) ^ 2 := by ring
  exact h

end Berw
