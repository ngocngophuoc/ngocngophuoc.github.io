import Berw.Weights

/-!
# R25: existence and uniqueness of the exponential rate

For `0 < p < 1`, this file proves the existence and uniqueness assertion used
in equation (1.3) of `BERW_absorption.tex`.  It also verifies the two facts in
the manuscript's one-line sketch: the normalising integral is strictly
increasing and tends to infinity.  No root is assumed.
-/

namespace Berw

open Filter Set

/-- The normalising integral is continuous in its exponential rate. -/
lemma continuous_weight_one (p : ℝ) :
    Continuous (fun lambda : ℝ ↦ weight p lambda 1) := by
  unfold weight
  exact (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := fun lambda u : ℝ ↦ Real.exp (lambda * u)) (by fun_prop) 0 1).const_mul p

@[simp] lemma weight_lambda_zero (p : ℝ) : weight p 0 1 = p := by
  simp [weight]

/-- An explicit lower bound, obtained from `1 + x ≤ exp x`. -/
lemma weight_one_lower_bound {p : ℝ} (hp : 0 ≤ p) (lambda : ℝ) :
    p * (1 + lambda / 2) ≤ weight p lambda 1 := by
  have hmono :
      (∫ u in (0 : ℝ)..1, (1 + lambda * u)) ≤
        ∫ u in (0 : ℝ)..1, Real.exp (lambda * u) := by
    apply intervalIntegral.integral_mono_on (by norm_num)
      (by apply Continuous.intervalIntegrable _ 0 1; fun_prop)
      (by apply Continuous.intervalIntegrable _ 0 1; fun_prop)
    intro u _hu
    simpa [add_comm] using Real.add_one_le_exp (lambda * u)
  have heval : (∫ u in (0 : ℝ)..1, (1 + lambda * u)) = 1 + lambda / 2 := by
    rw [intervalIntegral.integral_add
      (by apply Continuous.intervalIntegrable _ 0 1; fun_prop)
      (by apply Continuous.intervalIntegrable _ 0 1; fun_prop),
      intervalIntegral.integral_const_mul, integral_id]
    norm_num
    ring
  rw [heval] at hmono
  exact mul_le_mul_of_nonneg_left hmono hp

/-- The explicit test point `2/p` lies above the normalising value. -/
lemma one_lt_weight_one_two_div {p : ℝ} (hp : 0 < p) :
    1 < weight p (2 / p) 1 := by
  calc
    1 < p + 1 := by linarith
    _ = p * (1 + (2 / p) / 2) := by field_simp
    _ ≤ weight p (2 / p) 1 := weight_one_lower_bound hp.le (2 / p)

/-- The integral in R25 strictly increases in `lambda`. -/
lemma strictMono_weight_one {p : ℝ} (hp : 0 < p) :
    StrictMono (fun lambda : ℝ ↦ weight p lambda 1) := by
  intro lambda mu hlambda
  unfold weight
  apply mul_lt_mul_of_pos_left _ hp
  apply intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
    (by norm_num : (0 : ℝ) < 1) (by fun_prop) (by fun_prop)
  · intro u hu
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hlambda.le hu.1.le)
  · refine ⟨1, by norm_num, ?_⟩
    simpa using Real.exp_lt_exp.mpr hlambda

/-- The normalising integral tends to infinity, with an explicit rate bound. -/
lemma tendsto_weight_one_atTop {p : ℝ} (hp : 0 < p) :
    Tendsto (fun lambda : ℝ ↦ weight p lambda 1) atTop atTop := by
  refine tendsto_atTop.2 fun C ↦ ?_
  filter_upwards [eventually_ge_atTop (2 * C / p - 2)] with lambda hlambda
  have hC : C / p ≤ 1 + lambda / 2 := by
    apply (div_le_iff₀ hp).2
    have hmul := mul_le_mul_of_nonneg_right hlambda hp.le
    have hid : (2 * C / p - 2) * p = 2 * C - 2 * p := by
      field_simp
    rw [hid] at hmul
    nlinarith
  calc
    C ≤ (1 + lambda / 2) * p := (div_le_iff₀ hp).mp hC
    _ = p * (1 + lambda / 2) := by ring
    _ ≤ weight p lambda 1 := weight_one_lower_bound hp.le lambda

/-- For a nonzero rate, the integral and algebraic forms of R25 are equivalent. -/
lemma weight_one_iff {p lambda : ℝ} (hlambda : lambda ≠ 0) :
    weight p lambda 1 = 1 ↔ p * (Real.exp lambda - 1) = lambda := by
  rw [weight_eq_closed_form hlambda]
  simpa only [mul_one] using (div_eq_one_iff_eq hlambda :
    p * (Real.exp lambda - 1) / lambda = 1 ↔ p * (Real.exp lambda - 1) = lambda)

/-- R25, with the explicit interval supplied by the manuscript's IVT argument. -/
lemma exists_weight_one {p : ℝ} (hp : 0 < p) (hp1 : p < 1) :
    ∃ lambda : ℝ, 0 < lambda ∧ lambda ≤ 2 / p ∧ weight p lambda 1 = 1 := by
  have hnonneg : (0 : ℝ) ≤ 2 / p := (div_pos (by norm_num) hp).le
  have hmem : (1 : ℝ) ∈ Icc (weight p 0 1) (weight p (2 / p) 1) := by
    constructor
    · simpa using hp1.le
    · exact (one_lt_weight_one_two_div hp).le
  obtain ⟨lambda, hlambda, hroot⟩ :=
    intermediate_value_Icc hnonneg (continuous_weight_one p).continuousOn hmem
  have hne : lambda ≠ 0 := by
    intro hzero
    subst lambda
    simp only [weight_lambda_zero] at hroot
    linarith
  exact ⟨lambda, lt_of_le_of_ne hlambda.1 (Ne.symm hne), hlambda.2, hroot⟩

/-- R25 in its integral form: existence and uniqueness of the positive rate. -/
theorem exists_unique_lambda_integral {p : ℝ} (hp : 0 < p) (hp1 : p < 1) :
    ∃! lambda : ℝ, 0 < lambda ∧
      p * (∫ u in (0 : ℝ)..1, Real.exp (lambda * u)) = 1 := by
  obtain ⟨lambda, hlambda, _hbdd, hroot⟩ := exists_weight_one hp hp1
  refine ⟨lambda, ⟨hlambda, hroot⟩, ?_⟩
  intro mu hmu
  exact (strictMono_weight_one hp).injective (hmu.2.trans hroot.symm)

/-- R25 in its equivalent algebraic form, again including uniqueness. -/
theorem exists_unique_lambda {p : ℝ} (hp : 0 < p) (hp1 : p < 1) :
    ∃! lambda : ℝ, 0 < lambda ∧ p * (Real.exp lambda - 1) = lambda := by
  obtain ⟨lambda, hlambda, _hbdd, hroot⟩ := exists_weight_one hp hp1
  have hroot' : p * (Real.exp lambda - 1) = lambda :=
    (weight_one_iff hlambda.ne').mp hroot
  refine ⟨lambda, ⟨hlambda, hroot'⟩, ?_⟩
  intro mu hmu
  have hmuw : weight p mu 1 = 1 := (weight_one_iff hmu.1.ne').mpr hmu.2
  exact (strictMono_weight_one hp).injective (hmuw.trans hroot.symm)

end Berw
