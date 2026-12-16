import Mathlib

namespace Berw

/-- The positional weight from equation (1.4). -/
noncomputable def weight (p lambda s : ℝ) : ℝ :=
  p * ∫ u in (0 : ℝ)..s, Real.exp (lambda * u)

/-- The first-moment normaliser from equation (1.4). -/
noncomputable def mu (p lambda : ℝ) : ℝ :=
  p * ∫ u in (0 : ℝ)..1, u * Real.exp (lambda * u)

/-- The factor converting surviving-family weight to its Poisson intensity. -/
noncomputable def kappa (p lambda : ℝ) : ℝ :=
  (1 - p) / (p * mu p lambda)

/-- Exact primitive for the exponential integral at a nonzero `lambda`. -/
lemma integral_exp_mul {lambda s : ℝ} (hlambda : lambda ≠ 0) :
    (∫ u in (0 : ℝ)..s, Real.exp (lambda * u)) =
      (Real.exp (lambda * s) - 1) / lambda := by
  have hderiv (x : ℝ) :
      HasDerivAt (fun y : ℝ ↦ Real.exp (lambda * y) / lambda)
        (Real.exp (lambda * x)) x := by
    simpa [hlambda] using (((hasDerivAt_id x).const_mul lambda).exp.div_const lambda)
  have hint : IntervalIntegrable (fun u : ℝ ↦ Real.exp (lambda * u))
      MeasureTheory.volume 0 s := by
    apply Continuous.intervalIntegrable _ 0 s
    fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hderiv x) hint]
  simp only [mul_zero, Real.exp_zero]
  ring

@[simp] lemma weight_zero (p lambda : ℝ) : weight p lambda 0 = 0 := by
  simp [weight]

/-- R14 (equations (1.2)–(1.4)): the two forms of the defining equation for
`lambda` are equivalent, with the integral evaluated exactly. -/
lemma weight_eq_closed_form {p lambda s : ℝ} (hlambda : lambda ≠ 0) :
    weight p lambda s = p * (Real.exp (lambda * s) - 1) / lambda := by
  unfold weight
  rw [integral_exp_mul hlambda]
  ring

/-- R14: at `s = 1`, the equation `p(exp lambda - 1) = lambda` normalises `w` to one. -/
lemma weight_one {p lambda : ℝ} (hlambda : lambda ≠ 0)
    (hroot : p * (Real.exp lambda - 1) = lambda) :
    weight p lambda 1 = 1 := by
  rw [weight_eq_closed_form hlambda]
  simp only [mul_one]
  field_simp [hlambda]
  exact hroot

/-- R15 (Section 2, “The effect of location”): for a full window of ones the
mean positional weight is `(1-p)/lambda`. -/
lemma integral_weight {p lambda : ℝ} (hlambda : lambda ≠ 0)
    (hroot : p * (Real.exp lambda - 1) = lambda) :
    (∫ s in (0 : ℝ)..1, weight p lambda s) = (1 - p) / lambda := by
  have hexp : IntervalIntegrable (fun s : ℝ ↦ Real.exp (lambda * s))
      MeasureTheory.volume 0 1 := by
    apply Continuous.intervalIntegrable _ 0 1
    fun_prop
  calc
    (∫ s in (0 : ℝ)..1, weight p lambda s) =
        ∫ s in (0 : ℝ)..1, (p / lambda) * (Real.exp (lambda * s) - 1) := by
      apply intervalIntegral.integral_congr
      intro s hs
      rw [weight_eq_closed_form hlambda]
      ring
    _ = (p / lambda) * ∫ s in (0 : ℝ)..1, (Real.exp (lambda * s) - 1) := by
      rw [intervalIntegral.integral_const_mul]
    _ = (p / lambda) * ((Real.exp lambda - 1) / lambda - 1) := by
      rw [intervalIntegral.integral_sub hexp ((continuous_const).intervalIntegrable 0 1),
        integral_exp_mul hlambda]
      simp
    _ = (1 - p) / lambda := by
      field_simp [hlambda]
      nlinarith [hroot]

end Berw
