import Berw.Dsharp

/-!
# R27: the finite-root lower bound and two-sided decay estimate

This is the sentence immediately following `eq:approx`: the finite tilt root is
at least `log (1/p)`, and `1 - exp (-lambda_m / m)` is bounded above and below
by positive p-dependent multiples of `1/m`.
-/

namespace Berw

/-- Explicit lower constant for R27, depending only on `p`. -/
noncomputable def R27LowerConst (p : ℝ) : ℝ :=
  (-Real.log p) * Real.exp (-(2 / p))

/-- Explicit upper constant for R27, depending only on `p`. -/
noncomputable def R27UpperConst (p : ℝ) : ℝ := 2 / p

lemma R27LowerConst_pos {p : ℝ} (hp : 0 < p) (hp1 : p < 1) :
    0 < R27LowerConst p := by
  unfold R27LowerConst
  exact mul_pos (neg_pos.mpr (Real.log_neg hp hp1)) (Real.exp_pos _)

lemma R27UpperConst_pos {p : ℝ} (hp : 0 < p) : 0 < R27UpperConst p := by
  unfold R27UpperConst
  positivity

/-- R27. Two-sided bounds for the decay defect of an actual finite tilt root.
The proof uses only `1+x ≤ exp x` and the integrated root bounds. -/
theorem one_sub_exp_neg_tiltRoot_div_bounds {p t : ℝ} {m : ℕ}
    (hp : 0 < p) (hp1 : p < 1) (hm : 1 ≤ m)
    (ht : 0 < t) (hroot : tiltSum (p / (m : ℝ)) m t = 1) :
    R27LowerConst p / (m : ℝ) ≤ 1 - Real.exp (-(t / (m : ℝ))) ∧
      1 - Real.exp (-(t / (m : ℝ))) ≤ R27UpperConst p / (m : ℝ) := by
  have hmreal : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have htlower : -Real.log p ≤ t := neg_log_p_le_tiltRoot hp ht hm hroot
  have htupper : t ≤ 2 / p := tiltRoot_le_two_div_of_prob hp hm ht.le hroot
  have hx : 0 ≤ t / (m : ℝ) := div_nonneg ht.le hmreal.le
  have hxupper : t / (m : ℝ) ≤ 2 / p / (m : ℝ) :=
    div_le_div_of_nonneg_right htupper hmreal.le
  have hmreal1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hxglobal : t / (m : ℝ) ≤ 2 / p :=
    hxupper.trans (div_le_self (by positivity) hmreal1)
  have hexpneg : Real.exp (-(2 / p)) ≤ Real.exp (-(t / (m : ℝ))) := by
    exact Real.exp_le_exp.mpr (neg_le_neg hxglobal)
  have hgrowth := Real.add_one_le_exp (t / (m : ℝ))
  have hmul := mul_le_mul_of_nonneg_right hgrowth
    (Real.exp_pos (-(t / (m : ℝ)))).le
  have he : Real.exp (t / (m : ℝ)) * Real.exp (-(t / (m : ℝ))) = 1 := by
    rw [← Real.exp_add, show t / (m : ℝ) + -(t / (m : ℝ)) = 0 by ring,
      Real.exp_zero]
  have hlower_base : (t / (m : ℝ)) * Real.exp (-(t / (m : ℝ))) ≤
      1 - Real.exp (-(t / (m : ℝ))) := by
    nlinarith
  have hupper_base : 1 - Real.exp (-(t / (m : ℝ))) ≤ t / (m : ℝ) := by
    have h := Real.add_one_le_exp (-(t / (m : ℝ)))
    linarith
  constructor
  · calc
      R27LowerConst p / (m : ℝ) =
          ((-Real.log p) / (m : ℝ)) * Real.exp (-(2 / p)) := by
            unfold R27LowerConst
            ring
      _ ≤ (t / (m : ℝ)) * Real.exp (-(2 / p)) :=
        mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_right htlower hmreal.le) (Real.exp_pos _).le
      _ ≤ (t / (m : ℝ)) * Real.exp (-(t / (m : ℝ))) :=
        mul_le_mul_of_nonneg_left hexpneg hx
      _ ≤ 1 - Real.exp (-(t / (m : ℝ))) := hlower_base
  · exact hupper_base.trans hxupper

/-- Packaged source form of R27. The root lower bound is retained alongside
both decay inequalities; the constants are explicit and depend only on `p`. -/
theorem exists_R27_tiltDecay_bounds {p : ℝ} (hp : 0 < p) (hp1 : p < 1) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ {m : ℕ} {t : ℝ}, 2 ≤ m → 0 < t →
        tiltSum (p / (m : ℝ)) m t = 1 →
        -Real.log p ≤ t ∧
          c / (m : ℝ) ≤ 1 - Real.exp (-(t / (m : ℝ))) ∧
          1 - Real.exp (-(t / (m : ℝ))) ≤ C / (m : ℝ) := by
  refine ⟨R27LowerConst p, R27UpperConst p, R27LowerConst_pos hp hp1,
    R27UpperConst_pos hp, ?_⟩
  intro m t hm ht hroot
  exact ⟨neg_log_p_le_tiltRoot hp ht (by omega) hroot,
    one_sub_exp_neg_tiltRoot_div_bounds hp hp1 (by omega) ht hroot⟩

end Berw
