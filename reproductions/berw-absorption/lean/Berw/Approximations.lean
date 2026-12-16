import Berw.Lambda
import Berw.TiltRoot

/-!
# Quantitative R7 approximations

The mesh sums below use right endpoints on the `j` intervals partitioning
`[0,j/m]`. All estimates are explicit; no convergence or approximation is
assumed.
-/

namespace Berw

open Filter Set
open scoped BigOperators Topology

/-- The left endpoint rule on each mesh cell is below the integral of a
continuous monotone function. -/
lemma left_mesh_le_integral {f : ℝ → ℝ} (hf : Continuous f) (hmono : MonotoneOn f (Ici 0))
    {m j : ℕ} (hm : 0 < m) :
    (1 / (m : ℝ)) * ∑ k ∈ Finset.range j, f ((k : ℝ) / m) ≤
      ∫ u in (0 : ℝ)..(j : ℝ) / m, f u := by
  have hmreal : (0 : ℝ) < m := by exact_mod_cast hm
  have hcell (k : ℕ) :
      (1 / (m : ℝ)) * f ((k : ℝ) / m) ≤
        ∫ u in (k : ℝ) / m..((k + 1 : ℕ) : ℝ) / m, f u := by
    have hab : (k : ℝ) / m ≤ ((k + 1 : ℕ) : ℝ) / m := by
      apply div_le_div_of_nonneg_right _ hmreal.le
      exact_mod_cast Nat.le_succ k
    calc
      (1 / (m : ℝ)) * f ((k : ℝ) / m) =
          ∫ _u in (k : ℝ) / m..((k + 1 : ℕ) : ℝ) / m, f ((k : ℝ) / m) := by
        rw [intervalIntegral.integral_const]
        simp only [smul_eq_mul]
        congr 1
        push_cast
        field_simp
        ring
      _ ≤ ∫ u in (k : ℝ) / m..((k + 1 : ℕ) : ℝ) / m, f u := by
        apply intervalIntegral.integral_mono_on hab
          (continuous_const.intervalIntegrable _ _) (hf.intervalIntegrable _ _)
        intro u hu
        have hk0 : 0 ≤ (k : ℝ) / m := by positivity
        exact hmono hk0 (hk0.trans hu.1) hu.1
  calc
    (1 / (m : ℝ)) * ∑ k ∈ Finset.range j, f ((k : ℝ) / m) =
        ∑ k ∈ Finset.range j, (1 / (m : ℝ)) * f ((k : ℝ) / m) := by
      rw [Finset.mul_sum]
    _ ≤ ∑ k ∈ Finset.range j,
        ∫ u in (k : ℝ) / m..((k + 1 : ℕ) : ℝ) / m, f u := by
      exact Finset.sum_le_sum fun k _hk ↦ hcell k
    _ = ∫ u in (0 : ℝ)..(j : ℝ) / m, f u := by
      simpa using (intervalIntegral.sum_integral_adjacent_intervals
        (f := f) (a := fun k : ℕ ↦ (k : ℝ) / m) (n := j)
        (fun k _hk ↦ hf.intervalIntegrable _ _))

/-- The right endpoint rule on each mesh cell is above the integral of a
continuous monotone function. -/
lemma integral_le_right_mesh {f : ℝ → ℝ} (hf : Continuous f) (hmono : MonotoneOn f (Ici 0))
    {m j : ℕ} (hm : 0 < m) :
    (∫ u in (0 : ℝ)..(j : ℝ) / m, f u) ≤
      (1 / (m : ℝ)) * ∑ k ∈ Finset.range j, f (((k + 1 : ℕ) : ℝ) / m) := by
  have hmreal : (0 : ℝ) < m := by exact_mod_cast hm
  have hcell (k : ℕ) :
      (∫ u in (k : ℝ) / m..((k + 1 : ℕ) : ℝ) / m, f u) ≤
        (1 / (m : ℝ)) * f (((k + 1 : ℕ) : ℝ) / m) := by
    have hab : (k : ℝ) / m ≤ ((k + 1 : ℕ) : ℝ) / m := by
      apply div_le_div_of_nonneg_right _ hmreal.le
      exact_mod_cast Nat.le_succ k
    calc
      (∫ u in (k : ℝ) / m..((k + 1 : ℕ) : ℝ) / m, f u) ≤
          ∫ _u in (k : ℝ) / m..((k + 1 : ℕ) : ℝ) / m,
            f (((k + 1 : ℕ) : ℝ) / m) := by
        apply intervalIntegral.integral_mono_on hab
          (hf.intervalIntegrable _ _) (continuous_const.intervalIntegrable _ _)
        intro u hu
        have hk0 : 0 ≤ (k : ℝ) / m := by positivity
        have hk10 : 0 ≤ (((k + 1 : ℕ) : ℝ) / m) := by positivity
        exact hmono (hk0.trans hu.1) hk10 hu.2
      _ = (1 / (m : ℝ)) * f (((k + 1 : ℕ) : ℝ) / m) := by
        rw [intervalIntegral.integral_const]
        simp only [smul_eq_mul]
        congr 1
        push_cast
        field_simp
        ring
  calc
    (∫ u in (0 : ℝ)..(j : ℝ) / m, f u) =
        ∑ k ∈ Finset.range j,
          ∫ u in (k : ℝ) / m..((k + 1 : ℕ) : ℝ) / m, f u := by
      simpa using (intervalIntegral.sum_integral_adjacent_intervals
        (f := f) (a := fun k : ℕ ↦ (k : ℝ) / m) (n := j)
        (fun k _hk ↦ hf.intervalIntegrable _ _)).symm
    _ ≤ ∑ k ∈ Finset.range j,
        (1 / (m : ℝ)) * f (((k + 1 : ℕ) : ℝ) / m) := by
      exact Finset.sum_le_sum fun k _hk ↦ hcell k
    _ = (1 / (m : ℝ)) * ∑ k ∈ Finset.range j,
        f (((k + 1 : ℕ) : ℝ) / m) := by rw [Finset.mul_sum]

/-- Exact telescoping identity for the excess of the right rule over the
left rule. -/
lemma right_mesh_sub_left_mesh {f : ℝ → ℝ} (m j : ℕ) :
    (∑ k ∈ Finset.range j, f (((k + 1 : ℕ) : ℝ) / m)) -
        ∑ k ∈ Finset.range j, f ((k : ℝ) / m) =
      f ((j : ℝ) / m) - f 0 := by
  induction j with
  | zero => simp
  | succ j ih =>
      simp only [Finset.sum_range_succ]
      linear_combination ih

/-- The right-rule error is at most the total variation over the mesh,
divided by `m`; this is the quantitative Riemann-sum estimate used in R7. -/
lemma right_mesh_sub_integral_le {f : ℝ → ℝ} (hf : Continuous f)
    (hmono : MonotoneOn f (Ici 0)) {m j : ℕ} (hm : 0 < m) :
    (1 / (m : ℝ)) * ∑ k ∈ Finset.range j, f (((k + 1 : ℕ) : ℝ) / m) -
        (∫ u in (0 : ℝ)..(j : ℝ) / m, f u) ≤
      (f ((j : ℝ) / m) - f 0) / m := by
  have hleft := left_mesh_le_integral hf hmono (j := j) hm
  have htel := right_mesh_sub_left_mesh (f := f) m j
  calc
    (1 / (m : ℝ)) * ∑ k ∈ Finset.range j, f (((k + 1 : ℕ) : ℝ) / m) -
        (∫ u in (0 : ℝ)..(j : ℝ) / m, f u) ≤
      (1 / (m : ℝ)) * ∑ k ∈ Finset.range j, f (((k + 1 : ℕ) : ℝ) / m) -
        (1 / (m : ℝ)) * ∑ k ∈ Finset.range j, f ((k : ℝ) / m) :=
      sub_le_sub_left hleft _
    _ = (f ((j : ℝ) / m) - f 0) / m := by
      rw [← mul_sub, htel]
      ring

end Berw

namespace Berw

/-- The discrete tilt is `p` times its unnormalised right mesh sum. -/
lemma tiltSum_div_eq_right_mesh (p t : ℝ) (m : ℕ) :
    tiltSum (p / (m : ℝ)) m t = p *
      ((1 / (m : ℝ)) * ∑ k ∈ Finset.range m,
        Real.exp (t * (((k + 1 : ℕ) : ℝ) / m))) := by
  unfold tiltSum
  rw [← sum_range_shift_one_eq_Icc
    (fun k : ℕ ↦ Real.exp (t * ((k : ℝ) / m))) m]
  ring

/-- At a nonnegative exponent, the continuous normalising integral is below
the discrete right-endpoint sum. -/
lemma weight_le_tiltRight {p t : ℝ} (hp : 0 ≤ p) (ht : 0 ≤ t)
    {m : ℕ} (hm : 0 < m) :
    weight p t 1 ≤ p * ((1 / (m : ℝ)) * ∑ k ∈ Finset.range m,
      Real.exp (t * (((k + 1 : ℕ) : ℝ) / m))) := by
  have hmreal : (0 : ℝ) < m := by exact_mod_cast hm
  have hmono : Monotone (fun u : ℝ ↦ Real.exp (t * u)) := by
    intro x y hxy
    exact Real.exp_monotone (mul_le_mul_of_nonneg_left hxy ht)
  have h := integral_le_right_mesh
    (f := fun u : ℝ ↦ Real.exp (t * u)) (by fun_prop) (hmono.monotoneOn _) (j := m) hm
  have hp' := mul_le_mul_of_nonneg_left h hp
  simpa [weight, div_self (ne_of_gt hmreal)] using hp'

/-- Explicit excess of the discrete tilt over the continuous integral. -/
lemma tiltRight_sub_weight_le {p t : ℝ} (hp : 0 ≤ p) (ht : 0 ≤ t)
    {m : ℕ} (hm : 0 < m) :
    p * ((1 / (m : ℝ)) * ∑ k ∈ Finset.range m,
      Real.exp (t * (((k + 1 : ℕ) : ℝ) / m))) - weight p t 1 ≤
        p * (Real.exp t - 1) / m := by
  have hmreal : (0 : ℝ) < m := by exact_mod_cast hm
  have hmono : Monotone (fun u : ℝ ↦ Real.exp (t * u)) := by
    intro x y hxy
    exact Real.exp_monotone (mul_le_mul_of_nonneg_left hxy ht)
  have h := right_mesh_sub_integral_le
    (f := fun u : ℝ ↦ Real.exp (t * u)) (by fun_prop) (hmono.monotoneOn _) (j := m) hm
  rw [div_self (ne_of_gt hmreal)] at h
  have hp' := mul_le_mul_of_nonneg_left h hp
  calc
    p * ((1 / (m : ℝ)) * ∑ k ∈ Finset.range m,
      Real.exp (t * (((k + 1 : ℕ) : ℝ) / m))) - weight p t 1 =
        p * (((1 / (m : ℝ)) * ∑ k ∈ Finset.range m,
          Real.exp (t * (((k + 1 : ℕ) : ℝ) / m))) -
            ∫ u in (0 : ℝ)..1, Real.exp (t * u)) := by
      unfold weight
      ring
    _ ≤ p * ((Real.exp (t * 1) - Real.exp (t * 0)) / m) := hp'
    _ = p * (Real.exp t - 1) / m := by
      simp
      ring

/-- Evaluating the finite tilt at the continuous root brackets it by `1` and
`1 + lambda/m`. -/
lemma one_le_tiltSum_at_lambda_and_le {p lambda : ℝ} (hp : 0 < p)
    (hlambda : 0 < lambda) (hroot : p * (Real.exp lambda - 1) = lambda)
    {m : ℕ} (hm : 0 < m) :
    1 ≤ tiltSum (p / (m : ℝ)) m lambda ∧
      tiltSum (p / (m : ℝ)) m lambda ≤ 1 + lambda / m := by
  have hw : weight p lambda 1 = 1 := weight_one hlambda.ne' hroot
  rw [tiltSum_div_eq_right_mesh]
  constructor
  · calc
      1 = weight p lambda 1 := hw.symm
      _ ≤ p * ((1 / (m : ℝ)) * ∑ k ∈ Finset.range m,
        Real.exp (lambda * (((k + 1 : ℕ) : ℝ) / m))) :=
        weight_le_tiltRight hp.le hlambda.le hm
  · have h := tiltRight_sub_weight_le hp.le hlambda.le (p := p) (t := lambda) hm
    rw [hw, hroot] at h
    linarith

/-- Elementary arithmetic sum used for the uniform derivative lower bound. -/
lemma sum_cast_add_one (m : ℕ) :
    (∑ k ∈ Finset.range m, (((k + 1 : ℕ) : ℝ))) =
      (m : ℝ) * ((m : ℝ) + 1) / 2 := by
  induction m with
  | zero => simp
  | succ m ih =>
      rw [Finset.sum_range_succ, ih]
      push_cast
      ring

/-- Convexity of the exponential gives the exact finite-sum counterpart of
the manuscript's derivative lower bound `p/2`. -/
lemma tiltSum_sub_lower {p s t : ℝ} (hp : 0 ≤ p) (hs : 0 ≤ s) (hst : s ≤ t)
    {m : ℕ} (hm : 0 < m) :
    (p / (m : ℝ)) * (t - s) * (((m : ℝ) + 1) / 2) ≤
      tiltSum (p / (m : ℝ)) m t - tiltSum (p / (m : ℝ)) m s := by
  have hmreal : (0 : ℝ) < m := by exact_mod_cast hm
  have hpoint (k : ℕ) :
      (t - s) * (((k + 1 : ℕ) : ℝ) / m) ≤
        Real.exp (t * (((k + 1 : ℕ) : ℝ) / m)) -
          Real.exp (s * (((k + 1 : ℕ) : ℝ) / m)) := by
    set x : ℝ := ((k + 1 : ℕ) : ℝ) / m
    have hx : 0 ≤ x := by positivity
    have hδ : 0 ≤ (t - s) * x := mul_nonneg (sub_nonneg.mpr hst) hx
    have hexps : 1 ≤ Real.exp (s * x) := Real.one_le_exp (mul_nonneg hs hx)
    have hadd := Real.add_one_le_exp ((t - s) * x)
    have hmul := mul_le_mul_of_nonneg_left hadd (Real.exp_pos (s * x)).le
    have hmul' : Real.exp (s * x) * (1 + (t - s) * x) ≤ Real.exp (t * x) := by
      calc
        Real.exp (s * x) * (1 + (t - s) * x) ≤
            Real.exp (s * x) * Real.exp ((t - s) * x) := by
          simpa [add_comm] using hmul
        _ = Real.exp (t * x) := by
          rw [← Real.exp_add]
          congr 1
          ring
    have hprod : 0 ≤ (Real.exp (s * x) - 1) * ((t - s) * x) :=
      mul_nonneg (sub_nonneg.mpr hexps) hδ
    dsimp [x] at hmul' hprod ⊢
    nlinarith
  have hsum := Finset.sum_le_sum (s := Finset.range m) (fun k _hk ↦ hpoint k)
  have hb : 0 ≤ p / (m : ℝ) := div_nonneg hp hmreal.le
  have hmul := mul_le_mul_of_nonneg_left hsum hb
  calc
    (p / (m : ℝ)) * (t - s) * (((m : ℝ) + 1) / 2) =
        (p / (m : ℝ)) * ∑ k ∈ Finset.range m,
          (t - s) * (((k + 1 : ℕ) : ℝ) / m) := by
      have harith : (∑ k ∈ Finset.range m,
          (t - s) * (((k + 1 : ℕ) : ℝ) / m)) =
          (t - s) * (((m : ℝ) + 1) / 2) := by
        calc
          (∑ k ∈ Finset.range m, (t - s) * (((k + 1 : ℕ) : ℝ) / m)) =
              ((t - s) / m) * ∑ k ∈ Finset.range m, (((k + 1 : ℕ) : ℝ)) := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro k _hk
            ring
          _ = (t - s) * (((m : ℝ) + 1) / 2) := by
            rw [sum_cast_add_one]
            field_simp
      rw [harith]
      ring
    _ ≤ (p / (m : ℝ)) * ∑ k ∈ Finset.range m,
        (Real.exp (t * (((k + 1 : ℕ) : ℝ) / m)) -
          Real.exp (s * (((k + 1 : ℕ) : ℝ) / m))) := hmul
    _ = tiltSum (p / (m : ℝ)) m t - tiltSum (p / (m : ℝ)) m s := by
      unfold tiltSum
      rw [Finset.sum_sub_distrib, ← mul_sub]
      congr 2
      · exact sum_range_shift_one_eq_Icc
          (fun k : ℕ ↦ Real.exp (t * ((k : ℝ) / m))) m
      · exact sum_range_shift_one_eq_Icc
          (fun k : ℕ ↦ Real.exp (s * ((k : ℝ) / m))) m

end Berw

namespace Berw

/-- First display of `eq:approx`, with an explicit constant.  Here
`lambda` is the continuous root and `lambda_m` is the actual discrete root
from `TiltRoot`; neither root nor any approximation between them is assumed
in this theorem. -/
theorem finite_tilt_gap {p lambda lambda_m : ℝ} (hp : 0 < p)
    (hlambda : 0 < lambda) (hroot : p * (Real.exp lambda - 1) = lambda)
    {m : ℕ} (hm : 0 < m) (hlambda_m : 0 < lambda_m)
    (hroot_m : tiltSum (p / (m : ℝ)) m lambda_m = 1) :
    0 ≤ lambda - lambda_m ∧ lambda - lambda_m ≤ 2 * lambda / (p * m) := by
  have hmreal : (0 : ℝ) < m := by exact_mod_cast hm
  have hb : 0 < p / (m : ℝ) := div_pos hp hmreal
  have hsum := one_le_tiltSum_at_lambda_and_le hp hlambda hroot hm
  have hle : lambda_m ≤ lambda := by
    by_contra hnot
    have hlt : lambda < lambda_m := lt_of_not_ge hnot
    have hstrict := (tiltSum_strictMono hb hm) hlt
    rw [hroot_m] at hstrict
    linarith [hsum.1]
  have hgap0 : 0 ≤ lambda - lambda_m := sub_nonneg.mpr hle
  have hdiff := tiltSum_sub_lower hp.le hlambda_m.le hle hm
  rw [hroot_m] at hdiff
  have hfactor : (1 : ℝ) ≤ 1 + 1 / (m : ℝ) := by
    have : 0 ≤ 1 / (m : ℝ) := by positivity
    linarith
  have hnon : 0 ≤ p * (lambda - lambda_m) / 2 := by positivity
  have hcoef : (p / 2) * (lambda - lambda_m) ≤
      (p / (m : ℝ)) * (lambda - lambda_m) * (((m : ℝ) + 1) / 2) := by
    calc
      (p / 2) * (lambda - lambda_m) = (p * (lambda - lambda_m) / 2) * 1 := by ring
      _ ≤ (p * (lambda - lambda_m) / 2) * (1 + 1 / (m : ℝ)) :=
        mul_le_mul_of_nonneg_left hfactor hnon
      _ = (p / (m : ℝ)) * (lambda - lambda_m) * (((m : ℝ) + 1) / 2) := by
        field_simp [ne_of_gt hmreal]
  have hmain : (p / 2) * (lambda - lambda_m) ≤ lambda / m := by
    have hupper : tiltSum (p / (m : ℝ)) m lambda - 1 ≤ lambda / m := by
      linarith [hsum.2]
    exact hcoef.trans (hdiff.trans hupper)
  refine ⟨hgap0, (le_div_iff₀ (mul_pos hp hmreal)).2 ?_⟩
  have hmul := mul_le_mul_of_nonneg_right hmain
    (show 0 ≤ 2 * (m : ℝ) by positivity)
  calc
    (lambda - lambda_m) * (p * m) =
        ((p / 2) * (lambda - lambda_m)) * (2 * (m : ℝ)) := by ring
    _ ≤ (lambda / m) * (2 * (m : ℝ)) := hmul
    _ = 2 * lambda := by
      field_simp [ne_of_gt hmreal]

/-- The continuous root has the universal upper endpoint already supplied by
the IVT proof in `Berw.Lambda`. -/
lemma lambda_le_two_div_of_root {p lambda : ℝ} (hp : 0 < p) (hp1 : p < 1)
    (hlambda : 0 < lambda) (hroot : p * (Real.exp lambda - 1) = lambda) :
    lambda ≤ 2 / p := by
  obtain ⟨other, hother, hbound, hother_root⟩ := exists_weight_one hp hp1
  have hw : weight p lambda 1 = 1 := (weight_one_iff hlambda.ne').mpr hroot
  have heq : other = lambda :=
    (strictMono_weight_one hp).injective (hother_root.trans hw.symm)
  exact heq ▸ hbound

/-- The same root bound with a constant depending only on `p`, as required in
the uniform R7 estimates: one may take `C = 4/p^2`. -/
theorem finite_tilt_gap_const {p lambda lambda_m : ℝ} (hp : 0 < p) (hp1 : p < 1)
    (hlambda : 0 < lambda) (hroot : p * (Real.exp lambda - 1) = lambda)
    {m : ℕ} (hm : 0 < m) (hlambda_m : 0 < lambda_m)
    (hroot_m : tiltSum (p / (m : ℝ)) m lambda_m = 1) :
    0 ≤ lambda - lambda_m ∧ lambda - lambda_m ≤ 4 / (p ^ 2 * m) := by
  have hmreal : (0 : ℝ) < m := by exact_mod_cast hm
  have hgap := finite_tilt_gap hp hlambda hroot hm hlambda_m hroot_m
  have hl := lambda_le_two_div_of_root hp hp1 hlambda hroot
  have hnum : 2 * lambda ≤ 4 / p := by
    calc
      2 * lambda ≤ 2 * (2 / p) := mul_le_mul_of_nonneg_left hl (by norm_num)
      _ = 4 / p := by ring
  refine ⟨hgap.1, hgap.2.trans ?_⟩
  calc
    2 * lambda / (p * (m : ℝ)) ≤ (4 / p) / (p * (m : ℝ)) :=
      div_le_div_of_nonneg_right hnum (mul_pos hp hmreal).le
    _ = 4 / (p ^ 2 * (m : ℝ)) := by
      field_simp [ne_of_gt hp, ne_of_gt hmreal]

/-- Actual `m ≥ 2` instantiation: the unique positive discrete root exists and
satisfies the full first approximation in the manuscript. -/
theorem exists_discrete_root_eq_approx {p lambda : ℝ} (hp : 0 < p) (hp1 : p < 1)
    (hlambda : 0 < lambda) (hroot : p * (Real.exp lambda - 1) = lambda)
    {m : ℕ} (hm : 2 ≤ m) :
    ∃ lambda_m : ℝ, 0 < lambda_m ∧
      tiltSum (p / (m : ℝ)) m lambda_m = 1 ∧
      0 ≤ lambda - lambda_m ∧ lambda - lambda_m ≤ 4 / (p ^ 2 * m) := by
  have hmpos : 0 < m := by omega
  have hmreal : (0 : ℝ) < m := by exact_mod_cast hmpos
  have hb : 0 < p / (m : ℝ) := div_pos hp hmreal
  have hmb : (m : ℝ) * (p / (m : ℝ)) = p := by field_simp
  have hsub : (m : ℝ) * (p / (m : ℝ)) < 1 := by rw [hmb]; exact hp1
  obtain ⟨lambda_m, ⟨hpos, hroot_m⟩, _hunique⟩ :=
    exists_unique_tiltSum_eq_one hb (by omega : 1 ≤ m) hsub
  have hgap := finite_tilt_gap_const hp hp1 hlambda hroot hmpos hpos hroot_m
  exact ⟨lambda_m, hpos, hroot_m, hgap.1, hgap.2⟩

end Berw


namespace Berw

open Filter Set
open scoped BigOperators Topology

/-- The exact mean `mu_m` from equation `eq:tilt`, with `b=p/m` and
`r=exp(-t/m)`. -/
noncomputable def discreteTiltMean (p t : ℝ) (m : ℕ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 m, ((k : ℝ) / m) *
    tiltedMass (p / (m : ℝ)) (Real.exp (-t / m)) k

/-- It is also `p` times the right mesh rule for `u ↦ u*exp(t*u)`. -/
lemma discreteTiltMean_eq_right_mesh (p t : ℝ) (m : ℕ) :
    discreteTiltMean p t m = p * ((1 / (m : ℝ)) * ∑ k ∈ Finset.range m,
      (((k + 1 : ℕ) : ℝ) / m) * Real.exp (t * (((k + 1 : ℕ) : ℝ) / m))) := by
  unfold discreteTiltMean
  rw [← sum_range_shift_one_eq_Icc (fun k : ℕ ↦ ((k : ℝ) / m) *
    tiltedMass (p / (m : ℝ)) (Real.exp (-t / m)) k) m]
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _hk
  rw [tiltedMass_exp_neg]
  have hexp : t * (((k + 1 : ℕ) : ℝ) / m) =
      t * (((k + 1 : ℕ) : ℝ)) / m := by ring
  rw [hexp]
  ring

/-- On the nonnegative half-line, `u ↦ u*exp(t*u)` is monotone for `t≥0`. -/
lemma monotoneOn_mul_exp (t : ℝ) (ht : 0 ≤ t) :
    MonotoneOn (fun u : ℝ ↦ u * Real.exp (t * u)) (Ici 0) := by
  intro x hx y hy hxy
  have hexp : Real.exp (t * x) ≤ Real.exp (t * y) :=
    Real.exp_monotone (mul_le_mul_of_nonneg_left hxy ht)
  exact mul_le_mul hxy hexp (Real.exp_pos _).le hy

/-- A uniform Lipschitz bound in the tilt parameter on `0≤u≤1`. -/
lemma mul_exp_sub_le {s t u : ℝ} (hst : s ≤ t) (ht : 0 ≤ t)
    (hu : 0 ≤ u) (hu1 : u ≤ 1) :
    u * (Real.exp (t * u) - Real.exp (s * u)) ≤ (t - s) * Real.exp t := by
  have hd : 0 ≤ t - s := sub_nonneg.mpr hst
  have hdu : 0 ≤ (t - s) * u := mul_nonneg hd hu
  have hbase := Real.add_one_le_exp (-((t - s) * u))
  have hmul := mul_le_mul_of_nonneg_left hbase (Real.exp_pos ((t - s) * u)).le
  have hone : Real.exp ((t - s) * u) * Real.exp (-((t - s) * u)) = 1 := by
    rw [← Real.exp_add]
    simp
  rw [hone] at hmul
  have hexpbound : Real.exp ((t - s) * u) - 1 ≤
      (t - s) * u * Real.exp ((t - s) * u) := by
    nlinarith
  have hdiff : Real.exp (t * u) - Real.exp (s * u) ≤
      (t - s) * u * Real.exp (t * u) := by
    calc
      Real.exp (t * u) - Real.exp (s * u) = Real.exp (s * u) *
          (Real.exp ((t - s) * u) - 1) := by
        rw [show t * u = s * u + (t - s) * u by ring, Real.exp_add]
        ring
      _ ≤ Real.exp (s * u) * ((t - s) * u * Real.exp ((t - s) * u)) :=
        mul_le_mul_of_nonneg_left hexpbound (Real.exp_pos _).le
      _ = (t - s) * u * Real.exp (t * u) := by
        rw [show t * u = s * u + (t - s) * u by ring, Real.exp_add]
        ring
  have hu2 : u ^ 2 ≤ 1 := by nlinarith
  have hexpt : Real.exp (t * u) ≤ Real.exp t := by
    apply Real.exp_monotone
    nlinarith
  have hprod : u ^ 2 * Real.exp (t * u) ≤ Real.exp t := by
    calc
      u ^ 2 * Real.exp (t * u) ≤ 1 * Real.exp t :=
        mul_le_mul hu2 hexpt (Real.exp_pos _).le (by norm_num)
      _ = Real.exp t := one_mul _
  have hprod' := mul_le_mul_of_nonneg_left hprod hd
  have hmul' := mul_le_mul_of_nonneg_left hdiff hu
  calc
    u * (Real.exp (t * u) - Real.exp (s * u)) ≤
        u * ((t - s) * u * Real.exp (t * u)) := hmul'
    _ = (t - s) * (u ^ 2 * Real.exp (t * u)) := by ring
    _ ≤ (t - s) * Real.exp t := hprod'

/-- The continuous first-moment normaliser changes by at most
`(t-s)*exp(t)` on the unit interval when `s≤t`. -/
lemma integral_mul_exp_sub_le {p s t : ℝ} (hp : 0 ≤ p) (hst : s ≤ t)
    (ht : 0 ≤ t) :
    mu p t - mu p s ≤ p * ((t - s) * Real.exp t) := by
  have hpoint (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) :
      u * Real.exp (t * u) ≤
        u * Real.exp (s * u) + (t - s) * Real.exp t := by
    have h := mul_exp_sub_le hst ht hu.1 hu.2
    linarith
  have hint : (∫ u in (0 : ℝ)..1, u * Real.exp (t * u)) ≤
      ∫ u in (0 : ℝ)..1,
        (u * Real.exp (s * u) + (t - s) * Real.exp t) := by
    apply intervalIntegral.integral_mono_on (by norm_num)
      (by apply Continuous.intervalIntegrable _ 0 1; fun_prop)
      (by apply Continuous.intervalIntegrable _ 0 1; fun_prop)
    exact hpoint
  rw [intervalIntegral.integral_add
    (by apply Continuous.intervalIntegrable _ 0 1; fun_prop)
    (continuous_const.intervalIntegrable _ _), intervalIntegral.integral_const] at hint
  simp only [smul_eq_mul, sub_zero, one_mul] at hint
  have hp' := mul_le_mul_of_nonneg_left hint hp
  unfold mu
  nlinarith

end Berw


namespace Berw

open Filter Set
open scoped BigOperators Topology

/-- The discrete mean is at least the continuous mean at the same tilt. -/
lemma mu_le_discreteTiltMean {p s : ℝ} (hp : 0 ≤ p) (hs : 0 ≤ s)
    {m : ℕ} (hm : 0 < m) : mu p s ≤ discreteTiltMean p s m := by
  have hmreal : (0 : ℝ) < m := by exact_mod_cast hm
  have h := integral_le_right_mesh
    (f := fun u : ℝ ↦ u * Real.exp (s * u)) (by fun_prop)
    (monotoneOn_mul_exp s hs) (j := m) hm
  rw [div_self (ne_of_gt hmreal)] at h
  have hp' := mul_le_mul_of_nonneg_left h hp
  rw [discreteTiltMean_eq_right_mesh]
  exact hp'

/-- Mesh error for the discrete mean at a fixed tilt. -/
lemma discreteTiltMean_sub_own_mu_le {p s : ℝ} (hp : 0 ≤ p) (hs : 0 ≤ s)
    {m : ℕ} (hm : 0 < m) :
    discreteTiltMean p s m - mu p s ≤ p * Real.exp s / m := by
  have hmreal : (0 : ℝ) < m := by exact_mod_cast hm
  have h := right_mesh_sub_integral_le
    (f := fun u : ℝ ↦ u * Real.exp (s * u)) (by fun_prop)
    (monotoneOn_mul_exp s hs) (j := m) hm
  rw [div_self (ne_of_gt hmreal)] at h
  simp only [mul_one, mul_zero, Real.exp_zero, sub_zero] at h
  have hp' := mul_le_mul_of_nonneg_left h hp
  rw [discreteTiltMean_eq_right_mesh]
  unfold mu
  calc
    p * ((1 / (m : ℝ)) * ∑ k ∈ Finset.range m,
      (((k + 1 : ℕ) : ℝ) / m) * Real.exp (s * (((k + 1 : ℕ) : ℝ) / m))) -
        p * ∫ u in (0 : ℝ)..1, u * Real.exp (s * u) =
      p * (((1 / (m : ℝ)) * ∑ k ∈ Finset.range m,
        (((k + 1 : ℕ) : ℝ) / m) * Real.exp (s * (((k + 1 : ℕ) : ℝ) / m))) -
          ∫ u in (0 : ℝ)..1, u * Real.exp (s * u)) := by ring
    _ ≤ p * (Real.exp s / m) := by simpa only [one_mul] using hp'
    _ = p * Real.exp s / m := by ring

/-- One signed side of the `mu_m` approximation. -/
lemma discreteTiltMean_sub_mu_le {p s t : ℝ} (hp : 0 ≤ p) (hs : 0 ≤ s)
    (hst : s ≤ t) {m : ℕ} (hm : 0 < m) :
    discreteTiltMean p s m - mu p t ≤ p * Real.exp t / m := by
  have hmreal : (0 : ℝ) < m := by exact_mod_cast hm
  have hmesh := discreteTiltMean_sub_own_mu_le hp hs hm
  have hmono : mu p s ≤ mu p t := by
    have hInt : (∫ u in (0 : ℝ)..1, u * Real.exp (s * u)) ≤
        ∫ u in (0 : ℝ)..1, u * Real.exp (t * u) := by
      apply intervalIntegral.integral_mono_on (by norm_num)
        (by apply Continuous.intervalIntegrable _ 0 1; fun_prop)
        (by apply Continuous.intervalIntegrable _ 0 1; fun_prop)
      intro u hu
      apply mul_le_mul_of_nonneg_left _ hu.1
      exact Real.exp_monotone (mul_le_mul_of_nonneg_right hst hu.1)
    exact mul_le_mul_of_nonneg_left hInt hp
  have hexp : p * Real.exp s / m ≤ p * Real.exp t / m := by
    apply div_le_div_of_nonneg_right _ hmreal.le
    exact mul_le_mul_of_nonneg_left (Real.exp_monotone hst) hp
  linarith

/-- The other signed side, controlled by the tilt-parameter error. -/
lemma mu_sub_discreteTiltMean_le {p s t : ℝ} (hp : 0 ≤ p) (hs : 0 ≤ s)
    (hst : s ≤ t) (ht : 0 ≤ t) {m : ℕ} (hm : 0 < m) :
    mu p t - discreteTiltMean p s m ≤ p * ((t - s) * Real.exp t) := by
  have hown := mu_le_discreteTiltMean hp hs hm
  have hparam := integral_mul_exp_sub_le hp hst ht (p := p)
  linarith

/-- Absolute `mu_m` error before inserting the discrete-root estimate. -/
lemma abs_discreteTiltMean_sub_mu_le {p s t : ℝ} (hp : 0 ≤ p) (hs : 0 ≤ s)
    (hst : s ≤ t) (ht : 0 ≤ t) {m : ℕ} (hm : 0 < m) :
    |discreteTiltMean p s m - mu p t| ≤
      p * Real.exp t / m + p * ((t - s) * Real.exp t) := by
  have hmreal : (0 : ℝ) < m := by exact_mod_cast hm
  have hu := discreteTiltMean_sub_mu_le hp hs hst hm
  have hl := mu_sub_discreteTiltMean_le hp hs hst ht hm
  apply abs_le.2
  constructor
  · have hnon : 0 ≤ p * Real.exp t / m := by positivity
    linarith
  · have hnon : 0 ≤ p * ((t - s) * Real.exp t) := by positivity
    linarith

/-- Second display of `eq:approx`, with the explicit constant
`exp(lambda)*(p+2*lambda)`. -/
theorem discreteTiltMean_eq_approx {p lambda lambda_m : ℝ} (hp : 0 < p)
    (hlambda : 0 < lambda) (hroot : p * (Real.exp lambda - 1) = lambda)
    {m : ℕ} (hm : 0 < m) (hlambda_m : 0 < lambda_m)
    (hroot_m : tiltSum (p / (m : ℝ)) m lambda_m = 1) :
    |discreteTiltMean p lambda_m m - mu p lambda| ≤
      Real.exp lambda * (p + 2 * lambda) / m := by
  have hmreal : (0 : ℝ) < m := by exact_mod_cast hm
  have hgap := finite_tilt_gap hp hlambda hroot hm hlambda_m hroot_m
  have hle : lambda_m ≤ lambda := by linarith [hgap.1]
  have habs := abs_discreteTiltMean_sub_mu_le hp.le hlambda_m.le hle hlambda.le hm
  have hmul1 := mul_le_mul_of_nonneg_left hgap.2 hp.le
  have hmul2 := mul_le_mul_of_nonneg_right hmul1 (Real.exp_pos lambda).le
  have hmul : p * ((lambda - lambda_m) * Real.exp lambda) ≤
      p * ((2 * lambda / (p * (m : ℝ))) * Real.exp lambda) := by
    simpa only [mul_assoc, mul_left_comm, mul_comm] using hmul2
  calc
    |discreteTiltMean p lambda_m m - mu p lambda| ≤
        p * Real.exp lambda / m + p * ((lambda - lambda_m) * Real.exp lambda) := habs
    _ ≤ p * Real.exp lambda / m +
        p * ((2 * lambda / (p * (m : ℝ))) * Real.exp lambda) :=
      add_le_add le_rfl hmul
    _ = Real.exp lambda * (p + 2 * lambda) / m := by
      field_simp [ne_of_gt hp, ne_of_gt hmreal]

/-- The actual discrete root satisfies both the rate and mean displays of
`eq:approx`, simultaneously and with explicit constants. -/
theorem exists_discrete_root_rate_and_mean_eq_approx {p lambda : ℝ}
    (hp : 0 < p) (hp1 : p < 1) (hlambda : 0 < lambda)
    (hroot : p * (Real.exp lambda - 1) = lambda) {m : ℕ} (hm : 2 ≤ m) :
    ∃ lambda_m : ℝ, 0 < lambda_m ∧
      tiltSum (p / (m : ℝ)) m lambda_m = 1 ∧
      0 ≤ lambda - lambda_m ∧ lambda - lambda_m ≤ 4 / (p ^ 2 * m) ∧
      |discreteTiltMean p lambda_m m - mu p lambda| ≤
        Real.exp lambda * (p + 2 * lambda) / m := by
  obtain ⟨lambda_m, hpos, hroot_m, hgap0, hgap⟩ :=
    exists_discrete_root_eq_approx hp hp1 hlambda hroot hm
  have hmean := discreteTiltMean_eq_approx hp hlambda hroot (by omega : 0 < m)
    hpos hroot_m
  exact ⟨lambda_m, hpos, hroot_m, hgap0, hgap, hmean⟩

end Berw


namespace Berw

open Filter Set
open scoped BigOperators Topology

/-- The algebraic form of `1-y ≤ exp(-y)`. -/
lemma exp_sub_one_le_mul_exp (y : ℝ) : Real.exp y - 1 ≤ y * Real.exp y := by
  have h := Real.add_one_le_exp (-y)
  have hmul := mul_le_mul_of_nonneg_left h (Real.exp_pos y).le
  have hone : Real.exp y * Real.exp (-y) = 1 := by
    rw [← Real.exp_add]
    simp
  nlinarith

/-- A global exponential Lipschitz estimate on `(-∞,M]`. -/
lemma abs_exp_sub_exp_le {a b M : ℝ} (ha : a ≤ M) (hb : b ≤ M) :
    |Real.exp a - Real.exp b| ≤ Real.exp M * |a - b| := by
  have hone_sided : ∀ {x y : ℝ}, x ≤ y → y ≤ M →
      |Real.exp x - Real.exp y| ≤ Real.exp M * |x - y| := by
    intro x y hxy hyM
    have hd : 0 ≤ y - x := sub_nonneg.mpr hxy
    have he := exp_sub_one_le_mul_exp (y - x)
    have hdiff : Real.exp y - Real.exp x ≤ (y - x) * Real.exp y := by
      calc
        Real.exp y - Real.exp x = Real.exp x * (Real.exp (y - x) - 1) := by
          rw [show y = x + (y - x) by ring, Real.exp_add]
          ring
        _ ≤ Real.exp x * ((y - x) * Real.exp (y - x)) :=
          mul_le_mul_of_nonneg_left he (Real.exp_pos _).le
        _ = (y - x) * Real.exp y := by
          rw [show y = x + (y - x) by ring, Real.exp_add]
          ring
    have heM : Real.exp y ≤ Real.exp M := Real.exp_monotone hyM
    have hmod : |x - y| = y - x := by
      simpa only [neg_sub] using abs_of_nonpos (sub_nonpos.mpr hxy)
    have hem : |Real.exp x - Real.exp y| = Real.exp y - Real.exp x := by
      simpa only [neg_sub] using
        abs_of_nonpos (sub_nonpos.mpr (Real.exp_monotone hxy))
    rw [hem, hmod]
    calc
      Real.exp y - Real.exp x ≤ (y - x) * Real.exp y := hdiff
      _ ≤ (y - x) * Real.exp M := mul_le_mul_of_nonneg_left heM hd
      _ = Real.exp M * (y - x) := by ring
  rcases le_total a b with hab | hba
  · exact hone_sided hab hb
  · have h := hone_sided hba ha
    simpa only [abs_sub_comm, mul_comm] using h

/-- Cumulative actual tilted mass through position `j`. -/
noncomputable def cumulativeTilt (p t : ℝ) (m j : ℕ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 j, tiltedMass (p / (m : ℝ)) (Real.exp (-t / m)) k

/-- The cumulative mass is `p` times the partial right exponential mesh. -/
lemma cumulativeTilt_eq_right_mesh (p t : ℝ) (m j : ℕ) :
    cumulativeTilt p t m j = p * ((1 / (m : ℝ)) * ∑ k ∈ Finset.range j,
      Real.exp (t * (((k + 1 : ℕ) : ℝ) / m))) := by
  unfold cumulativeTilt
  rw [← sum_range_shift_one_eq_Icc
    (fun k : ℕ ↦ tiltedMass (p / (m : ℝ)) (Real.exp (-t / m)) k) j]
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _hk
  rw [tiltedMass_exp_neg]
  have hexp : t * (((k + 1 : ℕ) : ℝ) / m) =
      t * (((k + 1 : ℕ) : ℝ)) / m := by ring
  rw [hexp]
  ring

/-- Positive weights dominate the length of their interval. -/
lemma mul_pos_le_weight {p t s : ℝ} (hp : 0 ≤ p) (ht : 0 ≤ t) (hs : 0 ≤ s) :
    p * s ≤ weight p t s := by
  have hInt : (∫ _u in (0 : ℝ)..s, (1 : ℝ)) ≤
      ∫ u in (0 : ℝ)..s, Real.exp (t * u) := by
    apply intervalIntegral.integral_mono_on hs
      (continuous_const.intervalIntegrable _ _)
      (by apply Continuous.intervalIntegrable _ 0 s; fun_prop)
    intro u hu
    exact Real.one_le_exp (mul_nonneg ht hu.1)
  have hInt' : s ≤ ∫ u in (0 : ℝ)..s, Real.exp (t * u) := by
    simpa using hInt
  unfold weight
  exact mul_le_mul_of_nonneg_left hInt' hp

end Berw


namespace Berw

open Filter Set
open scoped BigOperators Topology

/-- Difference between a right-mesh exponent and an exponent in its cell. -/
lemma abs_mesh_exponent_sub_le {s t u x : ℝ} {m : ℕ} (hm : 0 < m)
    (hs : 0 ≤ s) (hst : s ≤ t) (hu : 0 ≤ u) (hu1 : u ≤ 1)
    (hxu : 0 ≤ x - u) (hxu1 : x - u ≤ 1 / (m : ℝ)) :
    |s * x - t * u| ≤ t / m + (t - s) := by
  have hmreal : (0 : ℝ) < m := by exact_mod_cast hm
  have hd : 0 ≤ t - s := sub_nonneg.mpr hst
  have hdiv : s / (m : ℝ) ≤ t / m := div_le_div_of_nonneg_right hst hmreal.le
  calc
    |s * x - t * u| = |s * (x - u) - (t - s) * u| := by
      congr 1
      ring
    _ ≤ |s * (x - u)| + |(t - s) * u| := by
      have h := abs_add_le (s * (x - u)) (-((t - s) * u))
      simpa only [sub_eq_add_neg, abs_neg] using h
    _ = s * (x - u) + (t - s) * u := by
      rw [abs_of_nonneg (mul_nonneg hs hxu), abs_of_nonneg (mul_nonneg hd hu)]
    _ ≤ s * (1 / (m : ℝ)) + (t - s) * 1 :=
      add_le_add (mul_le_mul_of_nonneg_left hxu1 hs)
        (mul_le_mul_of_nonneg_left hu1 hd)
    _ ≤ t / m + (t - s) := by
      simp only [mul_one, mul_one_div]
      linarith

/-- Quantitative exponential error on one right-endpoint mesh cell. -/
lemma abs_right_exp_cell_sub_integral_le {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t)
    (ht : 0 ≤ t) {m j k : ℕ} (hm : 0 < m) (hkj : k < j) (hjm : j ≤ m) :
    |(1 / (m : ℝ)) * Real.exp (s * (((k + 1 : ℕ) : ℝ) / m)) -
        ∫ u in (k : ℝ) / m..((k + 1 : ℕ) : ℝ) / m, Real.exp (t * u)| ≤
      (1 / (m : ℝ)) * (Real.exp t * (t / m + (t - s))) := by
  have hmreal : (0 : ℝ) < m := by exact_mod_cast hm
  have hk1m : k + 1 ≤ m := by omega
  let l : ℝ := (k : ℝ) / m
  let x : ℝ := ((k + 1 : ℕ) : ℝ) / m
  have hl : 0 ≤ l := by dsimp [l]; positivity
  have hx : 0 ≤ x := by dsimp [x]; positivity
  have hlxi : l ≤ x := by
    dsimp [l, x]
    apply div_le_div_of_nonneg_right _ hmreal.le
    exact_mod_cast Nat.le_succ k
  have hx1 : x ≤ 1 := by
    dsimp [x]
    rw [← div_self (ne_of_gt hmreal)]
    apply div_le_div_of_nonneg_right _ hmreal.le
    exact_mod_cast hk1m
  have hsx : s * x ≤ t := by
    calc
      s * x ≤ s * 1 := mul_le_mul_of_nonneg_left hx1 hs
      _ = s := mul_one _
      _ ≤ t := hst
  have hlength : x - l = 1 / (m : ℝ) := by
    dsimp [l, x]
    push_cast
    field_simp
    ring
  have hconst : (1 / (m : ℝ)) * (Real.exp t * (t / m + (t - s))) =
      ∫ _u in l..x, Real.exp t * (t / m + (t - s)) := by
    rw [intervalIntegral.integral_const]
    simp only [smul_eq_mul]
    rw [← hlength, mul_comm]
  have hpoint (u : ℝ) (hu : u ∈ Icc l x) :
      |Real.exp (s * x) - Real.exp (t * u)| ≤
        Real.exp t * (t / m + (t - s)) := by
    have hu0 : 0 ≤ u := hl.trans hu.1
    have hu1 : u ≤ 1 := hu.2.trans hx1
    have htu : t * u ≤ t := by
      calc
        t * u ≤ t * 1 := mul_le_mul_of_nonneg_left hu1 ht
        _ = t := mul_one _
    have hexp := abs_exp_sub_exp_le hsx htu
    have hxu : 0 ≤ x - u := sub_nonneg.mpr hu.2
    have hxu1 : x - u ≤ 1 / (m : ℝ) := by
      rw [← hlength]
      exact sub_le_sub_left hu.1 x
    have harg := abs_mesh_exponent_sub_le hm hs hst hu0 hu1 hxu hxu1
    exact hexp.trans (mul_le_mul_of_nonneg_left harg (Real.exp_pos _).le)
  change |(1 / (m : ℝ)) * Real.exp (s * x) - ∫ u in l..x, Real.exp (t * u)| ≤ _
  have hfirst : (1 / (m : ℝ)) * Real.exp (s * x) =
      ∫ _u in l..x, Real.exp (s * x) := by
    rw [intervalIntegral.integral_const]
    simp only [smul_eq_mul]
    rw [← hlength, mul_comm]
  rw [hfirst, ← intervalIntegral.integral_sub
    (continuous_const.intervalIntegrable _ _)
    (by apply Continuous.intervalIntegrable _ l x; fun_prop)]
  calc
    |∫ u in l..x, (Real.exp (s * x) - Real.exp (t * u))| ≤
        ∫ u in l..x, |Real.exp (s * x) - Real.exp (t * u)| :=
      intervalIntegral.abs_integral_le_integral_abs hlxi
    _ ≤ ∫ _u in l..x, Real.exp t * (t / m + (t - s)) := by
      apply intervalIntegral.integral_mono_on hlxi
        (by apply Continuous.intervalIntegrable _ l x; fun_prop)
        (continuous_const.intervalIntegrable _ _)
      exact hpoint
    _ = (1 / (m : ℝ)) * (Real.exp t * (t / m + (t - s))) := hconst.symm

end Berw


namespace Berw

open Filter Set
open scoped BigOperators Topology

/-- Absolute error for the partial cumulative tilted mass, before inserting
the root separation bound. -/
lemma abs_cumulativeTilt_sub_weight_le {p s t : ℝ} (hp : 0 ≤ p) (hs : 0 ≤ s)
    (hst : s ≤ t) (ht : 0 ≤ t) {m j : ℕ} (hm : 0 < m) (hjm : j ≤ m) :
    |cumulativeTilt p s m j - weight p t ((j : ℝ) / m)| ≤
      p * ((j : ℝ) / m) * (Real.exp t * (t / m + (t - s))) := by
  have hmreal : (0 : ℝ) < m := by exact_mod_cast hm
  let A : ℕ → ℝ := fun k ↦ (1 / (m : ℝ)) *
    Real.exp (s * (((k + 1 : ℕ) : ℝ) / m))
  let I : ℕ → ℝ := fun k ↦
    ∫ u in (k : ℝ) / m..((k + 1 : ℕ) : ℝ) / m, Real.exp (t * u)
  have hsumint : (∑ k ∈ Finset.range j, I k) =
      ∫ u in (0 : ℝ)..(j : ℝ) / m, Real.exp (t * u) := by
    simpa [I] using (intervalIntegral.sum_integral_adjacent_intervals
      (f := fun u : ℝ ↦ Real.exp (t * u)) (a := fun k : ℕ ↦ (k : ℝ) / m)
      (n := j) (fun k _hk ↦ by
        apply Continuous.intervalIntegrable _ _ _
        fun_prop))
  have hdecomp : cumulativeTilt p s m j - weight p t ((j : ℝ) / m) =
      p * ∑ k ∈ Finset.range j, (A k - I k) := by
    rw [cumulativeTilt_eq_right_mesh]
    unfold weight
    rw [← hsumint, Finset.sum_sub_distrib]
    dsimp [A]
    rw [← Finset.mul_sum]
    ring
  have htri := Finset.abs_sum_le_sum_abs (fun k ↦ A k - I k) (Finset.range j)
  have hcell : ∀ k ∈ Finset.range j, |A k - I k| ≤
      (1 / (m : ℝ)) * (Real.exp t * (t / m + (t - s))) := by
    intro k hk
    have hkj : k < j := Finset.mem_range.mp hk
    exact abs_right_exp_cell_sub_integral_le hs hst ht hm hkj hjm
  have hsum := Finset.sum_le_sum hcell
  rw [hdecomp, abs_mul, abs_of_nonneg hp]
  calc
    p * |∑ k ∈ Finset.range j, (A k - I k)| ≤
        p * ∑ k ∈ Finset.range j, |A k - I k| :=
      mul_le_mul_of_nonneg_left htri hp
    _ ≤ p * ∑ _k ∈ Finset.range j,
        (1 / (m : ℝ)) * (Real.exp t * (t / m + (t - s))) :=
      mul_le_mul_of_nonneg_left hsum hp
    _ = p * ((j : ℝ) / m) * (Real.exp t * (t / m + (t - s))) := by
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      ring


end Berw


namespace Berw

open Filter Set
open scoped BigOperators Topology

/-- The cumulative error is relative to `w(j/m)`, including at `j=1`. -/
lemma abs_cumulativeTilt_sub_weight_relative {p s t : ℝ} (hp : 0 ≤ p) (hs : 0 ≤ s)
    (hst : s ≤ t) (ht : 0 ≤ t) {m j : ℕ} (hm : 0 < m) (hjm : j ≤ m) :
    |cumulativeTilt p s m j - weight p t ((j : ℝ) / m)| ≤
      weight p t ((j : ℝ) / m) * (Real.exp t * (t / m + (t - s))) := by
  have hmreal : (0 : ℝ) < m := by exact_mod_cast hm
  have habs := abs_cumulativeTilt_sub_weight_le hp hs hst ht hm hjm
  have hw := mul_pos_le_weight hp ht (show 0 ≤ (j : ℝ) / m by positivity)
  have hE : 0 ≤ Real.exp t * (t / m + (t - s)) := by
    apply mul_nonneg (Real.exp_pos _).le
    exact add_nonneg (div_nonneg ht hmreal.le) (sub_nonneg.mpr hst)
  exact habs.trans (mul_le_mul_of_nonneg_right hw hE)

/-- Third display of `eq:approx` in an explicit additive relative form:
`|cumulative-w| ≤ w * (exp(lambda)*(lambda+2*lambda/p)/m)`.
This is exactly a `1+O(1/m)` relative approximation because `w≥0`. -/
theorem cumulativeTilt_relative_eq_approx {p lambda lambda_m : ℝ} (hp : 0 < p)
    (hlambda : 0 < lambda) (hroot : p * (Real.exp lambda - 1) = lambda)
    {m j : ℕ} (hm : 0 < m) (hjm : j ≤ m) (hlambda_m : 0 < lambda_m)
    (hroot_m : tiltSum (p / (m : ℝ)) m lambda_m = 1) :
    |cumulativeTilt p lambda_m m j - weight p lambda ((j : ℝ) / m)| ≤
      weight p lambda ((j : ℝ) / m) *
        (Real.exp lambda * (lambda + 2 * lambda / p) / m) := by
  have hmreal : (0 : ℝ) < m := by exact_mod_cast hm
  have hgap := finite_tilt_gap hp hlambda hroot hm hlambda_m hroot_m
  have hle : lambda_m ≤ lambda := by linarith [hgap.1]
  have hprelim := abs_cumulativeTilt_sub_weight_relative hp.le hlambda_m.le hle
    hlambda.le hm hjm
  have hgap' : lambda - lambda_m ≤ (2 * lambda / p) / m := by
    calc
      lambda - lambda_m ≤ 2 * lambda / (p * (m : ℝ)) := hgap.2
      _ = (2 * lambda / p) / m := by ring
  have harg : lambda / m + (lambda - lambda_m) ≤
      (lambda + 2 * lambda / p) / m := by
    calc
      lambda / m + (lambda - lambda_m) ≤ lambda / m + (2 * lambda / p) / m :=
        add_le_add le_rfl hgap'
      _ = (lambda + 2 * lambda / p) / m := by ring
  have hE : Real.exp lambda * (lambda / m + (lambda - lambda_m)) ≤
      Real.exp lambda * (lambda + 2 * lambda / p) / m := by
    simpa only [mul_div_assoc] using
      mul_le_mul_of_nonneg_left harg (Real.exp_pos lambda).le
  have hwbase := mul_pos_le_weight hp.le hlambda.le
    (show 0 ≤ (j : ℝ) / m by positivity)
  have hw0 : 0 ≤ weight p lambda ((j : ℝ) / m) := by
    have : 0 ≤ p * ((j : ℝ) / m) := by positivity
    exact this.trans hwbase
  exact hprelim.trans (mul_le_mul_of_nonneg_left hE hw0)

/-- Complete quantitative content of `eq:approx`: the same actual discrete
root satisfies the rate, mean, and uniform cumulative relative-mass bounds. -/
theorem exists_discrete_root_all_eq_approx {p lambda : ℝ}
    (hp : 0 < p) (hp1 : p < 1) (hlambda : 0 < lambda)
    (hroot : p * (Real.exp lambda - 1) = lambda) {m : ℕ} (hm : 2 ≤ m) :
    ∃ lambda_m : ℝ, 0 < lambda_m ∧
      tiltSum (p / (m : ℝ)) m lambda_m = 1 ∧
      0 ≤ lambda - lambda_m ∧ lambda - lambda_m ≤ 4 / (p ^ 2 * m) ∧
      |discreteTiltMean p lambda_m m - mu p lambda| ≤
        Real.exp lambda * (p + 2 * lambda) / m ∧
      ∀ j : ℕ, 1 ≤ j → j ≤ m →
        |cumulativeTilt p lambda_m m j - weight p lambda ((j : ℝ) / m)| ≤
          weight p lambda ((j : ℝ) / m) *
            (Real.exp lambda * (lambda + 2 * lambda / p) / m) := by
  obtain ⟨lambda_m, hpos, hroot_m, hgap0, hgap, hmean⟩ :=
    exists_discrete_root_rate_and_mean_eq_approx hp hp1 hlambda hroot hm
  refine ⟨lambda_m, hpos, hroot_m, hgap0, hgap, hmean, ?_⟩
  intro j _hj hjm
  exact cumulativeTilt_relative_eq_approx hp hlambda hroot (by omega : 0 < m)
    hjm hpos hroot_m

end Berw


namespace Berw

open Filter Set
open scoped BigOperators Topology

lemma weight_pos_of_pos {p t s : ℝ} (hp : 0 < p) (ht : 0 ≤ t) (hs : 0 < s) :
    0 < weight p t s :=
  (mul_pos hp hs).trans_le (mul_pos_le_weight hp.le ht hs.le)

/-- Literal relative-error form of the third display of `eq:approx`.  The
hypothesis `1 ≤ j` makes the denominator strictly positive, including the
smallest case `j=1`. -/
theorem cumulativeTilt_relative_ratio_eq_approx {p lambda lambda_m : ℝ}
    (hp : 0 < p) (hlambda : 0 < lambda)
    (hroot : p * (Real.exp lambda - 1) = lambda) {m j : ℕ}
    (hm : 0 < m) (hj : 1 ≤ j) (hjm : j ≤ m) (hlambda_m : 0 < lambda_m)
    (hroot_m : tiltSum (p / (m : ℝ)) m lambda_m = 1) :
    |cumulativeTilt p lambda_m m j / weight p lambda ((j : ℝ) / m) - 1| ≤
      Real.exp lambda * (lambda + 2 * lambda / p) / m := by
  have hmreal : (0 : ℝ) < m := by exact_mod_cast hm
  have hjreal : (0 : ℝ) < j := by exact_mod_cast (by omega : 0 < j)
  have hjs : 0 < (j : ℝ) / m := div_pos hjreal hmreal
  have hw := weight_pos_of_pos hp hlambda.le hjs
  have habs := cumulativeTilt_relative_eq_approx hp hlambda hroot hm hjm
    hlambda_m hroot_m
  have hid : cumulativeTilt p lambda_m m j / weight p lambda ((j : ℝ) / m) - 1 =
      (cumulativeTilt p lambda_m m j - weight p lambda ((j : ℝ) / m)) /
        weight p lambda ((j : ℝ) / m) := by
    field_simp [ne_of_gt hw]
  rw [hid, abs_div, abs_of_pos hw]
  apply (div_le_iff₀ hw).2
  simpa only [mul_comm] using habs

end Berw
