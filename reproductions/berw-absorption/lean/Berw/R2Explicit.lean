import Berw.FullMGF
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta

/-!
# R2: the explicit half-parameter Mittag--Leffler/Gaussian calculation

This file specializes the genuine full-history limit `fullLimit` from R23 at
`p = 1/2`.  It proves the manuscript's all-real Gaussian half-line MGF, its
complementary-tail mixed-absorption CDF, and every integer moment.  The MGF
and moments are also identified with those of `|X|` for
`X ~ gaussianReal 0 2`.

No convergence of switched-window absorption times is assumed here.  That
input belongs to R12/R16; this file proves the explicit limiting law formula
that such a convergence result consumes.
-/

open scoped BigOperators ENNReal NNReal Topology unitInterval
open Filter MeasureTheory ProbabilityTheory Preorder Set

namespace Berw

lemma R2_quarter_rpow (k : ℕ) :
    (1 / 4 : ℝ) ^ (-((k : ℝ) + 1) / 2) = (2 : ℝ) ^ (k + 1) := by
  have hbase : (1 / 4 : ℝ) = (2 : ℝ) ^ (-2 : ℝ) := by
    rw [Real.rpow_neg (by positivity), Real.rpow_two]
    norm_num
  rw [hbase, ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ 2)]
  rw [show (-2 : ℝ) * (-((k : ℝ) + 1) / 2) = ((k + 1 : ℕ) : ℝ) by
    push_cast
    ring]
  exact Real.rpow_natCast _ _

lemma R2_gamma_duplication (k : ℕ) :
    Real.Gamma (((k : ℝ) + 1) / 2) * Real.Gamma (1 + (k : ℝ) / 2) =
      (k.factorial : ℝ) * (2 : ℝ) ^ (-(k : ℝ)) * Real.sqrt Real.pi := by
  have h := Real.Gamma_mul_Gamma_add_half (((k : ℝ) + 1) / 2)
  rw [show 2 * (((k : ℝ) + 1) / 2) = (k : ℝ) + 1 by ring,
    Real.Gamma_nat_eq_factorial] at h
  have h₁ : (((k : ℝ) + 1) / 2) + 1 / 2 = 1 + (k : ℝ) / 2 := by ring
  have h₂ : 1 - ((k : ℝ) + 1) = -(k : ℝ) := by ring
  rw [h₁, h₂] at h
  exact h

lemma R2_halfLine_power_integral (k : ℕ) :
    ∫ u in Set.Ioi (0 : ℝ), u ^ k * Real.exp (-u ^ 2 / 4) =
      (2 : ℝ) ^ (k + 1) * (1 / 2 : ℝ) * Real.Gamma (((k : ℝ) + 1) / 2) := by
  have h := integral_rpow_mul_exp_neg_mul_rpow
    (p := (2 : ℝ)) (q := (k : ℝ)) (b := (1 / 4 : ℝ))
    (by positivity)
    (by have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k; linarith)
    (by positivity)
  simp only [Real.rpow_natCast, Real.rpow_two] at h
  rw [R2_quarter_rpow] at h
  rw [← h]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro u hu
  ring_nf

lemma R2_halfLine_series_coefficient (t : ℝ) (k : ℕ) :
    ∫ u in Set.Ioi (0 : ℝ),
      (t * u) ^ k / (k.factorial : ℝ) *
        ((Real.sqrt Real.pi)⁻¹ * Real.exp (-u ^ 2 / 4)) =
      t ^ k / Real.Gamma (1 + (k : ℝ) / 2) := by
  have hG : Real.Gamma (1 + (k : ℝ) / 2) ≠ 0 := by
    apply ne_of_gt (Real.Gamma_pos_of_pos _)
    positivity
  have hfact : (k.factorial : ℝ) ≠ 0 := by positivity
  have hpi : Real.sqrt Real.pi ≠ 0 := by positivity
  have htwo : (2 : ℝ) ^ (-(k : ℝ)) = ((2 : ℝ) ^ k)⁻¹ := by
    rw [Real.rpow_neg (by positivity), Real.rpow_natCast]
  have hGamma : Real.Gamma (((k : ℝ) + 1) / 2) =
      ((k.factorial : ℝ) * (2 : ℝ) ^ (-(k : ℝ)) * Real.sqrt Real.pi) /
        Real.Gamma (1 + (k : ℝ) / 2) :=
    (eq_div_iff hG).2 (R2_gamma_duplication k)
  calc
    (∫ u in Set.Ioi (0 : ℝ),
      (t * u) ^ k / (k.factorial : ℝ) *
        ((Real.sqrt Real.pi)⁻¹ * Real.exp (-u ^ 2 / 4))) =
        (t ^ k / (k.factorial : ℝ) * (Real.sqrt Real.pi)⁻¹) *
          ∫ u in Set.Ioi (0 : ℝ), u ^ k * Real.exp (-u ^ 2 / 4) := by
      rw [← integral_const_mul]
      apply setIntegral_congr_fun measurableSet_Ioi
      intro u hu
      dsimp only
      rw [mul_pow]
      ring
    _ = (t ^ k / (k.factorial : ℝ) * (Real.sqrt Real.pi)⁻¹) *
        ((2 : ℝ) ^ (k + 1) * (1 / 2 : ℝ) *
          Real.Gamma (((k : ℝ) + 1) / 2)) := by rw [R2_halfLine_power_integral]
    _ = t ^ k / Real.Gamma (1 + (k : ℝ) / 2) := by
      rw [hGamma, htwo, pow_succ]
      field_simp [hfact, hpi, hG]

lemma R2_halfLine_term_integrable (t : ℝ) (k : ℕ) :
    IntegrableOn (fun u : ℝ =>
      (t * u) ^ k / (k.factorial : ℝ) *
        ((Real.sqrt Real.pi)⁻¹ * Real.exp (-u ^ 2 / 4))) (Set.Ioi 0) := by
  have hk : (-1 : ℝ) < (k : ℝ) := by
    have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    linarith
  have hbase : IntegrableOn (fun u : ℝ => u ^ k * Real.exp (-u ^ 2 / 4))
      (Set.Ioi 0) := by
    apply (integrableOn_rpow_mul_exp_neg_mul_sq
      (b := (1 / 4 : ℝ)) (s := (k : ℝ)) (by positivity) hk).congr_fun
      _ measurableSet_Ioi
    intro u hu
    dsimp only
    rw [Real.rpow_natCast]
    congr 2
    ring
  have hscaled : IntegrableOn (fun u : ℝ =>
      (t ^ k / (k.factorial : ℝ) * (Real.sqrt Real.pi)⁻¹) *
        (u ^ k * Real.exp (-u ^ 2 / 4))) (Set.Ioi 0) := hbase.const_mul _
  refine hscaled.congr_fun ?_ measurableSet_Ioi
  intro u hu
  dsimp only
  rw [mul_pow]
  ring

lemma R2_integral_norm_halfLine_term (t : ℝ) (k : ℕ) :
    ∫ u in Set.Ioi (0 : ℝ), ‖(t * u) ^ k / (k.factorial : ℝ) *
      ((Real.sqrt Real.pi)⁻¹ * Real.exp (-u ^ 2 / 4))‖ =
      |t| ^ k / Real.Gamma (1 + (k : ℝ) / 2) := by
  calc
    (∫ u in Set.Ioi (0 : ℝ), ‖(t * u) ^ k / (k.factorial : ℝ) *
      ((Real.sqrt Real.pi)⁻¹ * Real.exp (-u ^ 2 / 4))‖) =
        ∫ u in Set.Ioi (0 : ℝ), (|t| * u) ^ k / (k.factorial : ℝ) *
          ((Real.sqrt Real.pi)⁻¹ * Real.exp (-u ^ 2 / 4)) := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      have hu0 : (0 : ℝ) ≤ u := le_of_lt hu
      have hexp : (0 : ℝ) ≤ Real.exp (-u ^ 2 / 4) := (Real.exp_pos _).le
      have hspi : (0 : ℝ) ≤ (Real.sqrt Real.pi)⁻¹ := by positivity
      simp only [norm_mul, norm_div, norm_pow, Real.norm_eq_abs]
      rw [abs_of_nonneg hu0, abs_of_nonneg hexp, abs_of_nonneg hspi,
        abs_of_nonneg (by positivity : (0 : ℝ) ≤ (k.factorial : ℝ))]
    _ = |t| ^ k / Real.Gamma (1 + (k : ℝ) / 2) :=
      R2_halfLine_series_coefficient |t| k

lemma R2_summable_integral_norm_halfLine_term (t : ℝ) :
    Summable (fun k : ℕ => ∫ u in Set.Ioi (0 : ℝ),
      ‖(t * u) ^ k / (k.factorial : ℝ) *
        ((Real.sqrt Real.pi)⁻¹ * Real.exp (-u ^ 2 / 4))‖) := by
  apply (summable_abs_pow_div_gamma (p := (1 / 2 : ℝ)) (by norm_num) |t|).congr
  intro k
  rw [R2_integral_norm_halfLine_term]
  have harg : 1 + (1 / 2 : ℝ) * (k : ℝ) = 1 + (k : ℝ) / 2 := by ring
  rw [harg, abs_abs]

lemma R2_tsum_halfLine_term (t u : ℝ) :
    (∑' k : ℕ, (t * u) ^ k / (k.factorial : ℝ) *
      ((Real.sqrt Real.pi)⁻¹ * Real.exp (-u ^ 2 / 4))) =
      (Real.sqrt Real.pi)⁻¹ * Real.exp (t * u - u ^ 2 / 4) := by
  have hfun : (fun k : ℕ => (t * u) ^ k / (k.factorial : ℝ) *
      ((Real.sqrt Real.pi)⁻¹ * Real.exp (-u ^ 2 / 4))) =
      (fun k : ℕ => ((t * u) ^ k / (k.factorial : ℝ)) *
        ((Real.sqrt Real.pi)⁻¹ * Real.exp (-u ^ 2 / 4))) := rfl
  rw [hfun, tsum_mul_right]
  have hexp : (∑' k : ℕ, (t * u) ^ k / (k.factorial : ℝ)) =
      Real.exp (t * u) := by
    rw [Real.exp_eq_exp_ℝ]
    exact (congrFun NormedSpace.exp_eq_tsum_div (t * u)).symm
  rw [hexp]
  calc
    Real.exp (t * u) * ((Real.sqrt Real.pi)⁻¹ * Real.exp (-u ^ 2 / 4)) =
        (Real.sqrt Real.pi)⁻¹ * (Real.exp (t * u) * Real.exp (-u ^ 2 / 4)) := by ring
    _ = (Real.sqrt Real.pi)⁻¹ * Real.exp (t * u - u ^ 2 / 4) := by
      rw [← Real.exp_add]
      congr 2
      ring

lemma R2_half_mgf_series (t : ℝ) :
    ∫ u in Set.Ioi (0 : ℝ),
      (Real.sqrt Real.pi)⁻¹ * Real.exp (t * u - u ^ 2 / 4) =
      ∑' k : ℕ, t ^ k / Real.Gamma (1 + (k : ℝ) / 2) := by
  calc
    (∫ u in Set.Ioi (0 : ℝ),
      (Real.sqrt Real.pi)⁻¹ * Real.exp (t * u - u ^ 2 / 4)) =
        ∫ u in Set.Ioi (0 : ℝ), ∑' k : ℕ,
          (t * u) ^ k / (k.factorial : ℝ) *
            ((Real.sqrt Real.pi)⁻¹ * Real.exp (-u ^ 2 / 4)) := by
      apply integral_congr_ae
      filter_upwards with u
      exact (R2_tsum_halfLine_term t u).symm
    _ = ∑' k : ℕ, ∫ u in Set.Ioi (0 : ℝ),
          (t * u) ^ k / (k.factorial : ℝ) *
            ((Real.sqrt Real.pi)⁻¹ * Real.exp (-u ^ 2 / 4)) :=
      (integral_tsum_of_summable_integral_norm
        (fun k => R2_halfLine_term_integrable t k)
        (R2_summable_integral_norm_halfLine_term t)).symm
    _ = ∑' k : ℕ, t ^ k / Real.Gamma (1 + (k : ℝ) / 2) :=
      tsum_congr (fun k => R2_halfLine_series_coefficient t k)

lemma R2_actual_half_mgf_aux {p : I} (hp₀ : 0 < (p : ℝ)) (hp₁ : (p : ℝ) < 1)
    (hp : (p : ℝ) = 1 / 2) (t : ℝ) :
    ∫ ω, Real.exp (t * fullLimit p ω) ∂fullMeasure p =
      (Real.sqrt Real.pi)⁻¹ * ∫ u in Set.Ioi (0 : ℝ),
        Real.exp (t * u - u ^ 2 / 4) := by
  calc
    (∫ ω, Real.exp (t * fullLimit p ω) ∂fullMeasure p) =
        ∑' k : ℕ, t ^ k / Real.Gamma (1 + (p : ℝ) * (k : ℝ)) :=
      integral_exp_fullLimit hp₀ hp₁ t
    _ = ∑' k : ℕ, t ^ k / Real.Gamma (1 + (k : ℝ) / 2) := by
      apply tsum_congr
      intro k
      rw [hp]
      congr 2
      ring
    _ = ∫ u in Set.Ioi (0 : ℝ),
        (Real.sqrt Real.pi)⁻¹ * Real.exp (t * u - u ^ 2 / 4) :=
      (R2_half_mgf_series t).symm
    _ = (Real.sqrt Real.pi)⁻¹ * ∫ u in Set.Ioi (0 : ℝ),
        Real.exp (t * u - u ^ 2 / 4) := by rw [integral_const_mul]

lemma R2_actual_half_moment_aux {p : I} (hp₀ : 0 < (p : ℝ)) (hp₁ : (p : ℝ) < 1)
    (hp : (p : ℝ) = 1 / 2) (k : ℕ) :
    ∫ ω, (fullLimit p ω) ^ k ∂fullMeasure p =
      (2 : ℝ) ^ k * Real.Gamma (((k : ℝ) + 1) / 2) / Real.sqrt Real.pi := by
  rw [integral_fullLimit_pow hp₀ hp₁, hp]
  have hG : Real.Gamma (1 + (k : ℝ) / 2) ≠ 0 := by
    apply ne_of_gt (Real.Gamma_pos_of_pos _)
    positivity
  have hpi : Real.sqrt Real.pi ≠ 0 := by positivity
  have hdup := R2_gamma_duplication k
  have htwo : (2 : ℝ) ^ (-(k : ℝ)) = ((2 : ℝ) ^ k)⁻¹ := by
    rw [Real.rpow_neg (by positivity), Real.rpow_natCast]
  rw [htwo] at hdup
  have harg : 1 + (1 / 2 : ℝ) * (k : ℝ) = 1 + (k : ℝ) / 2 := by ring
  rw [harg]
  apply (div_eq_div_iff hG hpi).2
  calc
    (k.factorial : ℝ) * Real.sqrt Real.pi =
        (2 : ℝ) ^ k * ((k.factorial : ℝ) * ((2 : ℝ) ^ k)⁻¹ *
          Real.sqrt Real.pi) := by
      field_simp
    _ = (2 : ℝ) ^ k * (Real.Gamma (((k : ℝ) + 1) / 2) *
        Real.Gamma (1 + (k : ℝ) / 2)) := by rw [hdup]
    _ = (2 : ℝ) ^ k * Real.Gamma (((k : ℝ) + 1) / 2) *
        Real.Gamma (1 + (k : ℝ) / 2) := by ring

lemma R2_gaussianPDFReal_variance_two (x : ℝ) :
    gaussianPDFReal 0 2 x = (2 * Real.sqrt Real.pi)⁻¹ * Real.exp (-x ^ 2 / 4) := by
  have hsqrt : √(2 * Real.pi * (2 : ℝ)) = 2 * Real.sqrt Real.pi := by
    rw [show (2 * Real.pi * (2 : ℝ)) = 4 * Real.pi by ring]
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)]
    norm_num
  simp only [gaussianPDFReal, sub_zero, NNReal.coe_ofNat]
  rw [hsqrt]
  congr 2
  norm_num

lemma R2_integral_abs_gaussian_variance_two (g : ℝ → ℝ) :
    ∫ x, g |x| ∂gaussianReal 0 2 =
      (Real.sqrt Real.pi)⁻¹ * ∫ u in Set.Ioi (0 : ℝ),
        Real.exp (-u ^ 2 / 4) * g u := by
  have hpi : Real.sqrt Real.pi ≠ 0 := by positivity
  rw [integral_gaussianReal_eq_integral_smul
    (by norm_num : (2 : ℝ≥0) ≠ 0)]
  simp only [smul_eq_mul, R2_gaussianPDFReal_variance_two]
  calc
    (∫ x : ℝ, (2 * Real.sqrt Real.pi)⁻¹ * Real.exp (-x ^ 2 / 4) * g |x|) =
        (2 * Real.sqrt Real.pi)⁻¹ * ∫ x : ℝ,
          Real.exp (-x ^ 2 / 4) * g |x| := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards with x
      ring
    _ = (2 * Real.sqrt Real.pi)⁻¹ *
        (2 * ∫ u in Set.Ioi (0 : ℝ), Real.exp (-u ^ 2 / 4) * g u) := by
      have hcomp := integral_comp_abs (f := fun u : ℝ => Real.exp (-u ^ 2 / 4) * g u)
      simp only [sq_abs] at hcomp
      rw [hcomp]
    _ = (Real.sqrt Real.pi)⁻¹ * ∫ u in Set.Ioi (0 : ℝ),
        Real.exp (-u ^ 2 / 4) * g u := by
      field_simp [hpi]

lemma R2_gaussian_abs_exp_integrable (t : ℝ) :
    Integrable (fun x : ℝ => Real.exp (t * |x|)) (gaussianReal 0 2) := by
  have hp : Integrable (fun x : ℝ => Real.exp (t * x)) (gaussianReal 0 2) :=
    integrable_exp_mul_gaussianReal t
  have hn : Integrable (fun x : ℝ => Real.exp ((-t) * x)) (gaussianReal 0 2) :=
    integrable_exp_mul_gaussianReal (-t)
  apply (hp.add hn).mono' (by fun_prop)
  filter_upwards with x
  rw [Real.norm_of_nonneg (Real.exp_pos _).le]
  by_cases hx : 0 ≤ x
  · rw [abs_of_nonneg hx]
    exact le_add_of_nonneg_right (Real.exp_pos _).le
  · have hx' : x ≤ 0 := le_of_not_ge hx
    rw [abs_of_nonpos hx', mul_neg, ← neg_mul]
    exact le_add_of_nonneg_left (Real.exp_pos _).le

lemma R2_gaussian_abs_mgf (t : ℝ) :
    ∫ x, Real.exp (t * |x|) ∂gaussianReal 0 2 =
      (Real.sqrt Real.pi)⁻¹ * ∫ u in Set.Ioi (0 : ℝ),
        Real.exp (t * u - u ^ 2 / 4) := by
  change (∫ x, (fun u : ℝ => Real.exp (t * u)) |x| ∂gaussianReal 0 2) = _
  rw [R2_integral_abs_gaussian_variance_two (g := fun u : ℝ => Real.exp (t * u))]
  congr 1
  apply integral_congr_ae
  filter_upwards with u
  rw [← Real.exp_add]
  congr 1
  ring

lemma R2_gaussian_abs_moment (k : ℕ) :
    ∫ x, |x| ^ k ∂gaussianReal 0 2 =
      (2 : ℝ) ^ k * Real.Gamma (((k : ℝ) + 1) / 2) / Real.sqrt Real.pi := by
  change (∫ x, (fun u : ℝ => u ^ k) |x| ∂gaussianReal 0 2) = _
  rw [R2_integral_abs_gaussian_variance_two (g := fun u : ℝ => u ^ k)]
  have h := R2_halfLine_power_integral k
  calc
    (Real.sqrt Real.pi)⁻¹ * ∫ u in Set.Ioi (0 : ℝ),
        Real.exp (-u ^ 2 / 4) * u ^ k =
      (Real.sqrt Real.pi)⁻¹ * ∫ u in Set.Ioi (0 : ℝ),
        u ^ k * Real.exp (-u ^ 2 / 4) := by
        congr 1
        apply integral_congr_ae
        filter_upwards with u
        ring
    _ = (Real.sqrt Real.pi)⁻¹ *
        ((2 : ℝ) ^ (k + 1) * (1 / 2 : ℝ) *
          Real.Gamma (((k : ℝ) + 1) / 2)) := by rw [h]
    _ = (2 : ℝ) ^ k * Real.Gamma (((k : ℝ) + 1) / 2) /
        Real.sqrt Real.pi := by
      rw [pow_succ]
      ring

lemma R2_actual_half_mgf_eq_gaussian_aux {p : I} (hp₀ : 0 < (p : ℝ))
    (hp₁ : (p : ℝ) < 1) (hp : (p : ℝ) = 1 / 2) (t : ℝ) :
    ∫ ω, Real.exp (t * fullLimit p ω) ∂fullMeasure p =
      ∫ x, Real.exp (t * |x|) ∂gaussianReal 0 2 := by
  rw [R2_actual_half_mgf_aux hp₀ hp₁ hp, R2_gaussian_abs_mgf]

lemma R2_actual_half_moment_eq_gaussian_aux {p : I} (hp₀ : 0 < (p : ℝ))
    (hp₁ : (p : ℝ) < 1) (hp : (p : ℝ) = 1 / 2) (k : ℕ) :
    ∫ ω, (fullLimit p ω) ^ k ∂fullMeasure p =
      ∫ x, |x| ^ k ∂gaussianReal 0 2 := by
  rw [R2_actual_half_moment_aux hp₀ hp₁ hp, R2_gaussian_abs_moment]

lemma R2_shift_tail (f : ℝ → ℝ) (q : ℝ) :
    ∫ v in Set.Ioi (0 : ℝ), f (q + v) = ∫ w in Set.Ioi q, f w := by
  rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi]
  let F : ℝ → ℝ := Set.indicator (Set.Ioi q) f
  have hpoint : (fun v : ℝ => Set.indicator (Set.Ioi 0) (fun v => f (q + v)) v) =
      (fun v => F (q + v)) := by
    funext v
    by_cases hv : 0 < v
    · have hv' : q < q + v := by linarith
      simp [F, hv, hv']
    · have hv' : ¬q < q + v := by linarith
      simp [F, hv, hv']
  rw [hpoint]
  exact integral_add_left_eq_self F q

lemma R2_shift_scale_tail (f : ℝ → ℝ) (q : ℝ) :
    ∫ u in Set.Ioi (0 : ℝ), f (q + u / 2) =
      2 * ∫ w in Set.Ioi q, f w := by
  have h := integral_comp_mul_left_Ioi (fun v : ℝ => f (q + v)) 0
    (by norm_num : (0 : ℝ) < 1 / 2)
  simp only [mul_zero] at h
  rw [R2_shift_tail f q] at h
  simpa [smul_eq_mul, div_eq_mul_inv, mul_comm] using h

lemma R2_completed_square_tail (q : ℝ) :
    ∫ u in Set.Ioi (0 : ℝ), Real.exp (-q * u - u ^ 2 / 4) =
      2 * Real.exp (q ^ 2) * ∫ v in Set.Ioi q, Real.exp (-v ^ 2) := by
  calc
    (∫ u in Set.Ioi (0 : ℝ), Real.exp (-q * u - u ^ 2 / 4)) =
        Real.exp (q ^ 2) * ∫ u in Set.Ioi (0 : ℝ),
          Real.exp (-(q + u / 2) ^ 2) := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards with u
      rw [← Real.exp_add]
      congr 1
      ring
    _ = Real.exp (q ^ 2) * (2 * ∫ v in Set.Ioi q, Real.exp (-v ^ 2)) := by
      rw [R2_shift_scale_tail (fun v : ℝ => Real.exp (-v ^ 2)) q]
    _ = 2 * Real.exp (q ^ 2) * ∫ v in Set.Ioi q, Real.exp (-v ^ 2) := by ring

lemma R2_actual_half_laplace_tail_aux {p : I} (hp₀ : 0 < (p : ℝ))
    (hp₁ : (p : ℝ) < 1) (hp : (p : ℝ) = 1 / 2) (q : ℝ) :
    ∫ ω, Real.exp ((-q) * fullLimit p ω) ∂fullMeasure p =
      Real.exp (q ^ 2) * (2 / Real.sqrt Real.pi) *
        ∫ v in Set.Ioi q, Real.exp (-v ^ 2) := by
  rw [R2_actual_half_mgf_aux hp₀ hp₁ hp]
  have hfirst : ∫ u in Set.Ioi (0 : ℝ), Real.exp ((-q) * u - u ^ 2 / 4) =
      2 * Real.exp (q ^ 2) * ∫ v in Set.Ioi q, Real.exp (-v ^ 2) :=
    R2_completed_square_tail q
  rw [hfirst]
  ring

/-- The source's explicit parameter `p = 1/2` as a unit-interval value. -/
noncomputable def R2HalfParameter : I := ⟨1 / 2, by norm_num, by norm_num⟩

@[simp] lemma R2HalfParameter_value : (R2HalfParameter : ℝ) = 1 / 2 := rfl

/-- R2's Gaussian half-line MGF for the actual full-history limit. -/
theorem actual_R2_half_mgf (t : ℝ) :
    ∫ ω, Real.exp (t * fullLimit R2HalfParameter ω) ∂fullMeasure R2HalfParameter =
      (Real.sqrt Real.pi)⁻¹ * ∫ u in Set.Ioi (0 : ℝ),
        Real.exp (t * u - u ^ 2 / 4) := by
  exact R2_actual_half_mgf_aux (p := R2HalfParameter)
    (by norm_num) (by norm_num) rfl t

/-- The actual MGF in R2 is integrable at every real argument. -/
theorem actual_R2_half_mgf_integrable (t : ℝ) :
    Integrable (fun ω => Real.exp (t * fullLimit R2HalfParameter ω))
      (fullMeasure R2HalfParameter) := by
  exact integrable_exp_fullLimit (p := R2HalfParameter) (by norm_num) (by norm_num) t

/-- R2: the explicit mixed-absorption CDF/Laplace transform at `p = 1/2`.
With `q = C * exp (-x)`, this is the manuscript's expression
`exp(q²) * (2 / √π) * ∫[q,∞) exp(-v²)`. -/
theorem actual_R2_mixedAbsorptionCDF (C x : ℝ) :
    ∫ ω, Real.exp ((-(C * Real.exp (-x))) * fullLimit R2HalfParameter ω)
      ∂fullMeasure R2HalfParameter =
    Real.exp ((C * Real.exp (-x)) ^ 2) * (2 / Real.sqrt Real.pi) *
      ∫ v in Set.Ioi (C * Real.exp (-x)), Real.exp (-v ^ 2) := by
  exact R2_actual_half_laplace_tail_aux (p := R2HalfParameter)
    (by norm_num) (by norm_num) rfl (C * Real.exp (-x))

/-- R2's integer moments, evaluated explicitly by Gamma duplication. -/
theorem actual_R2_half_moment (k : ℕ) :
    ∫ ω, (fullLimit R2HalfParameter ω) ^ k ∂fullMeasure R2HalfParameter =
      (2 : ℝ) ^ k * Real.Gamma (((k : ℝ) + 1) / 2) / Real.sqrt Real.pi := by
  exact R2_actual_half_moment_aux (p := R2HalfParameter)
    (by norm_num) (by norm_num) rfl k

/-- The actual R23 half-parameter limit has the same all-real MGF as the
absolute value under the centred variance-two Gaussian measure. -/
theorem actual_R2_half_mgf_eq_gaussian (t : ℝ) :
    ∫ ω, Real.exp (t * fullLimit R2HalfParameter ω) ∂fullMeasure R2HalfParameter =
      ∫ x, Real.exp (t * |x|) ∂gaussianReal 0 2 := by
  exact R2_actual_half_mgf_eq_gaussian_aux (p := R2HalfParameter)
    (by norm_num) (by norm_num) rfl t

/-- All integer moments of the actual R23 half-parameter limit agree with
those of the absolute centred variance-two Gaussian. -/
theorem actual_R2_half_moment_eq_gaussian (k : ℕ) :
    ∫ ω, (fullLimit R2HalfParameter ω) ^ k ∂fullMeasure R2HalfParameter =
      ∫ x, |x| ^ k ∂gaussianReal 0 2 := by
  exact R2_actual_half_moment_eq_gaussian_aux (p := R2HalfParameter)
    (by norm_num) (by norm_num) rfl k

end Berw
