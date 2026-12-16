import Berw.FullUI
import Mathlib.Analysis.SumOverResidueClass

open scoped BigOperators ENNReal NNReal Topology unitInterval
open Filter MeasureTheory ProbabilityTheory Preorder

namespace Berw

set_option maxHeartbeats 800000

/-- Absolute convergence of the one-parameter Mittag--Leffler coefficients.
The proof uses blocks on which `p * n` grows at least linearly, monotonicity
of `Gamma` on `[2,∞)`, and the ordinary exponential series. -/
lemma summable_abs_pow_div_gamma {p : ℝ} (hp : 0 < p) (t : ℝ) :
    Summable (fun k : ℕ => |t| ^ k / Real.Gamma (1 + p * (k : ℝ))) := by
  obtain ⟨N, hN⟩ := exists_nat_ge (2 / p)
  have hNpos : 0 < N := by
    have : (0 : ℝ) < N := (div_pos (by norm_num) hp).trans_le hN
    exact_mod_cast this
  have hNp : 2 ≤ p * (N : ℝ) := by
    calc
      2 = p * (2 / p) := by field_simp
      _ ≤ p * (N : ℝ) := mul_le_mul_of_nonneg_left hN hp.le
  letI : NeZero N := ⟨Nat.ne_of_gt hNpos⟩
  let f : ℕ → ℝ := fun k => |t| ^ k / Real.Gamma (1 + p * (k : ℝ))
  have hblock (r : ℕ) : Summable (fun q : ℕ => f (N * q + r)) := by
    rw [← summable_nat_add_iff 1]
    let A : ℝ := |t| ^ N
    let g : ℕ → ℝ := fun q => |t| ^ r * (A ^ (q + 1) / ((q + 1).factorial : ℝ))
    have hg : Summable g := by
      have hs : Summable (fun q : ℕ => A ^ (q + 1) / ((q + 1).factorial : ℝ)) :=
        (summable_nat_add_iff 1).2 (Real.summable_pow_div_factorial A)
      exact hs.mul_left (|t| ^ r)
    apply Summable.of_nonneg_of_le (fun q => by
      dsimp [f]
      positivity) (fun q => ?_) hg
    let n : ℕ := N * (q + 1) + r
    let d : ℕ := ⌊p * (n : ℝ)⌋₊
    have hqpos : (0 : ℝ) ≤ ((q + 1 : ℕ) : ℝ) := by positivity
    have hqn : ((q + 1 : ℕ) : ℝ) ≤ p * (n : ℝ) := by
      have hr : (0 : ℝ) ≤ r := by positivity
      calc
        ((q + 1 : ℕ) : ℝ) ≤ 2 * ((q + 1 : ℕ) : ℝ) := by linarith
        _ ≤ (p * (N : ℝ)) * ((q + 1 : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_right hNp hqpos
        _ ≤ p * (n : ℝ) := by
          dsimp [n]
          push_cast
          nlinarith
    have hd : q + 1 ≤ d := Nat.le_floor hqn
    have hd1 : 1 ≤ d := (Nat.succ_le_succ (Nat.zero_le q)).trans hd
    have hdn : (d : ℝ) ≤ p * (n : ℝ) :=
      Nat.floor_le (mul_nonneg hp.le (Nat.cast_nonneg n))
    have hGpos : 0 < Real.Gamma (1 + p * (n : ℝ)) :=
      Real.Gamma_pos_of_pos (by positivity)
    have hfactpos : (0 : ℝ) < ((q + 1).factorial : ℝ) := by positivity
    have hGarg₀ : 2 ≤ (d : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hd1 1
    have hGarg₁ : 2 ≤ 1 + p * (n : ℝ) := by
      have : (1 : ℝ) ≤ d := by exact_mod_cast hd1
      linarith
    have hGamma : (((q + 1).factorial : ℝ)) ≤ Real.Gamma (1 + p * (n : ℝ)) := by
      calc
        (((q + 1).factorial : ℝ)) ≤ (d.factorial : ℝ) := by
          exact_mod_cast Nat.factorial_le hd
        _ = Real.Gamma ((d : ℝ) + 1) := (Real.Gamma_nat_eq_factorial d).symm
        _ ≤ Real.Gamma (1 + p * (n : ℝ)) := by
          apply Real.Gamma_strictMonoOn_Ici.monotoneOn hGarg₀ hGarg₁
          linarith
    have hrepr : f (N * (q + 1) + r) =
        |t| ^ n / Real.Gamma (1 + p * (n : ℝ)) := by rfl
    rw [hrepr]
    have hnum : |t| ^ n = |t| ^ r * A ^ (q + 1) := by
      dsimp [n, A]
      rw [pow_add, pow_mul]
      ring
    rw [hnum]
    simp only [g, ← mul_div_assoc]
    exact div_le_div_of_nonneg_left (a := |t| ^ r * A ^ (q + 1))
      (by positivity) hfactpos hGamma
  have hind (r : ZMod N) :
      Summable ({n : ℕ | (n : ZMod N) = r}.indicator f) := by
    rw [← ZMod.natCast_zmod_val r, summable_indicator_mod_iff_summable]
    exact hblock r.val
  change Summable f
  rw [Finset.sum_indicator_mod N f]
  simpa only [← Finset.sum_apply] using
    (summable_sum (s := Finset.univ) (fun r _hr => hind r))

lemma summable_pow_div_gamma {p : ℝ} (hp : 0 < p) (t : ℝ) :
    Summable (fun k : ℕ => t ^ k / Real.Gamma (1 + p * (k : ℝ))) := by
  apply Summable.of_norm
  apply (summable_abs_pow_div_gamma hp t).congr
  intro k
  have hG : 0 < Real.Gamma (1 + p * (k : ℝ)) :=
    Real.Gamma_pos_of_pos (by positivity)
  simp [norm_div, norm_pow, Real.norm_eq_abs, abs_of_pos hG]


lemma stronglyMeasurable_fullLimit (p : I) : StronglyMeasurable (fullLimit p) := by
  unfold fullLimit scaledFullLimit
  exact Filtration.stronglyMeasurable_limit_process'.div stronglyMeasurable_const

/-- Integrability of the actual real-order full-history limit, extracted from
its uniform-integrability proof rather than inferred from a moment formula. -/
lemma integrable_fullLimit_rpow_all {p : I} (hp₀ : 0 < (p : ℝ)) (hp₁ : (p : ℝ) < 1)
    {t : ℝ} (ht : -1 < t) :
    Integrable (fun ω => (fullLimit p ω) ^ t) (fullMeasure p) := by
  obtain ⟨q, hq, hqt⟩ := exists_moment_multiplier ht
  let C : ℝ := Real.Gamma (1 + (p : ℝ) * t) / Real.Gamma (1 + t)
  let W : FullPath → ℝ := fun ω => C * (fullLimit p ω) ^ t
  have h₁t : (0 : ℝ) < 1 + t := by linarith
  have h₁pt : (0 : ℝ) < 1 + (p : ℝ) * t := one_add_copy_mul_pos hp₀ hp₁ ht
  have hC : 0 < C := div_pos (Real.Gamma_pos_of_pos h₁pt) (Real.Gamma_pos_of_pos h₁t)
  have hae : ∀ᵐ ω ∂fullMeasure p, Tendsto (fun n => normalizedH p t n ω) atTop
      (𝓝 (W ω)) := by
    simpa only [W, C] using ae_tendsto_normalizedH_to_fullLimit_rpow hp₀ hp₁ ht
  have hW : Integrable W (fullMeasure p) :=
    (uniformIntegrable_normalizedH hp₀ hp₁ ht hqt hq).integrable_of_ae_tendsto hae
  apply (hW.const_mul C⁻¹).congr
  filter_upwards with ω
  dsimp [W]
  rw [← mul_assoc, inv_mul_cancel₀ (ne_of_gt hC), one_mul]

lemma integral_fullLimit_pow {p : I} (hp₀ : 0 < (p : ℝ)) (hp₁ : (p : ℝ) < 1)
    (k : ℕ) :
    ∫ ω, (fullLimit p ω) ^ k ∂fullMeasure p =
      (k.factorial : ℝ) / Real.Gamma (1 + (p : ℝ) * (k : ℝ)) := by
  have hk : (-1 : ℝ) < (k : ℝ) := by
    have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    linarith
  have h := integral_fullLimit_rpow_all hp₀ hp₁ hk
  have hGamma : Real.Gamma (1 + (k : ℝ)) = (k.factorial : ℝ) := by
    rw [show (1 : ℝ) + (k : ℝ) = (k : ℝ) + 1 by ring, Real.Gamma_nat_eq_factorial]
  rw [hGamma] at h
  simpa only [Real.rpow_natCast] using h

lemma integrable_fullLimit_pow {p : I} (hp₀ : 0 < (p : ℝ)) (hp₁ : (p : ℝ) < 1)
    (k : ℕ) : Integrable (fun ω => (fullLimit p ω) ^ k) (fullMeasure p) := by
  have hk : (-1 : ℝ) < (k : ℝ) := by
    have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    linarith
  simpa only [Real.rpow_natCast] using integrable_fullLimit_rpow_all hp₀ hp₁ hk

lemma integrable_fullLimit_expTerm {p : I} (hp₀ : 0 < (p : ℝ)) (hp₁ : (p : ℝ) < 1)
    (t : ℝ) (k : ℕ) :
    Integrable (fun ω => (t * fullLimit p ω) ^ k / (k.factorial : ℝ)) (fullMeasure p) := by
  apply ((integrable_fullLimit_pow hp₀ hp₁ k).const_mul
    (t ^ k / (k.factorial : ℝ))).congr
  filter_upwards with ω
  rw [mul_pow]
  ring

lemma integral_fullLimit_expTerm {p : I} (hp₀ : 0 < (p : ℝ)) (hp₁ : (p : ℝ) < 1)
    (t : ℝ) (k : ℕ) :
    ∫ ω, (t * fullLimit p ω) ^ k / (k.factorial : ℝ) ∂fullMeasure p =
      t ^ k / Real.Gamma (1 + (p : ℝ) * (k : ℝ)) := by
  have hfun : (fun ω => (t * fullLimit p ω) ^ k / (k.factorial : ℝ)) =
      (fun ω => (t ^ k / (k.factorial : ℝ)) * (fullLimit p ω) ^ k) := by
    funext ω
    rw [mul_pow]
    ring
  rw [hfun, integral_const_mul, integral_fullLimit_pow hp₀ hp₁]
  have hG : Real.Gamma (1 + (p : ℝ) * (k : ℝ)) ≠ 0 :=
    ne_of_gt (Real.Gamma_pos_of_pos (by positivity))
  have hfact : (k.factorial : ℝ) ≠ 0 := by positivity
  field_simp

lemma integral_norm_fullLimit_expTerm {p : I} (hp₀ : 0 < (p : ℝ))
    (hp₁ : (p : ℝ) < 1) (t : ℝ) (k : ℕ) :
    ∫ ω, ‖(t * fullLimit p ω) ^ k / (k.factorial : ℝ)‖ ∂fullMeasure p =
      |t| ^ k / Real.Gamma (1 + (p : ℝ) * (k : ℝ)) := by
  calc
    (∫ ω, ‖(t * fullLimit p ω) ^ k / (k.factorial : ℝ)‖ ∂fullMeasure p) =
        ∫ ω, (|t| ^ k / (k.factorial : ℝ)) * (fullLimit p ω) ^ k
          ∂fullMeasure p := by
      apply integral_congr_ae
      filter_upwards [fullLimit_nonneg_ae hp₀ hp₁] with ω hZ
      rw [mul_pow]
      simp [norm_div, norm_mul, norm_pow, Real.norm_eq_abs, abs_of_nonneg hZ]
      ring
    _ = (|t| ^ k / (k.factorial : ℝ)) *
        ∫ ω, (fullLimit p ω) ^ k ∂fullMeasure p := by rw [integral_const_mul]
    _ = |t| ^ k / Real.Gamma (1 + (p : ℝ) * (k : ℝ)) := by
      rw [integral_fullLimit_pow hp₀ hp₁]
      have hG : Real.Gamma (1 + (p : ℝ) * (k : ℝ)) ≠ 0 :=
        ne_of_gt (Real.Gamma_pos_of_pos (by positivity))
      have hfact : (k.factorial : ℝ) ≠ 0 := by positivity
      field_simp

/-- The Bochner sum is integrable when the scalar integrals of the norms are
summable.  This is the integrability companion to
`integral_tsum_of_summable_integral_norm`. -/
lemma integrable_tsum_of_summable_integral_norm' {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {F : ℕ → Ω → ℝ}
    (hF_int : ∀ i, Integrable (F i) μ)
    (hF_sum : Summable (fun i => ∫ a, ‖F i a‖ ∂μ)) :
    Integrable (fun a => ∑' i, F i a) μ := by
  refine ⟨AEStronglyMeasurable.tsum (fun i => (hF_int i).1), ?_⟩
  apply hasFiniteIntegral_iff_enorm.2
  calc
    (∫⁻ a, ‖∑' i, F i a‖ₑ ∂μ) ≤ ∫⁻ a, ∑' i, ‖F i a‖ₑ ∂μ :=
      lintegral_mono (fun _a => enorm_tsum_le_tsum_enorm)
    _ = ∑' i, ∫⁻ a, ‖F i a‖ₑ ∂μ :=
      lintegral_tsum (fun i => (hF_int i).1.enorm)
    _ < ∞ := by
      have hterm (i : ℕ) : ∫⁻ a, ‖F i a‖ₑ ∂μ =
          ENNReal.ofReal (∫ a, ‖F i a‖ ∂μ) :=
        (ofReal_integral_norm_eq_lintegral_enorm (hF_int i)).symm
      rw [funext hterm]
      exact hF_sum.tsum_ofReal_lt_top

lemma summable_integral_norm_fullLimit_expTerm {p : I} (hp₀ : 0 < (p : ℝ))
    (hp₁ : (p : ℝ) < 1) (t : ℝ) :
    Summable (fun k : ℕ =>
      ∫ ω, ‖(t * fullLimit p ω) ^ k / (k.factorial : ℝ)‖ ∂fullMeasure p) := by
  apply (summable_abs_pow_div_gamma hp₀ t).congr
  intro k
  exact (integral_norm_fullLimit_expTerm hp₀ hp₁ t k).symm

lemma tsum_fullLimit_expTerm (p : I) (t : ℝ) (ω : FullPath) :
    (∑' k : ℕ, (t * fullLimit p ω) ^ k / (k.factorial : ℝ)) =
      Real.exp (t * fullLimit p ω) := by
  rw [Real.exp_eq_exp_ℝ]
  exact (congrFun NormedSpace.exp_eq_tsum_div (t * fullLimit p ω)).symm

/-- The exponential of the actual full-history Mittag--Leffler limit is
integrable at every real argument, including both positive and negative ones. -/
lemma integrable_exp_fullLimit {p : I} (hp₀ : 0 < (p : ℝ)) (hp₁ : (p : ℝ) < 1)
    (t : ℝ) : Integrable (fun ω => Real.exp (t * fullLimit p ω)) (fullMeasure p) := by
  have h := integrable_tsum_of_summable_integral_norm'
    (F := fun k : ℕ => fun ω : FullPath =>
      (t * fullLimit p ω) ^ k / (k.factorial : ℝ))
    (fun k => integrable_fullLimit_expTerm hp₀ hp₁ t k)
    (summable_integral_norm_fullLimit_expTerm hp₀ hp₁ t)
  apply h.congr
  filter_upwards with ω
  exact tsum_fullLimit_expTerm p t ω

/-- R23's exponential-moment series for the actual random variable `Z_p`.
Absolute convergence justifies the interchange for every real `t`; no moment
 generating function is postulated. -/
lemma integral_exp_fullLimit {p : I} (hp₀ : 0 < (p : ℝ)) (hp₁ : (p : ℝ) < 1)
    (t : ℝ) :
    ∫ ω, Real.exp (t * fullLimit p ω) ∂fullMeasure p =
      ∑' k : ℕ, t ^ k / Real.Gamma (1 + (p : ℝ) * (k : ℝ)) := by
  calc
    (∫ ω, Real.exp (t * fullLimit p ω) ∂fullMeasure p) =
        ∫ ω, (∑' k : ℕ, (t * fullLimit p ω) ^ k / (k.factorial : ℝ))
          ∂fullMeasure p := by
      apply integral_congr_ae
      filter_upwards with ω
      exact (tsum_fullLimit_expTerm p t ω).symm
    _ = ∑' k : ℕ, ∫ ω, (t * fullLimit p ω) ^ k / (k.factorial : ℝ)
          ∂fullMeasure p :=
      (integral_tsum_of_summable_integral_norm
        (fun k => integrable_fullLimit_expTerm hp₀ hp₁ t k)
        (summable_integral_norm_fullLimit_expTerm hp₀ hp₁ t)).symm
    _ = ∑' k : ℕ, t ^ k / Real.Gamma (1 + (p : ℝ) * (k : ℝ)) :=
      tsum_congr (fun k => integral_fullLimit_expTerm hp₀ hp₁ t k)

lemma hasSum_fullLimit_mgf {p : I} (hp₀ : 0 < (p : ℝ)) (hp₁ : (p : ℝ) < 1)
    (t : ℝ) :
    HasSum (fun k : ℕ => t ^ k / Real.Gamma (1 + (p : ℝ) * (k : ℝ)))
      (∫ ω, Real.exp (t * fullLimit p ω) ∂fullMeasure p) := by
  rw [integral_exp_fullLimit hp₀ hp₁ t]
  exact (summable_pow_div_gamma hp₀ t).hasSum

end Berw
