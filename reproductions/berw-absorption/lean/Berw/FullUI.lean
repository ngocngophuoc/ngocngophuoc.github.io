import Berw.RpowUI
import Berw.FullMomentLimits

open scoped BigOperators ENNReal NNReal Topology unitInterval
open Filter MeasureTheory ProbabilityTheory Preorder

namespace Berw

set_option maxHeartbeats 600000 in
lemma exists_normalizedH_rpow_bound {p : I} (hp₀ : 0 < (p : ℝ)) (hp₁ : (p : ℝ) < 1)
    {t q : ℝ} (ht : -1 < t) (hqt : -1 < q * t) (hq : 0 < q) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ n, ∀ᵐ ω ∂fullMeasure p,
      (normalizedH p t n ω) ^ q ≤ K * normalizedH p (q * t) n ω := by
  obtain ⟨ct, Ct, hct, hCt, hbt⟩ := exists_initialH_div_rpow_bounds ht
  obtain ⟨cqt, Cqt, hcqt, hCqt, hbqt⟩ := exists_initialH_div_rpow_bounds hqt
  obtain ⟨cmt, Cmt, hcmt, hCmt, hbmt⟩ := exists_initialMean_div_rpow_bounds hp₀ hp₁ ht
  obtain ⟨cmqt, Cmqt, hcmqt, hCmqt, hbmqt⟩ :=
    exists_initialMean_div_rpow_bounds hp₀ hp₁ hqt
  let K : ℝ := Ct ^ q * (cmt⁻¹) ^ q * (Cmqt * cqt⁻¹)
  have hK : 0 ≤ K := by positivity
  refine ⟨K, hK, fun n => ?_⟩
  filter_upwards [prefixCount_pos_ae p n] with ω hk
  let r := initialH t (prefixCount n ω) / (prefixCount n ω : ℝ) ^ t
  let rq := initialH (q * t) (prefixCount n ω) / (prefixCount n ω : ℝ) ^ (q * t)
  let m := initialMean p t (n + 1) / (((n + 1 : ℕ) : ℝ) ^ ((p : ℝ) * t))
  let mq := initialMean p (q * t) (n + 1) / (((n + 1 : ℕ) : ℝ) ^ ((p : ℝ) * (q * t)))
  let U := (prefixCount n ω : ℝ) / ((n + 1 : ℕ) : ℝ) ^ (p : ℝ)
  let x := U ^ (q * t)
  have hNt : normalizedH p t n ω = r * m⁻¹ * (U ^ t) := by
    exact normalizedH_eq_ratio_meanInv_rpow hp₀ hp₁ ht n ω hk
  have hNqt : normalizedH p (q * t) n ω = rq * mq⁻¹ * x := by
    exact normalizedH_eq_ratio_meanInv_rpow hp₀ hp₁ hqt n ω hk
  have hr : ct ≤ r ∧ r ≤ Ct := hbt hk
  have hrq : cqt ≤ rq ∧ rq ≤ Cqt := hbqt hk
  have hm : cmt ≤ m ∧ m ≤ Cmt := hbmt (n := n + 1) (by omega)
  have hmq : cmqt ≤ mq ∧ mq ≤ Cmqt := hbmqt (n := n + 1) (by omega)
  have hr₀ : 0 < r := lt_of_lt_of_le hct hr.1
  have hrq₀ : 0 < rq := lt_of_lt_of_le hcqt hrq.1
  have hm₀ : 0 < m := lt_of_lt_of_le hcmt hm.1
  have hmq₀ : 0 < mq := lt_of_lt_of_le hcmqt hmq.1
  have hU : 0 < U := div_pos (by exact_mod_cast (Nat.zero_lt_one.trans_le hk))
    (Real.rpow_pos_of_pos (by exact_mod_cast Nat.succ_pos n) (p : ℝ))
  have hmi : m⁻¹ ≤ cmt⁻¹ := (inv_le_inv₀ hm₀ hcmt).2 hm.1
  have hmqi : (Cmqt)⁻¹ ≤ mq⁻¹ := (inv_le_inv₀ hCmqt hmq₀).2 hmq.2
  have hx : 0 ≤ x := Real.rpow_nonneg hU.le _
  have hpow : (r * m⁻¹ * (U ^ t)) ^ q = r ^ q * (m⁻¹) ^ q * x := by
    rw [Real.mul_rpow (mul_nonneg hr₀.le (inv_nonneg.mpr hm₀.le))
      (Real.rpow_nonneg hU.le t), Real.mul_rpow hr₀.le (inv_nonneg.mpr hm₀.le),
      ← Real.rpow_mul hU.le t q]
    dsimp [x]
    rw [mul_comm t q]
  rw [hNt, hpow]
  have hu : r ^ q * (m⁻¹) ^ q * x ≤ Ct ^ q * (cmt⁻¹) ^ q * x := by
    apply mul_le_mul_of_nonneg_right _ hx
    apply mul_le_mul
    · exact Real.rpow_le_rpow hr₀.le hr.2 hq.le
    · exact Real.rpow_le_rpow (inv_nonneg.mpr hm₀.le) hmi hq.le
    · exact Real.rpow_nonneg (inv_nonneg.mpr hm₀.le) _
    · exact Real.rpow_nonneg hCt.le _
  calc
    r ^ q * (m⁻¹) ^ q * x ≤ Ct ^ q * (cmt⁻¹) ^ q * x := hu
    _ = K * (cqt * (Cmqt)⁻¹ * x) := by
      dsimp [K]
      field_simp [ne_of_gt hcqt, ne_of_gt hCmqt]
    _ ≤ K * normalizedH p (q * t) n ω := by
      rw [hNqt]
      apply mul_le_mul_of_nonneg_left _ hK
      apply mul_le_mul_of_nonneg_right _ hx
      exact mul_le_mul hrq.1 hmqi (inv_nonneg.mpr hCmqt.le) hrq₀.le

lemma uniformIntegrable_normalizedH {p : I} (hp₀ : 0 < (p : ℝ)) (hp₁ : (p : ℝ) < 1)
    {t q : ℝ} (ht : -1 < t) (hqt : -1 < q * t) (hq : 1 < q) :
    UniformIntegrable (normalizedH p t) 1 (fullMeasure p) := by
  obtain ⟨K, hK, hbound⟩ := exists_normalizedH_rpow_bound hp₀ hp₁ ht hqt (by linarith)
  have hfm : ∀ n, StronglyMeasurable (normalizedH p t n) := fun n =>
    (stronglyAdapted_normalizedH p t n).mono (fullFiltration.le n)
  have hpowmeas : ∀ n, Measurable (fun ω => (normalizedH p t n ω) ^ q) := fun n =>
    (Real.continuous_rpow_const (by linarith)).measurable.comp (hfm n).measurable
  have hKint : ∀ n, Integrable (fun ω => K * normalizedH p (q * t) n ω) (fullMeasure p) :=
    fun n => (integrable_normalizedH p (q * t) n).const_mul K
  have hpowint : ∀ n, Integrable (fun ω => (normalizedH p t n ω) ^ q) (fullMeasure p) := by
    intro n
    apply (hKint n).mono' (hpowmeas n).aestronglyMeasurable
    filter_upwards [hbound n, normalizedH_nonneg_ae hp₀ hp₁ ht n] with ω hb hnon
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hnon _)]
    exact hb
  apply uniformIntegrable_of_integral_rpow_bound (fullMeasure p) (normalizedH p t) hfm
    (normalizedH_nonneg_ae hp₀ hp₁ ht) (integrable_normalizedH p t) q K hq hK hpowint
  intro n
  calc
    (∫ ω, (normalizedH p t n ω) ^ q ∂fullMeasure p) ≤
        ∫ ω, K * normalizedH p (q * t) n ω ∂fullMeasure p :=
      integral_mono_ae (hpowint n) (hKint n) (hbound n)
    _ = K * ∫ ω, normalizedH p (q * t) n ω ∂fullMeasure p := by rw [integral_const_mul]
    _ = K := by rw [integral_normalizedH hp₀ hp₁ hqt, mul_one]

set_option maxHeartbeats 600000 in
/-- R23's exact real-order Mittag--Leffler moments, obtained by Vitali
convergence from the actual BERW normalized Gamma martingales. -/
lemma integral_fullLimit_rpow {p : I} (hp₀ : 0 < (p : ℝ)) (hp₁ : (p : ℝ) < 1)
    {t q : ℝ} (ht : -1 < t) (hqt : -1 < q * t) (hq : 1 < q) :
    ∫ ω, (fullLimit p ω) ^ t ∂fullMeasure p =
      Real.Gamma (1 + t) / Real.Gamma (1 + (p : ℝ) * t) := by
  let C : ℝ := Real.Gamma (1 + (p : ℝ) * t) / Real.Gamma (1 + t)
  let W : FullPath → ℝ := fun ω => C * (fullLimit p ω) ^ t
  have h₁t : (0 : ℝ) < 1 + t := by linarith
  have h₁pt : (0 : ℝ) < 1 + (p : ℝ) * t := one_add_copy_mul_pos hp₀ hp₁ ht
  have hC : 0 < C := div_pos (Real.Gamma_pos_of_pos h₁pt) (Real.Gamma_pos_of_pos h₁t)
  have hae : ∀ᵐ ω ∂fullMeasure p, Tendsto (fun n => normalizedH p t n ω) atTop (𝓝 (W ω)) := by
    simpa only [W, C] using ae_tendsto_normalizedH_to_fullLimit_rpow hp₀ hp₁ ht
  have hUI := uniformIntegrable_normalizedH hp₀ hp₁ ht hqt hq
  have hWint : Integrable W (fullMeasure p) := hUI.integrable_of_ae_tendsto hae
  have hfm : ∀ n, AEStronglyMeasurable (normalizedH p t n) (fullMeasure p) := fun n =>
    ((stronglyAdapted_normalizedH p t n).mono (fullFiltration.le n)).aestronglyMeasurable
  have hL1 := tendsto_Lp_finite_of_tendsto_ae le_rfl ENNReal.one_ne_top hfm
    (memLp_one_iff_integrable.2 hWint) hUI.unifIntegrable hae
  have hTi : Tendsto (fun n => ∫ ω, normalizedH p t n ω ∂fullMeasure p) atTop
      (𝓝 (∫ ω, W ω ∂fullMeasure p)) :=
    tendsto_integral_of_L1' W hWint.1
      (Eventually.of_forall (integrable_normalizedH p t)) hL1
  have hconst : (fun n => ∫ ω, normalizedH p t n ω ∂fullMeasure p) = fun _n => (1 : ℝ) := by
    funext n
    exact integral_normalizedH hp₀ hp₁ ht n
  rw [hconst] at hTi
  have hW : (∫ ω, W ω ∂fullMeasure p) = 1 :=
    (tendsto_nhds_unique tendsto_const_nhds hTi).symm
  have hInt : (∫ ω, W ω ∂fullMeasure p) = C * ∫ ω, (fullLimit p ω) ^ t ∂fullMeasure p := by
    exact integral_const_mul C (fun ω => (fullLimit p ω) ^ t)
  rw [hW] at hInt
  have hne : C ≠ 0 := ne_of_gt hC
  calc
    (∫ ω, (fullLimit p ω) ^ t ∂fullMeasure p) = C⁻¹ * (C * ∫ ω, (fullLimit p ω) ^ t ∂fullMeasure p) := by
      rw [inv_mul_cancel_left₀ hne]
    _ = C⁻¹ := by rw [← hInt, mul_one]
    _ = Real.Gamma (1 + t) / Real.Gamma (1 + (p : ℝ) * t) := by simp [C]


lemma exists_moment_multiplier {t : ℝ} (ht : -1 < t) :
    ∃ q : ℝ, 1 < q ∧ -1 < q * t := by
  by_cases ht₀ : 0 ≤ t
  · exact ⟨2, by norm_num, by nlinarith⟩
  · have ht₀' : t < 0 := lt_of_not_ge ht₀
    have hqi : (1 : ℝ) < -1 / t := by
      apply (lt_div_iff_of_neg ht₀').2
      linarith
    let q : ℝ := (1 - 1 / t) / 2
    refine ⟨q, ?_, ?_⟩
    · have hqi' : (1 : ℝ) / t < -1 := by
        have hid : -1 / t = -(1 / t) := by ring
        rw [hid] at hqi
        linarith
      dsimp [q]
      linarith
    · have hid : q * t = (t - 1) / 2 := by
        dsimp [q]
        field_simp [ne_of_lt ht₀']
      rw [hid]
      linarith

lemma integral_fullLimit_rpow_all {p : I} (hp₀ : 0 < (p : ℝ)) (hp₁ : (p : ℝ) < 1)
    {t : ℝ} (ht : -1 < t) :
    ∫ ω, (fullLimit p ω) ^ t ∂fullMeasure p =
      Real.Gamma (1 + t) / Real.Gamma (1 + (p : ℝ) * t) := by
  obtain ⟨q, hq, hqt⟩ := exists_moment_multiplier ht
  exact integral_fullLimit_rpow hp₀ hp₁ ht hqt hq

/-- The exactly normalized Gamma moment before the time normalization by its
mean. -/
noncomputable def initialScaledH (p : I) (t : ℝ) (n : ℕ) (ω : FullPath) : ℝ :=
  initialH t (prefixCount n ω) / (((n + 1 : ℕ) : ℝ) ^ ((p : ℝ) * t))

lemma initialScaledH_eq_normalizedH_mul {p : I} (hp₀ : 0 < (p : ℝ))
    (hp₁ : (p : ℝ) < 1) {t : ℝ} (ht : -1 < t) (n : ℕ) (ω : FullPath) :
    initialScaledH p t n ω = normalizedH p t n ω *
      (initialMean p t (n + 1) / (((n + 1 : ℕ) : ℝ) ^ ((p : ℝ) * t))) := by
  rw [initialScaledH, normalizedH_apply]
  have hnpt : (((n + 1 : ℕ) : ℝ) ^ ((p : ℝ) * t)) ≠ 0 := by
    apply ne_of_gt
    apply Real.rpow_pos_of_pos
    exact_mod_cast Nat.succ_pos n
  have hC : initialMean p t (n + 1) ≠ 0 :=
    ne_of_gt (initialMean_pos hp₀ hp₁ ht (n := n + 1) (by omega))
  field_simp [hnpt, hC]

lemma integral_initialScaledH {p : I} (hp₀ : 0 < (p : ℝ)) (hp₁ : (p : ℝ) < 1)
    {t : ℝ} (ht : -1 < t) (n : ℕ) :
    ∫ ω, initialScaledH p t n ω ∂fullMeasure p =
      initialMean p t (n + 1) / (((n + 1 : ℕ) : ℝ) ^ ((p : ℝ) * t)) := by
  calc
    (∫ ω, initialScaledH p t n ω ∂fullMeasure p) =
        ∫ ω, normalizedH p t n ω *
          (initialMean p t (n + 1) / (((n + 1 : ℕ) : ℝ) ^ ((p : ℝ) * t)))
          ∂fullMeasure p := by
      apply integral_congr_ae
      exact Eventually.of_forall (initialScaledH_eq_normalizedH_mul hp₀ hp₁ ht n)
    _ = (∫ ω, normalizedH p t n ω ∂fullMeasure p) *
        (initialMean p t (n + 1) / (((n + 1 : ℕ) : ℝ) ^ ((p : ℝ) * t))) := by
      rw [integral_mul_const]
    _ = initialMean p t (n + 1) / (((n + 1 : ℕ) : ℝ) ^ ((p : ℝ) * t)) := by
      rw [integral_normalizedH hp₀ hp₁ ht, one_mul]

lemma initialScaledH_nonneg_ae {p : I} (hp₀ : 0 < (p : ℝ)) (hp₁ : (p : ℝ) < 1)
    {t : ℝ} (ht : -1 < t) (n : ℕ) : 0 ≤ᵐ[fullMeasure p] initialScaledH p t n := by
  filter_upwards [prefixCount_pos_ae p n] with ω hk
  exact div_nonneg (initialH_pos ht hk).le
    (Real.rpow_nonneg (by exact_mod_cast Nat.zero_le (n + 1)) _)

lemma integrable_initialScaledH {p : I} (hp₀ : 0 < (p : ℝ)) (hp₁ : (p : ℝ) < 1)
    {t : ℝ} (ht : -1 < t) (n : ℕ) : Integrable (initialScaledH p t n) (fullMeasure p) := by
  apply (integrable_normalizedH p t n).mul_const (initialMean p t (n + 1) /
    (((n + 1 : ℕ) : ℝ) ^ ((p : ℝ) * t))) |>.congr
  filter_upwards with ω
  exact (initialScaledH_eq_normalizedH_mul hp₀ hp₁ ht n ω).symm


lemma stronglyMeasurable_prefixCount_real (n : ℕ) :
    StronglyMeasurable (fun ω : FullPath => (prefixCount n ω : ℝ)) := by
  have hc : Measurable (prefixCount n) := by
    unfold prefixCount
    apply Finset.measurable_sum
    intro j hj
    exact (measurable_of_countable (fun b : Bool => stepBit b)).comp (measurable_pi_apply j)
  exact (measurable_of_countable (fun k : ℕ => (k : ℝ))).comp hc |>.stronglyMeasurable

lemma aestronglyMeasurable_rpow_of_nonneg {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {f : Ω → ℝ} (hfm : StronglyMeasurable f)
    (hnon : 0 ≤ᵐ[μ] f) (t : ℝ) : AEStronglyMeasurable (fun ω => (f ω) ^ t) μ := by
  let g : Ω → ℝ := fun ω => ((ENNReal.ofReal ‖f ω‖) ^ t).toReal
  have hpow : Measurable (fun ω => (ENNReal.ofReal ‖f ω‖) ^ t) :=
    ENNReal.continuous_rpow_const.measurable.comp hfm.measurable.norm.ennreal_ofReal
  have hg : Measurable g := ENNReal.measurable_toReal.comp hpow
  apply hg.aestronglyMeasurable.congr
  filter_upwards [hnon] with ω hω
  change ((ENNReal.ofReal ‖f ω‖) ^ t).toReal = (f ω) ^ t
  rw [← ENNReal.toReal_rpow, ENNReal.toReal_ofReal (norm_nonneg _), Real.norm_of_nonneg hω]

noncomputable def prefixRpow (p : I) (t : ℝ) (n : ℕ) (ω : FullPath) : ℝ :=
  ((prefixCount n ω : ℝ) / ((n + 1 : ℕ) : ℝ) ^ (p : ℝ)) ^ t

lemma initialScaledH_eq_ratio_mul_prefixRpow {p : I} (hp₀ : 0 < (p : ℝ))
    (hp₁ : (p : ℝ) < 1) {t : ℝ} (ht : -1 < t) (n : ℕ) (ω : FullPath)
    (hk : 1 ≤ prefixCount n ω) :
    initialScaledH p t n ω =
      (initialH t (prefixCount n ω) / (prefixCount n ω : ℝ) ^ t) * prefixRpow p t n ω := by
  have hkpos : (0 : ℝ) < prefixCount n ω := by exact_mod_cast hk
  have hnpos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
  have hH := initialH_pos ht hk
  have hkpow := Real.rpow_pos_of_pos hkpos t
  have hnpow := Real.rpow_pos_of_pos hnpos (p : ℝ)
  have hnptpow := Real.rpow_pos_of_pos hnpos ((p : ℝ) * t)
  rw [initialScaledH, prefixRpow, Real.div_rpow hkpos.le hnpow.le t,
    ← Real.rpow_mul hnpos.le (p : ℝ) t]
  field_simp [ne_of_gt hH, ne_of_gt hkpow, ne_of_gt hnpow, ne_of_gt hnptpow]

lemma prefixRpow_nonneg (p : I) (t : ℝ) (n : ℕ) (ω : FullPath) :
    0 ≤ prefixRpow p t n ω := by
  apply Real.rpow_nonneg
  exact div_nonneg (by exact_mod_cast Nat.zero_le (prefixCount n ω))
    (Real.rpow_nonneg (by exact_mod_cast Nat.zero_le (n + 1)) _)

lemma exists_prefixRpow_integral_bound {p : I} (hp₀ : 0 < (p : ℝ))
    (hp₁ : (p : ℝ) < 1) {t : ℝ} (ht : -1 < t) :
    ∃ K : ℝ, 0 ≤ K ∧ (∀ n, Integrable (prefixRpow p t n) (fullMeasure p)) ∧
      ∀ n, (∫ ω, prefixRpow p t n ω ∂fullMeasure p) ≤ K := by
  obtain ⟨c, C, hc, hC, hb⟩ := exists_initialH_div_rpow_bounds ht
  obtain ⟨cm, CM, hcm, hCM, hbm⟩ := exists_initialMean_div_rpow_bounds hp₀ hp₁ ht
  have hscaled : ∀ n, AEStronglyMeasurable (initialScaledH p t n) (fullMeasure p) := by
    intro n
    have hnorm : StronglyMeasurable (normalizedH p t n) :=
      (stronglyAdapted_normalizedH p t n).mono (fullFiltration.le n)
    apply (hnorm.mul stronglyMeasurable_const).aestronglyMeasurable.congr
    filter_upwards with ω
    exact (initialScaledH_eq_normalizedH_mul hp₀ hp₁ ht n ω).symm
  have hmeas : ∀ n, AEStronglyMeasurable (prefixRpow p t n) (fullMeasure p) := by
    intro n
    change AEStronglyMeasurable
      (fun ω => ((prefixCount n ω : ℝ) / ((n + 1 : ℕ) : ℝ) ^ (p : ℝ)) ^ t) (fullMeasure p)
    apply aestronglyMeasurable_rpow_of_nonneg
      ((stronglyMeasurable_prefixCount_real n).div stronglyMeasurable_const)
      (Eventually.of_forall (fun ω => by
        apply div_nonneg _ (Real.rpow_nonneg (by exact_mod_cast Nat.zero_le (n + 1)) _)
        change (0 : ℝ) ≤ (prefixCount n ω : ℝ)
        exact_mod_cast Nat.zero_le (prefixCount n ω)))
  have hcomp : ∀ n, ∀ᵐ ω ∂fullMeasure p,
      prefixRpow p t n ω ≤ c⁻¹ * initialScaledH p t n ω := by
    intro n
    filter_upwards [prefixCount_pos_ae p n] with ω hk
    have hr := (hb hk).1
    have hU : 0 ≤ prefixRpow p t n ω := prefixRpow_nonneg p t n ω
    have hEq := initialScaledH_eq_ratio_mul_prefixRpow hp₀ hp₁ ht n ω hk
    have hcU : c * prefixRpow p t n ω ≤
        (initialH t (prefixCount n ω) / (prefixCount n ω : ℝ) ^ t) *
          prefixRpow p t n ω := by
      exact mul_le_mul_of_nonneg_right hr hU
    rw [← hEq] at hcU
    have hid : prefixRpow p t n ω = c⁻¹ * (c * prefixRpow p t n ω) := by
      rw [← mul_assoc, inv_mul_cancel₀ (ne_of_gt hc), one_mul]
    rw [hid]
    exact mul_le_mul_of_nonneg_left hcU (inv_nonneg.mpr hc.le)
  have hint : ∀ n, Integrable (prefixRpow p t n) (fullMeasure p) := by
    intro n
    apply ((integrable_initialScaledH hp₀ hp₁ ht n).const_mul c⁻¹).mono' (hmeas n)
    filter_upwards [hcomp n] with ω hω
    rw [Real.norm_of_nonneg (prefixRpow_nonneg p t n ω)]
    exact hω
  refine ⟨c⁻¹ * CM, mul_nonneg (inv_nonneg.mpr hc.le) hCM.le, hint, fun n => ?_⟩
  calc
    (∫ ω, prefixRpow p t n ω ∂fullMeasure p) ≤
        ∫ ω, c⁻¹ * initialScaledH p t n ω ∂fullMeasure p :=
      integral_mono_ae (hint n) ((integrable_initialScaledH hp₀ hp₁ ht n).const_mul c⁻¹)
        (hcomp n)
    _ = c⁻¹ * ∫ ω, initialScaledH p t n ω ∂fullMeasure p := by rw [integral_const_mul]
    _ = c⁻¹ * (initialMean p t (n + 1) / (((n + 1 : ℕ) : ℝ) ^ ((p : ℝ) * t))) := by
      rw [integral_initialScaledH hp₀ hp₁ ht]
    _ ≤ c⁻¹ * CM := mul_le_mul_of_nonneg_left (hbm (n := n + 1) (by omega)).2
      (inv_nonneg.mpr hc.le)

end Berw
