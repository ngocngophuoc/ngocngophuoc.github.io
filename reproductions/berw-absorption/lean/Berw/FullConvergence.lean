import Berw.FullMoments

open scoped BigOperators ENNReal NNReal Topology unitInterval
open Filter MeasureTheory ProbabilityTheory Preorder

namespace Berw

lemma normalizedH_nonneg_ae {p : I} (hp₀ : 0 < (p : ℝ)) (hp₁ : (p : ℝ) < 1)
    {t : ℝ} (ht : -1 < t) (n : ℕ) : 0 ≤ᵐ[fullMeasure p] normalizedH p t n := by
  filter_upwards [prefixCount_pos_ae p n] with ω hk
  rw [normalizedH_apply]
  exact (div_pos (initialH_pos ht hk)
    (initialMean_pos hp₀ hp₁ ht (n := n + 1) (by omega))).le

lemma integral_normalizedH {p : I} (hp₀ : 0 < (p : ℝ)) (hp₁ : (p : ℝ) < 1)
    {t : ℝ} (ht : -1 < t) (n : ℕ) :
    ∫ ω, normalizedH p t n ω ∂fullMeasure p = 1 := by
  calc
    (∫ ω, normalizedH p t n ω ∂fullMeasure p) =
        ∫ ω, initialH t (prefixCount n ω) / initialMean p t (n + 1) ∂fullMeasure p := by
      apply integral_congr_ae
      filter_upwards with ω
      exact normalizedH_apply p t n ω
    _ = ∫ ω, (initialMean p t (n + 1))⁻¹ * initialH t (prefixCount n ω)
        ∂fullMeasure p := by simp only [div_eq_inv_mul]
    _ = (initialMean p t (n + 1))⁻¹ *
        ∫ ω, initialH t (prefixCount n ω) ∂fullMeasure p := by rw [integral_const_mul]
    _ = 1 := by
      rw [integral_initialH_prefix hp₀ hp₁ ht]
      exact inv_mul_cancel₀ (ne_of_gt (initialMean_pos hp₀ hp₁ ht (n := n + 1) (by omega)))

lemma eLpNorm_normalizedH_one {p : I} (hp₀ : 0 < (p : ℝ)) (hp₁ : (p : ℝ) < 1)
    {t : ℝ} (ht : -1 < t) (n : ℕ) : eLpNorm (normalizedH p t n) 1 (fullMeasure p) = 1 := by
  rw [eLpNorm_one_eq_lintegral_enorm,
    ← ofReal_integral_norm_eq_lintegral_enorm (integrable_normalizedH p t n)]
  have hnorm : ∫ ω, ‖normalizedH p t n ω‖ ∂fullMeasure p =
      ∫ ω, normalizedH p t n ω ∂fullMeasure p := by
    apply integral_congr_ae
    filter_upwards [normalizedH_nonneg_ae hp₀ hp₁ ht n] with ω hω
    exact Real.norm_of_nonneg hω
  rw [hnorm, integral_normalizedH hp₀ hp₁ ht, ENNReal.ofReal_one]

lemma ae_tendsto_normalizedH {p : I} (hp₀ : 0 < (p : ℝ)) (hp₁ : (p : ℝ) < 1)
    {t : ℝ} (ht : -1 < t) :
    ∀ᵐ ω ∂fullMeasure p, Tendsto (fun n => normalizedH p t n ω) atTop
      (𝓝 (fullFiltration.limitProcess (normalizedH p t) (fullMeasure p) ω)) := by
  apply (martingale_normalizedH hp₀ hp₁ ht).submartingale.ae_tendsto_limitProcess (R := 1)
  intro n
  rw [eLpNorm_normalizedH_one hp₀ hp₁ ht]
  exact le_rfl

/-- The limit of the mean-one version of the manuscript's order-one
martingale; it equals `Gamma (1+p) * Z_p`. -/
noncomputable def scaledFullLimit (p : I) : FullPath → ℝ :=
  fullFiltration.limitProcess (normalizedH p 1) (fullMeasure p)

lemma ae_tendsto_scaledFullLimit {p : I} (hp₀ : 0 < (p : ℝ)) (hp₁ : (p : ℝ) < 1) :
    ∀ᵐ ω ∂fullMeasure p, Tendsto (fun n => normalizedH p 1 n ω) atTop
      (𝓝 (scaledFullLimit p ω)) := by
  exact ae_tendsto_normalizedH hp₀ hp₁ (by norm_num : (-1 : ℝ) < 1)

/-- The actual random factor `Z_p` in Lemma 5.1, with the manuscript's
normalisation. -/
noncomputable def fullLimit (p : I) : FullPath → ℝ := fun ω =>
  scaledFullLimit p ω / Real.Gamma (1 + (p : ℝ))

lemma initialMean_order_one {p : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1)
    {n : ℕ} (hn : 1 ≤ n) :
    initialMean p 1 n = initialH p n / Real.Gamma (1 + p) := by
  rw [initialMean_eq_gamma_mul_initialH hp₀ hp₁ (by norm_num : (-1 : ℝ) < 1) hn]
  rw [show (1 : ℝ) + 1 = 2 by norm_num, Real.Gamma_two]
  simpa only [mul_one, one_div] using
    (div_eq_inv_mul (initialH p n) (Real.Gamma (1 + p))).symm

lemma scaledFullLimit_eq (p : I) (ω : FullPath) :
    scaledFullLimit p ω = Real.Gamma (1 + (p : ℝ)) * fullLimit p ω := by
  have hG : Real.Gamma (1 + (p : ℝ)) ≠ 0 := by
    apply ne_of_gt
    apply Real.Gamma_pos_of_pos
    have := p.2.1
    linarith
  simpa only [fullLimit] using (mul_div_cancel₀ (scaledFullLimit p ω) hG).symm

set_option maxHeartbeats 400000 in
/-- The almost-sure Mittag--Leffler normalisation for the actual process:
`S_{n+1}/(n+1)^p → Z_p`. -/
lemma ae_tendsto_prefixCount_div_rpow {p : I} (hp₀ : 0 < (p : ℝ))
    (hp₁ : (p : ℝ) < 1) :
    ∀ᵐ ω ∂fullMeasure p, Tendsto
      (fun n => (prefixCount n ω : ℝ) / ((n + 1 : ℕ) : ℝ) ^ (p : ℝ)) atTop
      (𝓝 (fullLimit p ω)) := by
  have hp : -1 < (p : ℝ) := by linarith
  have hratio : Tendsto (fun n => initialH (p : ℝ) (n + 1) /
      (((n + 1 : ℕ) : ℝ) ^ (p : ℝ))) atTop (𝓝 1) := by
    simpa only [Nat.cast_add, Nat.cast_one] using
      (tendsto_add_atTop_iff_nat 1).2 (tendsto_initialH_div_rpow hp)
  have hG : Real.Gamma (1 + (p : ℝ)) ≠ 0 :=
    ne_of_gt (Real.Gamma_pos_of_pos (by linarith))
  filter_upwards [ae_tendsto_scaledFullLimit hp₀ hp₁, ae_all_iff.2 (prefixCount_pos_ae p)]
    with ω hlim hk
  have hprod := (hlim.const_mul ((Real.Gamma (1 + (p : ℝ)))⁻¹)).mul hratio
  have hfun : (fun n => ((Real.Gamma (1 + (p : ℝ)))⁻¹ * normalizedH p 1 n ω) *
      (initialH (p : ℝ) (n + 1) / (((n + 1 : ℕ) : ℝ) ^ (p : ℝ)))) =
      (fun n => (prefixCount n ω : ℝ) / ((n + 1 : ℕ) : ℝ) ^ (p : ℝ)) := by
    funext n
    have hH : initialH (p : ℝ) (n + 1) ≠ 0 := ne_of_gt (initialH_pos hp (by omega))
    have hx : (((n + 1 : ℕ) : ℝ) ^ (p : ℝ)) ≠ 0 := by
      apply ne_of_gt
      apply Real.rpow_pos_of_pos
      exact_mod_cast Nat.succ_pos n
    rw [normalizedH_apply, initialH_one_order (hk n),
      initialMean_order_one hp₀ hp₁ (by omega)]
    field_simp [hG, hH, hx]
  rw [hfun] at hprod
  have hval : (Real.Gamma (1 + (p : ℝ)))⁻¹ * scaledFullLimit p ω * 1 = fullLimit p ω := by
    rw [scaledFullLimit_eq, mul_one]
    calc
      (Real.Gamma (1 + (p : ℝ)))⁻¹ *
          (Real.Gamma (1 + (p : ℝ)) * fullLimit p ω) =
          ((Real.Gamma (1 + (p : ℝ)))⁻¹ * Real.Gamma (1 + (p : ℝ))) *
            fullLimit p ω := by ring
      _ = fullLimit p ω := by rw [inv_mul_cancel₀ hG, one_mul]
  rw [hval] at hprod
  exact hprod


lemma fullLimit_nonneg_ae {p : I} (hp₀ : 0 < (p : ℝ)) (hp₁ : (p : ℝ) < 1) :
    ∀ᵐ ω ∂fullMeasure p, 0 ≤ fullLimit p ω := by
  have hG : 0 < Real.Gamma (1 + (p : ℝ)) :=
    Real.Gamma_pos_of_pos (by linarith)
  filter_upwards [ae_tendsto_scaledFullLimit hp₀ hp₁,
    ae_all_iff.2 (normalizedH_nonneg_ae hp₀ hp₁ (by norm_num : (-1 : ℝ) < 1))]
    with ω hlim hnon
  have hs : 0 ≤ scaledFullLimit p ω := ge_of_tendsto hlim (Eventually.of_forall hnon)
  exact div_nonneg hs hG.le

lemma normalizedH_eq_ratio_meanInv_rpow {p : I} (hp₀ : 0 < (p : ℝ))
    (hp₁ : (p : ℝ) < 1) {t : ℝ} (ht : -1 < t) (n : ℕ) (ω : FullPath)
    (hk : 1 ≤ prefixCount n ω) :
    normalizedH p t n ω =
      (initialH t (prefixCount n ω) / (prefixCount n ω : ℝ) ^ t) *
        ((initialMean p t (n + 1) / (((n + 1 : ℕ) : ℝ) ^ ((p : ℝ) * t)))⁻¹) *
        ((prefixCount n ω : ℝ) / ((n + 1 : ℕ) : ℝ) ^ (p : ℝ)) ^ t := by
  have hkpos : (0 : ℝ) < prefixCount n ω := by exact_mod_cast hk
  have hnpos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
  have hH := initialH_pos ht hk
  have hC := initialMean_pos hp₀ hp₁ ht (n := n + 1) (by omega)
  have hkpow := Real.rpow_pos_of_pos hkpos t
  have hnpow := Real.rpow_pos_of_pos hnpos (p : ℝ)
  have hnptpow := Real.rpow_pos_of_pos hnpos ((p : ℝ) * t)
  rw [normalizedH_apply, Real.div_rpow hkpos.le hnpow.le t,
    ← Real.rpow_mul hnpos.le (p : ℝ) t]
  field_simp [ne_of_gt hH, ne_of_gt hC, ne_of_gt hkpow, ne_of_gt hnpow,
    ne_of_gt hnptpow]


lemma fullLimit_pos_of_tendsto {p : I} (hp₀ : 0 < (p : ℝ)) (hp₁ : (p : ℝ) < 1)
    {t : ℝ} (ht : -1 < t) (ht₀ : t < 0) (ω : FullPath)
    (hU : Tendsto (fun n => (prefixCount n ω : ℝ) / ((n + 1 : ℕ) : ℝ) ^ (p : ℝ))
      atTop (𝓝 (fullLimit p ω)))
    (hN : Tendsto (fun n => normalizedH p t n ω) atTop
      (𝓝 (fullFiltration.limitProcess (normalizedH p t) (fullMeasure p) ω)))
    (hk : ∀ n, 1 ≤ prefixCount n ω) (hnon : 0 ≤ fullLimit p ω) : 0 < fullLimit p ω := by
  let U : ℕ → ℝ := fun n => (prefixCount n ω : ℝ) / ((n + 1 : ℕ) : ℝ) ^ (p : ℝ)
  let M : ℕ → ℝ := fun n => initialMean p t (n + 1) / (((n + 1 : ℕ) : ℝ) ^ ((p : ℝ) * t))
  let A : ℝ := Real.Gamma (1 + t) / Real.Gamma (1 + (p : ℝ) * t)
  let N : ℕ → ℝ := fun n => normalizedH p t n ω
  by_contra! hZle
  have hZ : fullLimit p ω = 0 := le_antisymm hZle hnon
  have hU0 : Tendsto U atTop (𝓝 0) := by simpa only [U, hZ] using hU
  have hUpos : ∀ᶠ n in atTop, U n ∈ Set.Ioi 0 := by
    apply Eventually.of_forall
    intro n
    exact div_pos (by exact_mod_cast (Nat.zero_lt_one.trans_le (hk n)))
      (Real.rpow_pos_of_pos (by exact_mod_cast Nat.succ_pos n) (p : ℝ))
  have hUpow : Tendsto (fun n => (U n) ^ t) atTop atTop :=
    (tendsto_rpow_neg_nhdsGT_zero ht₀).comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within U hU0 hUpos)
  have h₁t : (0 : ℝ) < 1 + t := by linarith
  have h₁pt : (0 : ℝ) < 1 + (p : ℝ) * t := one_add_copy_mul_pos hp₀ hp₁ ht
  have hA : 0 < A := div_pos (Real.Gamma_pos_of_pos h₁t) (Real.Gamma_pos_of_pos h₁pt)
  have hM : Tendsto M atTop (𝓝 A) := by
    simpa only [M, A, Nat.cast_add, Nat.cast_one] using
      (tendsto_add_atTop_iff_nat 1).2 (tendsto_initialMean_div_rpow hp₀ hp₁ ht)
  have hMinv : Tendsto (fun n => (M n)⁻¹) atTop (𝓝 A⁻¹) := hM.inv₀ (ne_of_gt hA)
  obtain ⟨c, C, hc, hC, hbound⟩ := exists_initialH_div_rpow_bounds ht
  have hcA : 0 < c * A⁻¹ := mul_pos hc (inv_pos.mpr hA)
  have hd : 0 < c * A⁻¹ / 2 := half_pos hcA
  have hCInv : Tendsto (fun n => c * (M n)⁻¹) atTop (𝓝 (c * A⁻¹)) := hMinv.const_mul c
  have hev : ∀ᶠ n in atTop, c * A⁻¹ / 2 < c * (M n)⁻¹ :=
    hCInv.eventually (eventually_gt_nhds (half_lt_self hcA))
  have hbase : Tendsto (fun n => (c * A⁻¹ / 2) * (U n) ^ t) atTop atTop :=
    hUpow.const_mul_atTop hd
  have hle : (fun n => (c * A⁻¹ / 2) * (U n) ^ t) ≤ᶠ[atTop] N := by
    filter_upwards [hev] with n hn
    have hr := (hbound (hk n)).1
    have hMnon : 0 ≤ M n := div_nonneg
      (initialMean_pos hp₀ hp₁ ht (n := n + 1) (by omega)).le
      (Real.rpow_nonneg (by exact_mod_cast Nat.zero_le (n + 1)) ((p : ℝ) * t))
    have hMinvnon : 0 ≤ (M n)⁻¹ := inv_nonneg.mpr hMnon
    have hUpownon : 0 ≤ (U n) ^ t := Real.rpow_nonneg (by
      exact div_nonneg (by exact_mod_cast Nat.zero_le (prefixCount n ω))
        (Real.rpow_nonneg (by exact_mod_cast Nat.zero_le (n + 1)) (p : ℝ))) t
    calc
      (c * A⁻¹ / 2) * (U n) ^ t ≤ (c * (M n)⁻¹) * (U n) ^ t :=
        mul_le_mul_of_nonneg_right hn.le hUpownon
      _ ≤ ((initialH t (prefixCount n ω) / (prefixCount n ω : ℝ) ^ t) * (M n)⁻¹) *
          (U n) ^ t := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hr hMinvnon) hUpownon
      _ = N n := by
        exact (normalizedH_eq_ratio_meanInv_rpow hp₀ hp₁ ht n ω (hk n)).symm
  have htop : Tendsto N atTop atTop := tendsto_atTop_mono' atTop hle hbase
  exact not_tendsto_nhds_of_tendsto_atTop htop _ hN

lemma ae_fullLimit_pos {p : I} (hp₀ : 0 < (p : ℝ)) (hp₁ : (p : ℝ) < 1) :
    ∀ᵐ ω ∂fullMeasure p, 0 < fullLimit p ω := by
  let t : ℝ := -1 / 2
  have ht : -1 < t := by norm_num [t]
  have ht₀ : t < 0 := by norm_num [t]
  filter_upwards [ae_tendsto_prefixCount_div_rpow hp₀ hp₁,
    ae_tendsto_normalizedH hp₀ hp₁ ht, ae_all_iff.2 (prefixCount_pos_ae p),
    fullLimit_nonneg_ae hp₀ hp₁] with ω hU hN hk hnon
  exact fullLimit_pos_of_tendsto hp₀ hp₁ ht ht₀ ω hU hN hk hnon

end Berw
