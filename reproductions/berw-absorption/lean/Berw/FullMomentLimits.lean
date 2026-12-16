import Berw.FullConvergence

open scoped BigOperators ENNReal NNReal Topology unitInterval
open Filter MeasureTheory ProbabilityTheory Preorder

namespace Berw

lemma tendsto_prefixCount_atTop_of_tendsto {p : I} (hp₀ : 0 < (p : ℝ)) (ω : FullPath)
    (hU : Tendsto (fun n => (prefixCount n ω : ℝ) / ((n + 1 : ℕ) : ℝ) ^ (p : ℝ))
      atTop (𝓝 (fullLimit p ω))) (hZ : 0 < fullLimit p ω) :
    Tendsto (fun n => prefixCount n ω) atTop atTop := by
  let U : ℕ → ℝ := fun n => (prefixCount n ω : ℝ) / ((n + 1 : ℕ) : ℝ) ^ (p : ℝ)
  let D : ℕ → ℝ := fun n => ((n + 1 : ℕ) : ℝ) ^ (p : ℝ)
  have hD : Tendsto D atTop atTop := by
    apply (tendsto_rpow_atTop hp₀).comp
    exact tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
  have hd : 0 < fullLimit p ω / 2 := half_pos hZ
  have hev : ∀ᶠ n in atTop, fullLimit p ω / 2 < U n :=
    hU.eventually (eventually_gt_nhds (half_lt_self hZ))
  have hbase : Tendsto (fun n => (fullLimit p ω / 2) * D n) atTop atTop :=
    hD.const_mul_atTop hd
  have hreal : Tendsto (fun n => (prefixCount n ω : ℝ)) atTop atTop := by
    apply tendsto_atTop_mono' atTop _ hbase
    filter_upwards [hev] with n hn
    have hDpos : 0 < D n := Real.rpow_pos_of_pos (by exact_mod_cast Nat.succ_pos n) _
    have hEq : (fullLimit p ω / 2) * D n ≤ U n * D n :=
      mul_le_mul_of_nonneg_right hn.le hDpos.le
    calc
      (fullLimit p ω / 2) * D n ≤ U n * D n := hEq
      _ = (prefixCount n ω : ℝ) := by
        dsimp [U, D]
        field_simp [ne_of_gt hDpos]
  exact tendsto_natCast_atTop_iff.mp hreal

lemma ae_prefixCount_atTop {p : I} (hp₀ : 0 < (p : ℝ)) (hp₁ : (p : ℝ) < 1) :
    ∀ᵐ ω ∂fullMeasure p, Tendsto (fun n => prefixCount n ω) atTop atTop := by
  filter_upwards [ae_tendsto_prefixCount_div_rpow hp₀ hp₁, ae_fullLimit_pos hp₀ hp₁]
    with ω hU hZ
  exact tendsto_prefixCount_atTop_of_tendsto hp₀ ω hU hZ

lemma tendsto_normalizedH_to_fullLimit_rpow {p : I} (hp₀ : 0 < (p : ℝ))
    (hp₁ : (p : ℝ) < 1) {t : ℝ} (ht : -1 < t) (ω : FullPath)
    (hU : Tendsto (fun n => (prefixCount n ω : ℝ) / ((n + 1 : ℕ) : ℝ) ^ (p : ℝ))
      atTop (𝓝 (fullLimit p ω)))
    (hS : Tendsto (fun n => prefixCount n ω) atTop atTop)
    (hZ : 0 < fullLimit p ω) (hk : ∀ n, 1 ≤ prefixCount n ω) :
    Tendsto (fun n => normalizedH p t n ω) atTop
      (𝓝 ((Real.Gamma (1 + (p : ℝ) * t) / Real.Gamma (1 + t)) *
        (fullLimit p ω) ^ t)) := by
  let U : ℕ → ℝ := fun n => (prefixCount n ω : ℝ) / ((n + 1 : ℕ) : ℝ) ^ (p : ℝ)
  let M : ℕ → ℝ := fun n => initialMean p t (n + 1) / (((n + 1 : ℕ) : ℝ) ^ ((p : ℝ) * t))
  let A : ℝ := Real.Gamma (1 + t) / Real.Gamma (1 + (p : ℝ) * t)
  let R : ℕ → ℝ := fun n => initialH t (prefixCount n ω) / (prefixCount n ω : ℝ) ^ t
  have h₁t : (0 : ℝ) < 1 + t := by linarith
  have h₁pt : (0 : ℝ) < 1 + (p : ℝ) * t := one_add_copy_mul_pos hp₀ hp₁ ht
  have hA : 0 < A := div_pos (Real.Gamma_pos_of_pos h₁t) (Real.Gamma_pos_of_pos h₁pt)
  have hM : Tendsto M atTop (𝓝 A) := by
    simpa only [M, A, Nat.cast_add, Nat.cast_one] using
      (tendsto_add_atTop_iff_nat 1).2 (tendsto_initialMean_div_rpow hp₀ hp₁ ht)
  have hR : Tendsto R atTop (𝓝 1) := by
    simpa only [R, Function.comp_def] using (tendsto_initialH_div_rpow ht).comp hS
  have hUpow : Tendsto (fun n => (U n) ^ t) atTop (𝓝 ((fullLimit p ω) ^ t)) := by
    exact hU.rpow_const (Or.inl (ne_of_gt hZ))
  have hprod := (hR.mul (hM.inv₀ (ne_of_gt hA))).mul hUpow
  have hfun : (fun n => R n * (M n)⁻¹ * (U n) ^ t) = fun n => normalizedH p t n ω := by
    funext n
    exact (normalizedH_eq_ratio_meanInv_rpow hp₀ hp₁ ht n ω (hk n)).symm
  rw [hfun] at hprod
  have hval : 1 * A⁻¹ * (fullLimit p ω) ^ t =
      (Real.Gamma (1 + (p : ℝ) * t) / Real.Gamma (1 + t)) * (fullLimit p ω) ^ t := by
    simp [A]
  rw [hval] at hprod
  exact hprod

lemma ae_tendsto_normalizedH_to_fullLimit_rpow {p : I} (hp₀ : 0 < (p : ℝ))
    (hp₁ : (p : ℝ) < 1) {t : ℝ} (ht : -1 < t) :
    ∀ᵐ ω ∂fullMeasure p, Tendsto (fun n => normalizedH p t n ω) atTop
      (𝓝 ((Real.Gamma (1 + (p : ℝ) * t) / Real.Gamma (1 + t)) *
        (fullLimit p ω) ^ t)) := by
  filter_upwards [ae_tendsto_prefixCount_div_rpow hp₀ hp₁, ae_prefixCount_atTop hp₀ hp₁,
    ae_fullLimit_pos hp₀ hp₁, ae_all_iff.2 (prefixCount_pos_ae p)] with ω hU hS hZ hk
  exact tendsto_normalizedH_to_fullLimit_rpow hp₀ hp₁ ht ω hU hS hZ hk

end Berw
