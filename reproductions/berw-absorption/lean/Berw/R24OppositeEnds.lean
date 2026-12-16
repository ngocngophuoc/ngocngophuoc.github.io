import Berw.Lambda

set_option autoImplicit false

namespace Berw

open Filter Set
open scoped BigOperators Topology

/-- The positional weight of the oldest `k` ones in a window of `m` positions.
The summand at zero-based `i` is the source position `i + 1`. -/
noncomputable def oldestEndWeight (p lambda : ℝ) (m k : ℕ) : ℝ :=
  ∑ i ∈ Finset.range k, weight p lambda (((i + 1 : ℕ) : ℝ) / (m : ℝ))

/-- The positional weight of the newest `k` ones in a window of `m` positions.
The summand counts backwards from source position `m`; subtraction is in `ℕ`. -/
noncomputable def newestEndWeight (p lambda : ℝ) (m k : ℕ) : ℝ :=
  ∑ i ∈ Finset.range k, weight p lambda (((m - i : ℕ) : ℝ) / (m : ℝ))

lemma continuous_weight {p lambda : ℝ} (hlambda : lambda ≠ 0) :
    Continuous (weight p lambda) := by
  rw [show weight p lambda = fun s => p * (Real.exp (lambda * s) - 1) / lambda from
    funext fun _ => weight_eq_closed_form hlambda]
  fun_prop

lemma hasDerivAt_weight {p lambda : ℝ} (hlambda : lambda ≠ 0) (s : ℝ) :
    HasDerivAt (weight p lambda) (p * Real.exp (lambda * s)) s := by
  have h := ((((hasDerivAt_id s).const_mul lambda).exp.sub_const 1).const_mul p).div_const lambda
  rw [show weight p lambda = fun x => p * (Real.exp (lambda * x) - 1) / lambda from
    funext fun _ => weight_eq_closed_form hlambda]
  convert h using 1
  · rfl
  · rfl
  · ext x
    rfl
  · dsimp only [id_eq, mul_one]
    field_simp [hlambda]

/-- The triangular arithmetic sum used to approximate the oldest-end weight. -/
lemma sum_succ_div_cast (m k : ℕ) :
    (∑ i ∈ Finset.range k, (((i + 1 : ℕ) : ℝ) / (m : ℝ))) =
      (k : ℝ) * (k + 1) / (2 * (m : ℝ)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring


lemma tendsto_div_one_of_relative_error {A B : ℕ → ℝ}
    (hB : ∀ᶠ m in atTop, 0 < B m)
    (herr : ∀ ε : ℝ, 0 < ε → ∀ᶠ m in atTop, |A m - B m| ≤ ε * B m) :
    Tendsto (fun m => A m / B m) atTop (𝓝 1) := by
  apply Metric.tendsto_atTop.2
  intro ε hε
  apply eventually_atTop.1
  filter_upwards [hB, herr (ε / 2) (half_pos hε)] with m hBm herrm
  have hBne : B m ≠ 0 := ne_of_gt hBm
  have hid : A m / B m - 1 = (A m - B m) / B m := by
    field_simp [hBne]
  rw [dist_eq_norm, Real.norm_eq_abs, hid, abs_div, abs_of_pos hBm]
  have hle : |A m - B m| / B m ≤ ε / 2 := by
    rw [div_le_iff₀ hBm]
    nlinarith [herrm]
  linarith

lemma newestEndWeight_relative_error {p lambda : ℝ} {m k : ℕ} {ε : ℝ}
    (h : ∀ i ∈ Finset.range k,
      |weight p lambda (((m - i : ℕ) : ℝ) / (m : ℝ)) - 1| ≤ ε) :
    |newestEndWeight p lambda m k - (k : ℝ)| ≤ ε * (k : ℝ) := by
  have hid : newestEndWeight p lambda m k - (k : ℝ) =
      ∑ i ∈ Finset.range k, (weight p lambda (((m - i : ℕ) : ℝ) / (m : ℝ)) - 1) := by
    simp only [newestEndWeight, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_range, nsmul_eq_mul, mul_one]
  rw [hid]
  calc
    |∑ i ∈ Finset.range k, (weight p lambda (((m - i : ℕ) : ℝ) / (m : ℝ)) - 1)| ≤
        ∑ i ∈ Finset.range k, |weight p lambda (((m - i : ℕ) : ℝ) / (m : ℝ)) - 1| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i ∈ Finset.range k, ε := Finset.sum_le_sum h
    _ = ε * (k : ℝ) := by simp [mul_comm]

lemma oldestEndWeight_relative_error {p lambda : ℝ} {m k : ℕ} {ε : ℝ}
    (h : ∀ i ∈ Finset.range k,
      |weight p lambda (((i + 1 : ℕ) : ℝ) / (m : ℝ)) -
        p * (((i + 1 : ℕ) : ℝ) / (m : ℝ))| ≤
          ε * (p * (((i + 1 : ℕ) : ℝ) / (m : ℝ)))) :
    |oldestEndWeight p lambda m k -
        p * ((k : ℝ) * (k + 1) / (2 * (m : ℝ)))| ≤
      ε * (p * ((k : ℝ) * (k + 1) / (2 * (m : ℝ)))) := by
  let q : ℕ → ℝ := fun i => ((i + 1 : ℕ) : ℝ) / (m : ℝ)
  have hid : oldestEndWeight p lambda m k -
        p * ((k : ℝ) * (k + 1) / (2 * (m : ℝ))) =
      ∑ i ∈ Finset.range k, (weight p lambda (q i) - p * q i) := by
    simp only [oldestEndWeight, Finset.sum_sub_distrib]
    dsimp only [q]
    rw [← Finset.mul_sum, sum_succ_div_cast]
  rw [hid]
  calc
    |∑ i ∈ Finset.range k, (weight p lambda (q i) - p * q i)| ≤
        ∑ i ∈ Finset.range k, |weight p lambda (q i) - p * q i| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ Finset.range k, ε * (p * q i) := by
      apply Finset.sum_le_sum
      intro i hi
      exact h i hi
    _ = ε * (p * ∑ i ∈ Finset.range k, q i) := by simp only [Finset.mul_sum]
    _ = ε * (p * ((k : ℝ) * (k + 1) / (2 * (m : ℝ)))) := by
      rw [show (∑ i ∈ Finset.range k, q i) =
        (k : ℝ) * (k + 1) / (2 * (m : ℝ)) from sum_succ_div_cast m k]



lemma exists_newestEndWeight_local_bound {p lambda : ℝ}
    (hlambda : 0 < lambda) (hroot : p * (Real.exp lambda - 1) = lambda)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ s : ℝ, |s - 1| < δ →
      |weight p lambda s - 1| ≤ ε := by
  have hw1 : weight p lambda 1 = 1 := weight_one hlambda.ne' hroot
  have hc := (continuous_weight (p := p) hlambda.ne').continuousAt (x := 1)
  change Tendsto (weight p lambda) (𝓝 1) (𝓝 (weight p lambda 1)) at hc
  have ht : Tendsto (weight p lambda) (𝓝 1) (𝓝 1) := by rwa [hw1] at hc
  have he : ∀ᶠ s in 𝓝 1, dist (weight p lambda s) 1 < ε :=
    Metric.tendsto_nhds.1 ht ε hε
  obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhds_iff.1 he
  refine ⟨δ, hδ, fun s hs => ?_⟩
  have hmem : s ∈ Metric.ball 1 δ := by
    simpa only [Metric.mem_ball, Real.dist_eq] using hs
  have hs' : dist (weight p lambda s) 1 < ε := hsub hmem
  exact (by simpa only [Real.dist_eq] using hs'.le)

lemma exists_oldestEndWeight_local_bound {p lambda : ℝ}
    (hp : 0 < p) (hlambda : 0 < lambda) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ s ∈ Set.Ioo (0 : ℝ) δ,
      |weight p lambda s - p * s| ≤ ε * (p * s) := by
  have hd := (hasDerivAt_weight (p := p) hlambda.ne' 0).tendsto_slope_zero_right
  have ht : Tendsto (fun s : ℝ => s⁻¹ • (weight p lambda (0 + s) - weight p lambda 0))
      (𝓝[>] 0) (𝓝 p) := by
    simpa only [mul_zero, Real.exp_zero, mul_one] using hd
  have he : ∀ᶠ s in 𝓝[>] 0,
      dist (s⁻¹ • (weight p lambda (0 + s) - weight p lambda 0)) p < ε * p :=
    Metric.tendsto_nhds.1 ht (ε * p) (mul_pos hε hp)
  obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhdsWithin_iff.1 he
  refine ⟨δ, hδ, fun s hs => ?_⟩
  have hmem : s ∈ Metric.ball 0 δ ∩ Set.Ioi (0 : ℝ) := by
    refine ⟨?_, hs.1⟩
    simp only [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hs.1]
    exact hs.2
  have hdist : dist (s⁻¹ • (weight p lambda (0 + s) - weight p lambda 0)) p < ε * p :=
    hsub hmem
  have hdist' : |weight p lambda s / s - p| < ε * p := by
    simpa only [Real.dist_eq, zero_add, weight_zero, sub_zero, smul_eq_mul,
      div_eq_mul_inv, mul_comm] using hdist
  have hsne : s ≠ 0 := ne_of_gt hs.1
  have hid : weight p lambda s - p * s = (weight p lambda s / s - p) * s := by
    field_simp [hsne]
  have hlt : |weight p lambda s - p * s| < (ε * p) * s := by
    rw [hid, abs_mul, abs_of_pos hs.1]
    exact mul_lt_mul_of_pos_right hdist' hs.1
  linarith [hlt]



/-- Newest-end weights are asymptotic to the number of ones.  The natural
subtraction in `newestEndWeight` is controlled by `k m ≤ m`. -/
lemma tendsto_newestEndWeight_div {p lambda : ℝ}
    (hlambda : 0 < lambda) (hroot : p * (Real.exp lambda - 1) = lambda)
    (k : ℕ → ℕ) (hk : Tendsto k atTop atTop)
    (hk0 : Tendsto (fun m => (k m : ℝ) / (m : ℝ)) atTop (𝓝 0))
    (hkm : ∀ᶠ m in atTop, k m ≤ m) :
    Tendsto (fun m => newestEndWeight p lambda m (k m) / (k m : ℝ))
      atTop (𝓝 1) := by
  have hkpos : ∀ᶠ m in atTop, 0 < (k m : ℝ) := by
    filter_upwards [hk.eventually_gt_atTop 0] with m hm
    exact_mod_cast hm
  apply tendsto_div_one_of_relative_error hkpos
  intro ε hε
  obtain ⟨δ, hδ, hlocal⟩ := exists_newestEndWeight_local_bound hlambda hroot hε
  have hkδ : ∀ᶠ m in atTop, (k m : ℝ) / (m : ℝ) < δ :=
    (tendsto_order.1 hk0).2 _ hδ
  filter_upwards [hkδ, hkm, eventually_gt_atTop 0] with m hkδm hkmm hm
  apply newestEndWeight_relative_error
  intro i hi
  apply hlocal
  have him : i ≤ m := by
    have hik : i < k m := Finset.mem_range.1 hi
    omega
  have hmreal : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have harg : (((m - i : ℕ) : ℝ) / (m : ℝ)) - 1 = -((i : ℝ) / (m : ℝ)) := by
    rw [Nat.cast_sub him]
    field_simp [hmreal.ne'] <;> ring
  rw [harg, abs_neg, abs_of_nonneg (div_nonneg (Nat.cast_nonneg i) hmreal.le)]
  calc
    (i : ℝ) / (m : ℝ) ≤ (k m : ℝ) / (m : ℝ) := by
      apply div_le_div_of_nonneg_right _ hmreal.le
      exact_mod_cast (Nat.le_of_lt (Finset.mem_range.1 hi))
    _ < δ := hkδm

/-- Oldest-end weights normalized by the exact triangular sum
`p * k * (k+1) / (2*m)` have limit one. -/
lemma tendsto_oldestEndWeight_div_triangular {p lambda : ℝ}
    (hp : 0 < p) (hlambda : 0 < lambda) (k : ℕ → ℕ)
    (hk : Tendsto k atTop atTop)
    (hk0 : Tendsto (fun m => (k m : ℝ) / (m : ℝ)) atTop (𝓝 0)) :
    Tendsto (fun m => oldestEndWeight p lambda m (k m) /
      (p * ((k m : ℝ) * (k m + 1) / (2 * (m : ℝ))))) atTop (𝓝 1) := by
  have hkpos : ∀ᶠ m in atTop, 0 < (k m : ℝ) := by
    filter_upwards [hk.eventually_gt_atTop 0] with m hm
    exact_mod_cast hm
  have hmpos : ∀ᶠ m : ℕ in atTop, 0 < (m : ℝ) := by
    filter_upwards [show ∀ᶠ m : ℕ in atTop, 0 < m from eventually_gt_atTop 0] with m hm
    exact_mod_cast hm
  have hB : ∀ᶠ m in atTop,
      0 < p * ((k m : ℝ) * (k m + 1) / (2 * (m : ℝ))) := by
    filter_upwards [hkpos, hmpos] with m hk hm
    positivity
  apply tendsto_div_one_of_relative_error hB
  intro ε hε
  obtain ⟨δ, hδ, hlocal⟩ := exists_oldestEndWeight_local_bound hp hlambda hε
  have hkδ : ∀ᶠ m in atTop, (k m : ℝ) / (m : ℝ) < δ :=
    (tendsto_order.1 hk0).2 _ hδ
  filter_upwards [hkδ, hmpos] with m hkδm hm
  apply oldestEndWeight_relative_error
  intro i hi
  apply hlocal
  have hik : i + 1 ≤ k m := Finset.mem_range.1 hi
  have hq0 : 0 < ((i + 1 : ℕ) : ℝ) / (m : ℝ) := by positivity
  refine ⟨hq0, ?_⟩
  calc
    ((i + 1 : ℕ) : ℝ) / (m : ℝ) ≤ (k m : ℝ) / (m : ℝ) := by
      apply div_le_div_of_nonneg_right _ hm.le
      exact_mod_cast hik
    _ < δ := hkδm

/-- **R24, oldest-end asymptotic**: `V ~ p*k^2/(2*m)`. -/
lemma tendsto_oldestEndWeight_div_sq {p lambda : ℝ}
    (hp : 0 < p) (hlambda : 0 < lambda) (k : ℕ → ℕ)
    (hk : Tendsto k atTop atTop)
    (hk0 : Tendsto (fun m => (k m : ℝ) / (m : ℝ)) atTop (𝓝 0)) :
    Tendsto (fun m => oldestEndWeight p lambda m (k m) /
      (p * (k m : ℝ) ^ 2 / (2 * (m : ℝ)))) atTop (𝓝 1) := by
  have hfirst := tendsto_oldestEndWeight_div_triangular hp hlambda k hk hk0
  have hkpos : ∀ᶠ m in atTop, 0 < (k m : ℝ) := by
    filter_upwards [hk.eventually_gt_atTop 0] with m hm
    exact_mod_cast hm
  have hmpos : ∀ᶠ m : ℕ in atTop, 0 < (m : ℝ) := by
    filter_upwards [show ∀ᶠ m : ℕ in atTop, 0 < m from eventually_gt_atTop 0] with m hm
    exact_mod_cast hm
  have hkInv : Tendsto (fun m => (k m : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hk)
  have hfactor : Tendsto (fun m => ((k m : ℝ) + 1) / (k m : ℝ)) atTop (𝓝 1) := by
    have hlim : Tendsto (fun m => 1 + (k m : ℝ)⁻¹) atTop (𝓝 (1 + 0)) :=
      tendsto_const_nhds.add hkInv
    simp only [add_zero] at hlim
    apply hlim.congr'
    filter_upwards [hkpos] with m hkposm
    field_simp [ne_of_gt hkposm] <;> ring
  have hprod := hfirst.mul hfactor
  simp only [one_mul] at hprod
  apply hprod.congr'
  filter_upwards [hkpos, hmpos] with m hkposm hmposm
  have hk1 : (k m : ℝ) + 1 ≠ 0 := by positivity
  field_simp [hp.ne', ne_of_gt hkposm, ne_of_gt hmposm, hk1] <;> ring



lemma tendsto_natCast_rpow_atTop {rho : ℝ} (hrho : 0 < rho) :
    Tendsto (fun m : ℕ => (m : ℝ) ^ rho) atTop atTop :=
  (tendsto_rpow_atTop hrho).comp tendsto_natCast_atTop_atTop

lemma tendsto_floor_rpow_atTop {rho : ℝ} (hrho : 0 < rho) :
    Tendsto (fun m : ℕ => ⌊(m : ℝ) ^ rho⌋₊) atTop atTop :=
  tendsto_nat_floor_atTop.comp (tendsto_natCast_rpow_atTop hrho)

lemma tendsto_floor_rpow_div_rpow {rho : ℝ} (hrho : 0 < rho) :
    Tendsto (fun m : ℕ => (⌊(m : ℝ) ^ rho⌋₊ : ℝ) / (m : ℝ) ^ rho)
      atTop (𝓝 1) :=
  (tendsto_nat_floor_div_atTop (R := ℝ)).comp (tendsto_natCast_rpow_atTop hrho)

lemma tendsto_rpow_div_natCast {rho : ℝ} (hrho1 : rho < 1) :
    Tendsto (fun m : ℕ => (m : ℝ) ^ rho / (m : ℝ)) atTop (𝓝 0) := by
  have hpow : Tendsto (fun m : ℕ => (m : ℝ) ^ (rho - 1)) atTop (𝓝 0) := by
    simpa only [neg_sub, Function.comp_def] using
      (tendsto_rpow_neg_atTop (sub_pos.mpr hrho1)).comp tendsto_natCast_atTop_atTop
  apply hpow.congr'
  filter_upwards [eventually_gt_atTop 0] with m hm
  have hmreal : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  rw [Real.rpow_sub hmreal, Real.rpow_one]

lemma tendsto_floor_rpow_div_natCast {rho : ℝ} (hrho : 0 < rho) (hrho1 : rho < 1) :
    Tendsto (fun m : ℕ => (⌊(m : ℝ) ^ rho⌋₊ : ℝ) / (m : ℝ)) atTop (𝓝 0) := by
  have hprod := (tendsto_floor_rpow_div_rpow hrho).mul (tendsto_rpow_div_natCast hrho1)
  simp only [one_mul] at hprod
  apply hprod.congr'
  filter_upwards [eventually_gt_atTop 0] with m hm
  have hmreal : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hpow : (m : ℝ) ^ rho ≠ 0 := (Real.rpow_pos_of_pos hmreal rho).ne'
  field_simp [hpow] <;> ring

lemma eventually_floor_rpow_le {rho : ℝ} (hrho1 : rho < 1) :
    ∀ᶠ m : ℕ in atTop, ⌊(m : ℝ) ^ rho⌋₊ ≤ m := by
  filter_upwards [eventually_ge_atTop 1] with m hm
  have hmreal : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hr : (m : ℝ) ^ rho ≤ (m : ℝ) := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le hmreal hrho1.le
  have hf : (⌊(m : ℝ) ^ rho⌋₊ : ℝ) ≤ (m : ℝ) :=
    (Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg m) rho)).trans hr
  exact_mod_cast hf

/-- R24's exact newest-end sequence with `k = floor(m^rho)`. -/
lemma tendsto_newestEndWeight_floor_rpow_div {p lambda rho : ℝ}
    (hlambda : 0 < lambda) (hroot : p * (Real.exp lambda - 1) = lambda)
    (hrho : 0 < rho) (hrho1 : rho < 1) :
    Tendsto (fun m => newestEndWeight p lambda m ⌊(m : ℝ) ^ rho⌋₊ /
      (⌊(m : ℝ) ^ rho⌋₊ : ℝ)) atTop (𝓝 1) :=
  tendsto_newestEndWeight_div hlambda hroot _ (tendsto_floor_rpow_atTop hrho)
    (tendsto_floor_rpow_div_natCast hrho hrho1) (eventually_floor_rpow_le hrho1)

/-- R24's exact oldest-end sequence with `k = floor(m^rho)`. -/
lemma tendsto_oldestEndWeight_floor_rpow_div_sq {p lambda rho : ℝ}
    (hp : 0 < p) (hlambda : 0 < lambda) (hrho : 0 < rho) (hrho1 : rho < 1) :
    Tendsto (fun m => oldestEndWeight p lambda m ⌊(m : ℝ) ^ rho⌋₊ /
      (p * (⌊(m : ℝ) ^ rho⌋₊ : ℝ) ^ 2 / (2 * (m : ℝ)))) atTop (𝓝 1) :=
  tendsto_oldestEndWeight_div_sq hp hlambda _ (tendsto_floor_rpow_atTop hrho)
    (tendsto_floor_rpow_div_natCast hrho hrho1)



/-- Logarithmic growth is determined by a ratio to a real power tending to one. -/
lemma tendsto_log_div_log_of_div_rpow_pos {V : ℕ → ℝ} {rho c : ℝ}
    (hc : 0 < c) (h : Tendsto (fun m => V m / (m : ℝ) ^ rho) atTop (𝓝 c)) :
    Tendsto (fun m => Real.log (V m) / Real.log (m : ℝ)) atTop (𝓝 rho) := by
  have hrpos : ∀ᶠ m in atTop, 0 < V m / (m : ℝ) ^ rho :=
    (tendsto_order.1 h).1 0 hc
  have hlogratio : Tendsto (fun m => Real.log (V m / (m : ℝ) ^ rho))
      atTop (𝓝 (Real.log c)) := by
    have hcont := (Real.continuousAt_log (x := c) hc.ne').tendsto.comp h
    simpa only [Function.comp_def] using hcont
  have hInvLog : Tendsto (fun m : ℕ => (Real.log (m : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have hdiv : Tendsto (fun m => Real.log (V m / (m : ℝ) ^ rho) /
      Real.log (m : ℝ)) atTop (𝓝 0) := by
    have hp := hlogratio.mul hInvLog
    simpa only [mul_zero, div_eq_mul_inv] using hp
  have hsum := hdiv.add_const rho
  simp only [zero_add] at hsum
  apply hsum.congr'
  filter_upwards [hrpos, eventually_gt_atTop 1] with m hr hm
  have hm0 : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt hm)
  have hm1 : (1 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hpow : (m : ℝ) ^ rho ≠ 0 := (Real.rpow_pos_of_pos hm0 rho).ne'
  have hlog : Real.log (m : ℝ) ≠ 0 := ne_of_gt (Real.log_pos hm1)
  have hVpos : 0 < V m := by
    have he : V m = (V m / (m : ℝ) ^ rho) * (m : ℝ) ^ rho := by
      field_simp [hpow]
    rw [he]
    exact mul_pos hr (Real.rpow_pos_of_pos hm0 rho)
  rw [Real.log_div hVpos.ne' hpow, Real.log_rpow hm0]
  field_simp [hlog] <;> ring


lemma tendsto_log_div_log_of_div_rpow {V : ℕ → ℝ} {rho : ℝ}
    (h : Tendsto (fun m => V m / (m : ℝ) ^ rho) atTop (𝓝 1)) :
    Tendsto (fun m => Real.log (V m) / Real.log (m : ℝ)) atTop (𝓝 rho) :=
  tendsto_log_div_log_of_div_rpow_pos zero_lt_one h


/-- In the source's normalization, the newest-end weight is asymptotic to
`m^rho` when `k = floor(m^rho)`. -/
lemma tendsto_newestEndWeight_div_rpow {p lambda rho : ℝ}
    (hlambda : 0 < lambda) (hroot : p * (Real.exp lambda - 1) = lambda)
    (hrho : 0 < rho) (hrho1 : rho < 1) :
    Tendsto (fun m => newestEndWeight p lambda m ⌊(m : ℝ) ^ rho⌋₊ /
      (m : ℝ) ^ rho) atTop (𝓝 1) := by
  have hkpos : ∀ᶠ m : ℕ in atTop, 0 < (⌊(m : ℝ) ^ rho⌋₊ : ℝ) := by
    filter_upwards [(tendsto_floor_rpow_atTop hrho).eventually_gt_atTop 0] with m hm
    exact_mod_cast hm
  have hprod := (tendsto_newestEndWeight_floor_rpow_div hlambda hroot hrho hrho1).mul
    (tendsto_floor_rpow_div_rpow hrho)
  simp only [one_mul] at hprod
  apply hprod.congr'
  filter_upwards [hkpos, eventually_gt_atTop 0] with m hk hm
  have hmreal : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hpow : (m : ℝ) ^ rho ≠ 0 := (Real.rpow_pos_of_pos hmreal rho).ne'
  field_simp [ne_of_gt hk, hpow] <;> ring

/-- The oldest-end weight has the source's exact power-law normalization. -/
lemma tendsto_oldestEndWeight_div_rpow {p lambda rho : ℝ}
    (hp : 0 < p) (hlambda : 0 < lambda) (hrho : 0 < rho) (hrho1 : rho < 1) :
    Tendsto (fun m => oldestEndWeight p lambda m ⌊(m : ℝ) ^ rho⌋₊ /
      ((p / 2) * (m : ℝ) ^ (2 * rho - 1))) atTop (𝓝 1) := by
  have hkpos : ∀ᶠ m : ℕ in atTop, 0 < (⌊(m : ℝ) ^ rho⌋₊ : ℝ) := by
    filter_upwards [(tendsto_floor_rpow_atTop hrho).eventually_gt_atTop 0] with m hm
    exact_mod_cast hm
  have hprod := (tendsto_oldestEndWeight_floor_rpow_div_sq hp hlambda hrho hrho1).mul
    ((tendsto_floor_rpow_div_rpow hrho).pow 2)
  simp only [one_mul, one_pow] at hprod
  apply hprod.congr'
  filter_upwards [hkpos, eventually_gt_atTop 0] with m hk hm
  have hmreal : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hpow : (m : ℝ) ^ rho ≠ 0 := (Real.rpow_pos_of_pos hmreal rho).ne'
  have hpow2 : ((m : ℝ) ^ rho) ^ 2 = (m : ℝ) ^ (2 * rho) := by
    rw [← Real.rpow_natCast ((m : ℝ) ^ rho) 2, ← Real.rpow_mul hmreal.le]
    congr 1
    ring
  have hpowde : (m : ℝ) ^ (2 * rho) / (m : ℝ) = (m : ℝ) ^ (2 * rho - 1) := by
    rw [Real.rpow_sub hmreal, Real.rpow_one]
  calc
    oldestEndWeight p lambda m ⌊(m : ℝ) ^ rho⌋₊ /
          (p * (⌊(m : ℝ) ^ rho⌋₊ : ℝ) ^ 2 / (2 * (m : ℝ))) *
        ((⌊(m : ℝ) ^ rho⌋₊ : ℝ) / (m : ℝ) ^ rho) ^ 2 =
        oldestEndWeight p lambda m ⌊(m : ℝ) ^ rho⌋₊ /
          ((p / 2) * (((m : ℝ) ^ rho) ^ 2 / (m : ℝ))) := by
      field_simp [hp.ne', ne_of_gt hk, hpow, hmreal.ne'] <;> ring
    _ = oldestEndWeight p lambda m ⌊(m : ℝ) ^ rho⌋₊ /
          ((p / 2) * (m : ℝ) ^ (2 * rho - 1)) := by rw [hpow2, hpowde]

/-- **R24, newest-end logarithmic growth**: `log V / log m → rho`. -/
theorem tendsto_log_newestEndWeight_div_log {p lambda rho : ℝ}
    (hlambda : 0 < lambda) (hroot : p * (Real.exp lambda - 1) = lambda)
    (hrho : 0 < rho) (hrho1 : rho < 1) :
    Tendsto (fun m => Real.log (newestEndWeight p lambda m ⌊(m : ℝ) ^ rho⌋₊) /
      Real.log (m : ℝ)) atTop (𝓝 rho) :=
  tendsto_log_div_log_of_div_rpow (tendsto_newestEndWeight_div_rpow hlambda hroot hrho hrho1)

/-- **R24, oldest-end logarithmic growth**: `log V / log m → 2*rho - 1`. -/
theorem tendsto_log_oldestEndWeight_div_log {p lambda rho : ℝ}
    (hp : 0 < p) (hlambda : 0 < lambda) (hrho : 0 < rho) (hrho1 : rho < 1) :
    Tendsto (fun m => Real.log (oldestEndWeight p lambda m ⌊(m : ℝ) ^ rho⌋₊) /
      Real.log (m : ℝ)) atTop (𝓝 (2 * rho - 1)) := by
  have hconst : 0 < p / 2 := by positivity
  have hscaled := (tendsto_oldestEndWeight_div_rpow hp hlambda hrho hrho1).mul_const (p / 2)
  simp only [one_mul] at hscaled
  have hratio : Tendsto (fun m => oldestEndWeight p lambda m ⌊(m : ℝ) ^ rho⌋₊ /
      (m : ℝ) ^ (2 * rho - 1)) atTop (𝓝 (p / 2)) := by
    apply hscaled.congr'
    filter_upwards [eventually_gt_atTop 0] with m hm
    have hmreal : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
    have hpow : (m : ℝ) ^ (2 * rho - 1) ≠ 0 :=
      (Real.rpow_pos_of_pos hmreal (2 * rho - 1)).ne'
    field_simp [ne_of_gt hconst, hpow] <;> ring
  exact tendsto_log_div_log_of_div_rpow_pos hconst hratio


end Berw
