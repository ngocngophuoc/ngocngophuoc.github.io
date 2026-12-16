import Mathlib

/-!
# The Gamma cumulants in the proof of Theorem A

This file proves the logarithmic first- and second-derivative calculation at
zero for the limiting MGF in BERW's Theorem A.  In particular, it does not
postulate a Taylor expansion of `Real.Gamma`.  The second coefficient is
obtained from Euler's product and two termwise differentiations.
-/

set_option autoImplicit false

open Filter Set
open scoped Topology BigOperators

namespace Berw

/-- The convergent summands in the expansion of `log Gamma (1+t) + gamma*t`.
The sum is over `n : ℕ`, corresponding to the integer `j = n+1`. -/
noncomputable def logGammaSeriesTerm (n : ℕ) (t : ℝ) : ℝ :=
  t / ((n : ℝ) + 1) + Real.log (1 + ((n : ℝ) + 1)) -
    Real.log ((1 + ((n : ℝ) + 1)) + t)

/-- The first derivative of `logGammaSeriesTerm n`. -/
noncomputable def logGammaSeriesSlope (n : ℕ) (t : ℝ) : ℝ :=
  1 / ((n : ℝ) + 1) - 1 / ((1 + ((n : ℝ) + 1)) + t)

/-- The second derivative of `logGammaSeriesTerm n`. -/
noncomputable def logGammaSeriesCurvature (n : ℕ) (t : ℝ) : ℝ :=
  1 / ((1 + ((n : ℝ) + 1)) + t) ^ 2

lemma logGammaSeriesTerm_zero (n : ℕ) : logGammaSeriesTerm n 0 = 0 := by
  simp [logGammaSeriesTerm]

lemma hasDerivAt_logGammaSeriesTerm {t : ℝ} (n : ℕ)
    (ht : 0 < (1 + ((n : ℝ) + 1)) + t) :
    HasDerivAt (logGammaSeriesTerm n) (logGammaSeriesSlope n t) t := by
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hden : (1 + ((n : ℝ) + 1)) + t ≠ 0 := ne_of_gt ht
  have hlog0 := ((hasDerivAt_const t (1 + ((n : ℝ) + 1))).add
    (hasDerivAt_id t)).log hden
  change HasDerivAt (fun y : ℝ => Real.log ((1 + ((n : ℝ) + 1)) + y))
    ((0 + 1) / ((1 + ((n : ℝ) + 1)) + t)) t at hlog0
  have hlog : HasDerivAt (fun y : ℝ => Real.log ((1 + ((n : ℝ) + 1)) + y))
      (1 / ((1 + ((n : ℝ) + 1)) + t)) t := by
    simpa using hlog0
  change HasDerivAt
    (fun y : ℝ => y / ((n : ℝ) + 1) + Real.log (1 + ((n : ℝ) + 1)) -
      Real.log ((1 + ((n : ℝ) + 1)) + y))
    (1 / ((n : ℝ) + 1) - 1 / ((1 + ((n : ℝ) + 1)) + t)) t
  convert! (((hasDerivAt_id t).div_const ((n : ℝ) + 1)).add_const
    (Real.log (1 + ((n : ℝ) + 1)))).sub hlog using 1

lemma hasDerivAt_logGammaSeriesSlope {t : ℝ} (n : ℕ)
    (ht : 0 < (1 + ((n : ℝ) + 1)) + t) :
    HasDerivAt (logGammaSeriesSlope n) (logGammaSeriesCurvature n t) t := by
  have hden : (1 + ((n : ℝ) + 1)) + t ≠ 0 := ne_of_gt ht
  have hinv0 := ((hasDerivAt_const t (1 + ((n : ℝ) + 1))).add
    (hasDerivAt_id t)).inv hden
  have hinv : HasDerivAt (fun y : ℝ => 1 / ((1 + ((n : ℝ) + 1)) + y))
      (-1 / ((1 + ((n : ℝ) + 1)) + t) ^ 2) t := by
    convert! hinv0 using 1
    · ext y
      simp [Pi.inv_apply, Pi.add_apply, one_div]
    · simp [one_div]
  change HasDerivAt
    (fun y : ℝ => 1 / ((n : ℝ) + 1) - 1 / ((1 + ((n : ℝ) + 1)) + y))
    (1 / ((1 + ((n : ℝ) + 1)) + t) ^ 2) t
  convert! (hasDerivAt_const t (1 / ((n : ℝ) + 1))).sub hinv using 1
  ring

lemma norm_logGammaSeriesSlope_le {j t : ℝ} (hj : 1 ≤ j) (ht : |t| ≤ 1 / 2) :
    ‖1 / j - 1 / (j + 1 + t)‖ ≤ 3 / j ^ 2 := by
  have hj0 : 0 < j := lt_of_lt_of_le zero_lt_one hj
  have htlo : -(1 / 2 : ℝ) ≤ t := neg_le_of_abs_le ht
  have hthi : t ≤ 1 / 2 := le_of_abs_le ht
  have hdenpos : 0 < j + 1 + t := by nlinarith
  have hnum : |1 + t| ≤ 3 / 2 := by
    rw [abs_le]
    constructor <;> linarith
  have hdenlower : j ^ 2 / 2 ≤ j * (j + 1 + t) := by
    nlinarith [sq_nonneg j]
  have heq : 1 / j - 1 / (j + 1 + t) = (1 + t) / (j * (j + 1 + t)) := by
    field_simp [ne_of_gt hj0, ne_of_gt hdenpos]
    ring
  simp only [heq, norm_div, Real.norm_eq_abs, abs_of_pos (mul_pos hj0 hdenpos)]
  calc
    |1 + t| / (j * (j + 1 + t)) ≤ (3 / 2) / (j * (j + 1 + t)) := by
      exact div_le_div_of_nonneg_right hnum (mul_pos hj0 hdenpos).le
    _ ≤ (3 / 2) / (j ^ 2 / 2) := by
      exact div_le_div_of_nonneg_left (by norm_num) (by positivity) hdenlower
    _ = 3 / j ^ 2 := by field_simp [ne_of_gt hj0]

lemma summable_slope_bound : Summable (fun n : ℕ =>
    3 / ((n : ℝ) + 1) ^ 2) := by
  have h := (Real.summable_one_div_nat_pow (p := 2)).2 (by norm_num)
  have hshift := (summable_nat_add_iff 1).2 h
  exact hshift.mul_left 3 |>.congr fun n => by
    simp only [Nat.cast_add, Nat.cast_one]
    field_simp

lemma summable_curvature_bound : Summable (fun n : ℕ =>
    4 / ((n : ℝ) + 1) ^ 2) := by
  have h := (Real.summable_one_div_nat_pow (p := 2)).2 (by norm_num)
  have hshift := (summable_nat_add_iff 1).2 h
  exact hshift.mul_left 4 |>.congr fun n => by
    simp only [Nat.cast_add, Nat.cast_one]
    field_simp

lemma norm_logGammaSeriesSlope_apply_le (n : ℕ) {t : ℝ}
    (ht : t ∈ Set.Ioo (-(1 / 2 : ℝ)) (1 / 2)) :
    ‖logGammaSeriesSlope n t‖ ≤ 3 / ((n : ℝ) + 1) ^ 2 := by
  have habs : |t| ≤ 1 / 2 := abs_le.mpr ⟨le_of_lt ht.1, le_of_lt ht.2⟩
  have h := norm_logGammaSeriesSlope_le (j := (n : ℝ) + 1) (t := t)
    (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le n)) habs
  rw [logGammaSeriesSlope, show 1 + ((n : ℝ) + 1) = (n : ℝ) + 1 + 1 by ring]
  exact h

lemma norm_logGammaSeriesCurvature_le (n : ℕ) {t : ℝ}
    (ht : t ∈ Set.Ioo (-(1 / 2 : ℝ)) (1 / 2)) :
    ‖logGammaSeriesCurvature n t‖ ≤ 4 / ((n : ℝ) + 1) ^ 2 := by
  have hn : (1 : ℝ) ≤ (n : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le n)
  have htlo : -(1 / 2 : ℝ) < t := ht.1
  have hpos : 0 < (1 + ((n : ℝ) + 1)) + t := by nlinarith
  have hlower : ((n : ℝ) + 1) / 2 ≤ (1 + ((n : ℝ) + 1)) + t := by
    nlinarith
  rw [logGammaSeriesCurvature, norm_div, norm_one, norm_pow, Real.norm_eq_abs,
    abs_of_pos hpos]
  have hsquare : (((n : ℝ) + 1) / 2) ^ 2 ≤ ((1 + ((n : ℝ) + 1)) + t) ^ 2 :=
    (sq_le_sq₀ (by positivity) hpos.le).2 hlower
  calc
    1 / ((1 + ((n : ℝ) + 1)) + t) ^ 2 ≤ 1 / (((n : ℝ) + 1) / 2) ^ 2 := by
      exact one_div_le_one_div_of_le (by positivity) hsquare
    _ = 4 / ((n : ℝ) + 1) ^ 2 := by field_simp [ne_of_gt (lt_of_lt_of_le zero_lt_one hn)]; ring

lemma summable_logGammaSeriesTerm {t : ℝ}
    (ht : t ∈ Set.Ioo (-(1 / 2 : ℝ)) (1 / 2)) :
    Summable (fun n => logGammaSeriesTerm n t) := by
  apply summable_of_summable_hasDerivAt_of_isPreconnected
    summable_slope_bound isOpen_Ioo (convex_Ioo _ _).isPreconnected
    (fun n y hy => hasDerivAt_logGammaSeriesTerm (t := y) n (by linarith [hy.1]))
    norm_logGammaSeriesSlope_apply_le (show (0 : ℝ) ∈ Set.Ioo (-(1 / 2 : ℝ)) (1 / 2) by norm_num)
    (by simp [logGammaSeriesTerm_zero]) ht

lemma hasDerivAt_tsum_logGammaSeriesTerm {t : ℝ}
    (ht : t ∈ Set.Ioo (-(1 / 2 : ℝ)) (1 / 2)) :
    HasDerivAt (fun y => ∑' n, logGammaSeriesTerm n y)
      (∑' n, logGammaSeriesSlope n t) t := by
  exact hasDerivAt_tsum_of_isPreconnected
    summable_slope_bound isOpen_Ioo (convex_Ioo _ _).isPreconnected
    (fun n y hy => hasDerivAt_logGammaSeriesTerm (t := y) n (by linarith [hy.1]))
    norm_logGammaSeriesSlope_apply_le (show (0 : ℝ) ∈ Set.Ioo (-(1 / 2 : ℝ)) (1 / 2) by norm_num)
    (by simp [logGammaSeriesTerm_zero]) ht

lemma hasDerivAt_tsum_logGammaSeriesSlope :
    HasDerivAt (fun y => ∑' n, logGammaSeriesSlope n y)
      (∑' n, logGammaSeriesCurvature n 0) 0 := by
  apply hasDerivAt_tsum_of_isPreconnected
    summable_curvature_bound isOpen_Ioo (convex_Ioo _ _).isPreconnected
    (fun n y hy => hasDerivAt_logGammaSeriesSlope (t := y) n (by linarith [hy.1]))
    norm_logGammaSeriesCurvature_le
    (show (0 : ℝ) ∈ Set.Ioo (-(1 / 2 : ℝ)) (1 / 2) by norm_num)
  · have h := (Real.summable_one_div_nat_pow (p := 2)).2 (by norm_num)
    have hshift := (summable_nat_add_iff 1).2 h
    refine Summable.of_nonneg_of_le (fun n => ?_) (fun n => ?_) hshift
    · rw [logGammaSeriesSlope]
      have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have heq : 1 / ((n : ℝ) + 1) - 1 / (1 + ((n : ℝ) + 1) + 0) =
          1 / (((n : ℝ) + 1) * ((n : ℝ) + 2)) := by
        field_simp [ne_of_gt hn]
        ring
      rw [heq]
      positivity
    · rw [logGammaSeriesSlope]
      have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have heq : 1 / ((n : ℝ) + 1) - 1 / (1 + ((n : ℝ) + 1) + 0) =
          1 / (((n : ℝ) + 1) * ((n : ℝ) + 2)) := by
        field_simp [ne_of_gt hn]
        ring
      rw [heq]
      have hle : ((n : ℝ) + 1) ^ 2 ≤ ((n : ℝ) + 1) * ((n : ℝ) + 2) := by
        nlinarith
      simpa only [Nat.cast_add, Nat.cast_one] using
        one_div_le_one_div_of_le (sq_pos_of_pos hn) hle
  · norm_num

/-- The finite Euler-product sum with its harmless `j=0` term separated. -/
noncomputable def logGammaSeriesPartial (n : ℕ) (t : ℝ) : ℝ :=
  -Real.log (1 + t) + ∑ k ∈ Finset.range n, logGammaSeriesTerm k t

/-- The logarithm of Gamma with its first Taylor coefficient removed. -/
noncomputable def logGammaCorrection (t : ℝ) : ℝ :=
  Real.log (Real.Gamma (1 + t)) + Real.eulerMascheroniConstant * t

lemma cast_harmonic_eq_sum (n : ℕ) :
    (harmonic n : ℝ) = ∑ k ∈ Finset.range n, 1 / ((k : ℝ) + 1) := by
  simp only [harmonic, Rat.cast_sum, Rat.cast_inv, one_div]
  apply Finset.sum_congr rfl
  intro k hk
  push_cast
  rfl

lemma prod_one_add_one_add_range (n : ℕ) :
    (∏ k ∈ Finset.range n, (1 + ((k : ℝ) + 1))) = (Nat.factorial (n + 1) : ℝ) := by
  have hnat : (∏ k ∈ Finset.range n, (k + 2)) = Nat.factorial (n + 1) := by
    induction n with
    | zero => simp
    | succ n ih =>
        rw [Finset.prod_range_succ, ih, Nat.factorial_succ (n + 1)]
        ring
  calc
    (∏ k ∈ Finset.range n, (1 + ((k : ℝ) + 1))) =
        ∏ k ∈ Finset.range n, ((k : ℝ) + 2) := by
      apply Finset.prod_congr rfl
      intro k hk
      ring
    _ = (Nat.factorial (n + 1) : ℝ) := by exact_mod_cast hnat

lemma sum_log_one_add_one_add_range (n : ℕ) :
    (∑ k ∈ Finset.range n, Real.log (1 + ((k : ℝ) + 1))) =
      Real.log (Nat.factorial (n + 1) : ℝ) := by
  rw [← prod_one_add_one_add_range, Real.log_prod]
  intro k hk
  positivity

/-- The finite form of the logarithmic Euler-product expansion. -/
lemma logGammaSeriesPartial_eq {n : ℕ} (hn : 1 ≤ n) {t : ℝ} (ht : -1 < t) :
    logGammaSeriesPartial n t =
      Real.log (Real.GammaSeq (1 + t) n) +
        t * ((harmonic n : ℝ) - Real.log n) +
        Real.log (((n : ℝ) + 1) / n) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (Nat.zero_lt_one.trans_le hn)
  have ht0 : (0 : ℝ) < 1 + t := by linarith
  have hnpow : (n : ℝ) ^ (1 + t) ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hn0 _)
  have hfact : (Nat.factorial n : ℝ) ≠ 0 := by positivity
  have hprod : (∏ j ∈ Finset.range (n + 1), ((1 + t) + (j : ℝ))) ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro j hj
    have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    nlinarith
  have hsumt : (∑ k ∈ Finset.range n, t / ((k : ℝ) + 1)) =
      t * (harmonic n : ℝ) := by
    rw [cast_harmonic_eq_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k hk
    ring
  have hlogquot : Real.log (((n : ℝ) + 1) / n) =
      Real.log ((n : ℝ) + 1) - Real.log n := by
    rw [Real.log_div (by positivity) (ne_of_gt hn0)]
  have hfactlog : Real.log (Nat.factorial (n + 1) : ℝ) =
      Real.log ((n : ℝ) + 1) + Real.log (Nat.factorial n : ℝ) := by
    rw [Nat.factorial_succ]
    push_cast
    rw [Real.log_mul (by positivity) (by positivity)]
  simp only [logGammaSeriesPartial, logGammaSeriesTerm, Finset.sum_sub_distrib,
    Finset.sum_add_distrib]
  rw [hsumt, sum_log_one_add_one_add_range, hlogquot]
  unfold Real.GammaSeq
  rw [Real.log_div (mul_ne_zero hnpow hfact) hprod,
    Real.log_mul hnpow hfact, Real.log_rpow hn0, Real.log_prod]
  · rw [Finset.sum_range_succ']
    simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, add_zero]
    rw [hfactlog]
    ring
  · intro j hj
    have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    nlinarith

/-- The infinite logarithmic series with the `j=0` term included. -/
noncomputable def logGammaSeries (t : ℝ) : ℝ :=
  -Real.log (1 + t) + ∑' n : ℕ, logGammaSeriesTerm n t

lemma tendsto_logGammaSeriesPartial {t : ℝ}
    (ht : t ∈ Set.Ioo (-(1 / 2 : ℝ)) (1 / 2)) :
    Tendsto (fun n => logGammaSeriesPartial n t) atTop (𝓝 (logGammaSeries t)) := by
  have hsum := (summable_logGammaSeriesTerm ht).hasSum.tendsto_sum_nat
  exact tendsto_const_nhds.add hsum

lemma tendsto_log_quotient :
    Tendsto (fun n : ℕ => Real.log (((n : ℝ) + 1) / n)) atTop (𝓝 0) := by
  apply Real.tendsto_log_nat_add_one_sub_log.congr'
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (Nat.zero_lt_one.trans_le hn)
  rw [Real.log_div (by positivity) (ne_of_gt hn0)]

lemma tendsto_logGammaSeriesPartial_euler {t : ℝ}
    (ht : t ∈ Set.Ioo (-(1 / 2 : ℝ)) (1 / 2)) :
    Tendsto (fun n => logGammaSeriesPartial n t) atTop (𝓝 (logGammaCorrection t)) := by
  have ht0 : 0 < 1 + t := by linarith [ht.1]
  have hGamma := (Real.GammaSeq_tendsto_Gamma (1 + t)).log
    (ne_of_gt (Real.Gamma_pos_of_pos ht0))
  have hHarm := Real.tendsto_harmonic_sub_log.const_mul t
  have hmain := (hGamma.add hHarm).add tendsto_log_quotient
  have hEq : (fun n => Real.log (Real.GammaSeq (1 + t) n) +
        t * ((harmonic n : ℝ) - Real.log n) +
        Real.log (((n : ℝ) + 1) / n)) =ᶠ[atTop]
      (fun n => logGammaSeriesPartial n t) := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact (logGammaSeriesPartial_eq hn (by linarith [ht.1])).symm
  have hlim := hmain.congr' hEq
  simpa only [logGammaCorrection, add_zero, add_assoc, mul_comm] using hlim

/-- Euler's product gives the absolutely convergent logarithmic series used
below.  This is a proof of the expansion, not a Taylor hypothesis. -/
lemma logGammaCorrection_eq_series {t : ℝ}
    (ht : t ∈ Set.Ioo (-(1 / 2 : ℝ)) (1 / 2)) :
    logGammaCorrection t = logGammaSeries t :=
  (tendsto_nhds_unique (tendsto_logGammaSeriesPartial ht)
    (tendsto_logGammaSeriesPartial_euler ht)).symm

lemma logGammaCorrection_eventuallyEq_series {t : ℝ}
    (ht : t ∈ Set.Ioo (-(1 / 2 : ℝ)) (1 / 2)) :
    logGammaCorrection =ᶠ[𝓝 t] logGammaSeries := by
  filter_upwards [isOpen_Ioo.mem_nhds ht] with y hy
  exact logGammaCorrection_eq_series hy

lemma hasDerivAt_logGammaCorrection_zero :
    HasDerivAt logGammaCorrection 0 0 := by
  have hlin : HasDerivAt (fun t : ℝ => 1 + t) 1 0 := by
    convert! (hasDerivAt_const (0 : ℝ) (1 : ℝ)).add (hasDerivAt_id (0 : ℝ))
      using 1 <;> simp
  have hG1 : HasDerivAt Real.Gamma (-Real.eulerMascheroniConstant) (1 + 0) := by
    simpa using Real.hasDerivAt_Gamma_one
  have hgamma : HasDerivAt (fun t : ℝ => Real.Gamma (1 + t))
      (-Real.eulerMascheroniConstant) 0 := by
    convert! hG1.comp 0 hlin using 1 <;> simp
  have hlog := hgamma.log (by simp : Real.Gamma (1 + (0 : ℝ)) ≠ 0)
  have hmul : HasDerivAt (fun t : ℝ => Real.eulerMascheroniConstant * t)
      Real.eulerMascheroniConstant 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_mul Real.eulerMascheroniConstant
  convert! hlog.add hmul using 1 <;> simp [logGammaCorrection]

lemma hasDerivAt_logGammaSeries {t : ℝ}
    (ht : t ∈ Set.Ioo (-(1 / 2 : ℝ)) (1 / 2)) :
    HasDerivAt logGammaSeries
      (-1 / (1 + t) + ∑' n : ℕ, logGammaSeriesSlope n t) t := by
  have ht0 : 1 + t ≠ 0 := by linarith [ht.1]
  have hlog : HasDerivAt (fun y : ℝ => -Real.log (1 + y)) (-1 / (1 + t)) t := by
    convert! (((hasDerivAt_const t (1 : ℝ)).add (hasDerivAt_id t)).log ht0).neg
      using 1 <;> simp [one_div, neg_div, Pi.add_apply, id_eq]
  convert! hlog.add (hasDerivAt_tsum_logGammaSeriesTerm ht) using 1 <;>
    simp [logGammaSeries]

lemma hasDerivAt_logGammaCorrection {t : ℝ}
    (ht : t ∈ Set.Ioo (-(1 / 2 : ℝ)) (1 / 2)) :
    HasDerivAt logGammaCorrection
      (-1 / (1 + t) + ∑' n : ℕ, logGammaSeriesSlope n t) t :=
  (hasDerivAt_logGammaSeries ht).congr_of_eventuallyEq
    (logGammaCorrection_eventuallyEq_series ht)

lemma deriv_logGammaCorrection {t : ℝ}
    (ht : t ∈ Set.Ioo (-(1 / 2 : ℝ)) (1 / 2)) :
    deriv logGammaCorrection t =
      -1 / (1 + t) + ∑' n : ℕ, logGammaSeriesSlope n t := by
  rw [(logGammaCorrection_eventuallyEq_series ht).deriv_eq,
    (hasDerivAt_logGammaSeries ht).deriv]

lemma hasDerivAt_neg_one_div_one_add {t : ℝ} (ht : 1 + t ≠ 0) :
    HasDerivAt (fun y : ℝ => -1 / (1 + y)) (1 / (1 + t) ^ 2) t := by
  have h := (((hasDerivAt_const t (1 : ℝ)).add (hasDerivAt_id t)).inv ht).neg
  convert! h using 1
  · ext y
    simp [Pi.neg_apply, Pi.inv_apply, Pi.add_apply, id_eq, neg_div, one_div]
  · simp [neg_div, one_div]

lemma tsum_logGammaSeriesCurvature_zero :
    (∑' n : ℕ, logGammaSeriesCurvature n 0) = Real.pi ^ 2 / 6 - 1 := by
  have h := (hasSum_nat_add_iff' 2).2 hasSum_zeta_two
  have heq : (fun n : ℕ => logGammaSeriesCurvature n 0) =
      (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 2) ^ 2) := by
    funext n
    simp only [logGammaSeriesCurvature, add_zero, Nat.cast_add, Nat.cast_one]
    congr 2
    ring
  rw [heq]
  convert h.tsum_eq using 1 <;> norm_num

/-- The second logarithmic derivative of Gamma at one, obtained by two
justified differentiations of the Euler-product series. -/
lemma hasDerivAt_deriv_logGammaCorrection_zero :
    HasDerivAt (deriv logGammaCorrection) (Real.pi ^ 2 / 6) 0 := by
  have h := (hasDerivAt_neg_one_div_one_add (by norm_num : 1 + (0 : ℝ) ≠ 0)).add
    hasDerivAt_tsum_logGammaSeriesSlope
  rw [tsum_logGammaSeriesCurvature_zero] at h
  have heq : (deriv logGammaCorrection) =ᶠ[𝓝 0]
      (fun y => -1 / (1 + y) + ∑' n : ℕ, logGammaSeriesSlope n y) := by
    filter_upwards [isOpen_Ioo.mem_nhds
      (show (0 : ℝ) ∈ Set.Ioo (-(1 / 2 : ℝ)) (1 / 2) by norm_num)] with y hy
    exact deriv_logGammaCorrection hy
  convert! h.congr_of_eventuallyEq heq using 1 <;> norm_num <;> ring

lemma deriv_logGammaCorrection_zero : deriv logGammaCorrection 0 = 0 :=
  hasDerivAt_logGammaCorrection_zero.deriv

/-- The limiting MGF on the right-hand side of BERW's `eq:mgf`, with a real
power of the positive scale `C`. -/
noncomputable def theoremALimitingMGF (p C t : ℝ) : ℝ :=
  C ^ t * Real.Gamma (1 - t) * Real.Gamma (1 + t) / Real.Gamma (1 + p * t)

/-- Its logarithm after cancellation of the explicit Euler-constant terms. -/
noncomputable def theoremALogMGF (p C t : ℝ) : ℝ :=
  t * (Real.log C + p * Real.eulerMascheroniConstant) +
    logGammaCorrection t + logGammaCorrection (-t) - logGammaCorrection (p * t)

/-- A convenient exact formula for the first derivative of `theoremALogMGF`. -/
noncomputable def theoremALogMGFDeriv (p C t : ℝ) : ℝ :=
  Real.log C + p * Real.eulerMascheroniConstant + deriv logGammaCorrection t -
    deriv logGammaCorrection (-t) - p * deriv logGammaCorrection (p * t)

lemma one_add_mul_pos_of_mem {p t : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (ht : t ∈ Set.Ioo (-(1 / 2 : ℝ)) (1 / 2)) : 0 < 1 + p * t := by
  by_cases h : 0 ≤ t
  · have hlo : 0 ≤ p * t := mul_nonneg hp0.le h
    linarith
  · have hle : t ≤ p * t := by
      have h' := mul_le_mul_of_nonpos_right hp1.le (le_of_not_ge h)
      simpa using h'
    linarith [ht.1]

lemma mul_mem_small_interval {p t : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (ht : t ∈ Set.Ioo (-(1 / 2 : ℝ)) (1 / 2)) :
    p * t ∈ Set.Ioo (-(1 / 2 : ℝ)) (1 / 2) := by
  by_cases h : 0 ≤ t
  · have hlo : 0 ≤ p * t := mul_nonneg hp0.le h
    have hhi : p * t ≤ t := by
      have h' := mul_le_mul_of_nonneg_right hp1.le h
      simpa using h'
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  · have hhi : p * t ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hp0.le (le_of_not_ge h)
    have hle : t ≤ p * t := by
      have h' := mul_le_mul_of_nonpos_right hp1.le (le_of_not_ge h)
      simpa using h'
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩

lemma neg_mem_small_interval {t : ℝ}
    (ht : t ∈ Set.Ioo (-(1 / 2 : ℝ)) (1 / 2)) :
    -t ∈ Set.Ioo (-(1 / 2 : ℝ)) (1 / 2) := by
  exact ⟨by linarith [ht.2], by linarith [ht.1]⟩

/-- The logarithm of BERW's limiting Gamma MGF has the exact corrected form
used for the two cumulants. -/
lemma log_theoremALimitingMGF {p C t : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hC : 0 < C) (ht : t ∈ Set.Ioo (-(1 / 2 : ℝ)) (1 / 2)) :
    Real.log (theoremALimitingMGF p C t) = theoremALogMGF p C t := by
  have htpos : 0 < 1 + t := by linarith [ht.1]
  have htneg : 0 < 1 - t := by linarith [ht.2]
  have hpt : 0 < 1 + p * t := one_add_mul_pos_of_mem hp0 hp1 ht
  have hGp : Real.Gamma (1 + p * t) ≠ 0 := ne_of_gt (Real.Gamma_pos_of_pos hpt)
  have hGn : Real.Gamma (1 - t) ≠ 0 := ne_of_gt (Real.Gamma_pos_of_pos htneg)
  have hGt : Real.Gamma (1 + t) ≠ 0 := ne_of_gt (Real.Gamma_pos_of_pos htpos)
  have hCpow : C ^ t ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hC t)
  rw [theoremALimitingMGF, Real.log_div (mul_ne_zero (mul_ne_zero hCpow hGn) hGt) hGp,
    Real.log_mul (mul_ne_zero hCpow hGn) hGt, Real.log_mul hCpow hGn,
    Real.log_rpow hC]
  simp only [theoremALogMGF, logGammaCorrection]
  ring

lemma hasDerivAt_logGammaCorrection_neg {t : ℝ}
    (ht : t ∈ Set.Ioo (-(1 / 2 : ℝ)) (1 / 2)) :
    HasDerivAt (fun y => logGammaCorrection (-y))
      (-deriv logGammaCorrection (-t)) t := by
  have h := (hasDerivAt_logGammaCorrection (neg_mem_small_interval ht)).comp t
    (hasDerivAt_neg t)
  rw [← deriv_logGammaCorrection (neg_mem_small_interval ht)] at h
  convert! h using 1 <;> simp [Function.comp_def] <;> ring

lemma hasDerivAt_logGammaCorrection_mul {p : ℝ} {t : ℝ}
    (ht : p * t ∈ Set.Ioo (-(1 / 2 : ℝ)) (1 / 2)) :
    HasDerivAt (fun y => logGammaCorrection (p * y))
      (p * deriv logGammaCorrection (p * t)) t := by
  have h := (hasDerivAt_logGammaCorrection ht).comp t
    ((hasDerivAt_id t).const_mul p)
  rw [← deriv_logGammaCorrection ht] at h
  convert! h using 1 <;> simp [Function.comp_def] <;> ring

lemma hasDerivAt_theoremALogMGF {p C t : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (ht : t ∈ Set.Ioo (-(1 / 2 : ℝ)) (1 / 2)) :
    HasDerivAt (theoremALogMGF p C) (theoremALogMGFDeriv p C t) t := by
  have hlin : HasDerivAt
      (fun y : ℝ => y * (Real.log C + p * Real.eulerMascheroniConstant))
      (Real.log C + p * Real.eulerMascheroniConstant) t := by
    simpa using (hasDerivAt_id t).mul_const
      (Real.log C + p * Real.eulerMascheroniConstant)
  have hFt := hasDerivAt_logGammaCorrection ht
  rw [← deriv_logGammaCorrection ht] at hFt
  have hFn := hasDerivAt_logGammaCorrection_neg ht
  have hFp := hasDerivAt_logGammaCorrection_mul (p := p)
    (mul_mem_small_interval hp0 hp1 ht)
  convert! ((hlin.add hFt).add hFn).sub hFp using 1 <;>
    simp [theoremALogMGF, theoremALogMGFDeriv] <;> ring

/-- The two logarithmic derivatives of BERW's limiting MGF.  These are the
mean and variance constants appearing in `eq:mean` and `eq:var`. -/
theorem theoremA_cumulants {p C : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    HasDerivAt (theoremALogMGF p C)
        (Real.log C + p * Real.eulerMascheroniConstant) 0 ∧
      HasDerivAt (deriv (theoremALogMGF p C))
        ((2 - p ^ 2) * Real.pi ^ 2 / 6) 0 := by
  have hzero : (0 : ℝ) ∈ Set.Ioo (-(1 / 2 : ℝ)) (1 / 2) := by norm_num
  have hfirst := hasDerivAt_theoremALogMGF (C := C) hp0 hp1 hzero
  have hfirst_value : theoremALogMGFDeriv p C 0 =
      Real.log C + p * Real.eulerMascheroniConstant := by
    simp [theoremALogMGFDeriv, deriv_logGammaCorrection_zero]
  rw [hfirst_value] at hfirst
  refine ⟨hfirst, ?_⟩
  have hZn : HasDerivAt (deriv logGammaCorrection) (Real.pi ^ 2 / 6) (-0) := by
    simpa using hasDerivAt_deriv_logGammaCorrection_zero
  have hZp : HasDerivAt (deriv logGammaCorrection) (Real.pi ^ 2 / 6) (p * 0) := by
    simpa using hasDerivAt_deriv_logGammaCorrection_zero
  have hFn : HasDerivAt (fun y => deriv logGammaCorrection (-y))
      (-Real.pi ^ 2 / 6) 0 := by
    have h := hZn.comp (0 : ℝ) (hasDerivAt_neg (0 : ℝ))
    convert! h using 1 <;> simp [Function.comp_def] <;> ring
  have hFp : HasDerivAt (fun y => deriv logGammaCorrection (p * y))
      (p * (Real.pi ^ 2 / 6)) 0 := by
    have h := hZp.comp (0 : ℝ) ((hasDerivAt_id (0 : ℝ)).const_mul p)
    convert! h using 1 <;> simp [Function.comp_def] <;> ring
  have hF0 : HasDerivAt (fun _ : ℝ =>
      Real.log C + p * Real.eulerMascheroniConstant) 0 0 := hasDerivAt_const 0 _
  have hsecond := (((hF0.add hasDerivAt_deriv_logGammaCorrection_zero).sub hFn).sub
    (hFp.const_mul p))
  have heq : deriv (theoremALogMGF p C) =ᶠ[𝓝 0] (theoremALogMGFDeriv p C) := by
    filter_upwards [isOpen_Ioo.mem_nhds hzero] with y hy
    exact (hasDerivAt_theoremALogMGF hp0 hp1 hy).deriv
  have hfinal := hsecond.congr_of_eventuallyEq heq
  convert! hfinal using 1 <;> ring

/-- Source-faithful form of the cumulant computation for `eq:mgf` itself.
No convergence or tail statement is assumed here: this is exactly the analytic
step after those probabilistic inputs have supplied MGF convergence. -/
theorem theoremA_limitingMGF_cumulants {p C : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hC : 0 < C) :
    HasDerivAt (fun t => Real.log (theoremALimitingMGF p C t))
        (Real.log C + p * Real.eulerMascheroniConstant) 0 ∧
      HasDerivAt (deriv (fun t => Real.log (theoremALimitingMGF p C t)))
        ((2 - p ^ 2) * Real.pi ^ 2 / 6) 0 := by
  have hzero : (0 : ℝ) ∈ Set.Ioo (-(1 / 2 : ℝ)) (1 / 2) := by norm_num
  have heq : (fun t => Real.log (theoremALimitingMGF p C t)) =ᶠ[𝓝 0]
      (theoremALogMGF p C) := by
    filter_upwards [isOpen_Ioo.mem_nhds hzero] with y hy
    exact log_theoremALimitingMGF hp0 hp1 hC hy
  obtain ⟨hfirst, hsecond⟩ := theoremA_cumulants hp0 hp1 (C := C)
  refine ⟨hfirst.congr_of_eventuallyEq heq, ?_⟩
  have hdeq : deriv (fun t => Real.log (theoremALimitingMGF p C t)) =ᶠ[𝓝 0]
      deriv (theoremALogMGF p C) := by
    filter_upwards [isOpen_Ioo.mem_nhds hzero] with y hy
    have heq_y : (fun t => Real.log (theoremALimitingMGF p C t)) =ᶠ[𝓝 y]
        (theoremALogMGF p C) := by
      filter_upwards [isOpen_Ioo.mem_nhds hy] with z hz
      exact log_theoremALimitingMGF hp0 hp1 hC hz
    exact heq_y.deriv_eq
  exact hsecond.congr_of_eventuallyEq hdeq

end Berw
