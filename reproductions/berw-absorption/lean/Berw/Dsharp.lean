import Berw.PhiDenominator
import Berw.ResidualStep2Complete
import Berw.Approximations

/-!
# Sharp relative renewal and family-PGF estimates (R7)

This file assembles the sharp Step 3 estimate from the actual finite-window
renewal mixing theorem, the quantitative tilt approximations and the exact
PGF denominator identity. All constants are explicit and depend only on `p`.
-/

namespace Berw

open Filter Set
open scoped BigOperators Topology

/-- The residual-chain mean is literally the discrete tilt mean. -/
lemma residualMu_tiltedInterarrival (p t : ℝ) (m : ℕ) :
    residualMu (tiltedInterarrival (p / (m : ℝ))
      (Real.exp (-t / (m : ℝ))) m) m = discreteTiltMean p t m := by
  unfold residualMu discreteTiltMean
  apply Finset.sum_congr rfl
  intro k hk
  rw [show tiltedInterarrival (p / (m : ℝ))
      (Real.exp (-t / (m : ℝ))) m k = tiltedMass (p / (m : ℝ))
      (Real.exp (-t / (m : ℝ))) k by
    simp [tiltedInterarrival, Finset.mem_Icc.mp hk]]

/-- The normalized cumulative tilt at `m` is one. -/
lemma cumulativeTilt_full {p t : ℝ} (hp : 0 < p) (ht : 0 < t)
    {m : ℕ} (hm : 1 ≤ m) (hroot : tiltSum (p / (m : ℝ)) m t = 1) :
    cumulativeTilt p t m m = 1 := by
  have hnorm := (tiltedRenewal_norm_of_root
    (b := p / (m : ℝ)) ht hm hroot).2.2
  unfold cumulativeTilt
  rw [← sum_range_shift_one_eq_Icc
    (fun k : ℕ ↦ tiltedMass (p / (m : ℝ)) (Real.exp (-t / (m : ℝ))) k) m]
  exact hnorm

/-- The continuous first moment is at least `p/2`. -/
lemma half_p_le_mu {p lam : ℝ} (hp : 0 ≤ p) (hlam : 0 ≤ lam) :
    p / 2 ≤ mu p lam := by
  have hint : (∫ u in (0 : ℝ)..1, u) ≤
      ∫ u in (0 : ℝ)..1, u * Real.exp (lam * u) := by
    apply intervalIntegral.integral_mono_on (by norm_num)
      (by apply Continuous.intervalIntegrable _ _ _; fun_prop)
      (by apply Continuous.intervalIntegrable _ _ _; fun_prop)
    intro u hu
    have he : (1 : ℝ) ≤ Real.exp (lam * u) :=
      Real.one_le_exp (mul_nonneg hlam hu.1)
    nlinarith [mul_nonneg hu.1 (sub_nonneg.mpr he)]
  have hval : (∫ u in (0 : ℝ)..1, u) = (1 : ℝ) / 2 := by
    rw [integral_id]
    norm_num
  rw [hval] at hint
  unfold mu
  have hmul := mul_le_mul_of_nonneg_left hint hp
  nlinarith

/-- Under the continuous root equation, `mu ≤ 1`. -/
lemma mu_le_one_of_root {p lam : ℝ} (hp : 0 ≤ p) (hlam : 0 < lam)
    (hroot : p * (Real.exp lam - 1) = lam) : mu p lam ≤ 1 := by
  have hint : (∫ u in (0 : ℝ)..1, u * Real.exp (lam * u)) ≤
      ∫ u in (0 : ℝ)..1, Real.exp (lam * u) := by
    apply intervalIntegral.integral_mono_on (by norm_num)
      (by apply Continuous.intervalIntegrable _ _ _; fun_prop)
      (by apply Continuous.intervalIntegrable _ _ _; fun_prop)
    intro u hu
    exact mul_le_of_le_one_left (Real.exp_pos _).le hu.2
  have hw : weight p lam 1 = 1 := weight_one hlam.ne' hroot
  calc
    mu p lam ≤ p * ∫ u in (0 : ℝ)..1, Real.exp (lam * u) :=
      mul_le_mul_of_nonneg_left hint hp
    _ = weight p lam 1 := rfl
    _ = 1 := hw

/-- Positivity of the actual discrete tilt mean. -/
lemma discreteTiltMean_pos {p t : ℝ} (hp : 0 < p) (ht : 0 < t)
    {m : ℕ} (hm : 1 ≤ m) : 0 < discreteTiltMean p t m := by
  have hlow := half_p_le_mu (p := p) (lam := t) hp.le ht.le
  have hle := mu_le_discreteTiltMean (p := p) (s := t) hp.le ht.le
    (by omega : 0 < m)
  linarith

/-- The discrete tilt mean is at most one at the normalized root. -/
lemma discreteTiltMean_le_one_of_root {p t : ℝ} (hp : 0 < p) (ht : 0 < t)
    {m : ℕ} (hm : 1 ≤ m) (hroot : tiltSum (p / (m : ℝ)) m t = 1) :
    discreteTiltMean p t m ≤ 1 := by
  have hmreal : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hnonneg (k : ℕ) : 0 ≤ tiltedMass (p / (m : ℝ))
      (Real.exp (-t / (m : ℝ))) k :=
    tiltedMass_nonneg (div_nonneg hp.le hmreal.le) (Real.exp_pos _) _
  calc
    discreteTiltMean p t m = ∑ k ∈ Finset.Icc 1 m,
        ((k : ℝ) / m) * tiltedMass (p / (m : ℝ))
          (Real.exp (-t / (m : ℝ))) k := rfl
    _ ≤ ∑ k ∈ Finset.Icc 1 m, tiltedMass (p / (m : ℝ))
          (Real.exp (-t / (m : ℝ))) k := by
      apply Finset.sum_le_sum
      intro k hk
      have hkm := (Finset.mem_Icc.mp hk).2
      have hfrac : (k : ℝ) / m ≤ 1 :=
        (div_le_one hmreal).2 (by exact_mod_cast hkm)
      exact mul_le_of_le_one_left (hnonneg k) hfrac
    _ = cumulativeTilt p t m m := rfl
    _ = 1 := cumulativeTilt_full hp ht hm hroot

/-- The exact inverse-power-sum identity in cumulative-mass form. -/
lemma inv_m_mul_tilted_inverse_sum {p t : ℝ} (hp : 0 < p)
    {m : ℕ} (hm : 1 ≤ m) (j : ℕ) :
    (m : ℝ)⁻¹ * (∑ l ∈ Finset.range j,
      ((Real.exp (-t / (m : ℝ))) ^ l)⁻¹) =
      (Real.exp (-t / (m : ℝ)) / p) * cumulativeTilt p t m j := by
  have hmreal : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hb : p / (m : ℝ) ≠ 0 := div_ne_zero hp.ne' hmreal.ne'
  have hp' : p = (m : ℝ) * (p / m) := by field_simp
  have h := cumulative_tiltedMass (b := p / (m : ℝ))
    (r := Real.exp (-t / (m : ℝ))) (p := p)
    (Real.exp_pos _).ne' hb (by omega : m ≠ 0) hp' j
  unfold cumulativeTilt
  rw [← sum_range_shift_one_eq_Icc
    (fun k : ℕ ↦ tiltedMass (p / (m : ℝ)) (Real.exp (-t / (m : ℝ))) k) j]
  simpa only [zpow_natCast, Nat.cast_add, Nat.cast_one] using h

/-- The stationary renewal sum equals the scaled cumulative tilt. -/
lemma stationary_tilted_sum_eq {p t : ℝ} (hp : 0 < p) (ht : 0 < t)
    {m : ℕ} (hm : 1 ≤ m) (j : ℕ) :
    (((m : ℝ) * residualMu (tiltedInterarrival (p / (m : ℝ))
      (Real.exp (-t / (m : ℝ))) m) m)⁻¹) *
        (∑ l ∈ Finset.range j, ((Real.exp (-t / (m : ℝ))) ^ l)⁻¹) =
      (Real.exp (-t / (m : ℝ)) * cumulativeTilt p t m j) /
        (p * residualMu (tiltedInterarrival (p / (m : ℝ))
          (Real.exp (-t / (m : ℝ))) m) m) := by
  have hmreal : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hmu : 0 < residualMu (tiltedInterarrival (p / (m : ℝ))
      (Real.exp (-t / (m : ℝ))) m) m := by
    rw [residualMu_tiltedInterarrival]
    exact discreteTiltMean_pos hp ht hm
  calc
    (((m : ℝ) * residualMu (tiltedInterarrival (p / (m : ℝ))
      (Real.exp (-t / (m : ℝ))) m) m)⁻¹) *
        (∑ l ∈ Finset.range j, ((Real.exp (-t / (m : ℝ))) ^ l)⁻¹) =
      (residualMu (tiltedInterarrival (p / (m : ℝ))
        (Real.exp (-t / (m : ℝ))) m) m)⁻¹ *
        ((m : ℝ)⁻¹ * ∑ l ∈ Finset.range j,
          ((Real.exp (-t / (m : ℝ))) ^ l)⁻¹) := by
            rw [mul_inv]
            ring
    _ = (residualMu (tiltedInterarrival (p / (m : ℝ))
        (Real.exp (-t / (m : ℝ))) m) m)⁻¹ *
        ((Real.exp (-t / (m : ℝ)) / p) * cumulativeTilt p t m j) := by
          rw [inv_m_mul_tilted_inverse_sum hp hm j]
    _ = (Real.exp (-t / (m : ℝ)) * cumulativeTilt p t m j) /
        (p * residualMu (tiltedInterarrival (p / (m : ℝ))
          (Real.exp (-t / (m : ℝ))) m) m) := by
            field_simp [hmreal.ne', hp.ne', hmu.ne']

/-- The finite tilt root is at least `log (1/p)`. -/
lemma neg_log_p_le_tiltRoot {p t : ℝ} (hp : 0 < p) (ht : 0 < t)
    {m : ℕ} (hm : 1 ≤ m) (hroot : tiltSum (p / (m : ℝ)) m t = 1) :
    -Real.log p ≤ t := by
  have hmreal : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hterm (k : ℕ) (hk : k ∈ Finset.Icc 1 m) :
      Real.exp (t * ((k : ℝ) / m)) ≤ Real.exp t := by
    apply Real.exp_le_exp.mpr
    have hkm := (Finset.mem_Icc.mp hk).2
    have hfrac : (k : ℝ) / m ≤ 1 :=
      (div_le_one hmreal).2 (by exact_mod_cast hkm)
    simpa using mul_le_mul_of_nonneg_left hfrac ht.le
  have hsum : (∑ k ∈ Finset.Icc 1 m, Real.exp (t * ((k : ℝ) / m))) ≤
      ∑ _k ∈ Finset.Icc 1 m, Real.exp t := Finset.sum_le_sum hterm
  have hsum' : (∑ k ∈ Finset.Icc 1 m, Real.exp (t * ((k : ℝ) / m))) ≤
      (m : ℝ) * Real.exp t := by
    simpa [Nat.card_Icc, Nat.cast_sub (show 1 ≤ m + 1 by omega)] using hsum
  have hone : 1 ≤ p * Real.exp t := by
    calc
      1 = tiltSum (p / (m : ℝ)) m t := hroot.symm
      _ ≤ (p / (m : ℝ)) * ((m : ℝ) * Real.exp t) := by
        exact mul_le_mul_of_nonneg_left hsum'
          (div_nonneg hp.le hmreal.le)
      _ = p * Real.exp t := by field_simp
  have hinv : p⁻¹ ≤ Real.exp t := by
    have h := (div_le_iff₀ hp).2 (show 1 ≤ Real.exp t * p by nlinarith)
    simpa only [inv_eq_one_div] using h
  have hlog : Real.log p⁻¹ ≤ t := by
    apply Real.exp_le_exp.mp
    rw [Real.exp_log (inv_pos.mpr hp)]
    exact hinv
  simpa only [Real.log_inv] using hlog

/-- Uniform exponential rate for both mixing and denominator errors. -/
noncomputable def DsharpRate (p : ℝ) : ℝ := min (p ^ 2 / 8) (-Real.log p)

lemma DsharpRate_pos {p : ℝ} (hp : 0 < p) (hp1 : p < 1) : 0 < DsharpRate p := by
  unfold DsharpRate
  exact lt_min (by positivity) (by simpa using Real.log_neg hp hp1)

lemma mixing_exp_le_DsharpRate_exp {p : ℝ} (n m : ℕ) :
    Real.exp (-(p ^ 2 / 8) * ((n : ℝ) / m)) ≤
      Real.exp (-DsharpRate p * ((n : ℝ) / m)) := by
  have hx : 0 ≤ (n : ℝ) / m := by positivity
  apply Real.exp_le_exp.mpr
  have hcoef : -(p ^ 2 / 8) ≤ -DsharpRate p := neg_le_neg (min_le_left _ _)
  exact mul_le_mul_of_nonneg_right hcoef hx

lemma tilt_pow_le_DsharpRate_exp {p t : ℝ} (hp : 0 < p) (ht : 0 < t)
    {m : ℕ} (hm : 1 ≤ m) (hroot : tiltSum (p / (m : ℝ)) m t = 1) (n : ℕ) :
    (Real.exp (-t / (m : ℝ))) ^ n ≤
      Real.exp (-DsharpRate p * ((n : ℝ) / m)) := by
  have hmreal : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have ht' : DsharpRate p ≤ t :=
    (min_le_right _ _).trans (neg_log_p_le_tiltRoot hp ht hm hroot)
  rw [← Real.exp_nat_mul]
  apply Real.exp_le_exp.mpr
  have hx : 0 ≤ (n : ℝ) / m := by positivity
  have hmul := mul_le_mul_of_nonneg_right ht' hx
  calc
    (n : ℝ) * (-t / (m : ℝ)) = -t * ((n : ℝ) / m) := by ring
    _ ≤ -DsharpRate p * ((n : ℝ) / m) := by nlinarith

/-- The explicit amplitude in the mixing bound after cancelling the
stationary factor. -/
noncomputable def DsharpMixConst (p : ℝ) : ℝ :=
  8 / p * Real.exp (4 / p) * Real.exp (p ^ 2 / 2)

lemma DsharpMixConst_pos {p : ℝ} (hp : 0 < p) : 0 < DsharpMixConst p := by
  unfold DsharpMixConst
  positivity

/-- Renewal mixing gives a relative approximation by the exact discrete
main term.  No comparison with the continuous weight or mean is made here. -/
theorem D_sub_discrete_main_abs_le {p t : ℝ} {m n j : ℕ}
    (hp : 0 < p) (hp1 : p ≤ 1) (hm : 2 ≤ m) (ht : 0 < t)
    (hroot : tiltSum (p / (m : ℝ)) m t = 1)
    (hjm : j ≤ m) (hn : 2 * m ≤ n) :
    |D (p / (m : ℝ)) m n j -
        (Real.exp (-t / (m : ℝ))) ^ n *
          ((Real.exp (-t / (m : ℝ)) * cumulativeTilt p t m j) /
            (p * residualMu (tiltedInterarrival (p / (m : ℝ))
              (Real.exp (-t / (m : ℝ))) m) m))| ≤
      (Real.exp (-t / (m : ℝ))) ^ n *
          ((Real.exp (-t / (m : ℝ)) * cumulativeTilt p t m j) /
            (p * residualMu (tiltedInterarrival (p / (m : ℝ))
              (Real.exp (-t / (m : ℝ))) m) m)) *
        (DsharpMixConst p * Real.exp (-(p ^ 2 / 8) * ((n : ℝ) / m))) := by
  let r : ℝ := Real.exp (-t / (m : ℝ))
  let μm : ℝ := residualMu (tiltedInterarrival (p / (m : ℝ)) r m) m
  let a : ℝ := ((m : ℝ) * μm)⁻¹
  let S : ℝ := ∑ l ∈ Finset.range j, (r ^ l)⁻¹
  let E : ℝ := Real.exp (-(p ^ 2 / 8) * ((n : ℝ) / m))
  have hmreal : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hr : 0 < r := Real.exp_pos _
  have hμm : 0 < μm := by
    dsimp [μm, r]
    rw [residualMu_tiltedInterarrival]
    exact discreteTiltMean_pos hp ht (by omega)
  have hμm1 : μm ≤ 1 := by
    dsimp [μm, r]
    rw [residualMu_tiltedInterarrival]
    exact discreteTiltMean_le_one_of_root hp ht (by omega) hroot
  have ha : 0 < a := inv_pos.mpr (mul_pos hmreal hμm)
  have hS : 0 ≤ S := by dsimp [S]; positivity
  have hE : 0 < E := Real.exp_pos _
  have hC0 : 0 ≤ DsharpMixConst p := (DsharpMixConst_pos hp).le
  have hconst : 2 * ((4 / (p * (m : ℝ))) * Real.exp (4 / p)) *
      Real.exp (p ^ 2 / 2) = DsharpMixConst p / m := by
    unfold DsharpMixConst
    field_simp [hp.ne', hmreal.ne']
    ring
  have hmix (l : ℕ) (hl : l ∈ Finset.range j) :
      |tiltedRenewal (p / (m : ℝ)) m r ((n : ℤ) - l) - a| ≤
        (DsharpMixConst p / m) * E := by
    have hlj : l < j := Finset.mem_range.mp hl
    have hidx : ((n : ℤ) - l) = ((n - l : ℕ) : ℤ) := by omega
    rw [hidx]
    have h := tiltedRenewal_mixing_source_form_of_tilt_root hp hp1 ht hm hroot
      (n := n - l) (by omega)
    change |tiltedRenewal (p / (m : ℝ)) m r (((n - l : ℕ) : ℤ)) - a| ≤ _ at h
    rw [hconst] at h
    have hnat : n ≤ 2 * (n - l) := by omega
    have hreal : (n : ℝ) ≤ 2 * ((n - l : ℕ) : ℝ) := by exact_mod_cast hnat
    have htime : ((n : ℝ) / m) / 2 ≤ ((n - l : ℕ) : ℝ) / m := by
      rw [show ((n : ℝ) / m) / 2 = ((n : ℝ) / 2) / m by ring]
      apply div_le_div_of_nonneg_right _ hmreal.le
      nlinarith
    have hexp : Real.exp (-(p ^ 2 / 4) * ((((n - l : ℕ) : ℝ) / m))) ≤ E := by
      dsimp [E]
      apply Real.exp_le_exp.mpr
      have hcoef : 0 ≤ p ^ 2 / 4 := by positivity
      nlinarith [mul_nonneg hcoef (sub_nonneg.mpr htime)]
    exact h.trans (mul_le_mul_of_nonneg_left hexp (by positivity))
  have hdiff : D (p / (m : ℝ)) m n j - r ^ n * (a * S) =
      r ^ n * ∑ l ∈ Finset.range j,
        (r ^ l)⁻¹ * (tiltedRenewal (p / (m : ℝ)) m r ((n : ℤ) - l) - a) := by
    rw [D_eq_nat_tilted_sum hr.ne' m n j]
    change r ^ n * (∑ l ∈ Finset.range j,
        (r ^ l)⁻¹ * tiltedRenewal (p / (m : ℝ)) m r ((n : ℤ) - l)) -
      r ^ n * (a * S) = _
    have hsum : (∑ l ∈ Finset.range j,
        (r ^ l)⁻¹ * tiltedRenewal (p / (m : ℝ)) m r ((n : ℤ) - l)) - a * S =
        ∑ l ∈ Finset.range j,
          ((r ^ l)⁻¹ * tiltedRenewal (p / (m : ℝ)) m r ((n : ℤ) - l) -
            (r ^ l)⁻¹ * a) := by
      dsimp [S]
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro l hl
      ring
    calc
      r ^ n * (∑ l ∈ Finset.range j,
          (r ^ l)⁻¹ * tiltedRenewal (p / (m : ℝ)) m r ((n : ℤ) - l)) -
        r ^ n * (a * S) =
          r ^ n * ((∑ l ∈ Finset.range j,
            (r ^ l)⁻¹ * tiltedRenewal (p / (m : ℝ)) m r ((n : ℤ) - l)) - a * S) := by
              ring
      _ = r ^ n * ∑ l ∈ Finset.range j,
          ((r ^ l)⁻¹ * tiltedRenewal (p / (m : ℝ)) m r ((n : ℤ) - l) -
            (r ^ l)⁻¹ * a) := by rw [hsum]
      _ = r ^ n * ∑ l ∈ Finset.range j,
          (r ^ l)⁻¹ * (tiltedRenewal (p / (m : ℝ)) m r ((n : ℤ) - l) - a) := by
            congr 1
            apply Finset.sum_congr rfl
            intro l hl
            ring
  have habs0 : |D (p / (m : ℝ)) m n j - r ^ n * (a * S)| ≤
      r ^ n * ((DsharpMixConst p / m) * E * S) := by
    rw [hdiff, abs_mul, abs_of_pos (pow_pos hr n)]
    calc
      r ^ n * |∑ l ∈ Finset.range j,
          (r ^ l)⁻¹ * (tiltedRenewal (p / (m : ℝ)) m r ((n : ℤ) - l) - a)| ≤
        r ^ n * ∑ l ∈ Finset.range j,
          |(r ^ l)⁻¹ * (tiltedRenewal (p / (m : ℝ)) m r ((n : ℤ) - l) - a)| := by
            apply mul_le_mul_of_nonneg_left _ (pow_nonneg hr.le n)
            exact Finset.abs_sum_le_sum_abs _ _
      _ ≤ r ^ n * ∑ l ∈ Finset.range j,
          (r ^ l)⁻¹ * ((DsharpMixConst p / m) * E) := by
            apply mul_le_mul_of_nonneg_left _ (pow_nonneg hr.le n)
            apply Finset.sum_le_sum
            intro l hl
            rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr (pow_nonneg hr.le l))]
            exact mul_le_mul_of_nonneg_left (hmix l hl)
              (inv_nonneg.mpr (pow_nonneg hr.le l))
      _ = r ^ n * ((DsharpMixConst p / m) * E * S) := by
            dsimp [S]
            simp only [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro l hl
            ring
  have hcoef : (DsharpMixConst p / m) * E * S ≤
      (a * S) * (DsharpMixConst p * E) := by
    have hmμ : (m : ℝ) * μm ≤ m := by
      nlinarith [mul_nonneg hmreal.le (sub_nonneg.mpr hμm1)]
    have hinv : (m : ℝ)⁻¹ ≤ ((m : ℝ) * μm)⁻¹ := by
      rw [inv_eq_one_div, inv_eq_one_div]
      exact (one_div_le_one_div hmreal (mul_pos hmreal hμm)).2 hmμ
    calc
      (DsharpMixConst p / m) * E * S =
          (S * (DsharpMixConst p * E)) * (m : ℝ)⁻¹ := by
            field_simp [hmreal.ne']
      _ ≤ (S * (DsharpMixConst p * E)) * ((m : ℝ) * μm)⁻¹ := by
            exact mul_le_mul_of_nonneg_left hinv (by positivity)
      _ = (a * S) * (DsharpMixConst p * E) := by dsimp [a]; ring
  have hrelative : |D (p / (m : ℝ)) m n j - r ^ n * (a * S)| ≤
      (r ^ n * (a * S)) * (DsharpMixConst p * E) := by
    calc
      |D (p / (m : ℝ)) m n j - r ^ n * (a * S)| ≤
          r ^ n * ((DsharpMixConst p / m) * E * S) := habs0
      _ ≤ r ^ n * ((a * S) * (DsharpMixConst p * E)) :=
        mul_le_mul_of_nonneg_left hcoef (pow_nonneg hr.le n)
      _ = (r ^ n * (a * S)) * (DsharpMixConst p * E) := by ring
  have hmain : r ^ n * (a * S) = r ^ n *
      ((r * cumulativeTilt p t m j) / (p * μm)) := by
    congr 1
    dsimp [a, S, μm, r]
    exact stationary_tilted_sum_eq hp ht (by omega) j
  change |D (p / (m : ℝ)) m n j - r ^ n *
      ((r * cumulativeTilt p t m j) / (p * μm))| ≤
    (r ^ n * ((r * cumulativeTilt p t m j) / (p * μm))) *
      (DsharpMixConst p * E)
  rw [← hmain]
  exact hrelative

/-- A cutoff-free estimate for a product of three relative approximations. -/
lemma abs_mul_three_sub_one_le {r q s R Q S Qerr Serr : ℝ}
    (hR : 0 ≤ R) (hQ : 0 ≤ Q) (hS : 0 ≤ S)
    (hr : |r - 1| ≤ R) (hqabs : |q| ≤ Q) (hsabs : |s| ≤ S)
    (hq : |q - 1| ≤ Qerr) (hs : |s - 1| ≤ Serr) :
    |r * q * s - 1| ≤ R * Q * S + Qerr * S + Serr := by
  calc
    |r * q * s - 1| = |(r - 1) * (q * s) + (q - 1) * s + (s - 1)| := by
      congr 1
      ring
    _ ≤ |(r - 1) * (q * s)| + |(q - 1) * s| + |s - 1| := by
      calc
        |(r - 1) * (q * s) + (q - 1) * s + (s - 1)| ≤
            |(r - 1) * (q * s) + (q - 1) * s| + |s - 1| := abs_add_le _ _
        _ ≤ (|(r - 1) * (q * s)| + |(q - 1) * s|) + |s - 1| :=
          add_le_add (abs_add_le _ _) le_rfl
    _ = |r - 1| * |q| * |s| + |q - 1| * |s| + |s - 1| := by
      simp only [abs_mul]
      ring
    _ ≤ R * Q * S + Qerr * S + Serr := by
      have hQerr0 : 0 ≤ Qerr := (abs_nonneg _).trans hq
      have hSerr0 : 0 ≤ Serr := (abs_nonneg _).trans hs
      gcongr

/-- Explicit uniform constant for the cumulative tilt comparison. -/
noncomputable def DsharpWeightConst (p : ℝ) : ℝ :=
  Real.exp (2 / p) * (2 / p + 4 / p ^ 2)

/-- Explicit uniform constant for the discrete-mean comparison. -/
noncomputable def DsharpMeanConst (p : ℝ) : ℝ :=
  Real.exp (2 / p) * (p + 4 / p)

/-- Constant for the product of the three relative approximations. -/
noncomputable def DsharpMainConst (p : ℝ) : ℝ :=
  (2 / p) * (1 + DsharpWeightConst p / 2) * (1 + DsharpMeanConst p / p) +
    DsharpWeightConst p * (1 + DsharpMeanConst p / p) +
      2 * DsharpMeanConst p / p

lemma DsharpWeightConst_nonneg {p : ℝ} (hp : 0 < p) : 0 ≤ DsharpWeightConst p := by
  unfold DsharpWeightConst
  positivity

lemma DsharpMeanConst_nonneg {p : ℝ} (hp : 0 < p) : 0 ≤ DsharpMeanConst p := by
  unfold DsharpMeanConst
  positivity

lemma DsharpMainConst_pos {p : ℝ} (hp : 0 < p) : 0 < DsharpMainConst p := by
  unfold DsharpMainConst
  have hw := DsharpWeightConst_nonneg hp
  have hμ := DsharpMeanConst_nonneg hp
  positivity

/-- The exact discrete main term approximates the manuscript's continuous
main term with a uniform `O(1/m)` relative error. -/
theorem discrete_main_sub_continuous_main_abs_le {p t lam : ℝ} {m n j : ℕ}
    (hp : 0 < p) (hp1 : p < 1) (hm : 2 ≤ m)
    (ht : 0 < t) (hroot : tiltSum (p / (m : ℝ)) m t = 1)
    (hlam : 0 < lam) (hlamroot : p * (Real.exp lam - 1) = lam)
    (hj : 1 ≤ j) (hjm : j ≤ m) :
    |(Real.exp (-t / (m : ℝ))) ^ n *
          ((Real.exp (-t / (m : ℝ)) * cumulativeTilt p t m j) /
            (p * residualMu (tiltedInterarrival (p / (m : ℝ))
              (Real.exp (-t / (m : ℝ))) m) m)) -
        (Real.exp (-t / (m : ℝ))) ^ n *
          (weight p lam ((j : ℝ) / m) / (p * mu p lam))| ≤
      ((Real.exp (-t / (m : ℝ))) ^ n *
        (weight p lam ((j : ℝ) / m) / (p * mu p lam))) *
        (DsharpMainConst p / m) := by
  let r : ℝ := Real.exp (-t / (m : ℝ))
  let W : ℝ := weight p lam ((j : ℝ) / m)
  let C : ℝ := cumulativeTilt p t m j
  let μm : ℝ := residualMu (tiltedInterarrival (p / (m : ℝ)) r m) m
  let q : ℝ := C / W
  let s : ℝ := mu p lam / μm
  let T : ℝ := r ^ n * (W / (p * mu p lam))
  let M : ℝ := r ^ n * ((r * C) / (p * μm))
  have hmreal : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hm2real : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hr : 0 < r := Real.exp_pos _
  have hμm : 0 < μm := by
    dsimp [μm, r]
    rw [residualMu_tiltedInterarrival]
    exact discreteTiltMean_pos hp ht (by omega)
  have hμ : 0 < mu p lam := (half_p_le_mu hp.le hlam.le).trans_lt' (by positivity)
  have hjs : 0 < (j : ℝ) / m := by
    have hjreal : (0 : ℝ) < j := by exact_mod_cast (by omega : 0 < j)
    exact div_pos hjreal hmreal
  have hW : 0 < W := weight_pos_of_pos hp hlam.le hjs
  have hT : 0 < T := by dsimp [T]; positivity
  have hlbound : lam ≤ 2 / p := lambda_le_two_div_of_root_simple hp hlam hlamroot
  have htbound : t ≤ 2 / p := tiltRoot_le_two_div_of_prob hp (by omega) ht.le hroot
  have hCw : 0 ≤ DsharpWeightConst p := DsharpWeightConst_nonneg hp
  have hCμ : 0 ≤ DsharpMeanConst p := DsharpMeanConst_nonneg hp
  have hweightConst : Real.exp lam * (lam + 2 * lam / p) ≤ DsharpWeightConst p := by
    have htwo : 2 * lam / p ≤ 4 / p ^ 2 := by
      calc
        2 * lam / p ≤ (2 * (2 / p)) / p :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hlbound (by norm_num)) hp.le
        _ = 4 / p ^ 2 := by field_simp [hp.ne']; ring
    have harg : lam + 2 * lam / p ≤ 2 / p + 4 / p ^ 2 := by linarith
    unfold DsharpWeightConst
    exact mul_le_mul (Real.exp_le_exp.mpr hlbound) harg
      (by positivity) (Real.exp_pos _).le
  have hmeanConst : Real.exp lam * (p + 2 * lam) ≤ DsharpMeanConst p := by
    have htwo : 2 * lam ≤ 4 / p := by
      calc
        2 * lam ≤ 2 * (2 / p) := mul_le_mul_of_nonneg_left hlbound (by norm_num)
        _ = 4 / p := by ring
    have harg : p + 2 * lam ≤ p + 4 / p := add_le_add le_rfl htwo
    unfold DsharpMeanConst
    exact mul_le_mul (Real.exp_le_exp.mpr hlbound) harg
      (by positivity) (Real.exp_pos _).le
  have hq : |q - 1| ≤ DsharpWeightConst p / m := by
    have h := cumulativeTilt_relative_ratio_eq_approx hp hlam hlamroot
      (by omega : 0 < m) hj hjm ht hroot
    change |q - 1| ≤ _ at h
    exact h.trans (div_le_div_of_nonneg_right hweightConst hmreal.le)
  have hmean : |discreteTiltMean p t m - mu p lam| ≤ DsharpMeanConst p / m := by
    have h := discreteTiltMean_eq_approx hp hlam hlamroot (by omega : 0 < m) ht hroot
    exact h.trans (div_le_div_of_nonneg_right hmeanConst hmreal.le)
  have hμmlow : p / 2 ≤ μm := by
    have hlow := half_p_le_mu hp.le ht.le
    have hle := mu_le_discreteTiltMean (p := p) (s := t) hp.le ht.le
      (by omega : 0 < m)
    change p / 2 ≤ μm
    rw [show μm = discreteTiltMean p t m by
      dsimp [μm, r]
      exact residualMu_tiltedInterarrival p t m]
    exact hlow.trans hle
  have hs : |s - 1| ≤ 2 * DsharpMeanConst p / (p * m) := by
    have hμmval : μm = discreteTiltMean p t m := by
      dsimp [μm, r]
      exact residualMu_tiltedInterarrival p t m
    have hid : s - 1 = (mu p lam - μm) / μm := by
      dsimp [s]
      field_simp [hμm.ne']
    rw [hid, abs_div, abs_of_pos hμm]
    apply (div_le_iff₀ hμm).2
    calc
      |mu p lam - μm| = |μm - mu p lam| := abs_sub_comm _ _
      _ = |discreteTiltMean p t m - mu p lam| := by rw [hμmval]
      _ ≤ DsharpMeanConst p / m := hmean
      _ = (2 * DsharpMeanConst p / (p * m)) * (p / 2) := by
        field_simp [hp.ne', hmreal.ne']
      _ ≤ (2 * DsharpMeanConst p / (p * m)) * μm :=
        mul_le_mul_of_nonneg_left hμmlow (by positivity)
  have hr1 : r ≤ 1 := by
    dsimp [r]
    exact Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr ht.le) hmreal.le)
  have hrerror : |r - 1| ≤ (2 / p) / m := by
    have hbase : |r - 1| ≤ t / m := by
      rw [abs_of_nonpos (sub_nonpos.mpr hr1)]
      have h := Real.add_one_le_exp (-(t / (m : ℝ)))
      dsimp [r]
      have heq : -t / (m : ℝ) = -(t / (m : ℝ)) := by ring
      rw [heq]
      linarith
    exact hbase.trans (div_le_div_of_nonneg_right htbound hmreal.le)
  have hCwm : DsharpWeightConst p / m ≤ DsharpWeightConst p / 2 :=
    div_le_div_of_nonneg_left hCw (by norm_num) hm2real
  have hCμm : 2 * DsharpMeanConst p / (p * m) ≤ DsharpMeanConst p / p := by
    calc
      2 * DsharpMeanConst p / (p * m) = (2 * DsharpMeanConst p / p) / m := by ring
      _ ≤ (2 * DsharpMeanConst p / p) / 2 :=
        div_le_div_of_nonneg_left (by positivity) (by norm_num) hm2real
      _ = DsharpMeanConst p / p := by ring
  have hqabs : |q| ≤ 1 + DsharpWeightConst p / 2 := by
    calc
      |q| = |(q - 1) + 1| := by ring_nf
      _ ≤ |q - 1| + |1| := abs_add_le _ _
      _ ≤ 1 + DsharpWeightConst p / 2 := by simp only [abs_one]; linarith
  have hsabs : |s| ≤ 1 + DsharpMeanConst p / p := by
    calc
      |s| = |(s - 1) + 1| := by ring_nf
      _ ≤ |s - 1| + |1| := abs_add_le _ _
      _ ≤ 1 + DsharpMeanConst p / p := by simp only [abs_one]; linarith
  have hprod := abs_mul_three_sub_one_le
    (r := r) (q := q) (s := s)
    (R := (2 / p) / m)
    (Q := 1 + DsharpWeightConst p / 2)
    (S := 1 + DsharpMeanConst p / p)
    (Qerr := DsharpWeightConst p / m)
    (Serr := 2 * DsharpMeanConst p / (p * m))
    (by positivity) (by positivity) (by positivity)
    hrerror hqabs hsabs hq hs
  have hdecomp : M - T = T * (r * q * s - 1) := by
    dsimp [M, T, q, s]
    field_simp [hp.ne', hμ.ne', hμm.ne', hW.ne']
  have hprod' : |r * q * s - 1| ≤ DsharpMainConst p / m := by
    calc
      |r * q * s - 1| ≤
          ((2 / p) / m) * (1 + DsharpWeightConst p / 2) *
              (1 + DsharpMeanConst p / p) +
            (DsharpWeightConst p / m) * (1 + DsharpMeanConst p / p) +
              2 * DsharpMeanConst p / (p * m) := hprod
      _ = DsharpMainConst p / m := by
        unfold DsharpMainConst
        field_simp [hp.ne', hmreal.ne']
  change |M - T| ≤ T * (DsharpMainConst p / m)
  rw [hdecomp, abs_mul, abs_of_pos hT]
  exact mul_le_mul_of_nonneg_left hprod' hT.le

/-- Positivity of every nonempty cumulative tilt, including `j=1`. -/
lemma cumulativeTilt_pos {p t : ℝ} (hp : 0 < p)
    {m j : ℕ} (hm : 1 ≤ m) (hj : 1 ≤ j) : 0 < cumulativeTilt p t m j := by
  have hmreal : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  unfold cumulativeTilt
  apply Finset.sum_pos
  · intro k hk
    exact mul_pos (div_pos hp hmreal)
      (inv_pos.mpr (zpow_pos (Real.exp_pos _) _))
  · exact Finset.nonempty_Icc.mpr hj

/-- Final constant for the sharp family-mean approximation. -/
noncomputable def DsharpDConst (p : ℝ) : ℝ :=
  DsharpMixConst p * (1 + DsharpMainConst p / 2) + DsharpMainConst p

lemma DsharpDConst_pos {p : ℝ} (hp : 0 < p) : 0 < DsharpDConst p := by
  unfold DsharpDConst
  have hm := DsharpMixConst_pos hp
  have hmain := DsharpMainConst_pos hp
  positivity

/-- Sharp relative approximation of `D_n(j)`, with explicit constants and
exactly the error shape in the manuscript. -/
theorem D_sub_sharp_main_abs_le {p t lam : ℝ} {m n j : ℕ}
    (hp : 0 < p) (hp1 : p < 1) (hm : 2 ≤ m)
    (ht : 0 < t) (hroot : tiltSum (p / (m : ℝ)) m t = 1)
    (hlam : 0 < lam) (hlamroot : p * (Real.exp lam - 1) = lam)
    (hj : 1 ≤ j) (hjm : j ≤ m) (hn : 2 * m ≤ n) :
    |D (p / (m : ℝ)) m n j -
        (Real.exp (-t / (m : ℝ))) ^ n *
          (weight p lam ((j : ℝ) / m) / (p * mu p lam))| ≤
      ((Real.exp (-t / (m : ℝ))) ^ n *
        (weight p lam ((j : ℝ) / m) / (p * mu p lam))) *
        (DsharpDConst p * ((m : ℝ)⁻¹ +
          Real.exp (-DsharpRate p * ((n : ℝ) / m)))) := by
  let r : ℝ := Real.exp (-t / (m : ℝ))
  let W : ℝ := weight p lam ((j : ℝ) / m)
  let C : ℝ := cumulativeTilt p t m j
  let μm : ℝ := residualMu (tiltedInterarrival (p / (m : ℝ)) r m) m
  let M : ℝ := r ^ n * ((r * C) / (p * μm))
  let T : ℝ := r ^ n * (W / (p * mu p lam))
  let E : ℝ := Real.exp (-DsharpRate p * ((n : ℝ) / m))
  have hmreal : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hm2real : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hr : 0 < r := Real.exp_pos _
  have hμm : 0 < μm := by
    dsimp [μm, r]
    rw [residualMu_tiltedInterarrival]
    exact discreteTiltMean_pos hp ht (by omega)
  have hμ : 0 < mu p lam := (half_p_le_mu hp.le hlam.le).trans_lt' (by positivity)
  have hjs : 0 < (j : ℝ) / m := by
    have hjreal : (0 : ℝ) < j := by exact_mod_cast (by omega : 0 < j)
    exact div_pos hjreal hmreal
  have hW : 0 < W := weight_pos_of_pos hp hlam.le hjs
  have hC : 0 < C := cumulativeTilt_pos hp (by omega) hj
  have hM : 0 < M := by dsimp [M]; positivity
  have hT : 0 < T := by dsimp [T]; positivity
  have hE : 0 < E := Real.exp_pos _
  have hmix : |D (p / (m : ℝ)) m n j - M| ≤
      M * (DsharpMixConst p * E) := by
    have h := D_sub_discrete_main_abs_le hp hp1.le hm ht hroot hjm hn
    change |D (p / (m : ℝ)) m n j - M| ≤
      M * (DsharpMixConst p * Real.exp (-(p ^ 2 / 8) * ((n : ℝ) / m))) at h
    calc
      |D (p / (m : ℝ)) m n j - M| ≤
          M * (DsharpMixConst p * Real.exp (-(p ^ 2 / 8) * ((n : ℝ) / m))) := h
      _ ≤ M * (DsharpMixConst p * E) := by
        apply mul_le_mul_of_nonneg_left _ hM.le
        exact mul_le_mul_of_nonneg_left (mixing_exp_le_DsharpRate_exp n m)
          (DsharpMixConst_pos hp).le
  have hmain : |M - T| ≤ T * (DsharpMainConst p / m) := by
    have h := discrete_main_sub_continuous_main_abs_le hp hp1 hm ht hroot
      hlam hlamroot hj hjm (n := n)
    exact h
  have hmainm : DsharpMainConst p / m ≤ DsharpMainConst p / 2 :=
    div_le_div_of_nonneg_left (DsharpMainConst_pos hp).le (by norm_num) hm2real
  have hMupper : M ≤ T * (1 + DsharpMainConst p / 2) := by
    have htri : M - T ≤ T * (DsharpMainConst p / m) := (le_abs_self _).trans hmain
    calc
      M = T + (M - T) := by ring
      _ ≤ T + T * (DsharpMainConst p / m) := add_le_add le_rfl htri
      _ ≤ T + T * (DsharpMainConst p / 2) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left hmainm hT.le)
      _ = T * (1 + DsharpMainConst p / 2) := by ring
  have hCmix : 0 ≤ DsharpMixConst p := (DsharpMixConst_pos hp).le
  have hB : 0 ≤ DsharpMainConst p := (DsharpMainConst_pos hp).le
  have hA : 0 ≤ DsharpMixConst p * (1 + DsharpMainConst p / 2) :=
    mul_nonneg hCmix (by positivity)
  have hinvm : 0 ≤ (m : ℝ)⁻¹ := by positivity
  have hsum : 0 ≤ (m : ℝ)⁻¹ + E := add_nonneg hinvm hE.le
  have hEle : E ≤ (m : ℝ)⁻¹ + E := by linarith
  have hinvmle : (m : ℝ)⁻¹ ≤ (m : ℝ)⁻¹ + E := by linarith
  have hAB : (DsharpMixConst p * (1 + DsharpMainConst p / 2)) * E +
      DsharpMainConst p / m ≤
      (DsharpMixConst p * (1 + DsharpMainConst p / 2)) * ((m : ℝ)⁻¹ + E) +
        DsharpMainConst p * ((m : ℝ)⁻¹ + E) := by
    apply add_le_add
    · exact mul_le_mul_of_nonneg_left hEle hA
    · calc
        DsharpMainConst p / m = DsharpMainConst p * (m : ℝ)⁻¹ := by ring
        _ ≤ DsharpMainConst p * ((m : ℝ)⁻¹ + E) :=
          mul_le_mul_of_nonneg_left hinvmle hB
  change |D (p / (m : ℝ)) m n j - T| ≤
    T * (DsharpDConst p * ((m : ℝ)⁻¹ + E))
  calc
    |D (p / (m : ℝ)) m n j - T| ≤ |D (p / (m : ℝ)) m n j - M| + |M - T| :=
      abs_sub_le _ _ _
    _ ≤ M * (DsharpMixConst p * E) + T * (DsharpMainConst p / m) :=
      add_le_add hmix hmain
    _ ≤ (T * (1 + DsharpMainConst p / 2)) * (DsharpMixConst p * E) +
        T * (DsharpMainConst p / m) := by
      exact add_le_add
        (mul_le_mul_of_nonneg_right hMupper (mul_nonneg hCmix hE.le)) le_rfl
    _ = T * ((DsharpMixConst p * (1 + DsharpMainConst p / 2)) * E +
        DsharpMainConst p / m) := by ring
    _ ≤ T * ((DsharpMixConst p * (1 + DsharpMainConst p / 2)) *
          ((m : ℝ)⁻¹ + E) + DsharpMainConst p * ((m : ℝ)⁻¹ + E)) :=
      mul_le_mul_of_nonneg_left hAB hT.le
    _ = T * (DsharpDConst p * ((m : ℝ)⁻¹ + E)) := by
      unfold DsharpDConst
      ring

/-- Explicit constant for the denominator-substitution error. -/
noncomputable def DsharpDenominatorConst (p : ℝ) : ℝ :=
  DupperUpperConst p * BtailConst p

lemma DsharpDenominatorConst_pos {p : ℝ} (hp : 0 < p) (hp1 : p < 1) :
    0 < DsharpDenominatorConst p := by
  unfold DsharpDenominatorConst
  exact mul_pos (DupperUpperConst_pos p) (BtailConst_pos hp hp1)

/-- The denominator error retains the factor `1-z`, and is therefore relative
to the limiting family-PGF factor even at `z=1`. -/
theorem one_sub_Phi_limit_sharp_factor_error {p t lam z : ℝ} {m n j : ℕ}
    (hp : 0 < p) (hp1 : p < 1) (hm : 2 ≤ m)
    (ht : 0 < t) (hroot : tiltSum (p / (m : ℝ)) m t = 1)
    (hlam : 0 < lam) (hlamroot : p * (Real.exp lam - 1) = lam)
    (hj : 1 ≤ j) (hjm : j ≤ m) (hmn : m ≤ n) (hz0 : 0 ≤ z) (hz1 : z ≤ 1) :
    0 ≤ (1 - Phi (p / (m : ℝ)) m n j z) -
          D (p / (m : ℝ)) m n j * ((1 - p) * (1 - geometricPGF p z)) ∧
      (1 - Phi (p / (m : ℝ)) m n j z) -
          D (p / (m : ℝ)) m n j * ((1 - p) * (1 - geometricPGF p z)) ≤
        (((Real.exp (-t / (m : ℝ))) ^ n *
          (weight p lam ((j : ℝ) / m) / (p * mu p lam))) *
          ((1 - p) * (1 - geometricPGF p z))) *
          (DsharpDenominatorConst p *
            Real.exp (-DsharpRate p * ((n : ℝ) / m))) := by
  let r : ℝ := Real.exp (-t / (m : ℝ))
  let W : ℝ := weight p lam ((j : ℝ) / m)
  let T : ℝ := r ^ n * (W / (p * mu p lam))
  let L : ℝ := (1 - p) * (1 - geometricPGF p z)
  let K : ℝ := DsharpDenominatorConst p
  let E : ℝ := Real.exp (-DsharpRate p * ((n : ℝ) / m))
  let Binf : ℝ := (1 - p)⁻¹
  let dn : ℝ := 1 + (1 - z) * (B (p / (m : ℝ)) m n - 1)
  let di : ℝ := 1 + (1 - z) * (Binf - 1)
  let q : ℝ := Binf - B (p / (m : ℝ)) m n
  have hmreal : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hr : 0 < r := Real.exp_pos _
  have hb : 0 ≤ p / (m : ℝ) := div_nonneg hp.le hmreal.le
  have hF0 : 0 ≤ 1 - z := sub_nonneg.mpr hz1
  have hF1 : 1 - z ≤ 1 := by linarith
  have hBinf1 : 1 ≤ Binf := by
    dsimp [Binf]
    exact (one_le_inv₀ (sub_pos.mpr hp1)).2 (by linarith : 1 - p ≤ 1)
  have hBninf : B (p / (m : ℝ)) m n ≤ Binf := by
    exact B_prob_le_inv_one_sub hp.le hp1 (by omega : 0 < m) n
  have hq0 : 0 ≤ q := sub_nonneg.mpr hBninf
  have hdn1 : 1 ≤ dn := by
    have heq : dn = H (p / (m : ℝ)) m n z := by
      dsimp [dn]
      unfold H
      ring
    rw [heq]
    exact one_le_H hb m n hz0 hz1
  have hdi1 : 1 ≤ di := by
    dsimp [di]
    have hprod : 0 ≤ (1 - z) * (Binf - 1) :=
      mul_nonneg hF0 (sub_nonneg.mpr hBinf1)
    linarith
  have hdnpos : 0 < dn := zero_lt_one.trans_le hdn1
  have hdipos : 0 < di := zero_lt_one.trans_le hdi1
  have hpz : 0 < 1 - p * z := by
    have hpzle : p * z ≤ p := by
      calc p * z ≤ p * 1 := mul_le_mul_of_nonneg_left hz1 hp.le
           _ = p := mul_one p
    linarith
  have hlim : (1 - z) / di = L := by
    dsimp [di, Binf, L]
    exact B_infty_geometric_identity hp1.ne hpz.ne'
  have hL0 : 0 ≤ L := by
    rw [← hlim]
    exact div_nonneg hF0 hdipos.le
  have hjs : 0 < (j : ℝ) / m := by
    have hjreal : (0 : ℝ) < j := by exact_mod_cast (by omega : 0 < j)
    exact div_pos hjreal hmreal
  have hW : 0 < W := weight_pos_of_pos hp hlam.le hjs
  have hμ : 0 < mu p lam := (half_p_le_mu hp.le hlam.le).trans_lt' (by positivity)
  have hT : 0 < T := by dsimp [T]; positivity
  have hK : 0 < K := DsharpDenominatorConst_pos hp hp1
  have hD0 : 0 ≤ D (p / (m : ℝ)) m n j := D_nonneg hb m n j
  have herror := one_sub_Phi_factor_error_identity
    (p / (m : ℝ)) Binf z m n j hdnpos.ne' hdipos.ne'
  rw [hlim] at herror
  change (1 - Phi (p / (m : ℝ)) m n j z) -
      D (p / (m : ℝ)) m n j * L =
    D (p / (m : ℝ)) m n j * (1 - z) ^ 2 * q / (dn * di) at herror
  have hnonneg : 0 ≤ (1 - Phi (p / (m : ℝ)) m n j z) -
      D (p / (m : ℝ)) m n j * L := by
    rw [herror]
    positivity
  have htail : q ≤ BtailConst p * r ^ n := by
    have h := B_infty_sub_le_explicit (p := p) (t := t) (lam := lam)
      (m := m) (n := n) hp hp1 hm ht hroot hlam hlamroot
    exact h
  have hDupper : D (p / (m : ℝ)) m n j ≤
      DupperUpperConst p * W * r ^ n := by
    have h := (Dupper_explicit (p := p) (t := t) (lam := lam)
      (m := m) (n := n) (j := j) hp hp1 hm ht hroot hlam hlamroot hj hjm hmn).2
    exact h
  have hDq : D (p / (m : ℝ)) m n j * q ≤ K * W * (r ^ n) ^ 2 := by
    calc
      D (p / (m : ℝ)) m n j * q ≤
          (DupperUpperConst p * W * r ^ n) * (BtailConst p * r ^ n) :=
        mul_le_mul hDupper htail hq0
          (mul_nonneg (mul_nonneg (DupperUpperConst_pos p).le hW.le)
            (pow_nonneg hr.le n))
      _ = K * W * (r ^ n) ^ 2 := by
        dsimp [K, DsharpDenominatorConst]
        ring
  have hμ1 : mu p lam ≤ 1 := mu_le_one_of_root hp.le hlam hlamroot
  have hpμ : p * mu p lam ≤ 1 := by
    calc
      p * mu p lam ≤ 1 * 1 := mul_le_mul hp1.le hμ1 hμ.le (by norm_num)
      _ = 1 := by norm_num
  have hpμpos : 0 < p * mu p lam := mul_pos hp hμ
  have hinv : 1 ≤ (p * mu p lam)⁻¹ := (one_le_inv₀ hpμpos).2 hpμ
  have hfactorpos : 1 ≤ dn * (p * mu p lam)⁻¹ := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hdn1) (sub_nonneg.mpr hinv)]
  have htarget : K * W * (r ^ n) ^ 2 ≤ dn * (T * K * r ^ n) := by
    have hbase : 0 ≤ K * W * (r ^ n) ^ 2 := by positivity
    calc
      K * W * (r ^ n) ^ 2 = (K * W * (r ^ n) ^ 2) * 1 := by ring
      _ ≤ (K * W * (r ^ n) ^ 2) * (dn * (p * mu p lam)⁻¹) :=
        mul_le_mul_of_nonneg_left hfactorpos hbase
      _ = dn * (T * K * r ^ n) := by
        dsimp [T]
        field_simp [hpμpos.ne']
  have hcore : D (p / (m : ℝ)) m n j * (1 - z) * q ≤
      dn * (T * K * r ^ n) := by
    have hDq0 : 0 ≤ D (p / (m : ℝ)) m n j * q := mul_nonneg hD0 hq0
    calc
      D (p / (m : ℝ)) m n j * (1 - z) * q =
          (D (p / (m : ℝ)) m n j * q) * (1 - z) := by ring
      _ ≤ (D (p / (m : ℝ)) m n j * q) * 1 :=
        mul_le_mul_of_nonneg_left hF1 hDq0
      _ = D (p / (m : ℝ)) m n j * q := mul_one _
      _ ≤ K * W * (r ^ n) ^ 2 := hDq
      _ ≤ dn * (T * K * r ^ n) := htarget
  have hfactor : (T * L * K * r ^ n) * (dn * di) =
      (1 - z) * (dn * (T * K * r ^ n)) := by
    rw [← hlim]
    field_simp [hdipos.ne']
  have hstrong : (1 - Phi (p / (m : ℝ)) m n j z) -
      D (p / (m : ℝ)) m n j * L ≤ T * L * K * r ^ n := by
    rw [herror]
    apply (div_le_iff₀ (mul_pos hdnpos hdipos)).2
    rw [hfactor]
    calc
      D (p / (m : ℝ)) m n j * (1 - z) ^ 2 * q =
          (1 - z) * (D (p / (m : ℝ)) m n j * (1 - z) * q) := by ring
      _ ≤ (1 - z) * (dn * (T * K * r ^ n)) :=
        mul_le_mul_of_nonneg_left hcore hF0
  refine ⟨hnonneg, ?_⟩
  change (1 - Phi (p / (m : ℝ)) m n j z) -
      D (p / (m : ℝ)) m n j * L ≤ (T * L) * (K * E)
  calc
    (1 - Phi (p / (m : ℝ)) m n j z) - D (p / (m : ℝ)) m n j * L ≤
        T * L * K * r ^ n := hstrong
    _ ≤ T * L * K * E := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact tilt_pow_le_DsharpRate_exp hp ht (by omega) hroot n
    _ = (T * L) * (K * E) := by ring

/-- The single explicit constant in the complete `eq:Dsharp` estimate. -/
noncomputable def DsharpConst (p : ℝ) : ℝ :=
  DsharpDConst p + DsharpDenominatorConst p

lemma DsharpConst_pos {p : ℝ} (hp : 0 < p) (hp1 : p < 1) :
    0 < DsharpConst p := by
  unfold DsharpConst
  exact add_pos (DsharpDConst_pos hp) (DsharpDenominatorConst_pos hp hp1)

/-- Convert a two-sided absolute relative-error estimate to the multiplicative
`1+e` notation, including when the main term is zero. -/
lemma exists_relative_error_of_abs_sub_le {F U K : ℝ}
    (hU : 0 ≤ U) (hK : 0 ≤ K) (h : |F - U| ≤ U * K) :
    ∃ e : ℝ, F = U * (1 + e) ∧ |e| ≤ K := by
  by_cases hU0 : U = 0
  · subst U
    have hF : F = 0 := by
      have hz : |F| = 0 := le_antisymm (by simpa using h) (abs_nonneg F)
      exact abs_eq_zero.mp hz
    exact ⟨0, by simp [hF], by simpa using hK⟩
  · have hUpos : 0 < U := lt_of_le_of_ne hU (Ne.symm hU0)
    refine ⟨(F - U) / U, ?_, ?_⟩
    · field_simp [hUpos.ne']
      ring
    · rw [abs_div, abs_of_pos hUpos]
      apply (div_le_iff₀ hUpos).2
      simpa only [mul_comm] using h

/-- Complete R7, equation `eq:Dsharp`, for the actual family PGF.  The error
factor is literal `1+e`; there is no big-O hypothesis or cutoff. -/
theorem one_sub_Phi_Dsharp {p t lam z : ℝ} {m n j : ℕ}
    (hp : 0 < p) (hp1 : p < 1) (hm : 2 ≤ m)
    (ht : 0 < t) (hroot : tiltSum (p / (m : ℝ)) m t = 1)
    (hlam : 0 < lam) (hlamroot : p * (Real.exp lam - 1) = lam)
    (hj : 1 ≤ j) (hjm : j ≤ m) (hn : 2 * m ≤ n) (hz0 : 0 ≤ z) (hz1 : z ≤ 1) :
    ∃ e : ℝ,
      1 - Phi (p / (m : ℝ)) m n j z =
        kappa p lam * weight p lam ((j : ℝ) / m) *
          (Real.exp (-t / (m : ℝ))) ^ n * (1 - geometricPGF p z) * (1 + e) ∧
      |e| ≤ DsharpConst p * ((m : ℝ)⁻¹ +
        Real.exp (-DsharpRate p * ((n : ℝ) / m))) := by
  let r : ℝ := Real.exp (-t / (m : ℝ))
  let W : ℝ := weight p lam ((j : ℝ) / m)
  let T : ℝ := r ^ n * (W / (p * mu p lam))
  let L : ℝ := (1 - p) * (1 - geometricPGF p z)
  let U : ℝ := T * L
  let E : ℝ := Real.exp (-DsharpRate p * ((n : ℝ) / m))
  let δ : ℝ := (m : ℝ)⁻¹ + E
  let KD : ℝ := DsharpDConst p
  let KB : ℝ := DsharpDenominatorConst p
  let K : ℝ := DsharpConst p
  have hmreal : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hr : 0 < r := Real.exp_pos _
  have hjs : 0 < (j : ℝ) / m := by
    have hjreal : (0 : ℝ) < j := by exact_mod_cast (by omega : 0 < j)
    exact div_pos hjreal hmreal
  have hW : 0 < W := weight_pos_of_pos hp hlam.le hjs
  have hμ : 0 < mu p lam := (half_p_le_mu hp.le hlam.le).trans_lt' (by positivity)
  have hT : 0 < T := by dsimp [T]; positivity
  have hpz : 0 < 1 - p * z := by
    have hpzle : p * z ≤ p := by
      calc p * z ≤ p * 1 := mul_le_mul_of_nonneg_left hz1 hp.le
           _ = p := mul_one p
    linarith
  have hLformula : L = (1 - p) * (1 - z) / (1 - p * z) := by
    dsimp [L]
    unfold geometricPGF
    field_simp [hpz.ne', (sub_pos.mpr hp1).ne']
    ring
  have hL0 : 0 ≤ L := by
    rw [hLformula]
    positivity
  have hU0 : 0 ≤ U := mul_nonneg hT.le hL0
  have hE : 0 < E := Real.exp_pos _
  have hδ : 0 ≤ δ := by dsimp [δ]; positivity
  have hKD : 0 ≤ KD := (DsharpDConst_pos hp).le
  have hKB : 0 ≤ KB := (DsharpDenominatorConst_pos hp hp1).le
  have hK : 0 < K := DsharpConst_pos hp hp1
  have hD := D_sub_sharp_main_abs_le hp hp1 hm ht hroot hlam hlamroot hj hjm hn
    (lam := lam) (t := t)
  change |D (p / (m : ℝ)) m n j - T| ≤ T * (KD * δ) at hD
  have hden := one_sub_Phi_limit_sharp_factor_error hp hp1 hm ht hroot
    hlam hlamroot hj hjm (by omega : m ≤ n) hz0 hz1
  change 0 ≤ (1 - Phi (p / (m : ℝ)) m n j z) -
      D (p / (m : ℝ)) m n j * L ∧
    (1 - Phi (p / (m : ℝ)) m n j z) - D (p / (m : ℝ)) m n j * L ≤
      U * (KB * E) at hden
  have hEle : E ≤ δ := by
    have hinvm : 0 ≤ (m : ℝ)⁻¹ := by positivity
    dsimp [δ]
    linarith
  have hsum : KD * δ + KB * E ≤ K * δ := by
    calc
      KD * δ + KB * E ≤ KD * δ + KB * δ :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left hEle hKB)
      _ = K * δ := by dsimp [K, DsharpConst, KD, KB]; ring
  have habs : |1 - Phi (p / (m : ℝ)) m n j z - U| ≤ U * (K * δ) := by
    calc
      |1 - Phi (p / (m : ℝ)) m n j z - U| =
          |(D (p / (m : ℝ)) m n j - T) * L +
            ((1 - Phi (p / (m : ℝ)) m n j z) -
              D (p / (m : ℝ)) m n j * L)| := by
            dsimp [U]
            congr 1
            ring
      _ ≤ |(D (p / (m : ℝ)) m n j - T) * L| +
          |(1 - Phi (p / (m : ℝ)) m n j z) -
            D (p / (m : ℝ)) m n j * L| := abs_add_le _ _
      _ = |D (p / (m : ℝ)) m n j - T| * L +
          ((1 - Phi (p / (m : ℝ)) m n j z) -
            D (p / (m : ℝ)) m n j * L) := by
            rw [abs_mul, abs_of_nonneg hL0, abs_of_nonneg hden.1]
      _ ≤ (T * (KD * δ)) * L + U * (KB * E) :=
        add_le_add (mul_le_mul_of_nonneg_right hD hL0) hden.2
      _ = U * (KD * δ + KB * E) := by dsimp [U]; ring
      _ ≤ U * (K * δ) := mul_le_mul_of_nonneg_left hsum hU0
  have hmain : U = kappa p lam * W * r ^ n * (1 - geometricPGF p z) := by
    dsimp [U, T, L]
    unfold kappa
    field_simp [hp.ne', hμ.ne']
  rw [hmain] at habs
  apply exists_relative_error_of_abs_sub_le
    (U := kappa p lam * W * r ^ n * (1 - geometricPGF p z)) (K := K * δ)
  · rw [← hmain]
    exact hU0
  · exact mul_nonneg hK.le hδ
  · exact habs

/-- Unconditional packaging of R7: the continuous and discrete roots are
constructed from `0<p<1`, not taken as additional hypotheses. -/
theorem exists_one_sub_Phi_Dsharp {p z : ℝ} {m n j : ℕ}
    (hp : 0 < p) (hp1 : p < 1) (hm : 2 ≤ m)
    (hj : 1 ≤ j) (hjm : j ≤ m) (hn : 2 * m ≤ n) (hz0 : 0 ≤ z) (hz1 : z ≤ 1) :
    ∃ t lam e : ℝ, 0 < t ∧ tiltSum (p / (m : ℝ)) m t = 1 ∧
      0 < lam ∧ p * (Real.exp lam - 1) = lam ∧
      (1 - Phi (p / (m : ℝ)) m n j z =
        kappa p lam * weight p lam ((j : ℝ) / m) *
          (Real.exp (-t / (m : ℝ))) ^ n * (1 - geometricPGF p z) * (1 + e) ∧
      |e| ≤ DsharpConst p * ((m : ℝ)⁻¹ +
        Real.exp (-DsharpRate p * ((n : ℝ) / m)))) := by
  obtain ⟨lam, ⟨hlam, hlamroot⟩, _hlamunique⟩ := exists_unique_lambda hp hp1
  have hmreal : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hb : 0 < p / (m : ℝ) := div_pos hp hmreal
  have hmb : (m : ℝ) * (p / m) < 1 := by
    calc
      (m : ℝ) * (p / m) = p := by field_simp
      _ < 1 := hp1
  obtain ⟨t, ⟨ht, hroot⟩, _htunique⟩ :=
    exists_unique_tiltSum_eq_one hb (by omega : 1 ≤ m) hmb
  obtain ⟨e, heq, herr⟩ := one_sub_Phi_Dsharp hp hp1 hm ht hroot
    hlam hlamroot hj hjm hn hz0 hz1
  exact ⟨t, lam, e, ht, hroot, hlam, hlamroot, heq, herr⟩

end Berw
