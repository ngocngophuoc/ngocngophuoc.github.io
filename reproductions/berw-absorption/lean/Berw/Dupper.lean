import Berw.RenewalKernel
import Berw.Lambda

/-!
# The two-sided family-mean estimate in Lemma 4.1

This file completes `eq:Dupper` with explicit (deliberately crude) constants.
It uses only the renewal-mass bounds in `Berw.RenewalBounds`; no residual-chain
mixing or approximation of `lambda_m` by `lambda` is assumed.
-/

namespace Berw

open scoped BigOperators Topology
open Filter Set

/-- On a nonnegative interval, the positional weight is at most the value of
its exponential integrand at the right endpoint times the interval length. -/
lemma weight_le_mul_exp_of_nonneg {p lam s : ℝ} (hp : 0 ≤ p)
    (hlam : 0 ≤ lam) (hs : 0 ≤ s) :
    weight p lam s ≤ p * s * Real.exp (lam * s) := by
  unfold weight
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hp
  have hexp : IntervalIntegrable (fun u : ℝ ↦ Real.exp (lam * u))
      MeasureTheory.volume 0 s := by
    apply Continuous.intervalIntegrable _ 0 s
    fun_prop
  calc
    (∫ u in (0 : ℝ)..s, Real.exp (lam * u)) ≤
        ∫ _u in (0 : ℝ)..s, Real.exp (lam * s) := by
      apply intervalIntegral.integral_mono_on hs hexp
        (Continuous.intervalIntegrable continuous_const 0 s)
      intro u hu
      apply Real.exp_le_exp.mpr
      exact mul_le_mul_of_nonneg_left hu.2 hlam
    _ = s * Real.exp (lam * s) := by
      simp [intervalIntegral.integral_const]

/-- The elementary lower bound `p*s ≤ w(s)` for a nonnegative rate. -/
lemma mul_le_weight_of_nonneg {p lam s : ℝ} (hp : 0 ≤ p)
    (hlam : 0 ≤ lam) (hs : 0 ≤ s) :
    p * s ≤ weight p lam s := by
  unfold weight
  apply mul_le_mul_of_nonneg_left _ hp
  have hexp : IntervalIntegrable (fun u : ℝ ↦ Real.exp (lam * u))
      MeasureTheory.volume 0 s := by
    apply Continuous.intervalIntegrable _ 0 s
    fun_prop
  calc
    s = ∫ _u in (0 : ℝ)..s, (1 : ℝ) := by
      simp [intervalIntegral.integral_const]
    _ ≤ ∫ u in (0 : ℝ)..s, Real.exp (lam * u) := by
      apply intervalIntegral.integral_mono_on hs
        (Continuous.intervalIntegrable continuous_const 0 s) hexp
      intro u hu
      have hu0 : 0 ≤ lam * u := mul_nonneg hlam hu.1
      exact Real.one_le_exp hu0

/-- The positive continuous-time root has the explicit uniform upper bound
`lam ≤ 2/p`, independently of any discrete approximation. -/
lemma lambda_le_two_div_of_root_simple {p lam : ℝ} (hp : 0 < p)
    (hlam : 0 < lam) (hroot : p * (Real.exp lam - 1) = lam) :
    lam ≤ 2 / p := by
  have hw : weight p lam 1 = 1 := weight_one hlam.ne' hroot
  have hbound := weight_one_lower_bound hp.le lam
  rw [hw] at hbound
  apply (le_div_iff₀ hp).2
  nlinarith

/-- The sum of `k+1` over `range m`, in real arithmetic. -/
private lemma sum_range_succ_cast (m : ℕ) :
    (∑ k ∈ Finset.range m, ((k + 1 : ℕ) : ℝ)) =
      (m : ℝ) * ((m : ℝ) + 1) / 2 := by
  induction m with
  | zero => simp
  | succ m ih =>
      rw [Finset.sum_range_succ, ih]
      push_cast
      field_simp
      ring

/-- A linear lower bound for the finite tilt sum.  This is the elementary
Riemann-sum input needed for a bound on the discrete root; it is not an
assertion that the discrete and continuous roots are close. -/
lemma tiltSum_linear_lower {b t : ℝ} (hb : 0 ≤ b) (ht : 0 ≤ t)
    {m : ℕ} (hm : 1 ≤ m) :
    (m : ℝ) * b * (1 + t / 2) ≤ tiltSum b m t := by
  have hm0 : (m : ℝ) ≠ 0 := by
    exact_mod_cast (by omega : m ≠ 0)
  have hlinear :
      (∑ k ∈ Finset.range m,
          (1 + (t / m) * ((k + 1 : ℕ) : ℝ))) =
        (m : ℝ) + (t / m) * ((m : ℝ) * ((m : ℝ) + 1) / 2) := by
    simp_rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul, ← Finset.mul_sum]
    rw [sum_range_succ_cast]
    ring
  have hdiff : (t / m) * ((m : ℝ) * ((m : ℝ) + 1) / 2) =
      (m : ℝ) * t / 2 + t / 2 := by
    field_simp [hm0]
  have hfirst : (m : ℝ) * (1 + t / 2) ≤
      ∑ k ∈ Finset.range m, (1 + (t / m) * ((k + 1 : ℕ) : ℝ)) := by
    rw [hlinear, hdiff]
    nlinarith
  have hsum : (m : ℝ) * (1 + t / 2) ≤
      ∑ k ∈ Finset.Icc 1 m, Real.exp (t * ((k : ℝ) / m)) := by
    calc
      (m : ℝ) * (1 + t / 2) ≤
          ∑ k ∈ Finset.range m, (1 + (t / m) * ((k + 1 : ℕ) : ℝ)) := hfirst
      _ ≤ ∑ k ∈ Finset.range m,
          Real.exp (t * (((k + 1 : ℕ) : ℝ) / m)) := by
        apply Finset.sum_le_sum
        intro k hk
        have hle := Real.add_one_le_exp
          ((t / m) * ((k + 1 : ℕ) : ℝ))
        have heq : t * (((k + 1 : ℕ) : ℝ) / m) =
            (t / m) * ((k + 1 : ℕ) : ℝ) := by ring
        rw [heq]
        simpa only [add_comm] using hle
      _ = ∑ k ∈ Finset.Icc 1 m, Real.exp (t * ((k : ℝ) / m)) := by
        exact sum_range_shift_one_eq_Icc
          (fun k : ℕ ↦ Real.exp (t * ((k : ℝ) / m))) m
  unfold tiltSum
  nlinarith [mul_le_mul_of_nonneg_left hsum hb]

/-- Uniform upper bound for every positive discrete tilt root. -/
lemma tiltRoot_le_two_div_of_prob {p t : ℝ} {m : ℕ}
    (hp : 0 < p) (hm : 1 ≤ m) (ht : 0 ≤ t)
    (hroot : tiltSum (p / (m : ℝ)) m t = 1) :
    t ≤ 2 / p := by
  have hm0 : (m : ℝ) ≠ 0 := by
    exact_mod_cast (by omega : m ≠ 0)
  have hbound := tiltSum_linear_lower
    (b := p / (m : ℝ)) (div_nonneg hp.le (Nat.cast_nonneg m)) ht hm
  rw [hroot] at hbound
  have hmb : (m : ℝ) * (p / (m : ℝ)) = p := by field_simp
  rw [hmb] at hbound
  apply (le_div_iff₀ hp).2
  nlinarith

@[simp] lemma inv_pow_exp_neg_div (t : ℝ) {m : ℕ} (l : ℕ) :
    ((Real.exp (-t / (m : ℝ))) ^ l)⁻¹ =
      Real.exp (t * (l : ℝ) / m) := by
  rw [← Real.exp_nat_mul, ← Real.exp_neg]
  congr 1
  ring

/-- Lower bound for the inverse-power sum associated with the actual tilt. -/
lemma tilted_inverse_sum_lower {t : ℝ} (ht : 0 ≤ t) {m : ℕ} (hm : 1 ≤ m)
    (j : ℕ) :
    (j : ℝ) ≤ ∑ l ∈ Finset.range j,
      ((Real.exp (-t / (m : ℝ))) ^ l)⁻¹ := by
  have hmreal : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  calc
    (j : ℝ) = ∑ _l ∈ Finset.range j, (1 : ℝ) := by simp
    _ ≤ ∑ l ∈ Finset.range j,
        ((Real.exp (-t / (m : ℝ))) ^ l)⁻¹ := by
      apply Finset.sum_le_sum
      intro l hl
      rw [inv_pow_exp_neg_div]
      exact Real.one_le_exp
        (div_nonneg (mul_nonneg ht (Nat.cast_nonneg l)) hmreal.le)

/-- Upper bound for the same sum, using only `0 ≤ t`, `0 < m` and `j ≤ m`. -/
lemma tilted_inverse_sum_upper {t : ℝ} (ht : 0 ≤ t) {m : ℕ} (hm : 1 ≤ m)
    {j : ℕ} (hjm : j ≤ m) :
    (∑ l ∈ Finset.range j, ((Real.exp (-t / (m : ℝ))) ^ l)⁻¹) ≤
      (j : ℝ) * Real.exp t := by
  have hmreal : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  calc
    (∑ l ∈ Finset.range j, ((Real.exp (-t / (m : ℝ))) ^ l)⁻¹) ≤
        ∑ _l ∈ Finset.range j, Real.exp t := by
      apply Finset.sum_le_sum
      intro l hl
      rw [inv_pow_exp_neg_div]
      apply Real.exp_le_exp.mpr
      have hlm : l ≤ m := by
        have : l < j := Finset.mem_range.mp hl
        omega
      have hfrac : (l : ℝ) / m ≤ 1 :=
        (div_le_one hmreal).2 (by exact_mod_cast hlm)
      calc
        t * (l : ℝ) / m = t * ((l : ℝ) / m) := by ring
        _ ≤ t * 1 := mul_le_mul_of_nonneg_left hfrac ht
        _ = t := mul_one t
    _ = (j : ℝ) * Real.exp t := by simp

/-- The integrated two-sided renewal estimate, specialized to a positive
manuscript tilt root and weakened to an exponential upper constant. -/
lemma D_bounds_of_tiltRoot {p t : ℝ} {m n j : ℕ}
    (hp : 0 < p) (hm : 1 ≤ m) (ht : 0 < t)
    (hroot : tiltSum (p / (m : ℝ)) m t = 1)
    (hjm : j ≤ m) (hmn : m ≤ n) :
    (Real.exp (-t / (m : ℝ))) ^ n *
          ((p / (m : ℝ)) * ∑ l ∈ Finset.range j,
            ((Real.exp (-t / (m : ℝ))) ^ l)⁻¹) ≤
        D (p / (m : ℝ)) m n j ∧
      D (p / (m : ℝ)) m n j ≤
        (Real.exp (-t / (m : ℝ))) ^ n *
          ((tiltedMass (p / (m : ℝ)) (Real.exp (-t / (m : ℝ))) m *
              Real.exp (tiltedMass (p / (m : ℝ))
                (Real.exp (-t / (m : ℝ))) m * (m : ℝ))) *
            ∑ l ∈ Finset.range j,
              ((Real.exp (-t / (m : ℝ))) ^ l)⁻¹) := by
  have hb : 0 ≤ p / (m : ℝ) := div_nonneg hp.le (Nat.cast_nonneg m)
  obtain ⟨hr, hr1, hnorm⟩ := tiltedRenewal_norm_of_root
    (b := p / (m : ℝ)) ht hm hroot
  have hC : 0 ≤ tiltedMass (p / (m : ℝ)) (Real.exp (-t / (m : ℝ))) m :=
    tiltedMass_nonneg hb hr _
  have hpi : ∀ k : ℕ, 1 ≤ k → k ≤ m →
      tiltedMass (p / (m : ℝ)) (Real.exp (-t / (m : ℝ))) k ≤
        tiltedMass (p / (m : ℝ)) (Real.exp (-t / (m : ℝ))) m :=
    fun _k _hk hkm ↦ tiltedMass_le_last hb hr hr1 hkm
  constructor
  · simpa only [zpow_natCast] using
      (D_bounds_of_tilt hb hr hr1 hC hnorm hpi hjm hmn).1
  · have hupper := D_upper_of_tilted_upper (b := p / (m : ℝ))
      (q := tiltedMass (p / (m : ℝ)) (Real.exp (-t / (m : ℝ))) m *
        Real.exp (tiltedMass (p / (m : ℝ)) (Real.exp (-t / (m : ℝ))) m *
          (m : ℝ))) hr m n j (by
        intro l hl
        have hlj : l < j := Finset.mem_range.mp hl
        have hidx : (n : ℤ) - l = ((n - l : ℕ) : ℤ) := by omega
        rw [hidx]
        exact tiltedRenewal_exp_upper_bound hb hr hC hnorm hpi (n - l) (by omega))
    simpa only [zpow_natCast, zpow_natCast] using hupper

/-- An explicit positive lower constant for `eq:Dupper`. -/
noncomputable def DupperLowerConst (p : ℝ) : ℝ :=
  (Real.exp (2 / p))⁻¹

/-- An explicit positive upper constant for `eq:Dupper`.  Crudeness is
intentional: it avoids any unproved approximation of the discrete tilt root. -/
noncomputable def DupperUpperConst (p : ℝ) : ℝ :=
  (Real.exp (2 / p)) ^ 2 * Real.exp (Real.exp (2 / p))

@[simp] lemma DupperLowerConst_pos (p : ℝ) : 0 < DupperLowerConst p := by
  unfold DupperLowerConst
  positivity

@[simp] lemma DupperUpperConst_pos (p : ℝ) : 0 < DupperUpperConst p := by
  unfold DupperUpperConst
  positivity

/-- R7, `eq:Dupper`, with constants depending only on `p`.

Here `t` is the finite-window root `lambda_m`, `lam` is the continuous-time
root `lambda`, and the decay factor is `exp (-t/m)`.  The quantifiers `1 ≤ j`,
`j ≤ m` and `m ≤ n` are exactly those of the manuscript. -/
theorem Dupper_explicit {p t lam : ℝ} {m n j : ℕ}
    (hp : 0 < p) (hp1 : p < 1) (hm : 2 ≤ m)
    (ht : 0 < t) (hroot : tiltSum (p / (m : ℝ)) m t = 1)
    (hlam : 0 < lam) (hlamroot : p * (Real.exp lam - 1) = lam)
    (_hj : 1 ≤ j) (hjm : j ≤ m) (hmn : m ≤ n) :
    DupperLowerConst p * weight p lam ((j : ℝ) / m) *
          (Real.exp (-t / (m : ℝ))) ^ n ≤ D (p / (m : ℝ)) m n j ∧
      D (p / (m : ℝ)) m n j ≤
        DupperUpperConst p * weight p lam ((j : ℝ) / m) *
          (Real.exp (-t / (m : ℝ))) ^ n := by
  have hm1 : 1 ≤ m := by omega
  have hmreal : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hm0 : (m : ℝ) ≠ 0 := ne_of_gt hmreal
  have hb : 0 ≤ p / (m : ℝ) := div_nonneg hp.le (Nat.cast_nonneg m)
  have hs0 : 0 ≤ (j : ℝ) / m := div_nonneg (Nat.cast_nonneg j) hmreal.le
  have hs1 : (j : ℝ) / m ≤ 1 :=
    (div_le_one hmreal).2 (by exact_mod_cast hjm)
  have htbound : t ≤ 2 / p :=
    tiltRoot_le_two_div_of_prob hp hm1 ht.le hroot
  have hlbound : lam ≤ 2 / p :=
    lambda_le_two_div_of_root_simple hp hlam hlamroot
  let K : ℝ := Real.exp (2 / p)
  let r : ℝ := Real.exp (-t / (m : ℝ))
  let S : ℝ := ∑ l ∈ Finset.range j,
    ((Real.exp (-t / (m : ℝ))) ^ l)⁻¹
  let C : ℝ := tiltedMass (p / (m : ℝ)) (Real.exp (-t / (m : ℝ))) m
  have hKpos : 0 < K := Real.exp_pos _
  have hrpos : 0 < r := Real.exp_pos _
  have htK : Real.exp t ≤ K := Real.exp_le_exp.mpr htbound
  have hCval : C = (p / (m : ℝ)) * Real.exp t := by
    dsimp [C]
    rw [tiltedMass_exp_neg]
    have hmdiv : t * (m : ℝ) / m = t := by field_simp [hm0]
    rw [hmdiv]
  have hC0 : 0 ≤ C := by rw [hCval]; positivity
  have hCm : C * (m : ℝ) = p * Real.exp t := by
    rw [hCval]
    field_simp [hm0]
  have hCmK : C * (m : ℝ) ≤ K := by
    rw [hCm]
    have hmul := mul_le_mul hp1.le htK (Real.exp_pos t).le
      (by norm_num : (0 : ℝ) ≤ 1)
    simpa using hmul
  have hCK : C ≤ (p / (m : ℝ)) * K := by
    rw [hCval]
    exact mul_le_mul_of_nonneg_left htK hb
  have hCexpK : C * Real.exp (C * (m : ℝ)) ≤
      ((p / (m : ℝ)) * K) * Real.exp K := by
    exact mul_le_mul hCK (Real.exp_le_exp.mpr hCmK)
      (Real.exp_pos _).le (mul_nonneg hb hKpos.le)
  have hS0 : 0 ≤ S := by
    dsimp [S]
    positivity
  have hSlower : (j : ℝ) ≤ S := tilted_inverse_sum_lower ht.le hm1 j
  have hSupperK : S ≤ (j : ℝ) * K :=
    (tilted_inverse_sum_upper ht.le hm1 hjm).trans
      (mul_le_mul_of_nonneg_left htK (Nat.cast_nonneg j))
  obtain ⟨hlow, hhigh⟩ := D_bounds_of_tiltRoot
    hp hm1 ht hroot hjm hmn
  change r ^ n * ((p / (m : ℝ)) * S) ≤ D (p / (m : ℝ)) m n j at hlow
  change D (p / (m : ℝ)) m n j ≤
    r ^ n * ((C * Real.exp (C * (m : ℝ))) * S) at hhigh
  change K⁻¹ * weight p lam ((j : ℝ) / m) * r ^ n ≤
      D (p / (m : ℝ)) m n j ∧
    D (p / (m : ℝ)) m n j ≤
      (K ^ 2 * Real.exp K) * weight p lam ((j : ℝ) / m) * r ^ n
  have hls : lam * ((j : ℝ) / m) ≤ 2 / p := by
    calc
      lam * ((j : ℝ) / m) ≤ lam * 1 :=
        mul_le_mul_of_nonneg_left hs1 hlam.le
      _ = lam := mul_one lam
      _ ≤ 2 / p := hlbound
  have hwUpper : weight p lam ((j : ℝ) / m) ≤
      p * ((j : ℝ) / m) * K := by
    calc
      weight p lam ((j : ℝ) / m) ≤
          p * ((j : ℝ) / m) * Real.exp (lam * ((j : ℝ) / m)) :=
        weight_le_mul_exp_of_nonneg hp.le hlam.le hs0
      _ ≤ p * ((j : ℝ) / m) * K :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hls)
          (mul_nonneg hp.le hs0)
  have hcoefLower : K⁻¹ * weight p lam ((j : ℝ) / m) ≤
      (p / (m : ℝ)) * S := by
    have hfirst : K⁻¹ * weight p lam ((j : ℝ) / m) ≤
        p * ((j : ℝ) / m) := by
      rw [inv_mul_eq_div]
      exact (div_le_iff₀ hKpos).2 hwUpper
    have hsecond : p * ((j : ℝ) / m) ≤ (p / (m : ℝ)) * S := by
      calc
        p * ((j : ℝ) / m) = (p / (m : ℝ)) * (j : ℝ) := by ring
        _ ≤ (p / (m : ℝ)) * S := mul_le_mul_of_nonneg_left hSlower hb
    exact hfirst.trans hsecond
  have hweightLower : p * ((j : ℝ) / m) ≤ weight p lam ((j : ℝ) / m) :=
    mul_le_weight_of_nonneg hp.le hlam.le hs0
  have hprodUpper : (C * Real.exp (C * (m : ℝ))) * S ≤
      (p * ((j : ℝ) / m)) * (K ^ 2 * Real.exp K) := by
    calc
      (C * Real.exp (C * (m : ℝ))) * S ≤
          (((p / (m : ℝ)) * K) * Real.exp K) * ((j : ℝ) * K) :=
        mul_le_mul hCexpK hSupperK hS0
          (mul_nonneg (mul_nonneg hb hKpos.le) (Real.exp_pos _).le)
      _ = (p * ((j : ℝ) / m)) * (K ^ 2 * Real.exp K) := by ring
  constructor
  · calc
      K⁻¹ * weight p lam ((j : ℝ) / m) * r ^ n =
          r ^ n * (K⁻¹ * weight p lam ((j : ℝ) / m)) := by ring
      _ ≤ r ^ n * ((p / (m : ℝ)) * S) :=
        mul_le_mul_of_nonneg_left hcoefLower (pow_nonneg hrpos.le n)
      _ ≤ D (p / (m : ℝ)) m n j := hlow
  · calc
      D (p / (m : ℝ)) m n j ≤
          r ^ n * ((C * Real.exp (C * (m : ℝ))) * S) := hhigh
      _ ≤ r ^ n * ((p * ((j : ℝ) / m)) * (K ^ 2 * Real.exp K)) :=
        mul_le_mul_of_nonneg_left hprodUpper (pow_nonneg hrpos.le n)
      _ ≤ r ^ n * (weight p lam ((j : ℝ) / m) * (K ^ 2 * Real.exp K)) := by
        apply mul_le_mul_of_nonneg_left _ (pow_nonneg hrpos.le n)
        exact mul_le_mul_of_nonneg_right hweightLower (by positivity)
      _ = (K ^ 2 * Real.exp K) * weight p lam ((j : ℝ) / m) * r ^ n := by ring

end Berw
