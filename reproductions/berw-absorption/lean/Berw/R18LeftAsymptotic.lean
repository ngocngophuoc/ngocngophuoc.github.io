import Berw.SwitchedWindow
import Berw.Approximations

/-!
# R18 left-tail asymptotic on the actual switched coupling

This file specializes the finite R9/R18 estimate at `u = exp x / M^p`.
The finite cutoff is derived from `lambda_M ≤ lambda`; it is not assumed.
The remaining powers of `M` cancel exactly, leaving a uniform exponential
in `x` with constants depending only on `p` and `theta` (and the uniform R18
negative-moment constant).
-/

open scoped BigOperators ENNReal NNReal Topology unitInterval
open Filter MeasureTheory ProbabilityTheory Preorder Set

namespace Berw

set_option autoImplicit false

lemma exp_div_rpow_eq_exp_sub_log {M x q : ℝ} (hM : 0 < M) :
    Real.exp x / M ^ q = Real.exp (x - Real.log (M ^ q)) := by
  rw [Real.exp_sub, Real.exp_log (Real.rpow_pos_of_pos hM q)]

lemma exp_div_rpow_le_one {M x q : ℝ} (hM : 0 < M)
    (hx : x ≤ Real.log (M ^ q)) : Real.exp x / M ^ q ≤ 1 := by
  rw [exp_div_rpow_eq_exp_sub_log hM]
  have h := Real.exp_le_exp.mpr (show x - Real.log (M ^ q) ≤ 0 by linarith)
  simpa only [Real.exp_zero] using h

/-- The left-tail substitution is below the finite R9 cutoff.  Only the root
comparison `t ≤ lam` is used; in the application it follows from R7. -/
lemma exp_div_rpow_le_observationDeadline_power {t lam x M q : ℝ}
    (hM : 0 < M) (hlam : 0 < lam) (ht : 0 ≤ t) (htlam : t ≤ lam)
    (hx : 0 ≤ Real.log (M ^ q) + -x) :
    Real.exp x / M ^ q ≤ (Real.exp (-t / M)) ^
      observationDeadline lam M (M ^ q) (-x) := by
  have hmass : 0 ≤ M / lam * (Real.log (M ^ q) + -x) :=
    mul_nonneg (div_nonneg hM.le hlam.le) hx
  have hn : (observationDeadline lam M (M ^ q) (-x) : ℝ) ≤
      M / lam * (Real.log (M ^ q) + -x) := by
    exact Nat.floor_le hmass
  have hcoef : 0 ≤ t / M := div_nonneg ht hM.le
  have hmul := mul_le_mul_of_nonneg_left hn hcoef
  have hid : (t / M) * (M / lam * (Real.log (M ^ q) + -x)) =
      (t / lam) * (Real.log (M ^ q) + -x) := by
    field_simp [ne_of_gt hM, ne_of_gt hlam]
  rw [hid] at hmul
  have htdiv : t / lam ≤ 1 := (div_le_one hlam).2 htlam
  have hprod := mul_le_mul_of_nonneg_right htdiv hx
  rw [exp_div_rpow_eq_exp_sub_log hM, ← Real.exp_nat_mul]
  apply Real.exp_le_exp.mpr
  have hleft : (t / M) * (observationDeadline lam M (M ^ q) (-x) : ℝ) ≤
      Real.log (M ^ q) - x := by
    calc
      (t / M) * (observationDeadline lam M (M ^ q) (-x) : ℝ) ≤
          (t / lam) * (Real.log (M ^ q) + -x) := hmul
      _ ≤ 1 * (Real.log (M ^ q) + -x) := hprod
      _ = Real.log (M ^ q) - x := by ring
  calc
    x - Real.log (M ^ q) = -(Real.log (M ^ q) - x) := by ring
    _ ≤ -((t / M) * (observationDeadline lam M (M ^ q) (-x) : ℝ)) :=
      neg_le_neg hleft
    _ = (observationDeadline lam M (M ^ q) (-x) : ℝ) * (-t / M) := by ring

/-- The constant in the uniform lower bound for the R18 rate after the
half-window and `weight (1/2)` lower bounds are inserted. -/
noncomputable def R18LeftRateConst (p : I) : ℝ :=
  ((p : ℝ) ^ 2 / 4) * (1 - Real.exp (-(R9LowerConst (p : ℝ))))

lemma R18LeftRateConst_pos {p : I} (hp : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) :
    0 < R18LeftRateConst p := by
  have hc := R9LowerConst_pos hp hp1
  have hd : 0 < 1 - Real.exp (-(R9LowerConst (p : ℝ))) := by
    have he : Real.exp (-(R9LowerConst (p : ℝ))) < 1 :=
      Real.exp_lt_one_iff.2 (by linarith)
    linarith
  exact mul_pos (div_pos (sq_pos_of_pos hp) (by norm_num)) hd

lemma R18Rate_leftTail_lower {p : I} (hp : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    {lam x : ℝ} {N : ℕ} (hN : 2 ≤ N) (hlam : 0 < lam) :
    R18LeftRateConst p * (Real.exp x / (N : ℝ) ^ (p : ℝ)) ≤
      R18Rate p (R9LowerConst (p : ℝ))
        (weight (p : ℝ) lam (1 / 2 : ℝ) * (Real.exp x / (N : ℝ) ^ (p : ℝ)))
        (N / 2) N := by
  let u : ℝ := Real.exp x / (N : ℝ) ^ (p : ℝ)
  let w : ℝ := weight (p : ℝ) lam (1 / 2 : ℝ)
  let d : ℝ := 1 - Real.exp (-(R9LowerConst (p : ℝ)))
  let B : ℝ := ((N - N / 2 : ℕ) : ℝ) * ((p : ℝ) / (N : ℝ))
  have hNreal : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hnl_nat : N ≤ 2 * (N - N / 2) := by omega
  have hnl : (N : ℝ) ≤ 2 * ((N - N / 2 : ℕ) : ℝ) := by exact_mod_cast hnl_nat
  have hB : (p : ℝ) / 2 ≤ B := by
    calc
      (p : ℝ) / 2 = ((N : ℝ) / 2) * ((p : ℝ) / (N : ℝ)) := by
        field_simp [ne_of_gt hNreal]
      _ ≤ ((N - N / 2 : ℕ) : ℝ) * ((p : ℝ) / (N : ℝ)) := by
        apply mul_le_mul_of_nonneg_right _ (div_nonneg hp.le hNreal.le)
        nlinarith
      _ = B := rfl
  have hw : (p : ℝ) / 2 ≤ w := by
    simpa only [w, one_mul, div_eq_mul_inv] using
      (mul_le_weight_of_nonneg hp.le hlam.le (by norm_num : (0 : ℝ) ≤ 1 / 2))
  have hB0 : 0 ≤ B := (by positivity : (0 : ℝ) ≤ (p : ℝ) / 2).trans hB
  have hBw : ((p : ℝ) / 2) * ((p : ℝ) / 2) ≤ B * w :=
    mul_le_mul hB hw (by positivity) hB0
  have hd : 0 < d := by
    have hc := R9LowerConst_pos hp hp1
    have he : Real.exp (-(R9LowerConst (p : ℝ))) < 1 :=
      Real.exp_lt_one_iff.2 (by linarith)
    dsimp [d]
    linarith
  have hu : 0 ≤ u := by dsimp [u]; positivity
  calc
    R18LeftRateConst p * (Real.exp x / (N : ℝ) ^ (p : ℝ)) =
        (((p : ℝ) / 2) * ((p : ℝ) / 2)) * (u * d) := by
      dsimp [R18LeftRateConst, u, d]
      ring
    _ ≤ (B * w) * (u * d) := mul_le_mul_of_nonneg_right hBw (mul_nonneg hu hd.le)
    _ = R18Rate p (R9LowerConst (p : ℝ))
        (weight (p : ℝ) lam (1 / 2 : ℝ) * (Real.exp x / (N : ℝ) ^ (p : ℝ)))
        (N / 2) N := by
      dsimp [B, w, u, d]
      unfold R18Rate
      ring

/-- Exact cancellation of the scale powers in the R18 left-tail estimate.
The factor `4^(q*theta)` is the price of `floor (N/2) ≥ N/4`. -/
lemma leftTail_rpow_cancellation {a N q θ x : ℝ} (ha : 0 < a) (hN : 0 < N) :
    (a * (Real.exp x / N ^ q)) ^ (-θ) * (((N / 4) ^ q)) ^ (-θ) =
      a ^ (-θ) * 4 ^ (q * θ) * Real.exp (-θ * x) := by
  have hu : 0 ≤ Real.exp x / N ^ q := by positivity
  rw [Real.mul_rpow ha.le hu]
  rw [Real.div_rpow (Real.exp_nonneg x) (Real.rpow_nonneg hN.le q) (-θ)]
  rw [← Real.rpow_mul hN.le q (-θ)]
  rw [← Real.rpow_mul (by positivity : (0 : ℝ) ≤ N / 4) q (-θ)]
  rw [← Real.exp_mul x (-θ)]
  rw [Real.div_rpow hN.le (by norm_num : (0 : ℝ) ≤ 4) (q * -θ)]
  have h4 : (4 : ℝ) ^ (q * -θ) = ((4 : ℝ) ^ (q * θ))⁻¹ := by
    rw [show q * -θ = -(q * θ) by ring, Real.rpow_neg (by norm_num)]
  rw [h4, show x * -θ = -θ * x by ring]
  have hNp : 0 < (N : ℝ) ^ (q * -θ) := Real.rpow_pos_of_pos hN _
  have h4p : 0 < (4 : ℝ) ^ (q * θ) := Real.rpow_pos_of_pos (by norm_num) _
  field_simp [ne_of_gt hNp, ne_of_gt h4p]

lemma halfWindow_rpow_neg_le {N : ℕ} {q θ : ℝ} (hN : 2 ≤ N)
    (hq : 0 < q) (hθ : 0 < θ) :
    (((N / 2 : ℕ) : ℝ) ^ q) ^ (-θ) ≤ (((N : ℝ) / 4) ^ q) ^ (-θ) := by
  have hNreal : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hnat : N ≤ 4 * (N / 2) := by omega
  have hreal : (N : ℝ) ≤ 4 * ((N / 2 : ℕ) : ℝ) := by exact_mod_cast hnat
  have hbase : (N : ℝ) / 4 ≤ ((N / 2 : ℕ) : ℝ) := by nlinarith
  have hpow : ((N : ℝ) / 4) ^ q ≤ (((N / 2 : ℕ) : ℝ)) ^ q :=
    Real.rpow_le_rpow (by positivity) hbase hq.le
  have hpos : 0 < ((N : ℝ) / 4) ^ q :=
    Real.rpow_pos_of_pos (by positivity) q
  exact Real.rpow_le_rpow_of_nonpos hpos hpow (neg_nonpos.mpr hθ.le)

/-- The full uniform constant after the substitution and cancellation. -/
noncomputable def R18LeftTailConst (p : I) (θ K : ℝ) : ℝ :=
  K * (R18LeftRateConst p) ^ (-θ) * 4 ^ ((p : ℝ) * θ)

lemma R18LeftTailConst_nonneg {p : I} (hp : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    {θ K : ℝ} (hK : 0 ≤ K) : 0 ≤ R18LeftTailConst p θ K := by
  exact mul_nonneg
    (mul_nonneg hK (Real.rpow_nonneg (R18LeftRateConst_pos hp hp1).le _))
    (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 4) _)

/-- Scalar form of the R18 left-tail asymptotic, retaining the exact original
rate and negative-moment factors on the left. -/
lemma R18_leftTail_scalar_bound {p : I} (hp : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    {θ K lam x : ℝ} {N : ℕ} (hθ : 0 < θ) (hK : 0 ≤ K)
    (hN : 2 ≤ N) (hlam : 0 < lam) :
    K * (R18Rate p (R9LowerConst (p : ℝ))
        (weight (p : ℝ) lam (1 / 2 : ℝ) * (Real.exp x / (N : ℝ) ^ (p : ℝ)))
        (N / 2) N) ^ (-θ) * ((((N / 2 : ℕ)) : ℝ) ^ (p : ℝ)) ^ (-θ) ≤
      R18LeftTailConst p θ K * Real.exp (-θ * x) := by
  let a : ℝ := R18LeftRateConst p
  let u : ℝ := Real.exp x / (N : ℝ) ^ (p : ℝ)
  let R : ℝ := R18Rate p (R9LowerConst (p : ℝ))
    (weight (p : ℝ) lam (1 / 2 : ℝ) * u) (N / 2) N
  let B : ℝ := (((N / 2 : ℕ) : ℝ) ^ (p : ℝ)) ^ (-θ)
  let Q : ℝ := (((N : ℝ) / 4) ^ (p : ℝ)) ^ (-θ)
  have hNreal : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have ha : 0 < a := R18LeftRateConst_pos hp hp1
  have hu : 0 < u := by dsimp [u]; positivity
  have hau : 0 < a * u := mul_pos ha hu
  have hlower : a * u ≤ R := R18Rate_leftTail_lower hp hp1 hN hlam
  have hRpow : R ^ (-θ) ≤ (a * u) ^ (-θ) :=
    Real.rpow_le_rpow_of_nonpos hau hlower (neg_nonpos.mpr hθ.le)
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hQ : B ≤ Q := halfWindow_rpow_neg_le hN hp hθ
  calc
    K * (R18Rate p (R9LowerConst (p : ℝ))
        (weight (p : ℝ) lam (1 / 2 : ℝ) * (Real.exp x / (N : ℝ) ^ (p : ℝ)))
        (N / 2) N) ^ (-θ) * ((((N / 2 : ℕ)) : ℝ) ^ (p : ℝ)) ^ (-θ) =
        K * R ^ (-θ) * B := rfl
    _ ≤ K * (a * u) ^ (-θ) * B :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hRpow hK) hB
    _ ≤ K * (a * u) ^ (-θ) * Q := by
      apply mul_le_mul_of_nonneg_left hQ
      exact mul_nonneg hK (Real.rpow_nonneg hau.le _)
    _ = R18LeftTailConst p θ K * Real.exp (-θ * x) := by
      dsimp [Q]
      rw [mul_assoc]
      dsimp [a, u]
      rw [leftTail_rpow_cancellation (R18LeftRateConst_pos hp hp1) hNreal]
      dsimp [R18LeftTailConst]
      ring

/-- **Uniform R18 left tail on the actual switched full-history coupling.**
For every `m ≥ 3` and `0 ≤ x ≤ p log (m+1)`, the source substitution
`u = exp x / (m+1)^p` gives a `p,theta`-uniform exponential bound.  The
finite cutoff and all powers are proved, not added as premises. -/
theorem exists_uniform_switched_leftAbsorption_exp_bound {p : I}
    (hp : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    {θ : ℝ} (hθ : 0 < θ) (hθ1 : θ < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {t lam x : ℝ} {m : ℕ},
      3 ≤ m → 0 < t →
      tiltSum ((p : ℝ) / ((m + 1 : ℕ) : ℝ)) (m + 1) t = 1 →
      0 < lam → (p : ℝ) * (Real.exp lam - 1) = lam →
      0 ≤ x → x ≤ (p : ℝ) * Real.log (((m + 1 : ℕ) : ℝ)) →
      (switchedCouplingMeasure p m).real {z |
        switchedRescaledAbsorption p lam m z.2 ≤ ((-x : ℝ) : WithTop ℝ)} ≤
      C * Real.exp (-θ * x) := by
  obtain ⟨K, hK, hbound⟩ :=
    exists_uniform_switched_leftAbsorption_bound hp hp1 hθ hθ1
  refine ⟨R18LeftTailConst p θ K, R18LeftTailConst_nonneg hp hp1 hK, ?_⟩
  intro t lam x m hm ht hroot hlam hlamroot hx0 hxp
  have hM : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
  have hlog : Real.log ((((m + 1 : ℕ) : ℝ)) ^ (p : ℝ)) =
      (p : ℝ) * Real.log (((m + 1 : ℕ) : ℝ)) := Real.log_rpow hM _
  have hxA : 0 ≤ Real.log ((((m + 1 : ℕ) : ℝ)) ^ (p : ℝ)) + -x := by
    rw [hlog]
    linarith
  have hx : 0 ≤ ((m + 1 : ℕ) : ℝ) / lam *
      (Real.log ((((m + 1 : ℕ) : ℝ)) ^ (p : ℝ)) + -x) :=
    mul_nonneg (div_nonneg hM.le hlam.le) hxA
  have hgap := (finite_tilt_gap_const hp hp1 hlam hlamroot
    (m := m + 1) (by omega) ht hroot).1
  have htle : t ≤ lam := by linarith
  have hu : 0 < Real.exp x / (((m + 1 : ℕ) : ℝ)) ^ (p : ℝ) := by positivity
  have hu1 : Real.exp x / (((m + 1 : ℕ) : ℝ)) ^ (p : ℝ) ≤ 1 := by
    apply exp_div_rpow_le_one hM
    rw [hlog]
    exact hxp
  have hur : Real.exp x / (((m + 1 : ℕ) : ℝ)) ^ (p : ℝ) ≤
      (Real.exp (-t / ((m + 1 : ℕ) : ℝ))) ^
        observationDeadline lam ((m + 1 : ℕ) : ℝ)
          ((((m + 1 : ℕ) : ℝ)) ^ (p : ℝ)) (-x) :=
    exp_div_rpow_le_observationDeadline_power hM hlam ht.le htle hxA
  calc
    (switchedCouplingMeasure p m).real {z |
        switchedRescaledAbsorption p lam m z.2 ≤ ((-x : ℝ) : WithTop ℝ)} ≤
      K * (R18Rate p (R9LowerConst (p : ℝ))
        (weight (p : ℝ) lam (1 / 2 : ℝ) *
          (Real.exp x / (((m + 1 : ℕ) : ℝ)) ^ (p : ℝ)))
        ((m + 1) / 2) (m + 1)) ^ (-θ) *
        (((((m + 1) / 2 : ℕ)) : ℝ) ^ (p : ℝ)) ^ (-θ) :=
      hbound hm ht hroot hlam hlamroot hx hu hu1 hur
    _ ≤ R18LeftTailConst p θ K * Real.exp (-θ * x) :=
      R18_leftTail_scalar_bound hp hp1 hθ hK (by omega) hlam

/-- Absorption time is nonnegative, so the source fluctuation is never below
`-log scale`, including on paths which never absorb. -/
lemma neg_log_scale_le_switchedRescaledAbsorption {p : I} {lam : ℝ} {m : ℕ}
    (hlam : 0 < lam) (hM : (0 : ℝ) < ((m + 1 : ℕ) : ℝ))
    (z : (ℕ → Window (m + 1) (Fin (m + 1)))) :
    ((-Real.log ((((m + 1 : ℕ) : ℝ)) ^ (p : ℝ)) : ℝ) : WithTop ℝ) ≤
      switchedRescaledAbsorption p lam m z := by
  unfold switchedRescaledAbsorption
  generalize absorptionTime z = T
  induction T using WithTop.recTopCoe with
  | top => exact le_top
  | coe n =>
      change ((-Real.log ((((m + 1 : ℕ) : ℝ)) ^ (p : ℝ)) : ℝ) : WithTop ℝ) ≤
        ((lam * (n : ℝ) / ((m + 1 : ℕ) : ℝ) -
          Real.log ((((m + 1 : ℕ) : ℝ)) ^ (p : ℝ)) : ℝ) : WithTop ℝ)
      rw [WithTop.coe_le_coe]
      have hn : 0 ≤ lam * (n : ℝ) / ((m + 1 : ℕ) : ℝ) :=
        div_nonneg (mul_nonneg hlam.le (Nat.cast_nonneg _)) hM.le
      linarith

lemma switched_leftAbsorption_eq_empty_of_log_lt {p : I} {lam x : ℝ} {m : ℕ}
    (hlam : 0 < lam) (hx : (p : ℝ) * Real.log (((m + 1 : ℕ) : ℝ)) < x) :
    {z : FullPath × (ℕ → Window (m + 1) (Fin (m + 1))) |
      switchedRescaledAbsorption p lam m z.2 ≤ ((-x : ℝ) : WithTop ℝ)} = ∅ := by
  have hM : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
  have hlog : Real.log ((((m + 1 : ℕ) : ℝ)) ^ (p : ℝ)) =
      (p : ℝ) * Real.log (((m + 1 : ℕ) : ℝ)) := Real.log_rpow hM _
  ext z
  simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
  intro hz
  have hlo := neg_log_scale_le_switchedRescaledAbsorption (p := p) hlam hM z.2
  have hle : -Real.log ((((m + 1 : ℕ) : ℝ)) ^ (p : ℝ)) ≤ -x :=
    WithTop.coe_le_coe.mp (hlo.trans hz)
  rw [hlog] at hle
  linarith

/-- **Full left half of R18.**  The range `x > p log (m+1)` is empty by
nonnegativity of absorption time (including the `+infty` case); the remaining
range is the exponential estimate above. -/
theorem exists_uniform_switched_leftAbsorption_exp_bound_all {p : I}
    (hp : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    {θ : ℝ} (hθ : 0 < θ) (hθ1 : θ < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {t lam x : ℝ} {m : ℕ},
      3 ≤ m → 0 < t →
      tiltSum ((p : ℝ) / ((m + 1 : ℕ) : ℝ)) (m + 1) t = 1 →
      0 < lam → (p : ℝ) * (Real.exp lam - 1) = lam →
      0 ≤ x →
      (switchedCouplingMeasure p m).real {z |
        switchedRescaledAbsorption p lam m z.2 ≤ ((-x : ℝ) : WithTop ℝ)} ≤
      C * Real.exp (-θ * x) := by
  obtain ⟨C, hC, hbound⟩ :=
    exists_uniform_switched_leftAbsorption_exp_bound hp hp1 hθ hθ1
  refine ⟨C, hC, ?_⟩
  intro t lam x m hm ht hroot hlam hlamroot hx0
  by_cases hxp : x ≤ (p : ℝ) * Real.log (((m + 1 : ℕ) : ℝ))
  · exact hbound hm ht hroot hlam hlamroot hx0 hxp
  · have hxp' : (p : ℝ) * Real.log (((m + 1 : ℕ) : ℝ)) < x :=
      lt_of_not_ge hxp
    rw [switched_leftAbsorption_eq_empty_of_log_lt hlam hxp']
    simp only [measureReal_empty]
    exact mul_nonneg hC (Real.exp_nonneg _)

end Berw
