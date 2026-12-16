import Berw.Dsharp


/-!
# R10: observation times and their exponential scaling

The observation index is the one in `BERW_absorption.tex`, equation `eq:V`.
`observationTimeReal` keeps the real expression before rounding, while
`observationTime` is its natural floor.  All estimates below concern the
actual finite-memory decay factor `exp (-lambda_m / m)`.
-/

namespace Berw.R10

open Berw

/-- The real number whose floor is the manuscript's `n_m(a,x)`. -/
noncomputable def observationTimeReal (lam : ℝ) (m : ℕ) (a x : ℝ) : ℝ :=
  (m : ℝ) / lam * (Real.log a + x)

/-- The natural-valued observation index `n_m(a,x)`.  On the nonnegative
range used in the paper this is exactly the real floor; `Nat.floor` also gives
the conventional zero value before that range is reached. -/
noncomputable def observationTime (lam : ℝ) (m : ℕ) (a x : ℝ) : ℕ :=
  Nat.floor (observationTimeReal lam m a x)

/-- The additive exponent error caused by the finite tilt and by rounding. -/
noncomputable def exponentError (t lam : ℝ) (m : ℕ) (a x : ℝ) : ℝ :=
  Real.log a + x - t * (observationTime lam m a x : ℝ) / m

lemma observationTimeReal_nonneg {lam a x : ℝ} {m : ℕ}
    (hlam : 0 < lam) (hL : 0 ≤ Real.log a + x) :
    0 ≤ observationTimeReal lam m a x := by
  unfold observationTimeReal
  positivity

lemma observationTime_cast_le {lam a x : ℝ} {m : ℕ}
    (hlam : 0 < lam) (hL : 0 ≤ Real.log a + x) :
    (observationTime lam m a x : ℝ) ≤ observationTimeReal lam m a x := by
  exact Nat.floor_le (observationTimeReal_nonneg hlam hL)

lemma observationTimeReal_sub_one_lt {lam a x : ℝ} {m : ℕ} :
    observationTimeReal lam m a x - 1 < (observationTime lam m a x : ℝ) := by
  exact Nat.sub_one_lt_floor _

/-- The rounded power is exactly the continuous main term times
`exp (exponentError)`. -/
lemma observationTime_pow_eq {t lam a x : ℝ} {m : ℕ}
    (ha : 0 < a) (hm : 0 < m) :
    (Real.exp (-t / (m : ℝ))) ^ (observationTime lam m a x) =
      a⁻¹ * Real.exp (-x) * Real.exp (exponentError t lam m a x) := by
  have hmreal : (0 : ℝ) < m := by exact_mod_cast hm
  have hainv : a⁻¹ = Real.exp (-Real.log a) := by
    rw [Real.exp_neg, Real.exp_log ha]
  rw [← Real.exp_nat_mul, hainv, ← Real.exp_add, ← Real.exp_add]
  congr 1
  unfold exponentError
  ring

/-- The two terms in the exponent-error decomposition are nonnegative, and
floor rounding contributes at most `t/m`. -/
lemma exponentError_nonneg_and_le {t lam a x : ℝ} {m : ℕ}
    (hm : 0 < m) (hlam : 0 < lam) (ht : 0 ≤ t) (htl : t ≤ lam)
    (hL : 0 ≤ Real.log a + x) :
    0 ≤ exponentError t lam m a x ∧
      exponentError t lam m a x ≤
        (1 - t / lam) * (Real.log a + x) + t / m := by
  have hmreal : (0 : ℝ) < m := by exact_mod_cast hm
  let L : ℝ := Real.log a + x
  let q : ℝ := observationTimeReal lam m a x
  let n : ℝ := (observationTime lam m a x : ℝ)
  have hnupper : n ≤ q := observationTime_cast_le hlam hL
  have hnlower : q - 1 < n := observationTimeReal_sub_one_lt
  have htm : 0 ≤ t / (m : ℝ) := div_nonneg ht hmreal.le
  have htmm : t / (m : ℝ) * q = t / lam * L := by
    dsimp [q, observationTimeReal, L]
    field_simp [hlam.ne', hmreal.ne']
  have hupper : t * n / m ≤ t / lam * L := by
    calc
      t * n / m = (t / (m : ℝ)) * n := by ring
      _ ≤ (t / (m : ℝ)) * q := mul_le_mul_of_nonneg_left hnupper htm
      _ = t / lam * L := htmm
  have hlower : t / lam * L - t / m ≤ t * n / m := by
    have hmul := mul_le_mul_of_nonneg_left hnlower.le htm
    calc
      t / lam * L - t / m = (t / (m : ℝ)) * (q - 1) := by
        calc
          t / lam * L - t / m = (t / (m : ℝ)) * q - t / m := by rw [htmm]
          _ = (t / (m : ℝ)) * (q - 1) := by ring
      _ ≤ (t / (m : ℝ)) * n := hmul
      _ = t * n / m := by ring
  have hcoef : 0 ≤ (1 - t / lam) * L := by
    apply mul_nonneg _ hL
    have : t / lam ≤ 1 := (div_le_one hlam).2 htl
    linarith
  have herr : exponentError t lam m a x = L - t * n / m := rfl
  constructor
  · rw [herr]
    have hid : L - t * n / m =
        (1 - t / lam) * L + (t / lam * L - t * n / m) := by ring
    rw [hid]
    exact add_nonneg hcoef (sub_nonneg.mpr hupper)
  · rw [herr]
    nlinarith

/-- The constant multiplying `L = log a + x` in the explicit R10 bound. -/
noncomputable def rtimeSlope (p lam : ℝ) : ℝ := 4 / (p ^ 2 * lam)

lemma rtimeSlope_pos {p lam : ℝ} (hp : 0 < p) (hlam : 0 < lam) :
    0 < rtimeSlope p lam := by
  unfold rtimeSlope
  positivity

/-- Instantiate the exponent bound with the proved finite-tilt root gap. -/
lemma exponentError_le_root_bound {p t lam a x : ℝ} {m : ℕ}
    (hp : 0 < p) (hp1 : p < 1) (hm : 2 ≤ m)
    (ht : 0 < t) (hroot : tiltSum (p / (m : ℝ)) m t = 1)
    (hlam : 0 < lam) (hlamroot : p * (Real.exp lam - 1) = lam)
    (hL : 0 ≤ Real.log a + x) :
    0 ≤ exponentError t lam m a x ∧
      exponentError t lam m a x ≤
        (rtimeSlope p lam * (Real.log a + x) + lam) / m := by
  have hmpos : 0 < m := by omega
  have hmreal : (0 : ℝ) < m := by exact_mod_cast hmpos
  have hgap := finite_tilt_gap_const hp hp1 hlam hlamroot hmpos ht hroot
  have htl : t ≤ lam := by linarith [hgap.1]
  obtain ⟨hδ0, hδ⟩ := exponentError_nonneg_and_le
    hmpos hlam ht.le htl hL
  refine ⟨hδ0, hδ.trans ?_⟩
  have hcoef : ((1 - t / lam) * (Real.log a + x)) ≤
      (4 / (p ^ 2 * (m : ℝ))) * (Real.log a + x) / lam := by
    have hid : 1 - t / lam = (lam - t) / lam := by
      field_simp [hlam.ne']
    rw [hid]
    have hmul := mul_le_mul_of_nonneg_right hgap.2 hL
    have hdiv := div_le_div_of_nonneg_right hmul hlam.le
    simpa only [div_mul_eq_mul_div] using hdiv
  have htm : t / (m : ℝ) ≤ lam / m :=
    div_le_div_of_nonneg_right htl hmreal.le
  calc
    (1 - t / lam) * (Real.log a + x) + t / m ≤
        (4 / (p ^ 2 * (m : ℝ))) * (Real.log a + x) / lam + lam / m :=
      add_le_add hcoef htm
    _ = (rtimeSlope p lam * (Real.log a + x) + lam) / m := by
      unfold rtimeSlope
      field_simp [hp.ne', hlam.ne', hmreal.ne']

/-- A convenient sufficient condition for entering the `n ≥ 2m` domain of
R7.  In particular this applies when `log a + x ≥ 3*lam`. -/
lemma two_mul_le_observationTime {lam a x : ℝ} {m : ℕ}
    (hm : 0 < m) (hlam : 0 < lam)
    (hL : 3 * lam ≤ Real.log a + x) :
    2 * m ≤ observationTime lam m a x := by
  have hmreal : (0 : ℝ) < m := by exact_mod_cast hm
  have hmone : (1 : ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
  have hL0 : 0 ≤ Real.log a + x :=
    (mul_nonneg (by norm_num) hlam.le).trans hL
  have hq : 3 * (m : ℝ) ≤ observationTimeReal lam m a x := by
    have hmul := mul_le_mul_of_nonneg_left hL
      (div_nonneg hmreal.le hlam.le)
    calc
      3 * (m : ℝ) = ((m : ℝ) / lam) * (3 * lam) := by
        field_simp [hlam.ne']
      _ ≤ ((m : ℝ) / lam) * (Real.log a + x) := hmul
      _ = observationTimeReal lam m a x := rfl
  have hn := observationTimeReal_sub_one_lt
    (lam := lam) (m := m) (a := a) (x := x)
  have hnreal : 2 * (m : ℝ) < (observationTime lam m a x : ℝ) := by
    linarith
  have hnat : 2 * m < observationTime lam m a x := by exact_mod_cast hnreal
  omega

/-- Exact relative-error form of `eq:rtime`, with an explicit bound.  Here
`B = (4*(log a+x)/(p^2*lam) + lam)/m`; no smallness cutoff is hidden. -/
theorem exists_observationTime_relative_error {p t lam a x : ℝ} {m : ℕ}
    (hp : 0 < p) (hp1 : p < 1) (hm : 2 ≤ m)
    (ht : 0 < t) (hroot : tiltSum (p / (m : ℝ)) m t = 1)
    (hlam : 0 < lam) (hlamroot : p * (Real.exp lam - 1) = lam)
    (ha : 0 < a) (hL : 0 ≤ Real.log a + x) :
    ∃ e : ℝ,
      (Real.exp (-t / (m : ℝ))) ^ (observationTime lam m a x) =
        a⁻¹ * Real.exp (-x) * (1 + e) ∧
      0 ≤ e ∧
      e ≤ Real.exp ((rtimeSlope p lam * (Real.log a + x) + lam) / m) *
        ((rtimeSlope p lam * (Real.log a + x) + lam) / m) := by
  let δ : ℝ := exponentError t lam m a x
  let B : ℝ := (rtimeSlope p lam * (Real.log a + x) + lam) / m
  obtain ⟨hδ0, hδB⟩ := exponentError_le_root_bound
    hp hp1 hm ht hroot hlam hlamroot hL
  have hB0 : 0 ≤ B := hδ0.trans hδB
  have he0 : 0 ≤ Real.exp δ - 1 := sub_nonneg.mpr (Real.one_le_exp hδ0)
  have hebase : Real.exp δ - 1 ≤ δ * Real.exp δ :=
    exp_sub_one_le_mul_exp δ
  have heB : Real.exp δ - 1 ≤ Real.exp B * B := by
    have hmul : δ * Real.exp δ ≤ B * Real.exp B :=
      mul_le_mul hδB (Real.exp_le_exp.mpr hδB) (Real.exp_pos _).le hB0
    exact hebase.trans (hmul.trans_eq (mul_comm _ _))
  refine ⟨Real.exp δ - 1, ?_, he0, ?_⟩
  · rw [observationTime_pow_eq ha (by omega : 0 < m)]
    dsimp [δ]
    ring
  · exact heB

/-- Once the explicit relative-error bound is at most one, `eq:rtime` has
the linear big-O form used in the manuscript. -/
theorem exists_observationTime_relative_error_of_le_one {p t lam a x : ℝ} {m : ℕ}
    (hp : 0 < p) (hp1 : p < 1) (hm : 2 ≤ m)
    (ht : 0 < t) (hroot : tiltSum (p / (m : ℝ)) m t = 1)
    (hlam : 0 < lam) (hlamroot : p * (Real.exp lam - 1) = lam)
    (ha : 0 < a) (hL : 0 ≤ Real.log a + x)
    (hB : (rtimeSlope p lam * (Real.log a + x) + lam) / m ≤ 1) :
    ∃ e : ℝ,
      (Real.exp (-t / (m : ℝ))) ^ (observationTime lam m a x) =
        a⁻¹ * Real.exp (-x) * (1 + e) ∧
      |e| ≤ Real.exp 1 *
        ((rtimeSlope p lam * (Real.log a + x) + lam) / m) := by
  obtain ⟨e, heq, he0, he⟩ := exists_observationTime_relative_error
    hp hp1 hm ht hroot hlam hlamroot ha hL
  have hB0 : 0 ≤ (rtimeSlope p lam * (Real.log a + x) + lam) / m := by
    obtain ⟨hδ0, hδ⟩ := exponentError_le_root_bound
      hp hp1 hm ht hroot hlam hlamroot hL
    exact hδ0.trans hδ
  refine ⟨e, heq, ?_⟩
  rw [abs_of_nonneg he0]
  calc
    e ≤ Real.exp ((rtimeSlope p lam * (Real.log a + x) + lam) / m) *
        ((rtimeSlope p lam * (Real.log a + x) + lam) / m) := he
    _ ≤ Real.exp 1 * ((rtimeSlope p lam * (Real.log a + x) + lam) / m) :=
      mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hB) hB0

/-- On `|x| ≤ R`, once `R ≤ log a` and `lam ≤ C*log a`, the
R10 error has exactly the advertised `O(log a / m)` shape. -/
lemma rtime_bound_le_log {p lam a x R : ℝ} {m : ℕ}
    (hp : 0 < p) (hlam : 0 < lam) (hR : 0 ≤ R)
    (hx : |x| ≤ R) (hRa : R ≤ Real.log a)
    (hlamlog : lam ≤ rtimeSlope p lam * Real.log a) :
    (rtimeSlope p lam * (Real.log a + x) + lam) / m ≤
      3 * rtimeSlope p lam * Real.log a / m := by
  have hxu : x ≤ R := (abs_le.mp hx).2
  have hlog0 : 0 ≤ Real.log a := hR.trans hRa
  have hLle : Real.log a + x ≤ 2 * Real.log a := by linarith
  have hC0 : 0 ≤ rtimeSlope p lam := (rtimeSlope_pos hp hlam).le
  have hmul := mul_le_mul_of_nonneg_left hLle hC0
  have hnum : rtimeSlope p lam * (Real.log a + x) + lam ≤
      3 * rtimeSlope p lam * Real.log a := by
    nlinarith
  exact div_le_div_of_nonneg_right hnum (Nat.cast_nonneg m)

/-- The uniform `O((log a)/m)` version of `eq:rtime`.  The explicit
threshold conditions are precisely those later discharged by choosing
`a₀` large for fixed `p,R`. -/
theorem exists_observationTime_relative_error_log {p t lam a x R : ℝ} {m : ℕ}
    (hp : 0 < p) (hp1 : p < 1) (hm : 2 ≤ m)
    (ht : 0 < t) (hroot : tiltSum (p / (m : ℝ)) m t = 1)
    (hlam : 0 < lam) (hlamroot : p * (Real.exp lam - 1) = lam)
    (ha : 0 < a) (hL : 0 ≤ Real.log a + x)
    (hR : 0 ≤ R) (hx : |x| ≤ R) (hRa : R ≤ Real.log a)
    (hlamlog : lam ≤ rtimeSlope p lam * Real.log a)
    (hsmall : 3 * rtimeSlope p lam * Real.log a / m ≤ 1) :
    ∃ e : ℝ,
      (Real.exp (-t / (m : ℝ))) ^ (observationTime lam m a x) =
        a⁻¹ * Real.exp (-x) * (1 + e) ∧
      |e| ≤ 3 * Real.exp 1 * rtimeSlope p lam * Real.log a / m := by
  have hbound := rtime_bound_le_log
    (m := m) (x := x) hp hlam hR hx hRa hlamlog
  have hB := hbound.trans hsmall
  obtain ⟨e, heq, he⟩ := exists_observationTime_relative_error_of_le_one
    hp hp1 hm ht hroot hlam hlamroot ha hL hB
  refine ⟨e, heq, he.trans ?_⟩
  have hmul := mul_le_mul_of_nonneg_left hbound (Real.exp_pos 1).le
  calc
    Real.exp 1 * ((rtimeSlope p lam * (Real.log a + x) + lam) / m) ≤
        Real.exp 1 * (3 * rtimeSlope p lam * Real.log a / m) := hmul
    _ = 3 * Real.exp 1 * rtimeSlope p lam * Real.log a / m := by ring

/-- Per-label R10 assembly: the sharp family-PGF formula and `eq:rtime`
combine into an exact `1+eta` identity, with the product-of-errors bound
retained explicitly. -/
theorem one_sub_Phi_observationTime_Dsharp {p t lam z a x : ℝ} {m j : ℕ}
    (hp : 0 < p) (hp1 : p < 1) (hm : 2 ≤ m)
    (ht : 0 < t) (hroot : tiltSum (p / (m : ℝ)) m t = 1)
    (hlam : 0 < lam) (hlamroot : p * (Real.exp lam - 1) = lam)
    (hj : 1 ≤ j) (hjm : j ≤ m) (hz0 : 0 ≤ z) (hz1 : z ≤ 1)
    (ha : 0 < a) (hL : 0 ≤ Real.log a + x)
    (hn : 2 * m ≤ observationTime lam m a x)
    (hB : (rtimeSlope p lam * (Real.log a + x) + lam) / m ≤ 1) :
    ∃ eta : ℝ,
      1 - Phi (p / (m : ℝ)) m (observationTime lam m a x) j z =
        kappa p lam * weight p lam ((j : ℝ) / m) * a⁻¹ * Real.exp (-x) *
          (1 - geometricPGF p z) * (1 + eta) ∧
      |eta| ≤
        DsharpConst p * ((m : ℝ)⁻¹ +
            Real.exp (-DsharpRate p *
              ((observationTime lam m a x : ℝ) / m))) +
        Real.exp 1 * ((rtimeSlope p lam * (Real.log a + x) + lam) / m) +
        (DsharpConst p * ((m : ℝ)⁻¹ +
            Real.exp (-DsharpRate p *
              ((observationTime lam m a x : ℝ) / m)))) *
          (Real.exp 1 * ((rtimeSlope p lam * (Real.log a + x) + lam) / m)) := by
  obtain ⟨eD, hD, hDerr⟩ := one_sub_Phi_Dsharp
    hp hp1 hm ht hroot hlam hlamroot hj hjm hn hz0 hz1
  obtain ⟨eT, hT, hTerr⟩ := exists_observationTime_relative_error_of_le_one
    hp hp1 hm ht hroot hlam hlamroot ha hL hB
  let KD : ℝ := DsharpConst p * ((m : ℝ)⁻¹ +
    Real.exp (-DsharpRate p * ((observationTime lam m a x : ℝ) / m)))
  let KT : ℝ := Real.exp 1 *
    ((rtimeSlope p lam * (Real.log a + x) + lam) / m)
  have hKD0 : 0 ≤ KD := (abs_nonneg eD).trans hDerr
  have hKT0 : 0 ≤ KT := (abs_nonneg eT).trans hTerr
  have h1e : |1 + eT| ≤ 1 + |eT| := by
    simpa only [abs_one] using abs_add_le (1 : ℝ) eT
  refine ⟨eD + eT + eD * eT, ?_, ?_⟩
  · rw [hD, hT]
    ring
  · have hid : eD + eT + eD * eT = eD * (1 + eT) + eT := by ring
    rw [hid]
    calc
      |eD * (1 + eT) + eT| ≤ |eD * (1 + eT)| + |eT| := abs_add_le _ _
      _ = |eD| * |1 + eT| + |eT| := by rw [abs_mul]
      _ ≤ |eD| * (1 + |eT|) + |eT| :=
        add_le_add (mul_le_mul_of_nonneg_left h1e (abs_nonneg eD)) le_rfl
      _ ≤ KD * (1 + KT) + KT := by
        apply add_le_add _ hTerr
        exact mul_le_mul hDerr (add_le_add le_rfl hTerr)
          (by positivity) hKD0
      _ = KD + KT + KD * KT := by ring

/-- The power exponent for the R7 exponential error at an observation time. -/
noncomputable def observationDecayRate (p lam : ℝ) : ℝ :=
  min 1 (DsharpRate p / lam)

lemma observationDecayRate_pos {p lam : ℝ}
    (hp : 0 < p) (hp1 : p < 1) (hlam : 0 < lam) :
    0 < observationDecayRate p lam := by
  unfold observationDecayRate
  exact lt_min (by norm_num) (div_pos (DsharpRate_pos hp hp1) hlam)

lemma observationDecayRate_le_one (p lam : ℝ) :
    observationDecayRate p lam ≤ 1 := min_le_left _ _

/-- The constant multiplying `a^(-observationDecayRate)`. -/
noncomputable def observationDecayConst (p lam R : ℝ) : ℝ :=
  Real.exp (DsharpRate p / 2 + (DsharpRate p / lam) * R)

/-- Convert the R7 exponential-in-time error to a genuine power of `a`.
Only flooring, `m ≥ 2`, `a ≥ 1`, and `|x| ≤ R` are used. -/
theorem Dsharp_exp_at_observationTime_le {p lam a x R : ℝ} {m : ℕ}
    (hp : 0 < p) (hp1 : p < 1) (hm : 2 ≤ m) (hlam : 0 < lam)
    (ha : 0 < a) (ha1 : 1 ≤ a) (hx : |x| ≤ R) :
    Real.exp (-DsharpRate p *
        ((observationTime lam m a x : ℝ) / m)) ≤
      observationDecayConst p lam R * a ^ (-observationDecayRate p lam) := by
  have hmpos : 0 < m := by omega
  have hmreal : (0 : ℝ) < m := by exact_mod_cast hmpos
  have hm2real : (2 : ℝ) ≤ m := by exact_mod_cast hm
  let ρ : ℝ := DsharpRate p
  let q : ℝ := ρ / lam
  let c : ℝ := observationDecayRate p lam
  have hρ : 0 < ρ := DsharpRate_pos hp hp1
  have hq : 0 < q := div_pos hρ hlam
  have hqc : c ≤ q := min_le_right _ _
  have hn := observationTimeReal_sub_one_lt
    (lam := lam) (m := m) (a := a) (x := x)
  have htime : (Real.log a + x) / lam - 1 / m ≤
      (observationTime lam m a x : ℝ) / m := by
    have hdiv := div_le_div_of_nonneg_right hn.le hmreal.le
    calc
      (Real.log a + x) / lam - 1 / m =
          (observationTimeReal lam m a x - 1) / m := by
        unfold observationTimeReal
        field_simp [hlam.ne', hmreal.ne']
      _ ≤ (observationTime lam m a x : ℝ) / m := hdiv
  have hfirst :
      Real.exp (-ρ * ((observationTime lam m a x : ℝ) / m)) ≤
        Real.exp (ρ / m) * a ^ (-q) * Real.exp (-q * x) := by
    calc
      Real.exp (-ρ * ((observationTime lam m a x : ℝ) / m)) ≤
          Real.exp (-ρ * ((Real.log a + x) / lam - 1 / m)) := by
        apply Real.exp_le_exp.mpr
        exact mul_le_mul_of_nonpos_left htime (neg_nonpos.mpr hρ.le)
      _ = Real.exp (ρ / m) * a ^ (-q) * Real.exp (-q * x) := by
        rw [Real.rpow_def_of_pos ha, ← Real.exp_add, ← Real.exp_add]
        congr 1
        dsimp [q]
        field_simp [hlam.ne', hmreal.ne']
        ring
  have hpow : a ^ (-q) ≤ a ^ (-c) := by
    rw [Real.rpow_def_of_pos ha, Real.rpow_def_of_pos ha]
    apply Real.exp_le_exp.mpr
    have hlog := Real.log_nonneg ha1
    have hmul := mul_le_mul_of_nonneg_right hqc hlog
    nlinarith
  have hxexp : Real.exp (-q * x) ≤ Real.exp (q * R) := by
    apply Real.exp_le_exp.mpr
    have hxlow : -R ≤ x := (abs_le.mp hx).1
    have hmul := mul_le_mul_of_nonneg_left hxlow hq.le
    nlinarith
  have hmexp : Real.exp (ρ / m) ≤ Real.exp (ρ / 2) := by
    apply Real.exp_le_exp.mpr
    exact div_le_div_of_nonneg_left hρ.le (by norm_num) hm2real
  have hfac : Real.exp (ρ / m) * a ^ (-q) ≤
      Real.exp (ρ / 2) * a ^ (-c) := by
    exact mul_le_mul hmexp hpow (Real.rpow_nonneg ha.le _) (Real.exp_pos _).le
  change Real.exp (-ρ * ((observationTime lam m a x : ℝ) / m)) ≤ _
  calc
    Real.exp (-ρ * ((observationTime lam m a x : ℝ) / m)) ≤
        Real.exp (ρ / m) * a ^ (-q) * Real.exp (-q * x) := hfirst
    _ ≤ Real.exp (ρ / 2) * a ^ (-c) * Real.exp (q * R) := by
      exact mul_le_mul hfac hxexp (Real.exp_pos _).le (by positivity)
    _ = observationDecayConst p lam R * a ^ (-observationDecayRate p lam) := by
      unfold observationDecayConst
      dsimp [c, q, ρ]
      rw [Real.exp_add]
      ring

/-- Coefficient of `a^(-observationDecayRate)` in the per-label R10 error. -/
noncomputable def observationPGFDecayCoeff (p lam R : ℝ) : ℝ :=
  DsharpConst p * observationDecayConst p lam R

/-- Coefficient of `log a / m` in the per-label R10 error. -/
noncomputable def observationPGFLogCoeff (p lam R : ℝ) : ℝ :=
  DsharpConst p + 3 * Real.exp 1 * rtimeSlope p lam +
    DsharpConst p * (1 / (3 * rtimeSlope p lam) + observationDecayConst p lam R) *
      (3 * Real.exp 1 * rtimeSlope p lam)

/-- Source-form per-label R10 asymptotic.  All threshold conditions are
elementary inequalities in `a,m,p,lam,R`; in particular `L ≥ 3*lam` proves
the required `n ≥ 2*m` internally. -/
theorem one_sub_Phi_observationTime_error {p t lam z a x R : ℝ} {m j : ℕ}
    (hp : 0 < p) (hp1 : p < 1) (hm : 2 ≤ m)
    (ht : 0 < t) (hroot : tiltSum (p / (m : ℝ)) m t = 1)
    (hlam : 0 < lam) (hlamroot : p * (Real.exp lam - 1) = lam)
    (hj : 1 ≤ j) (hjm : j ≤ m) (hz0 : 0 ≤ z) (hz1 : z ≤ 1)
    (ha : 0 < a) (ha1 : 1 ≤ a)
    (hLtime : 3 * lam ≤ Real.log a + x)
    (hR : 0 ≤ R) (hx : |x| ≤ R) (hRa : R ≤ Real.log a)
    (hlamlog : lam ≤ rtimeSlope p lam * Real.log a)
    (hsmall : 3 * rtimeSlope p lam * Real.log a / m ≤ 1)
    (hlog1 : 1 ≤ Real.log a) :
    ∃ eta : ℝ,
      1 - Phi (p / (m : ℝ)) m (observationTime lam m a x) j z =
        kappa p lam * weight p lam ((j : ℝ) / m) * a⁻¹ * Real.exp (-x) *
          (1 - geometricPGF p z) * (1 + eta) ∧
      |eta| ≤ observationPGFDecayCoeff p lam R *
          a ^ (-observationDecayRate p lam) +
        observationPGFLogCoeff p lam R * (Real.log a / m) := by
  have hmpos : 0 < m := by omega
  have hmreal : (0 : ℝ) < m := by exact_mod_cast hmpos
  have hm2real : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hL : 0 ≤ Real.log a + x :=
    (mul_nonneg (by norm_num) hlam.le).trans hLtime
  have hn : 2 * m ≤ observationTime lam m a x :=
    two_mul_le_observationTime hmpos hlam hLtime
  have htimeBound := rtime_bound_le_log
    (m := m) (a := a) (x := x) (R := R) hp hlam hR hx hRa hlamlog
  have hB := htimeBound.trans hsmall
  obtain ⟨eta, heta, herr⟩ := one_sub_Phi_observationTime_Dsharp
    hp hp1 hm ht hroot hlam hlamroot hj hjm hz0 hz1 ha hL hn hB
  let K : ℝ := DsharpConst p
  let C : ℝ := observationDecayConst p lam R
  let S : ℝ := rtimeSlope p lam
  let T : ℝ := 3 * Real.exp 1 * S
  let L : ℝ := Real.log a
  let P : ℝ := a ^ (-observationDecayRate p lam)
  let E : ℝ := Real.exp (-DsharpRate p *
    ((observationTime lam m a x : ℝ) / m))
  let KD : ℝ := K * ((m : ℝ)⁻¹ + E)
  let KT : ℝ := Real.exp 1 * ((S * (L + x) + lam) / m)
  change |eta| ≤ KD + KT + KD * KT at herr
  have hK0 : 0 ≤ K := (DsharpConst_pos hp hp1).le
  have hC0 : 0 ≤ C := by dsimp [C, observationDecayConst]; positivity
  have hS0 : 0 ≤ S := (rtimeSlope_pos hp hlam).le
  have hT0 : 0 ≤ T := by dsimp [T]; positivity
  have hP0 : 0 ≤ P := Real.rpow_nonneg ha.le _
  have hc0 : 0 ≤ observationDecayRate p lam :=
    (observationDecayRate_pos hp hp1 hlam).le
  have hP1 : P ≤ 1 := by
    dsimp [P]
    rw [Real.rpow_def_of_pos ha]
    apply Real.exp_le_one_iff.mpr
    exact mul_nonpos_of_nonneg_of_nonpos (Real.log_nonneg ha1)
      (neg_nonpos.mpr hc0)
  have hE : E ≤ C * P := Dsharp_exp_at_observationTime_le
    hp hp1 hm hlam ha ha1 hx
  have hinvm_log : (m : ℝ)⁻¹ ≤ L / m := by
    rw [inv_eq_one_div]
    exact div_le_div_of_nonneg_right hlog1 hmreal.le
  have hKD : KD ≤ K * (L / m + C * P) := by
    dsimp [KD]
    exact mul_le_mul_of_nonneg_left (add_le_add hinvm_log hE) hK0
  have hSpos : 0 < S := rtimeSlope_pos hp hlam
  have hLm : L / m ≤ 1 / (3 * S) := by
    change 3 * S * L / (m : ℝ) ≤ 1 at hsmall
    have hsmallreal : 3 * S * L ≤ (m : ℝ) := by
      have hh := (div_le_iff₀ hmreal).mp hsmall
      nlinarith
    apply (div_le_iff₀ hmreal).2
    have hh : L * (3 * S) ≤ (m : ℝ) := by nlinarith [hsmallreal]
    have hl : L ≤ (m : ℝ) / (3 * S) :=
      (le_div_iff₀ (mul_pos (by norm_num) hSpos)).2 (by nlinarith [hh])
    calc
      L ≤ (m : ℝ) / (3 * S) := hl
      _ = (1 / (3 * S)) * m := by ring
  have hKD1 : KD ≤ K * (1 / (3 * S) + C) := by
    calc
      KD ≤ K * (L / m + C * P) := hKD
      _ ≤ K * (1 / (3 * S) + C) := by
        apply mul_le_mul_of_nonneg_left _ hK0
        have hCP : C * P ≤ C := by
          simpa only [mul_one] using mul_le_mul_of_nonneg_left hP1 hC0
        linarith
  have hKT : KT ≤ T * (L / m) := by
    have hmul := mul_le_mul_of_nonneg_left htimeBound (Real.exp_pos 1).le
    dsimp [KT, T, S, L]
    calc
      Real.exp 1 * ((rtimeSlope p lam * (Real.log a + x) + lam) / m) ≤
          Real.exp 1 * (3 * rtimeSlope p lam * Real.log a / m) := hmul
      _ = 3 * Real.exp 1 * rtimeSlope p lam * (Real.log a / m) := by ring
  have hKT0 : 0 ≤ KT := by
    dsimp [KT, S, L]
    positivity
  have hprod : KD * KT ≤ (K * (1 / (3 * S) + C)) * (T * (L / m)) :=
    mul_le_mul hKD1 hKT hKT0 (by positivity)
  refine ⟨eta, heta, herr.trans ?_⟩
  change KD + KT + KD * KT ≤
    K * C * P + (K + T + K * (1 / (3 * S) + C) * T) * (L / m)
  calc
    KD + KT + KD * KT ≤ K * (L / m + C * P) + T * (L / m) +
        (K * (1 / (3 * S) + C)) * (T * (L / m)) :=
      add_le_add (add_le_add hKD hKT) hprod
    _ = K * C * P + (K + T + K * (1 / (3 * S) + C) * T) * (L / m) := by ring

end Berw.R10


/- ===== Source module: R10Product.lean ===== -/


/-!
# R10: finite products and exponentials

The logarithmic defect `0 ≤ -log(1-d)-d ≤ 2*d^2` for `0≤d≤1/2`
turns a finite product into an exponential with quadratic error.  This is the
product step of Proposition 4.3, separated from the actual trajectory's
dependence error.
-/

namespace Berw.R10

open Berw
open scoped BigOperators

/-- Sharp elementary logarithmic defect on `[0,1/2]`. -/
lemma log_one_sub_error_bounds {d : ℝ} (_hd0 : 0 ≤ d) (hd : d ≤ 1 / 2) :
    0 ≤ -Real.log (1 - d) - d ∧
      -Real.log (1 - d) - d ≤ 2 * d ^ 2 := by
  have hpos : 0 < 1 - d := by linarith
  have hup := Real.log_le_sub_one_of_pos hpos
  have hlow := Real.one_sub_inv_le_log_of_pos hpos
  constructor
  · linarith
  · have hid : (1 - d)⁻¹ - 1 - d = d ^ 2 / (1 - d) := by
      field_simp [hpos.ne']
      ring
    have hratio : (1 - d)⁻¹ - 1 - d ≤ 2 * d ^ 2 := by
      rw [hid]
      apply (div_le_iff₀ hpos).2
      nlinarith [sq_nonneg d]
    linarith

/-- A finite product of `1-d_i` differs from the exponential of `-∑d_i` by
at most twice the sum of squares.  No nonemptiness or total-smallness
hypothesis is needed. -/
theorem abs_prod_one_sub_exp_neg_sum_le {ι : Type*} (s : Finset ι) (d : ι → ℝ)
    (hd0 : ∀ i ∈ s, 0 ≤ d i) (hd : ∀ i ∈ s, d i ≤ 1 / 2) :
    |∏ i ∈ s, (1 - d i) - Real.exp (-∑ i ∈ s, d i)| ≤
      2 * ∑ i ∈ s, d i ^ 2 := by
  let D : ℝ := ∑ i ∈ s, d i
  let Q : ℝ := ∑ i ∈ s, d i ^ 2
  let E : ℝ := ∑ i ∈ s, (-Real.log (1 - d i) - d i)
  have hD0 : 0 ≤ D := Finset.sum_nonneg hd0
  have hE0 : 0 ≤ E := by
    apply Finset.sum_nonneg
    intro i hi
    exact (log_one_sub_error_bounds (hd0 i hi) (hd i hi)).1
  have hEQ : E ≤ 2 * Q := by
    have hsum := Finset.sum_le_sum (fun i hi =>
      (log_one_sub_error_bounds (hd0 i hi) (hd i hi)).2)
    dsimp [E, Q]
    rw [Finset.mul_sum]
    exact hsum
  have hpos : ∀ i ∈ s, 0 < 1 - d i := by
    intro i hi
    have := hd i hi
    linarith
  have hprod0 : 0 < ∏ i ∈ s, (1 - d i) :=
    Finset.prod_pos hpos
  have hprodexp : ∏ i ∈ s, (1 - d i) = Real.exp (-D - E) := by
    calc
      ∏ i ∈ s, (1 - d i) = Real.exp (Real.log (∏ i ∈ s, (1 - d i))) :=
        (Real.exp_log hprod0).symm
      _ = Real.exp (-D - E) := by
        congr 1
        rw [Real.log_prod (fun i hi => (hpos i hi).ne')]
        dsimp [D, E]
        simp only [Finset.sum_sub_distrib, Finset.sum_neg_distrib]
        ring
  have hle : ∏ i ∈ s, (1 - d i) ≤ Real.exp (-D) := by
    rw [hprodexp]
    apply Real.exp_le_exp.mpr
    linarith
  have hdiff : Real.exp (-D) - ∏ i ∈ s, (1 - d i) =
      Real.exp (-D) * (1 - Real.exp (-E)) := by
    rw [hprodexp, show -D - E = -D + (-E) by ring, Real.exp_add]
    ring
  have hneg0 : 0 ≤ 1 - Real.exp (-E) := by
    have hh : Real.exp (-E) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hE0)
    linarith
  have hneg_le : 1 - Real.exp (-E) ≤ E := by
    have hh := Real.add_one_le_exp (-E)
    linarith
  have hexpD : Real.exp (-D) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hD0)
  change |∏ i ∈ s, (1 - d i) - Real.exp (-D)| ≤ 2 * Q
  rw [abs_of_nonpos (sub_nonpos.mpr hle), neg_sub, hdiff]
  calc
    Real.exp (-D) * (1 - Real.exp (-E)) ≤ 1 * E :=
      mul_le_mul hexpD hneg_le hneg0 (by norm_num)
    _ = E := one_mul E
    _ ≤ 2 * Q := hEQ

/-- Product assembly for defects with a common relative-error scale.
The hypotheses on `A` are deterministic and are later discharged by the
per-label R10 theorem and the positional weights. -/
theorem abs_prod_one_sub_relative_exp_neg_sum_le {ι : Type*}
    (s : Finset ι) (A eta : ι → ℝ) (ε Amax Asum : ℝ)
    (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 2)
    (hA0 : ∀ i ∈ s, 0 ≤ A i) (hAmax0 : 0 ≤ Amax)
    (hAmax : ∀ i ∈ s, A i ≤ Amax) (hAmax3 : Amax ≤ 1 / 3)
    (hAsum : ∑ i ∈ s, A i ≤ Asum)
    (heta : ∀ i ∈ s, |eta i| ≤ ε) :
    |∏ i ∈ s, (1 - A i * (1 + eta i)) - Real.exp (-∑ i ∈ s, A i)| ≤
      ε * Asum + (9 / 2) * Amax * Asum := by
  let d : ι → ℝ := fun i => A i * (1 + eta i)
  have hAsum0 : 0 ≤ Asum := (Finset.sum_nonneg hA0).trans hAsum
  have heta_lower (i : ι) (hi : i ∈ s) : 1 / 2 ≤ 1 + eta i := by
    have hlo : -ε ≤ eta i := (abs_le.mp (heta i hi)).1
    linarith
  have heta_upper (i : ι) (hi : i ∈ s) : 1 + eta i ≤ 3 / 2 := by
    have hup : eta i ≤ ε := (abs_le.mp (heta i hi)).2
    linarith
  have hd0 : ∀ i ∈ s, 0 ≤ d i := by
    intro i hi
    exact mul_nonneg (hA0 i hi) (by linarith [heta_lower i hi])
  have hdA : ∀ i ∈ s, d i ≤ (3 / 2) * A i := by
    intro i hi
    dsimp [d]
    nlinarith [mul_nonneg (hA0 i hi)
      (sub_nonneg.mpr (heta_upper i hi))]
  have hd : ∀ i ∈ s, d i ≤ 1 / 2 := by
    intro i hi
    have hleft := hdA i hi
    have hright : A i ≤ Amax := hAmax i hi
    have hA0i := hA0 i hi
    have hmul : (3 / 2) * A i ≤ (3 / 2) * Amax := by nlinarith
    linarith
  have hprod := abs_prod_one_sub_exp_neg_sum_le s d hd0 hd
  have hsq_point : ∀ i ∈ s, d i ^ 2 ≤ (9 / 4) * Amax * A i := by
    intro i hi
    have hdAi := hdA i hi
    have hsquare : d i ^ 2 ≤ ((3 / 2) * A i) ^ 2 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hdAi)
        (add_nonneg (hd0 i hi)
          (mul_nonneg (by norm_num) (hA0 i hi) : 0 ≤ (3 / 2) * A i))]
    have hAA : A i ^ 2 ≤ Amax * A i := by
      nlinarith [mul_nonneg (sub_nonneg.mpr (hAmax i hi)) (hA0 i hi)]
    nlinarith
  have hQ : (∑ i ∈ s, d i ^ 2) ≤ (9 / 4) * Amax * Asum := by
    calc
      (∑ i ∈ s, d i ^ 2) ≤ ∑ i ∈ s, ((9 / 4) * Amax * A i) :=
        Finset.sum_le_sum hsq_point
      _ = (9 / 4) * Amax * ∑ i ∈ s, A i := by rw [Finset.mul_sum]
      _ ≤ (9 / 4) * Amax * Asum :=
        mul_le_mul_of_nonneg_left hAsum (by positivity)
  have habs_sum : |(∑ i ∈ s, d i) - ∑ i ∈ s, A i| ≤ ε * Asum := by
    have hpoint : ∀ i ∈ s, |d i - A i| ≤ ε * A i := by
      intro i hi
      have hid : d i - A i = A i * eta i := by dsimp [d]; ring
      rw [hid, abs_mul, abs_of_nonneg (hA0 i hi)]
      nlinarith [mul_le_mul_of_nonneg_left (heta i hi) (hA0 i hi)]
    calc
      |(∑ i ∈ s, d i) - ∑ i ∈ s, A i| = |∑ i ∈ s, (d i - A i)| := by
        rw [Finset.sum_sub_distrib]
      _ ≤ ∑ i ∈ s, |d i - A i| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i ∈ s, ε * A i := Finset.sum_le_sum hpoint
      _ = ε * ∑ i ∈ s, A i := by rw [Finset.mul_sum]
      _ ≤ ε * Asum := mul_le_mul_of_nonneg_left hAsum hε0
  have hD0 : 0 ≤ ∑ i ∈ s, d i := Finset.sum_nonneg hd0
  have hA_sum0 : 0 ≤ ∑ i ∈ s, A i := Finset.sum_nonneg hA0
  have hExp : |Real.exp (-∑ i ∈ s, d i) - Real.exp (-∑ i ∈ s, A i)| ≤
      ε * Asum := by
    have hbase := abs_exp_sub_exp_le
      (a := -∑ i ∈ s, d i) (b := -∑ i ∈ s, A i) (M := 0)
      (by simpa only [neg_nonpos] using neg_nonpos.mpr hD0)
      (by simpa only [neg_nonpos] using neg_nonpos.mpr hA_sum0)
    have hab : |(-∑ i ∈ s, d i) - (-∑ i ∈ s, A i)| ≤ ε * Asum := by
      have hid : (-∑ i ∈ s, d i) - (-∑ i ∈ s, A i) =
          -((∑ i ∈ s, d i) - ∑ i ∈ s, A i) := by ring
      rw [hid, abs_neg]
      exact habs_sum
    rw [Real.exp_zero, one_mul] at hbase
    exact hbase.trans hab
  change |∏ i ∈ s, (1 - d i) - Real.exp (-∑ i ∈ s, A i)| ≤ _
  calc
    |∏ i ∈ s, (1 - d i) - Real.exp (-∑ i ∈ s, A i)| =
        |(∏ i ∈ s, (1 - d i) - Real.exp (-∑ i ∈ s, d i)) +
          (Real.exp (-∑ i ∈ s, d i) - Real.exp (-∑ i ∈ s, A i))| := by
      congr 1
      ring
    _ ≤ |∏ i ∈ s, (1 - d i) - Real.exp (-∑ i ∈ s, d i)| +
          |Real.exp (-∑ i ∈ s, d i) - Real.exp (-∑ i ∈ s, A i)| :=
      abs_add_le _ _
    _ ≤ (2 * ∑ i ∈ s, d i ^ 2) + ε * Asum := add_le_add hprod hExp
    _ ≤ (2 * ((9 / 4) * Amax * Asum)) + ε * Asum :=
      add_le_add (mul_le_mul_of_nonneg_left hQ (by norm_num)) le_rfl
    _ = ε * Asum + (9 / 2) * Amax * Asum := by ring

end Berw.R10


/- ===== Source module: R10ActualProduct.lean ===== -/


/-!
# R10: independent-family product at actual observation times

This module proves the independent-product half of Proposition 4.3.  It does
not identify that product with the expectation on the dependent BERW
trajectory: that comparison is R8 and is deliberately outside this file.
-/

namespace Berw.R10

open Berw
open scoped BigOperators

lemma one_sub_geometricPGF_eq {p z : ℝ}
    (hp : 0 < p) (hp1 : p < 1) (_hz0 : 0 ≤ z) (hz1 : z ≤ 1) :
    1 - geometricPGF p z = (1 - z) / (1 - p * z) := by
  have hpz : 0 < 1 - p * z := by
    have hpzle : p * z ≤ p := by
      calc p * z ≤ p * 1 := mul_le_mul_of_nonneg_left hz1 hp.le
           _ = p := mul_one p
    linarith
  unfold geometricPGF
  field_simp [hpz.ne']
  ring

lemma one_sub_geometricPGF_mem_Icc {p z : ℝ}
    (hp : 0 < p) (hp1 : p < 1) (hz0 : 0 ≤ z) (hz1 : z ≤ 1) :
    1 - geometricPGF p z ∈ Set.Icc (0 : ℝ) 1 := by
  rw [one_sub_geometricPGF_eq hp hp1 hz0 hz1]
  have hpz : 0 < 1 - p * z := by
    have hpzle : p * z ≤ p := by
      calc p * z ≤ p * 1 := mul_le_mul_of_nonneg_left hz1 hp.le
           _ = p := mul_one p
    linarith
  constructor
  · exact div_nonneg (sub_nonneg.mpr hz1) hpz.le
  · apply (div_le_one hpz).2
    nlinarith [mul_nonneg hp.le hz0]

lemma kappa_pos_of_root {p lam : ℝ}
    (hp : 0 < p) (hp1 : p < 1) (hlam : 0 < lam) : 0 < kappa p lam := by
  have hμ : 0 < mu p lam :=
    lt_of_lt_of_le (div_pos hp (by norm_num)) (half_p_le_mu hp.le hlam.le)
  unfold kappa
  exact div_pos (sub_pos.mpr hp1) (mul_pos hp hμ)

lemma weight_le_one_of_root {p lam s : ℝ}
    (hp : 0 < p) (hlam : 0 < lam)
    (hroot : p * (Real.exp lam - 1) = lam)
    (_hs0 : 0 ≤ s) (hs1 : s ≤ 1) : weight p lam s ≤ 1 := by
  have hw : weight p lam s ≤ weight p lam 1 := by
    rw [weight_eq_closed_form hlam.ne', weight_eq_closed_form hlam.ne']
    apply div_le_div_of_nonneg_right _ hlam.le
    apply mul_le_mul_of_nonneg_left _ hp.le
    have he : Real.exp (lam * s) ≤ Real.exp (lam * 1) := by
      apply Real.exp_le_exp.mpr
      exact mul_le_mul_of_nonneg_left hs1 hlam.le
    linarith
  simpa only [weight_one hlam.ne' hroot] using hw

/-- The main defect for one labelled family, before its relative error. -/
noncomputable def observationMainDefect (p lam a x z : ℝ) (m j : ℕ) : ℝ :=
  kappa p lam * weight p lam ((j : ℝ) / m) * a⁻¹ * Real.exp (-x) *
    (1 - geometricPGF p z)

/-- The uniform coefficient in `max_i A_i ≤ C/a` and `∑A_i ≤ C*M`. -/
noncomputable def observationMainConst (p lam R : ℝ) : ℝ :=
  kappa p lam * Real.exp R

lemma observationMainConst_pos {p lam R : ℝ}
    (hp : 0 < p) (hp1 : p < 1) (hlam : 0 < lam) :
    0 < observationMainConst p lam R := by
  unfold observationMainConst
  exact mul_pos (kappa_pos_of_root hp hp1 hlam) (Real.exp_pos R)

lemma observationMainDefect_nonneg {p lam a x z : ℝ} {m j : ℕ}
    (hp : 0 < p) (hp1 : p < 1) (hlam : 0 < lam)
    (ha : 0 < a) (hm : 0 < m) (hj : 1 ≤ j)
    (hz0 : 0 ≤ z) (hz1 : z ≤ 1) :
    0 ≤ observationMainDefect p lam a x z m j := by
  have hjs : 0 < (j : ℝ) / m := by
    have hjreal : (0 : ℝ) < j := by exact_mod_cast (by omega : 0 < j)
    exact div_pos hjreal (by exact_mod_cast hm)
  have hw := weight_pos_of_pos hp hlam.le hjs
  have hk := kappa_pos_of_root hp hp1 hlam
  have hg := (one_sub_geometricPGF_mem_Icc hp hp1 hz0 hz1).1
  unfold observationMainDefect
  exact mul_nonneg
    (mul_nonneg (mul_nonneg (mul_nonneg hk.le hw.le) (inv_nonneg.mpr ha.le))
      (Real.exp_pos _).le) hg

lemma observationMainDefect_le_const_div {p lam a x R z : ℝ} {m j : ℕ}
    (hp : 0 < p) (hp1 : p < 1) (hm : 0 < m)
    (hlam : 0 < lam) (hlamroot : p * (Real.exp lam - 1) = lam)
    (hj : 1 ≤ j) (hjm : j ≤ m) (ha : 0 < a)
    (hx : |x| ≤ R) (hz0 : 0 ≤ z) (hz1 : z ≤ 1) :
    observationMainDefect p lam a x z m j ≤ observationMainConst p lam R / a := by
  have hmreal : (0 : ℝ) < m := by exact_mod_cast hm
  have hjs0 : 0 ≤ (j : ℝ) / m := by positivity
  have hjs1 : (j : ℝ) / m ≤ 1 := by
    apply (div_le_one hmreal).2
    exact_mod_cast hjm
  have hwle := weight_le_one_of_root hp hlam hlamroot hjs0 hjs1
  have hw0 := observationMainDefect_nonneg
    (p := p) (lam := lam) (a := a) (x := x) (z := z) (m := m) (j := j)
    hp hp1 hlam ha hm hj hz0 hz1
  have hjs : 0 < (j : ℝ) / m := by
    have hjreal : (0 : ℝ) < j := by exact_mod_cast (by omega : 0 < j)
    exact div_pos hjreal hmreal
  have hw0' := (weight_pos_of_pos hp hlam.le hjs).le
  obtain ⟨hg0, hg1⟩ := one_sub_geometricPGF_mem_Icc hp hp1 hz0 hz1
  have hexp : Real.exp (-x) ≤ Real.exp R := by
    apply Real.exp_le_exp.mpr
    have hxlow := (abs_le.mp hx).1
    linarith
  have hk0 := (kappa_pos_of_root hp hp1 hlam).le
  unfold observationMainDefect observationMainConst
  calc
    kappa p lam * weight p lam ((j : ℝ) / m) * a⁻¹ * Real.exp (-x) *
        (1 - geometricPGF p z) ≤
      kappa p lam * 1 * a⁻¹ * Real.exp R * 1 := by gcongr
    _ = kappa p lam * Real.exp R / a := by
      field_simp [ha.ne']

lemma observationMainDefect_le_const_weight_div {p lam a x R z : ℝ} {m j : ℕ}
    (hp : 0 < p) (hp1 : p < 1) (hm : 0 < m)
    (hlam : 0 < lam) (_hlamroot : p * (Real.exp lam - 1) = lam)
    (ha : 0 < a) (hx : |x| ≤ R) (hz0 : 0 ≤ z) (hz1 : z ≤ 1) :
    observationMainDefect p lam a x z m j ≤
      (observationMainConst p lam R / a) * weight p lam ((j : ℝ) / m) := by
  have hmreal : (0 : ℝ) < m := by exact_mod_cast hm
  have hjs0 : 0 ≤ (j : ℝ) / m := by positivity
  have hw0 : 0 ≤ weight p lam ((j : ℝ) / m) :=
    (mul_nonneg hp.le hjs0).trans (mul_pos_le_weight hp.le hlam.le hjs0)
  obtain ⟨hg0, hg1⟩ := one_sub_geometricPGF_mem_Icc hp hp1 hz0 hz1
  have hexp : Real.exp (-x) ≤ Real.exp R := by
    apply Real.exp_le_exp.mpr
    have hxlow := (abs_le.mp hx).1
    linarith
  have hk0 := (kappa_pos_of_root hp hp1 hlam).le
  unfold observationMainDefect observationMainConst
  calc
    kappa p lam * weight p lam ((j : ℝ) / m) * a⁻¹ * Real.exp (-x) *
        (1 - geometricPGF p z) ≤
      kappa p lam * weight p lam ((j : ℝ) / m) * a⁻¹ * Real.exp R * 1 := by
        gcongr
    _ = (kappa p lam * Real.exp R / a) * weight p lam ((j : ℝ) / m) := by
      field_simp [ha.ne']

/-- The sum of main defects is bounded independently of the number of labels
by the manuscript's condition `V ≤ M*a`. -/
lemma sum_observationMainDefect_le {p lam a R M : ℝ} {m : ℕ}
    (s : Finset ℕ) (x z : ℕ → ℝ)
    (hp : 0 < p) (hp1 : p < 1) (hm : 0 < m)
    (hlam : 0 < lam) (hlamroot : p * (Real.exp lam - 1) = lam)
    (ha : 0 < a) (hx : ∀ j ∈ s, |x j| ≤ R)
    (hz0 : ∀ j ∈ s, 0 ≤ z j) (hz1 : ∀ j ∈ s, z j ≤ 1)
    (hV : (∑ j ∈ s, weight p lam ((j : ℝ) / m)) ≤ M * a) :
    (∑ j ∈ s, observationMainDefect p lam a (x j) (z j) m j) ≤
      observationMainConst p lam R * M := by
  let C : ℝ := observationMainConst p lam R
  have hC0 : 0 ≤ C := (observationMainConst_pos hp hp1 hlam).le
  calc
    (∑ j ∈ s, observationMainDefect p lam a (x j) (z j) m j) ≤
        ∑ j ∈ s, ((C / a) * weight p lam ((j : ℝ) / m)) := by
      apply Finset.sum_le_sum
      intro j hj
      exact observationMainDefect_le_const_weight_div
        hp hp1 hm hlam hlamroot ha (hx j hj) (hz0 j hj) (hz1 j hj)
    _ = (C / a) * ∑ j ∈ s, weight p lam ((j : ℝ) / m) := by
      rw [Finset.mul_sum]
    _ ≤ (C / a) * (M * a) :=
      mul_le_mul_of_nonneg_left hV (div_nonneg hC0 ha.le)
    _ = C * M := by field_simp [ha.ne']

lemma observationMainDefect_sum_eq (p lam a : ℝ) (m : ℕ)
    (s : Finset ℕ) (x z : ℕ → ℝ) :
    (∑ j ∈ s, observationMainDefect p lam a (x j) (z j) m j) =
      (kappa p lam / a) * ∑ j ∈ s,
        (weight p lam ((j : ℝ) / m) * Real.exp (-x j) *
          (1 - geometricPGF p (z j))) := by
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  unfold observationMainDefect
  simp only [div_eq_mul_inv]
  ring

lemma observationPGFDecayCoeff_nonneg {p lam R : ℝ}
    (hp : 0 < p) (hp1 : p < 1) (_hlam : 0 < lam) :
    0 ≤ observationPGFDecayCoeff p lam R := by
  unfold observationPGFDecayCoeff observationDecayConst
  exact mul_nonneg (DsharpConst_pos hp hp1).le (Real.exp_pos _).le

lemma observationPGFLogCoeff_nonneg {p lam R : ℝ}
    (hp : 0 < p) (hp1 : p < 1) (hlam : 0 < lam) :
    0 ≤ observationPGFLogCoeff p lam R := by
  have hK := (DsharpConst_pos hp hp1).le
  have hS := (rtimeSlope_pos hp hlam).le
  have hC : 0 ≤ observationDecayConst p lam R := by
    unfold observationDecayConst
    positivity
  unfold observationPGFLogCoeff
  positivity

/-- Product-level coefficient of `a^(-c)`. -/
noncomputable def observationProductDecayCoeff (p lam R M : ℝ) : ℝ :=
  observationMainConst p lam R * M * observationPGFDecayCoeff p lam R +
    (9 / 2) * observationMainConst p lam R * observationMainConst p lam R * M

/-- Product-level coefficient of `log a / m`. -/
noncomputable def observationProductLogCoeff (p lam R M : ℝ) : ℝ :=
  observationMainConst p lam R * M * observationPGFLogCoeff p lam R

lemma inv_le_observationDecayPower {p lam a : ℝ}
    (_hp : 0 < p) (_hp1 : p < 1) (_hlam : 0 < lam)
    (ha : 0 < a) (ha1 : 1 ≤ a) :
    a⁻¹ ≤ a ^ (-observationDecayRate p lam) := by
  have hainv : a⁻¹ = Real.exp (-Real.log a) := by
    rw [Real.exp_neg, Real.exp_log ha]
  have hc1 : observationDecayRate p lam ≤ 1 := observationDecayRate_le_one p lam
  have hlog := Real.log_nonneg ha1
  calc
    a⁻¹ = Real.exp (-Real.log a) := hainv
    _ ≤ Real.exp (Real.log a * (-observationDecayRate p lam)) := by
      apply Real.exp_le_exp.mpr
      have hmul := mul_le_mul_of_nonneg_right hc1 hlog
      nlinarith
    _ = a ^ (-observationDecayRate p lam) := (Real.rpow_def_of_pos ha _).symm

/-- Independent-product R10 at the actual, individually rounded observation
 times.  The conclusion is precisely the source exponential functional with
 `a^{-c}` and `log a/m` errors.  It is deliberately not a statement about the
 dependent trajectory expectation. -/
theorem prod_Phi_observationTime_error {p t lam a R M : ℝ} {m : ℕ}
    (s : Finset ℕ) (x z : ℕ → ℝ)
    (hp : 0 < p) (hp1 : p < 1) (hm : 2 ≤ m)
    (ht : 0 < t) (hroot : tiltSum (p / (m : ℝ)) m t = 1)
    (hlam : 0 < lam) (hlamroot : p * (Real.exp lam - 1) = lam)
    (hj : ∀ j ∈ s, 1 ≤ j ∧ j ≤ m)
    (hz0 : ∀ j ∈ s, 0 ≤ z j) (hz1 : ∀ j ∈ s, z j ≤ 1)
    (ha : 0 < a) (ha1 : 1 ≤ a) (hM : 0 < M)
    (hLtime : ∀ j ∈ s, 3 * lam ≤ Real.log a + x j)
    (hR : 0 ≤ R) (hx : ∀ j ∈ s, |x j| ≤ R) (hRa : R ≤ Real.log a)
    (hlamlog : lam ≤ rtimeSlope p lam * Real.log a)
    (hsmall : 3 * rtimeSlope p lam * Real.log a / m ≤ 1)
    (hlog1 : 1 ≤ Real.log a)
    (hV : (∑ j ∈ s, weight p lam ((j : ℝ) / m)) ≤ M * a)
    (heps : observationPGFDecayCoeff p lam R *
        a ^ (-observationDecayRate p lam) +
      observationPGFLogCoeff p lam R * (Real.log a / m) ≤ 1 / 2)
    (hmain : observationMainConst p lam R / a ≤ 1 / 3) :
    |∏ j ∈ s, Phi (p / (m : ℝ)) m (observationTime lam m a (x j)) j (z j) -
      Real.exp (-(kappa p lam / a) * ∑ j ∈ s,
        (weight p lam ((j : ℝ) / m) * Real.exp (-x j) *
          (1 - geometricPGF p (z j))))| ≤
      observationProductDecayCoeff p lam R M * a ^ (-observationDecayRate p lam) +
        observationProductLogCoeff p lam R M * (Real.log a / m) := by
  classical
  let A : ℕ → ℝ := fun j => observationMainDefect p lam a (x j) (z j) m j
  let ε : ℝ := observationPGFDecayCoeff p lam R *
      a ^ (-observationDecayRate p lam) +
    observationPGFLogCoeff p lam R * (Real.log a / m)
  let C : ℝ := observationMainConst p lam R
  let P : ℝ := a ^ (-observationDecayRate p lam)
  have hmpos : 0 < m := by omega
  have hCpos : 0 < C := observationMainConst_pos hp hp1 hlam
  have hC0 : 0 ≤ C := hCpos.le
  have hP0 : 0 ≤ P := Real.rpow_nonneg ha.le _
  have hCD0 := observationPGFDecayCoeff_nonneg
    (p := p) (lam := lam) (R := R) hp hp1 hlam
  have hCL0 := observationPGFLogCoeff_nonneg
    (p := p) (lam := lam) (R := R) hp hp1 hlam
  have hε0 : 0 ≤ ε := by
    apply add_nonneg
    · exact mul_nonneg hCD0 hP0
    · exact mul_nonneg hCL0
        (div_nonneg (Real.log_nonneg ha1) (Nat.cast_nonneg m))
  have hper (j : ℕ) : ∃ eta : ℝ, j ∈ s →
      (1 - Phi (p / (m : ℝ)) m (observationTime lam m a (x j)) j (z j) =
          A j * (1 + eta) ∧ |eta| ≤ ε) := by
    by_cases hjs : j ∈ s
    · obtain ⟨eta, heq, heb⟩ := one_sub_Phi_observationTime_error
        hp hp1 hm ht hroot hlam hlamroot (hj j hjs).1 (hj j hjs).2
        (hz0 j hjs) (hz1 j hjs) ha ha1 (hLtime j hjs) hR (hx j hjs)
        hRa hlamlog hsmall hlog1
      refine ⟨eta, fun _ => ?_⟩
      simpa only [A, ε, observationMainDefect] using And.intro heq heb
    · exact ⟨0, fun hmem => (hjs hmem).elim⟩
  choose eta heta using hper
  have hA0 : ∀ j ∈ s, 0 ≤ A j := by
    intro j hjs
    exact observationMainDefect_nonneg hp hp1 hlam ha hmpos (hj j hjs).1
      (hz0 j hjs) (hz1 j hjs)
  have hAmax : ∀ j ∈ s, A j ≤ C / a := by
    intro j hjs
    exact observationMainDefect_le_const_div hp hp1 hmpos hlam hlamroot
      (hj j hjs).1 (hj j hjs).2 ha (hx j hjs) (hz0 j hjs) (hz1 j hjs)
  have hAsum : (∑ j ∈ s, A j) ≤ C * M :=
    sum_observationMainDefect_le s x z hp hp1 hmpos hlam hlamroot ha hx hz0 hz1 hV
  have hgeneric := abs_prod_one_sub_relative_exp_neg_sum_le
    s A eta ε (C / a) (C * M) hε0 heps hA0 (div_nonneg hC0 ha.le)
    hAmax hmain hAsum (fun j hjs => (heta j hjs).2)
  have hprodPhi : (∏ j ∈ s,
      Phi (p / (m : ℝ)) m (observationTime lam m a (x j)) j (z j)) =
      ∏ j ∈ s, (1 - A j * (1 + eta j)) := by
    apply Finset.prod_congr rfl
    intro j hjs
    have heq := (heta j hjs).1
    linarith
  have hg' : |∏ j ∈ s,
      Phi (p / (m : ℝ)) m (observationTime lam m a (x j)) j (z j) -
      Real.exp (-(kappa p lam / a) * ∑ j ∈ s,
        (weight p lam ((j : ℝ) / m) * Real.exp (-x j) *
          (1 - geometricPGF p (z j))))| ≤
      ε * (C * M) + (9 / 2) * (C / a) * (C * M) := by
    rw [hprodPhi]
    simpa only [A, observationMainDefect_sum_eq, neg_mul] using hgeneric
  have hinv : a⁻¹ ≤ P := inv_le_observationDecayPower hp hp1 hlam ha ha1
  have hCpow : C / a ≤ C * P := by
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left hinv hC0
  have hCM0 : 0 ≤ C * M := mul_nonneg hC0 hM.le
  have hsecond : (9 / 2) * (C / a) * (C * M) ≤
      (9 / 2) * (C * P) * (C * M) := by
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hCpow (by norm_num)) hCM0
  change |∏ j ∈ s, Phi (p / (m : ℝ)) m (observationTime lam m a (x j)) j (z j) -
      Real.exp (-(kappa p lam / a) * ∑ j ∈ s,
        (weight p lam ((j : ℝ) / m) * Real.exp (-x j) *
          (1 - geometricPGF p (z j))))| ≤ _
  calc
    _ ≤ ε * (C * M) + (9 / 2) * (C / a) * (C * M) := hg'
    _ ≤ ε * (C * M) + (9 / 2) * (C * P) * (C * M) :=
      add_le_add le_rfl hsecond
    _ = observationProductDecayCoeff p lam R M * P +
        observationProductLogCoeff p lam R M * (Real.log a / m) := by
      dsimp [ε, observationProductDecayCoeff, observationProductLogCoeff, C]
      ring

end Berw.R10


/- ===== Source module: R10Thresholds.lean ===== -/


/-!
# R10: uniform finite cutoffs

This file turns the explicit smallness inequalities in the per-label and
independent-product estimates into a single `a₀`.  The only limiting inputs
are the standard facts `log x / x → 0` and `x^(-c) → 0`; the conclusion gives
ordinary finite inequalities for every `a₀ ≤ a ≤ m`.
-/

namespace Berw.R10

open Berw Filter Set
open scoped BigOperators Topology

lemma tendsto_nat_log_div : Tendsto (fun m : ℕ => Real.log (m : ℝ) / (m : ℝ))
    atTop (nhds 0) := by
  have h := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp
    tendsto_natCast_atTop_atTop
  simpa [Function.comp_def] using h

lemma exists_nat_log_ratio_lt {q δ : ℝ} (hδ : 0 < δ) :
    ∃ N : ℕ, ∀ m : ℕ, N ≤ m → q * (Real.log (m : ℝ) / (m : ℝ)) < δ := by
  have ht : Tendsto (fun m : ℕ => q * (Real.log (m : ℝ) / (m : ℝ)))
      atTop (nhds 0) := by
    simpa using tendsto_nat_log_div.const_mul q
  exact eventually_atTop.mp (ht.eventually (Iio_mem_nhds hδ))

lemma exists_real_rpow_neg_mul_lt {q c δ : ℝ} (hc : 0 < c) (hδ : 0 < δ) :
    ∃ A : ℝ, ∀ a : ℝ, A ≤ a → q * a ^ (-c) < δ := by
  have ht : Tendsto (fun a : ℝ => q * a ^ (-c)) atTop (nhds 0) := by
    simpa using (tendsto_rpow_neg_atTop hc).const_mul q
  exact eventually_atTop.mp (ht.eventually (Iio_mem_nhds hδ))

lemma exists_real_log_ge (K : ℝ) :
    ∃ A : ℝ, ∀ a : ℝ, A ≤ a → K ≤ Real.log a :=
  eventually_atTop.mp (Real.tendsto_log_atTop.eventually (eventually_ge_atTop K))

/-- A single finite cutoff for all analytic smallness and rounding conditions
in the independent-product R10 theorem. -/
theorem exists_uniform_observation_cutoffs {p lam R : ℝ}
    (hp : 0 < p) (hp1 : p < 1) (hlam : 0 < lam) (hR : 0 ≤ R) :
    ∃ a0 : ℝ, 1 < a0 ∧
      ∀ (a : ℝ) (m : ℕ), a0 ≤ a → a ≤ (m : ℝ) → 2 ≤ m →
        (3 * rtimeSlope p lam * Real.log a / m ≤ 1) ∧
        (observationPGFDecayCoeff p lam R *
            a ^ (-observationDecayRate p lam) +
          observationPGFLogCoeff p lam R * (Real.log a / m) ≤ 1 / 2) ∧
        (observationMainConst p lam R / a ≤ 1 / 3) ∧
        (∀ x : ℝ, |x| ≤ R → 3 * lam ≤ Real.log a + x) ∧
        (R ≤ Real.log a) ∧
        (lam ≤ rtimeSlope p lam * Real.log a) ∧
        (1 ≤ Real.log a) := by
  let S : ℝ := rtimeSlope p lam
  let C : ℝ := observationMainConst p lam R
  let CD : ℝ := observationPGFDecayCoeff p lam R
  let CL : ℝ := observationPGFLogCoeff p lam R
  let c : ℝ := observationDecayRate p lam
  let K : ℝ := 3 * lam + R + R + lam / S + 1
  have hS : 0 < S := rtimeSlope_pos hp hlam
  have hC : 0 < C := observationMainConst_pos hp hp1 hlam
  have hc : 0 < c := observationDecayRate_pos hp hp1 hlam
  have hCL : 0 ≤ CL := observationPGFLogCoeff_nonneg hp hp1 hlam
  obtain ⟨N1, hN1⟩ := exists_nat_log_ratio_lt
    (q := 3 * S) (δ := 1) (by norm_num)
  obtain ⟨N2, hN2⟩ := exists_nat_log_ratio_lt
    (q := CL) (δ := 1 / 4) (by norm_num)
  obtain ⟨AD, hAD⟩ := exists_real_rpow_neg_mul_lt
    (q := CD) (c := c) (δ := 1 / 4) hc (by norm_num)
  obtain ⟨AL, hAL⟩ := exists_real_log_ge K
  let a0 : ℝ := max 2 (max AD (max AL (max (3 * C) (max (N1 : ℝ) (N2 : ℝ)))))
  have ha02 : 2 ≤ a0 := le_max_left _ _
  have ha0AD : AD ≤ a0 := (le_max_left _ _).trans (le_max_right _ _)
  have ha0AL : AL ≤ a0 :=
    (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have ha0C : 3 * C ≤ a0 :=
    (le_max_left _ _).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  have ha0N1 : (N1 : ℝ) ≤ a0 :=
    (le_max_left _ _).trans
      ((le_max_right _ _).trans
        ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))))
  have ha0N2 : (N2 : ℝ) ≤ a0 :=
    (le_max_right _ _).trans
      ((le_max_right _ _).trans
        ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))))
  refine ⟨a0, by linarith, ?_⟩
  intro a m ha0 ham hmm
  have ha2 : 2 ≤ a := ha02.trans ha0
  have ha : 0 < a := by linarith
  have ha1 : 1 ≤ a := by linarith
  have hmreal : (0 : ℝ) < m := by
    have : (2 : ℝ) ≤ m := by exact_mod_cast hmm
    linarith
  have hloga0 : 0 ≤ Real.log a := Real.log_nonneg ha1
  have hlogratio : Real.log a / m ≤ Real.log (m : ℝ) / m := by
    apply div_le_div_of_nonneg_right _ hmreal.le
    exact Real.log_le_log ha ham
  have hN1m : N1 ≤ m := by
    have hreal : (N1 : ℝ) ≤ (m : ℝ) := (ha0N1.trans ha0).trans ham
    exact_mod_cast hreal
  have hN2m : N2 ≤ m := by
    have hreal : (N2 : ℝ) ≤ (m : ℝ) := (ha0N2.trans ha0).trans ham
    exact_mod_cast hreal
  have hsmall : 3 * S * Real.log a / m ≤ 1 := by
    have hmul := mul_le_mul_of_nonneg_left hlogratio (by positivity : 0 ≤ 3 * S)
    calc
      3 * S * Real.log a / m = 3 * S * (Real.log a / m) := by ring
      _ ≤ 3 * S * (Real.log (m : ℝ) / m) := hmul
      _ ≤ 1 := (hN1 m hN1m).le
  have hlog_small : CL * (Real.log a / m) < 1 / 4 := by
    calc
      CL * (Real.log a / m) ≤ CL * (Real.log (m : ℝ) / m) :=
        mul_le_mul_of_nonneg_left hlogratio hCL
      _ < 1 / 4 := hN2 m hN2m
  have hdec : CD * a ^ (-c) < 1 / 4 := hAD a (ha0AD.trans ha0)
  have heps : CD * a ^ (-c) + CL * (Real.log a / m) ≤ 1 / 2 := by
    linarith
  have hCa : 3 * C ≤ a := ha0C.trans ha0
  have hmain : C / a ≤ 1 / 3 := by
    apply (div_le_iff₀ ha).2
    nlinarith
  have hK : K ≤ Real.log a := hAL a (ha0AL.trans ha0)
  have hlamS0 : 0 ≤ lam / S := div_nonneg hlam.le hS.le
  have hLtime : ∀ x : ℝ, |x| ≤ R → 3 * lam ≤ Real.log a + x := by
    intro x hx
    have hxlow := (abs_le.mp hx).1
    dsimp [K] at hK
    linarith
  have hRa : R ≤ Real.log a := by
    dsimp [K] at hK
    linarith
  have hlamlogS : lam / S ≤ Real.log a := by
    dsimp [K] at hK
    linarith
  have hlamlog : lam ≤ S * Real.log a := by
    calc
      lam = S * (lam / S) := by field_simp [hS.ne']
      _ ≤ S * Real.log a := mul_le_mul_of_nonneg_left hlamlogS hS.le
  have hlog1 : 1 ≤ Real.log a := by
    dsimp [K] at hK
    linarith
  exact ⟨hsmall, by simpa only [CD, CL, c] using heps,
    by simpa only [C] using hmain, hLtime, hRa, by simpa only [S] using hlamlog, hlog1⟩

end Berw.R10


/- ===== Source module: R10Uniform.lean ===== -/


/-!
# R10: uniform independent-product proposition

This is the complete deterministic independent-family half of Proposition 4.3.
Both roots are constructed internally.  The dependent BERW expectation is not
included: identifying it with this independent product is the separate R8
comparison problem.
-/

namespace Berw.R10

open Berw
open scoped BigOperators

/-- For fixed `p,R,M`, there are a finite `a₀` and explicit error coefficients
such that the source-form independent-product estimate holds throughout
`a₀ ≤ a ≤ m`.  No discrete-root or cutoff hypothesis appears in the
statement. -/
theorem exists_uniform_prod_Phi_observationTime_error {p R M : ℝ}
    (hp : 0 < p) (hp1 : p < 1) (hR : 0 < R) (hM : 0 < M) :
    ∃ lam a0 : ℝ, 0 < lam ∧ p * (Real.exp lam - 1) = lam ∧ 1 < a0 ∧
      0 < observationDecayRate p lam ∧ observationDecayRate p lam ≤ 1 ∧
      ∀ (m : ℕ) (a : ℝ), 2 ≤ m → a0 ≤ a → a ≤ (m : ℝ) →
        ∀ (s : Finset ℕ) (x z : ℕ → ℝ),
          (∀ j ∈ s, 1 ≤ j ∧ j ≤ m) →
          (∀ j ∈ s, |x j| ≤ R) →
          (∀ j ∈ s, 0 ≤ z j) → (∀ j ∈ s, z j ≤ 1) →
          (∑ j ∈ s, weight p lam ((j : ℝ) / m)) ≤ M * a →
          |∏ j ∈ s, Phi (p / (m : ℝ)) m (observationTime lam m a (x j)) j (z j) -
            Real.exp (-(kappa p lam / a) * ∑ j ∈ s,
              (weight p lam ((j : ℝ) / m) * Real.exp (-x j) *
                (1 - geometricPGF p (z j))))| ≤
          observationProductDecayCoeff p lam R M *
              a ^ (-observationDecayRate p lam) +
            observationProductLogCoeff p lam R M * (Real.log a / m) := by
  obtain ⟨lam, ⟨hlam, hlamroot⟩, _hlamunique⟩ := exists_unique_lambda hp hp1
  obtain ⟨a0, ha0, hcut⟩ := exists_uniform_observation_cutoffs
    hp hp1 hlam hR.le
  refine ⟨lam, a0, hlam, hlamroot, ha0,
    observationDecayRate_pos hp hp1 hlam,
    observationDecayRate_le_one p lam, ?_⟩
  intro m a hmm ha0a ham s x z hj hx hz0 hz1 hV
  have hmpos : 0 < m := by omega
  have hmreal : (0 : ℝ) < m := by exact_mod_cast hmpos
  have ha : 0 < a := by linarith
  have ha1 : 1 ≤ a := by linarith
  have hb : 0 < p / (m : ℝ) := div_pos hp hmreal
  have hmb : (m : ℝ) * (p / m) < 1 := by
    calc
      (m : ℝ) * (p / m) = p := by field_simp
      _ < 1 := hp1
  obtain ⟨t, ⟨ht, hroot⟩, _htunique⟩ :=
    exists_unique_tiltSum_eq_one hb (by omega : 1 ≤ m) hmb
  obtain ⟨hsmall, heps, hmain, hLtime, hRa, hlamlog, hlog1⟩ :=
    hcut a m ha0a ham hmm
  have hLtime' : ∀ j ∈ s, 3 * lam ≤ Real.log a + x j :=
    fun j hjs => hLtime (x j) (hx j hjs)
  exact prod_Phi_observationTime_error s x z hp hp1 hmm ht hroot hlam hlamroot
    hj hz0 hz1 ha ha1 hM hLtime' hR.le hx hRa hlamlog hsmall hlog1 hV heps hmain

end Berw.R10
