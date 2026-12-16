import Berw.TheoremB
import Mathlib.Probability.Distributions.Poisson.Basic

/-!
# Fixed-window Poisson--geometric PGF limit

This file takes the limit in the actual BERW path-integral estimate of
`Berw.exists_deterministic_TheoremB`. It does not assume a limiting law.
-/

namespace Berw

open Filter MeasureTheory ProbabilityTheory Set
open Berw.R10
open scoped BigOperators ENNReal NNReal Topology unitInterval

local instance fixedWindowOptionFinMeasurableSpace (m : ℕ) :
    MeasurableSpace (Option (Fin m)) := ⊤

local instance fixedWindowWindowMeasurableSpace (m : ℕ) :
    MeasurableSpace (Window m (Fin m)) := ⊤

set_option autoImplicit false

/-- The actual joint generating function of the number of nonempty initial
families and their total occupancy on a canonical BERW path measure. -/
noncomputable def fixedWindowObservationPGF {m : ℕ}
    (μ : Measure (ℕ → Window (m + 1) (Fin (m + 1))))
    (n : ℕ) (y : I) (z : ℝ) : ℝ :=
  ∫ ξ, (y : ℝ) ^ (nonemptyLabels (familyCount (ξ n))).card *
    z ^ occupancy (ξ n) ∂μ

/-- The canonical path measure and observation time used in Theorem B. -/
noncomputable def fixedWindowPGF (p lam a x z : ℝ)
    (hp : 0 < p) (hp1 : p < 1) (m : ℕ) (J : Finset ℕ) (y : I) : ℝ :=
  let pn : NNReal := ⟨p, hp.le⟩
  let b : NNReal := pn / ((m + 1 : ℕ) : NNReal)
  let hb : ((m + 1 : ℕ) : NNReal) * b ≤ 1 := birthParam_mul_le pn hp1.le
  fixedWindowObservationPGF
    (berwPathMeasure
      (R10.selectedInitialWindow (m := m + 1) J :
        Window (m + 1) (Fin (m + 1))) b hb)
    (R10.observationTime lam (m + 1) a x) y z

/-- The weighted initial-window mass from equation `eq:V`. -/
noncomputable def fixedWindowWeight (p lam : ℝ) (m : ℕ) (J : Finset ℕ) : ℝ :=
  ∑ j ∈ J, weight p lam ((j : ℝ) / ((m + 1 : ℕ) : ℝ))

/-- The PGF of the number of surviving initial families alone. -/
noncomputable def fixedWindowFamilyPGF (p lam a x : ℝ)
    (hp : 0 < p) (hp1 : p < 1) (m : ℕ) (J : Finset ℕ) (y : I) : ℝ :=
  let pn : NNReal := ⟨p, hp.le⟩
  let b : NNReal := pn / ((m + 1 : ℕ) : NNReal)
  let hb : ((m + 1 : ℕ) : NNReal) * b ≤ 1 := birthParam_mul_le pn hp1.le
  ∫ ξ, (y : ℝ) ^ (nonemptyLabels (familyCount
    (ξ (R10.observationTime lam (m + 1) a x)))).card ∂
    (berwPathMeasure
      (R10.selectedInitialWindow (m := m + 1) J :
        Window (m + 1) (Fin (m + 1))) b hb)

lemma fixedWindowPGF_at_one (p lam a x : ℝ)
    (hp : 0 < p) (hp1 : p < 1) (m : ℕ) (J : Finset ℕ) (y : I) :
    fixedWindowPGF p lam a x 1 hp hp1 m J y =
      fixedWindowFamilyPGF p lam a x hp hp1 m J y := by
  simp [fixedWindowPGF, fixedWindowFamilyPGF, fixedWindowObservationPGF]

lemma geometricPGF_one {p : ℝ} (hp1 : p < 1) : geometricPGF p 1 = 1 := by
  simp only [geometricPGF, mul_one]
  exact div_self (sub_ne_zero.mpr hp1.ne')

/-- The real PGF of Mathlib's Poisson law, in the normalization used by the
manuscript. -/
lemma integral_poissonMeasure_pgf (r : ℝ≥0) (y : ℝ) :
    (∫ k, y ^ k ∂poissonMeasure r) = Real.exp (-(r : ℝ) * (1 - y)) := by
  rw [integral_poissonMeasure]
  simp_rw [smul_eq_mul]
  calc
    (∑' k : ℕ, Real.exp (-(r : ℝ)) * (r : ℝ) ^ k / (k.factorial : ℝ) * y ^ k) =
        Real.exp (-(r : ℝ)) * ∑' k : ℕ,
          ((r : ℝ) * y) ^ k / (k.factorial : ℝ) := by
      rw [← tsum_mul_left]
      apply tsum_congr
      intro k
      rw [mul_pow]
      ring
    _ = Real.exp (-(r : ℝ)) * Real.exp ((r : ℝ) * y) := by
      rw [(NormedSpace.expSeries_div_hasSum_exp ((r : ℝ) * y)).tsum_eq,
        ← Real.exp_eq_exp_ℝ]
    _ = Real.exp (-(r : ℝ) * (1 - y)) := by
      rw [← Real.exp_add]
      congr 1
      ring

/-- The logarithmic Theorem-B error is automatic from `a n -> infinity` and
`a n <= n+1`; it is not an additional hypothesis of the fixed-window
corollary. -/
lemma tendsto_log_div_natCast_of_tendsto_atTop (a : ℕ → ℝ)
    (ha : Tendsto a atTop atTop) (haN : ∀ n, a n ≤ ((n + 1 : ℕ) : ℝ)) :
    Tendsto (fun n => Real.log (a n) / ((n + 1 : ℕ) : ℝ)) atTop (𝓝 0) := by
  have hN : Tendsto (fun n : ℕ => Real.log (((n + 1 : ℕ) : ℝ)) /
      ((n + 1 : ℕ) : ℝ)) atTop (𝓝 0) := by
    have h := (tendsto_add_atTop_iff_nat 1).2 R10.tendsto_nat_log_div
    simpa [Function.comp_def] using h
  apply squeeze_zero' ?_ ?_ hN
  · filter_upwards [ha.eventually_ge_atTop 1] with n hn
    exact div_nonneg (Real.log_nonneg hn) (by positivity)
  · filter_upwards [ha.eventually_ge_atTop 1] with n hn
    have hapos : 0 < a n := by linarith
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact Real.log_le_log hapos (haN n)

/-- **Fixed-window Poisson--geometric corollary.** For every sequence of
initial windows whose scaled weight converges to `v > 0`, the actual BERW
joint PGF at the Theorem-B observation time converges to the displayed
Poisson--geometric PGF. The proof uses no law-convergence or limiting-PGF
hypothesis: both error terms are supplied by the actual path estimate. -/
theorem exists_tendsto_fixedWindowPGF {p v x : ℝ}
    (hp : 0 < p) (hp1 : p < 1) (hv : 0 < v) :
    ∃ lam : ℝ, 0 < lam ∧ p * (Real.exp lam - 1) = lam ∧ 0 < kappa p lam ∧
      ∀ (a : ℕ → ℝ) (J : ℕ → Finset ℕ),
        Tendsto a atTop atTop →
        (∀ n, a n ≤ ((n + 1 : ℕ) : ℝ)) →
        (∀ n, ∀ j ∈ J n, 1 ≤ j ∧ j ≤ n + 1) →
        Tendsto (fun n => fixedWindowWeight p lam n (J n) / a n) atTop (𝓝 v) →
        ∀ (y : I) (z : ℝ), 0 ≤ z → z ≤ 1 →
          Tendsto (fun n => fixedWindowPGF p lam (a n) x z hp hp1 n (J n) y)
            atTop (𝓝 (Real.exp (-(kappa p lam * Real.exp (-x)) * v *
              (1 - (y : ℝ) * geometricPGF p z)))) := by
  obtain ⟨lam, a0, hlam, hroot, ha0, hcpos, hc1, hB⟩ :=
    exists_deterministic_TheoremB hp hp1
      (show 0 < |x| + 1 by positivity) (show 0 < v + 1 by linarith)
  have hk : 0 < kappa p lam := R10.kappa_pos_of_root hp hp1 hlam
  refine ⟨lam, hlam, hroot, hk, ?_⟩
  intro a J ha haN hJ hV y z hz0 hz1
  have hlog := tendsto_log_div_natCast_of_tendsto_atTop a ha haN
  let V : ℕ → ℝ := fun n => fixedWindowWeight p lam n (J n)
  let A : ℕ → ℝ := fun n => fixedWindowPGF p lam (a n) x z hp hp1 n (J n) y
  let N : ℕ → ℝ := fun n => (kappa p lam * Real.exp (-x)) * (V n / a n) *
    (1 - (y : ℝ) * geometricPGF p z)
  let E : ℕ → ℝ := fun n =>
    theoremBTotalDecayCoeff p lam (|x| + 1) (v + 1) *
        (a n) ^ (-R10.observationDecayRate p lam) +
      R10.jointProductLogCoeff p lam (|x| + 1) (v + 1) *
        (Real.log (a n) / ((n + 1 : ℕ) : ℝ))
  have hVbound : ∀ᶠ n in atTop, V n ≤ (v + 1) * a n := by
    have hlt : ∀ᶠ n in atTop, V n / a n < v + 1 :=
      (tendsto_order.1 hV).2 _ (lt_add_one v)
    filter_upwards [hlt, ha.eventually_ge_atTop a0] with n hn hna
    have ha_pos : 0 < a n := by linarith
    exact ((div_lt_iff₀ ha_pos).1 hn).le
  have herr_point : ∀ᶠ n in atTop, |A n - Real.exp (-N n)| ≤ E n := by
    filter_upwards [eventually_ge_atTop 1, ha.eventually_ge_atTop a0,
      hVbound] with n hn hna hnV
    have h := hB n (a n) hn hna (haN n) (J n) x z y (hJ n)
      (show |x| ≤ |x| + 1 by linarith) hz0 hz1 hnV
    simpa [A, N, V, E, fixedWindowPGF, fixedWindowObservationPGF,
      fixedWindowWeight] using h
  have hpow : Tendsto
      (fun n => (a n) ^ (-R10.observationDecayRate p lam)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop hcpos).comp ha
  have hE : Tendsto E atTop (𝓝 0) := by
    have h := (hpow.const_mul
      (theoremBTotalDecayCoeff p lam (|x| + 1) (v + 1))).add
      (hlog.const_mul (R10.jointProductLogCoeff p lam (|x| + 1) (v + 1)))
    simpa [E] using h
  have habs : Tendsto (fun n => |A n - Real.exp (-N n)|) atTop (𝓝 0) :=
    squeeze_zero' (Filter.Eventually.of_forall (fun n => abs_nonneg _))
      herr_point hE
  have hdiff : Tendsto (fun n => A n - Real.exp (-N n)) atTop (𝓝 0) := by
    apply (tendsto_zero_iff_abs_tendsto_zero (fun n => A n - Real.exp (-N n))).2
    simpa only [Function.comp_def] using habs
  have hNlim : Tendsto N atTop
      (𝓝 ((kappa p lam * Real.exp (-x)) * v *
        (1 - (y : ℝ) * geometricPGF p z))) := by
    exact (hV.const_mul (kappa p lam * Real.exp (-x))).mul_const
      (1 - (y : ℝ) * geometricPGF p z)
  have hexp : Tendsto (fun n => Real.exp (-N n)) atTop
      (𝓝 (Real.exp (-(kappa p lam * Real.exp (-x)) * v *
        (1 - (y : ℝ) * geometricPGF p z)))) := by
    have h := (Real.continuous_exp.tendsto
      (-((kappa p lam * Real.exp (-x)) * v *
        (1 - (y : ℝ) * geometricPGF p z)))).comp hNlim.neg
    simpa only [Function.comp_def, neg_mul] using h
  have hadd := hdiff.add hexp
  simpa only [A, sub_add_cancel, zero_add] using hadd

/-- **Poisson family-count corollary.** At `z = 1`, the same actual BERW
path integrals converge to the PGF of the genuine Poisson law with rate
`kappa * v * exp (-x)`. -/
theorem exists_tendsto_fixedWindowFamilyPGF {p v x : ℝ}
    (hp : 0 < p) (hp1 : p < 1) (hv : 0 < v) :
    ∃ lam : ℝ, 0 < lam ∧ p * (Real.exp lam - 1) = lam ∧ 0 < kappa p lam ∧
      ∀ (a : ℕ → ℝ) (J : ℕ → Finset ℕ),
        Tendsto a atTop atTop →
        (∀ n, a n ≤ ((n + 1 : ℕ) : ℝ)) →
        (∀ n, ∀ j ∈ J n, 1 ≤ j ∧ j ≤ n + 1) →
        Tendsto (fun n => fixedWindowWeight p lam n (J n) / a n) atTop (𝓝 v) →
        ∀ y : I,
          Tendsto (fun n => fixedWindowFamilyPGF p lam (a n) x hp hp1 n (J n) y)
            atTop (𝓝 (∫ k, (y : ℝ) ^ k ∂poissonMeasure
              (Real.toNNReal (kappa p lam * Real.exp (-x) * v)))) := by
  obtain ⟨lam, hlam, hroot, hk, hlim⟩ :=
    exists_tendsto_fixedWindowPGF (x := x) hp hp1 hv
  refine ⟨lam, hlam, hroot, hk, ?_⟩
  intro a J ha haN hJ hV y
  have h := hlim a J ha haN hJ hV y 1 (by norm_num) (by norm_num)
  have hr : 0 ≤ kappa p lam * Real.exp (-x) * v := by positivity
  have hfun : (fun n => fixedWindowFamilyPGF p lam (a n) x hp hp1 n (J n) y) =
      (fun n => fixedWindowPGF p lam (a n) x 1 hp hp1 n (J n) y) := by
    funext n
    exact (fixedWindowPGF_at_one p lam (a n) x hp hp1 n (J n) y).symm
  rw [hfun, integral_poissonMeasure_pgf, Real.coe_toNNReal _ hr]
  simpa only [geometricPGF_one hp1, mul_one, neg_mul] using h

#print axioms Berw.exists_tendsto_fixedWindowPGF
#print axioms Berw.exists_tendsto_fixedWindowFamilyPGF
#print axioms Berw.tendsto_log_div_natCast_of_tendsto_atTop
#print axioms Berw.integral_poissonMeasure_pgf
#print axioms Berw.fixedWindowPGF_at_one

end Berw
