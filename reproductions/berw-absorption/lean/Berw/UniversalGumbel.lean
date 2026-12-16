import Berw.TheoremB
import Berw.TheoremCStep1
import Berw.RandomWindowGumbel
import Berw.SwitchedWindow

namespace Berw

open Filter MeasureTheory ProbabilityTheory Set
open Berw.R10
open scoped BigOperators ENNReal Topology unitInterval

local instance universalOptionFinMeasurableSpace (m : ℕ) :
    MeasurableSpace (Option (Fin m)) := ⊤

local instance universalWindowMeasurableSpace (m : ℕ) :
    MeasurableSpace (Window m (Fin m)) := ⊤

set_option autoImplicit false

/-- At `y = z = 0`, Theorem B's PGF integrand is exactly the indicator of
absorption by the observation time on every actual BERW path. -/
lemma zero_zero_pgf_eq_absorption_indicator {m : ℕ}
    {ξ : ℕ → Window (m + 1) (Fin (m + 1))} (hξ : IsBERWPath ξ) (n : ℕ) :
    (0 : ℝ) ^ (nonemptyLabels (familyCount (ξ n))).card *
        (0 : ℝ) ^ occupancy (ξ n) =
      {ζ : ℕ → Window (m + 1) (Fin (m + 1)) |
        absorptionTime ζ ≤ (n : WithTop ℕ)}.indicator (fun _ => (1 : ℝ)) ξ := by
  classical
  by_cases hocc : occupancy (ξ n) = 0
  · have hcount (i : Fin (m + 1)) : familyCount (ξ n) i = 0 :=
      nonpos_iff_eq_zero.mp ((familyCount_le_occupancy _ _).trans_eq hocc)
    have hcard : (nonemptyLabels (familyCount (ξ n))).card = 0 := by
      simp [nonemptyLabels, hcount]
    have hmem : ξ ∈ {ζ : ℕ → Window (m + 1) (Fin (m + 1)) |
        absorptionTime ζ ≤ (n : WithTop ℕ)} :=
      (absorptionTime_le_nat_iff hξ n).mpr hocc
    simp [hocc, hcard, hmem]
  · have hmem : ξ ∉ {ζ : ℕ → Window (m + 1) (Fin (m + 1)) |
        absorptionTime ζ ≤ (n : WithTop ℕ)} := by
      exact mt (absorptionTime_le_nat_iff hξ n).mp hocc
    simp [hocc, hmem]

/-- The zero-family expectation in Theorem B is the genuine probability of
the finite absorption-deadline event. -/
lemma integral_zero_zero_pgf_eq_absorption_real {m : ℕ}
    (η : Window (m + 1) (Fin (m + 1))) (b : NNReal)
    (hb : ((m + 1 : ℕ) : NNReal) * b ≤ 1) (n : ℕ) :
    (∫ ξ, (0 : ℝ) ^ (nonemptyLabels (familyCount (ξ n))).card *
        (0 : ℝ) ^ occupancy (ξ n) ∂berwPathMeasure η b hb) =
      (berwPathMeasure η b hb).real {ξ |
        absorptionTime ξ ≤ (n : WithTop ℕ)} := by
  classical
  calc
    _ = ∫ ξ, {ζ : ℕ → Window (m + 1) (Fin (m + 1)) |
          absorptionTime ζ ≤ (n : WithTop ℕ)}.indicator (fun _ => (1 : ℝ)) ξ
        ∂berwPathMeasure η b hb := by
      apply integral_congr_ae
      filter_upwards [ae_isBERWPath_berwPathMeasure η b hb] with ξ hξ
      exact zero_zero_pgf_eq_absorption_indicator hξ n
    _ = _ := integral_indicator_one (measurableSet_absorptionTime_le_nat n)

/-- The shifted universal-absorption event is exactly the observation event
used by Theorem B, with `scale = kappa * V`. -/
lemma universalRescaledAbsorption_event {m : ℕ} {lam V kappa0 x : ℝ}
    (hlam : 0 < lam) (hkappa0 : 0 < kappa0) (hV : 0 < V)
    (hx : 0 ≤ ((m + 1 : ℕ) : ℝ) / lam * (Real.log (kappa0 * V) + x)) :
    {ξ : ℕ → Window (m + 1) (Fin (m + 1)) |
      rescaledDeathTime lam ((m + 1 : ℕ) : ℝ) (kappa0 * V) (absorptionTime ξ) ≤
        (x : WithTop ℝ)} =
    {ξ | absorptionTime ξ ≤
      (R10.observationTime lam (m + 1) V (x + Real.log kappa0) : WithTop ℕ)} := by
  have hlog : Real.log (kappa0 * V) + x =
      Real.log V + (x + Real.log kappa0) := by
    rw [Real.log_mul hkappa0.ne' hV.ne']
    ring
  have hdeadline : observationDeadline lam ((m + 1 : ℕ) : ℝ) (kappa0 * V) x =
      R10.observationTime lam (m + 1) V (x + Real.log kappa0) := by
    unfold observationDeadline R10.observationTime R10.observationTimeReal
    rw [hlog]
  ext ξ
  calc
    _ ↔ absorptionTime ξ ≤
        (observationDeadline lam ((m + 1 : ℕ) : ℝ) (kappa0 * V) x : WithTop ℕ) :=
      rescaledDeathTime_le_coe_iff _ _ _ _ hlam (by positivity) hx _
    _ ↔ _ := by rw [hdeadline]; rfl

/-- **Universal zero-family/Gumbel bridge.**  Theorem B at `a = V`,
`y = z = 0` and `x + log kappa` is an approximation to the CDF of the actual
shifted extended absorption time by the genuine standard Gumbel law.  The
larger threshold `a0` makes the observation deadline nonnegative throughout
the stated bounded-height range. -/
theorem exists_universal_absorption_gumbel_error {p R : ℝ}
    (hp : 0 < p) (hp1 : p < 1) (hR : 0 < R) :
    ∃ lam a0 : ℝ, 0 < lam ∧ p * (Real.exp lam - 1) = lam ∧ 1 < a0 ∧
      0 < R10.observationDecayRate p lam ∧ R10.observationDecayRate p lam ≤ 1 ∧
      ∀ (m : ℕ) (J : Finset ℕ) (V x : ℝ), 1 ≤ m → a0 ≤ V →
        V ≤ ((m + 1 : ℕ) : ℝ) →
        (∀ j ∈ J, 1 ≤ j ∧ j ≤ m + 1) →
        V = (∑ j ∈ J, weight p lam ((j : ℝ) / ((m + 1 : ℕ) : ℝ))) →
        |x + Real.log (kappa p lam)| ≤ R →
          let pn : NNReal := ⟨p, hp.le⟩
          let b : NNReal := pn / ((m + 1 : ℕ) : NNReal)
          let hb : ((m + 1 : ℕ) : NNReal) * b ≤ 1 := birthParam_mul_le pn hp1.le
          let μ := berwPathMeasure
            (R10.selectedInitialWindow (m := m + 1) J : Window (m + 1) (Fin (m + 1))) b hb
          |μ.real {ξ | rescaledDeathTime lam ((m + 1 : ℕ) : ℝ)
              (kappa p lam * V) (absorptionTime ξ) ≤ (x : WithTop ℝ)} -
              standardGumbelMeasure.real (Set.Iic x)| ≤
            theoremBTotalDecayCoeff p lam R 1 * V ^ (-R10.observationDecayRate p lam) +
              R10.jointProductLogCoeff p lam R 1 *
                (Real.log V / ((m + 1 : ℕ) : ℝ)) := by
  obtain ⟨lam, a0, hlam, hroot, ha0, hc, hc1, hB⟩ :=
    exists_deterministic_TheoremB hp hp1 hR zero_lt_one
  refine ⟨lam, a0 + Real.exp R, hlam, hroot, by linarith [Real.exp_pos R],
    hc, hc1, ?_⟩
  intro m J V x hm hVa hVm hJ hV hx
  have ha0V : a0 ≤ V :=
    (le_add_of_nonneg_right (Real.exp_pos R).le).trans hVa
  have hVpos : 0 < V := by linarith
  have hκ : 0 < kappa p lam := R10.kappa_pos_of_root hp hp1 hlam
  have hexp : Real.exp R ≤ V :=
    (le_add_of_nonneg_left (by linarith : (0 : ℝ) ≤ a0)).trans hVa
  have hRlog : R ≤ Real.log V := (Real.le_log_iff_exp_le hVpos).mpr hexp
  have hL : 0 ≤ Real.log (kappa p lam * V) + x := by
    rw [Real.log_mul hκ.ne' hVpos.ne']
    have hxlo := (abs_le.mp hx).1
    linarith
  have hdeadline : 0 ≤ ((m + 1 : ℕ) : ℝ) / lam *
      (Real.log (kappa p lam * V) + x) := mul_nonneg (by positivity) hL
  have hB' := hB m V hm ha0V hVm J (x + Real.log (kappa p lam)) 0 (0 : I)
    hJ (by simpa using hx) (by norm_num) (by norm_num)
    (by rw [one_mul, ← hV])
  have hIzero : ((0 : I) : ℝ) = 0 := rfl
  have hmain : -(kappa p lam * Real.exp (-(x + Real.log (kappa p lam)))) *
      (V / V) * (1 - (0 : ℝ) * geometricPGF p 0) = -Real.exp (-x) := by
    rw [zero_mul, sub_zero, mul_one, div_self hVpos.ne']
    rw [show -(x + Real.log (kappa p lam)) =
      -x + -(Real.log (kappa p lam)) by ring, Real.exp_add,
      Real.exp_neg (Real.log (kappa p lam)), Real.exp_log hκ]
    field_simp
  dsimp only at hB' ⊢
  rw [hIzero, ← hV, hmain, integral_zero_zero_pgf_eq_absorption_real] at hB'
  rw [← universalRescaledAbsorption_event hlam hκ hVpos hdeadline] at hB'
  rw [standardGumbelMeasure_real_Iic]
  exact hB'

/-- At a general scale `a`, the finite-height extended absorption event is the
unshifted Theorem-B observation event. -/
lemma scaledAbsorption_event {m : ℕ} {lam a x : ℝ}
    (hlam : 0 < lam)
    (hx : 0 ≤ ((m + 1 : ℕ) : ℝ) / lam * (Real.log a + x)) :
    {ξ : ℕ → Window (m + 1) (Fin (m + 1)) |
      rescaledDeathTime lam ((m + 1 : ℕ) : ℝ) a (absorptionTime ξ) ≤
        (x : WithTop ℝ)} =
    {ξ | absorptionTime ξ ≤
      (R10.observationTime lam (m + 1) a x : WithTop ℕ)} := by
  ext ξ
  exact rescaledDeathTime_le_coe_iff _ _ _ _ hlam (by positivity) hx _

/-- **Deterministic input for random-window mixing.**  This is the zero-family
CDF version of Theorem B at arbitrary `a`, with the actual absorption time and
the exact exponential required by `tendsto_randomWindow_gumbel_cdf_tests`.
The ratio is only required to satisfy the source cutoff `V ≤ M*a`. -/
theorem exists_scaled_absorption_mixedGumbel_error {p R M : ℝ}
    (hp : 0 < p) (hp1 : p < 1) (hR : 0 < R) (hM : 0 < M) :
    ∃ lam a0 : ℝ, 0 < lam ∧ p * (Real.exp lam - 1) = lam ∧ 1 < a0 ∧
      0 < R10.observationDecayRate p lam ∧ R10.observationDecayRate p lam ≤ 1 ∧
      ∀ (m : ℕ) (J : Finset ℕ) (V a x : ℝ), 1 ≤ m → a0 ≤ a →
        a ≤ ((m + 1 : ℕ) : ℝ) →
        (∀ j ∈ J, 1 ≤ j ∧ j ≤ m + 1) →
        V = (∑ j ∈ J, weight p lam ((j : ℝ) / ((m + 1 : ℕ) : ℝ))) →
        V ≤ M * a → |x| ≤ R →
          let pn : NNReal := ⟨p, hp.le⟩
          let b : NNReal := pn / ((m + 1 : ℕ) : NNReal)
          let hb : ((m + 1 : ℕ) : NNReal) * b ≤ 1 := birthParam_mul_le pn hp1.le
          let μ := berwPathMeasure
            (R10.selectedInitialWindow (m := m + 1) J : Window (m + 1) (Fin (m + 1))) b hb
          |μ.real {ξ | rescaledDeathTime lam ((m + 1 : ℕ) : ℝ) a
              (absorptionTime ξ) ≤ (x : WithTop ℝ)} -
              Real.exp (-(kappa p lam * (V / a) * Real.exp (-x)))| ≤
            theoremBTotalDecayCoeff p lam R M * a ^ (-R10.observationDecayRate p lam) +
              R10.jointProductLogCoeff p lam R M *
                (Real.log a / ((m + 1 : ℕ) : ℝ)) := by
  obtain ⟨lam, a0, hlam, hroot, ha0, hc, hc1, hB⟩ :=
    exists_deterministic_TheoremB hp hp1 hR hM
  refine ⟨lam, a0 + Real.exp R, hlam, hroot, by linarith [Real.exp_pos R],
    hc, hc1, ?_⟩
  intro m J V a x hm ha0a ham hJ hV hVM hx
  have ha0a' : a0 ≤ a := (le_add_of_nonneg_right (Real.exp_pos R).le).trans ha0a
  have ha : 0 < a := by linarith
  have hexp : Real.exp R ≤ a :=
    (le_add_of_nonneg_left (by linarith : (0 : ℝ) ≤ a0)).trans ha0a
  have hRlog : R ≤ Real.log a := (Real.le_log_iff_exp_le ha).mpr hexp
  have hL : 0 ≤ Real.log a + x := by
    have hxlo := (abs_le.mp hx).1
    linarith
  have hdeadline : 0 ≤ ((m + 1 : ℕ) : ℝ) / lam * (Real.log a + x) :=
    mul_nonneg (by positivity) hL
  have hB' := hB m a hm ha0a' ham J x 0 (0 : I) hJ hx (by norm_num) (by norm_num)
    (by rwa [← hV])
  have hIzero : ((0 : I) : ℝ) = 0 := rfl
  have hmain : -(kappa p lam * Real.exp (-x)) * (V / a) *
      (1 - (0 : ℝ) * geometricPGF p 0) =
      -(kappa p lam * (V / a) * Real.exp (-x)) := by
    rw [zero_mul, sub_zero, mul_one]
    ring
  dsimp only at hB' ⊢
  rw [hIzero, ← hV, hmain, integral_zero_zero_pgf_eq_absorption_real] at hB'
  rw [← scaledAbsorption_event hlam hdeadline] at hB'
  exact hB'

/-- If `1 ≤ V ≤ N` eventually and `V → ∞`, then `log V / N → 0`. -/
lemma tendsto_log_div_of_le {m : ℕ → ℕ} {V : ℕ → ℝ}
    (hVm : ∀ k, V k ≤ ((m k + 1 : ℕ) : ℝ))
    (hVtop : Tendsto V atTop atTop) :
    Tendsto (fun k => Real.log (V k) / ((m k + 1 : ℕ) : ℝ)) atTop (𝓝 0) := by
  let N : ℕ → ℝ := fun k => ((m k + 1 : ℕ) : ℝ)
  have hNtop : Tendsto N atTop atTop := tendsto_atTop_mono hVm hVtop
  have hbase : Tendsto (fun k => Real.log (N k) / N k) atTop (𝓝 0) := by
    have h := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hNtop
    simpa [Function.comp_def, id] using h
  have hVone : ∀ᶠ k in atTop, (1 : ℝ) ≤ V k :=
    hVtop.eventually (eventually_ge_atTop 1)
  apply squeeze_zero' (g := fun k => Real.log (N k) / N k)
  · filter_upwards [hVone] with k hk
    exact div_nonneg (Real.log_nonneg hk) (by positivity)
  · filter_upwards [hVone] with k hk
    have hVpos : 0 < V k := zero_lt_one.trans_le hk
    exact div_le_div_of_nonneg_right (Real.log_le_log hVpos (hVm k)) (by positivity)
  · exact hbase

/-- **Sequential universal absorption CDF limit.**  For every sequence of
labelled initial windows in the source range `a = V ≤ m`, divergence of `V`
implies that the actual shifted extended absorption time converges at every
finite height to the standard Gumbel CDF.  The errors are those of Theorem B;
there is no separate limiting-law or tightness premise. -/
theorem exists_tendsto_universal_absorption_gumbel {p : ℝ}
    (hp : 0 < p) (hp1 : p < 1) :
    ∃ lam : ℝ, 0 < lam ∧ p * (Real.exp lam - 1) = lam ∧
      ∀ (m : ℕ → ℕ) (J : ℕ → Finset ℕ) (V : ℕ → ℝ),
        (∀ k, 1 ≤ m k) →
        (∀ k j, j ∈ J k → 1 ≤ j ∧ j ≤ m k + 1) →
        (∀ k, V k = ∑ j ∈ J k,
          weight p lam ((j : ℝ) / ((m k + 1 : ℕ) : ℝ))) →
        Tendsto V atTop atTop →
        (∀ k, V k ≤ ((m k + 1 : ℕ) : ℝ)) →
        ∀ x : ℝ,
          Tendsto (fun k =>
            (berwPathMeasure
              (R10.selectedInitialWindow (m := m k + 1) (J k) :
                Window (m k + 1) (Fin (m k + 1)))
              (⟨p, hp.le⟩ / ((m k + 1 : ℕ) : NNReal))
              (birthParam_mul_le ⟨p, hp.le⟩ hp1.le)).real
              {ξ | rescaledDeathTime lam ((m k + 1 : ℕ) : ℝ)
                (kappa p lam * V k) (absorptionTime ξ) ≤ (x : WithTop ℝ)})
            atTop (𝓝 (standardGumbelMeasure.real (Set.Iic x))) := by
  obtain ⟨lam0, _a00, hlam0, hroot0, _ha00, _hc0, _hc10, _hB0⟩ :=
    exists_universal_absorption_gumbel_error hp hp1 zero_lt_one
  refine ⟨lam0, hlam0, hroot0, ?_⟩
  intro m J V hm hJ hV hVtop hVm x
  let R : ℝ := |x + Real.log (kappa p lam0)| + 1
  have hR : 0 < R := by
    dsimp [R]
    linarith [abs_nonneg (x + Real.log (kappa p lam0))]
  obtain ⟨lam, a0, hlam, hroot, _ha0, hc, _hc1, hError⟩ :=
    exists_universal_absorption_gumbel_error hp hp1 hR
  have hlamEq : lam = lam0 :=
    (exists_unique_lambda hp hp1).unique ⟨hlam, hroot⟩ ⟨hlam0, hroot0⟩
  subst lam0
  have hlog := tendsto_log_div_of_le hVm hVtop
  let C : ℝ := theoremBTotalDecayCoeff p lam R 1
  let D : ℝ := R10.jointProductLogCoeff p lam R 1
  let E : ℕ → ℝ := fun k =>
    C * V k ^ (-R10.observationDecayRate p lam) +
      D * (Real.log (V k) / ((m k + 1 : ℕ) : ℝ))
  let P : ℕ → ℝ := fun k =>
    (berwPathMeasure
      (R10.selectedInitialWindow (m := m k + 1) (J k) :
        Window (m k + 1) (Fin (m k + 1)))
      (⟨p, hp.le⟩ / ((m k + 1 : ℕ) : NNReal))
      (birthParam_mul_le ⟨p, hp.le⟩ hp1.le)).real
      {ξ | rescaledDeathTime lam ((m k + 1 : ℕ) : ℝ)
        (kappa p lam * V k) (absorptionTime ξ) ≤ (x : WithTop ℝ)}
  have hbound : ∀ᶠ k in atTop,
      dist (P k) (standardGumbelMeasure.real (Set.Iic x)) ≤ E k := by
    filter_upwards [hVtop.eventually (eventually_ge_atTop a0)] with k hk
    have h := hError (m k) (J k) (V k) x (hm k) hk (hVm k) (hJ k) (hV k)
      (by dsimp [R]; exact le_add_of_nonneg_right zero_le_one)
    simpa only [P, E, C, D, Real.dist_eq] using h
  have hE : Tendsto E atTop (𝓝 0) := by
    have hpow : Tendsto (fun k => V k ^ (-R10.observationDecayRate p lam))
        atTop (𝓝 0) := (tendsto_rpow_neg_atTop hc).comp hVtop
    have hsum := (hpow.const_mul C).add (hlog.const_mul D)
    simpa only [E, mul_zero, add_zero] using hsum
  change Tendsto P atTop (𝓝 (standardGumbelMeasure.real (Set.Iic x)))
  exact tendsto_iff_dist_tendsto_zero.mpr
    (squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) hbound hE)

end Berw

#check Berw.exists_universal_absorption_gumbel_error
#check Berw.exists_scaled_absorption_mixedGumbel_error
#check Berw.exists_tendsto_universal_absorption_gumbel

#print axioms Berw.zero_zero_pgf_eq_absorption_indicator
#print axioms Berw.integral_zero_zero_pgf_eq_absorption_real
#print axioms Berw.universalRescaledAbsorption_event
#print axioms Berw.exists_universal_absorption_gumbel_error
#print axioms Berw.scaledAbsorption_event
#print axioms Berw.exists_scaled_absorption_mixedGumbel_error
#print axioms Berw.tendsto_log_div_of_le
#print axioms Berw.exists_tendsto_universal_absorption_gumbel
