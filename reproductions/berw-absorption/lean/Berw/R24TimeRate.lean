import Berw.R24OppositeEnds
import Berw.RandomWindowMixing

/-!
# R24: logarithmic rescaling of the universal window limit

The deterministic opposite-end asymptotics are in `R24OppositeEnds`.  This file
proves the remaining probabilistic rescaling step.  The universal weak limit is
kept as an explicit hypothesis; no absorption estimate or Gumbel convergence is
postulated as a conclusion.
-/

set_option autoImplicit false

namespace Berw

open Filter Set MeasureTheory ProbabilityTheory
open scoped BigOperators Topology

/-- Tightness makes a weakly convergent fluctuation negligible after division
by a constant multiple of `log n`. -/
lemma tendstoInMeasure_div_const_mul_log_of_tendstoInDistribution
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (μ : Measure Ω) (ν : Measure Ω')
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {X : ℕ → Ω → ℝ} {G : Ω' → ℝ}
    (hXG : TendstoInDistribution X atTop G (fun _ => μ) ν)
    {lambda : ℝ} (hlambda : lambda ≠ 0) :
    TendstoInMeasure μ
      (fun n ω => X n ω / (lambda * Real.log (n : ℝ))) atTop (fun _ => 0) := by
  have habs : TendstoInDistribution (fun n ω => |X n ω|) atTop
      (fun ω => |G ω|) (fun _ => μ) ν := by
    simpa only [Function.comp_def] using
      hXG.continuous_comp (g := fun x : ℝ => |x|) continuous_abs
  rw [tendstoInMeasure_iff_measureReal_norm]
  intro ε hε
  have hεlambda : 0 < ε * |lambda| := mul_pos hε (abs_pos.mpr hlambda)
  apply Metric.tendsto_atTop.2
  intro δ hδ
  obtain ⟨M, hM⟩ := exists_forall_real_tail_le_of_tendstoInDistribution
    μ ν habs (fun _ _ => abs_nonneg _) (half_pos hδ)
  have hlogTop : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hlarge : ∀ᶠ n : ℕ in atTop,
      M / (ε * |lambda|) < Real.log (n : ℝ) :=
    hlogTop.eventually_gt_atTop _
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hlarge.and (eventually_gt_atTop 1))
  refine ⟨N, fun n hn => ?_⟩
  have hl := hN n hn
  have hn1 : 1 < n := hl.2
  have hlog : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn1)
  have hden : 0 < |lambda| * Real.log (n : ℝ) :=
    mul_pos (abs_pos.mpr hlambda) hlog
  have hsubset :
      {ω | ε ≤ ‖X n ω / (lambda * Real.log (n : ℝ)) - (0 : ℝ)‖} ⊆
        {ω | M < |X n ω|} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, sub_zero, Real.norm_eq_abs, abs_div, abs_mul,
      abs_of_pos hlog] at hω
    change M < |X n ω|
    have hX : ε * (|lambda| * Real.log (n : ℝ)) ≤ |X n ω| :=
      (le_div_iff₀ hden).1 hω
    have hMl : M < Real.log (n : ℝ) * (ε * |lambda|) :=
      (div_lt_iff₀ hεlambda).1 hl.1
    have hMl' : M < ε * (|lambda| * Real.log (n : ℝ)) := by
      simpa only [mul_comm, mul_left_comm, mul_assoc] using hMl
    exact hMl'.trans_le hX
  have hmeasure := (measureReal_mono hsubset).trans (hM n)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
  exact hmeasure.trans_lt (half_lt_self hδ)

/-- Adding a deterministic convergent sequence preserves convergence in
probability of a negligible real random sequence. -/
lemma tendstoInMeasure_add_deterministic
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {U : ℕ → Ω → ℝ} {D : ℕ → ℝ} {d : ℝ}
    (hU : TendstoInMeasure μ U atTop (fun _ => 0))
    (hD : Tendsto D atTop (𝓝 d)) :
    TendstoInMeasure μ (fun n ω => U n ω + D n) atTop (fun _ => d) := by
  rw [tendstoInMeasure_iff_measureReal_norm] at hU ⊢
  simp only [sub_zero] at hU
  intro ε hε
  have hDe : ∀ᶠ n : ℕ in atTop, |D n - d| < ε / 2 := by
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hD (ε / 2) (half_pos hε)
    filter_upwards [eventually_ge_atTop N] with n hn
    simpa only [Real.dist_eq] using hN n hn
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds (hU (ε / 2) (half_pos hε))
  · exact Eventually.of_forall fun _ => measureReal_nonneg
  · filter_upwards [hDe] with n hn
    apply measureReal_mono _ (measure_ne_top _ _)
    intro ω hω
    simp only [Set.mem_ofPred_eq] at hω ⊢
    by_contra hUn
    have hU_abs : ‖U n ω‖ < ε / 2 := lt_of_not_ge hUn
    have htri : ‖U n ω + D n - d‖ ≤ ‖U n ω‖ + |D n - d| := by
      calc
        ‖U n ω + D n - d‖ = ‖U n ω + (D n - d)‖ := by congr 1; ring
        _ ≤ ‖U n ω‖ + ‖D n - d‖ := norm_add_le _ _
        _ = ‖U n ω‖ + |D n - d| := by rw [Real.norm_eq_abs (D n - d)]
    linarith

/-- The deterministic logarithmic centring, including the constant `kappa`,
has the same logarithmic growth as `V`. -/
lemma tendsto_log_mul_div_const_mul_log
    {V : ℕ → ℝ} {kappa lambda rho : ℝ}
    (hkappa : kappa ≠ 0)
    (hVpos : ∀ᶠ n : ℕ in atTop, 0 < V n)
    (hVlog : Tendsto (fun n => Real.log (V n) / Real.log (n : ℝ)) atTop (𝓝 rho)) :
    Tendsto (fun n => Real.log (kappa * V n) / (lambda * Real.log (n : ℝ)))
      atTop (𝓝 (rho / lambda)) := by
  have hInvLog : Tendsto (fun n : ℕ => (Real.log (n : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have hk : Tendsto (fun n : ℕ => Real.log kappa / Real.log (n : ℝ)) atTop (𝓝 0) := by
    have h := (tendsto_const_nhds :
      Tendsto (fun _ : ℕ => Real.log kappa) atTop (𝓝 (Real.log kappa))).mul hInvLog
    simpa only [mul_zero, div_eq_mul_inv] using
      (h : Tendsto (fun n : ℕ => Real.log kappa * (Real.log (n : ℝ))⁻¹)
        atTop (𝓝 (Real.log kappa * 0)))
  have hsum : Tendsto
      (fun n => (Real.log kappa + Real.log (V n)) / Real.log (n : ℝ))
      atTop (𝓝 rho) := by
    have h := hVlog.add hk
    simp only [add_zero] at h
    apply h.congr'
    exact Eventually.of_forall fun n => by ring
  have hD := hsum.div_const lambda
  apply hD.congr'
  filter_upwards [hVpos] with n hn
  rw [Real.log_mul hkappa hn.ne']
  ring

/-- A ratio tending to one against an eventually positive denominator forces
the numerator to be eventually positive. -/
lemma eventually_pos_of_tendsto_div_one
    {V B : ℕ → ℝ} (hB : ∀ᶠ n : ℕ in atTop, 0 < B n)
    (h : Tendsto (fun n => V n / B n) atTop (𝓝 1)) :
    ∀ᶠ n : ℕ in atTop, 0 < V n := by
  have hr : ∀ᶠ n : ℕ in atTop, 0 < V n / B n :=
    (tendsto_order.1 h).1 0 zero_lt_one
  filter_upwards [hr, hB] with n hrn hBn
  have hid : V n = (V n / B n) * B n := by field_simp [hBn.ne']
  rw [hid]
  exact mul_pos hrn hBn

/-- **R24 universal time-rate transfer.**  If `X` is the exact universal
fluctuation `lambda*T/m - log(kappa*V)`, any weak limit for `X`, together with
`log V / log m → rho`, implies the source's time-rate limit in probability.
The weak-limit premise is intentionally explicit: this theorem does not claim
to prove Theorem B or its universal corollary. -/
theorem tendstoInMeasure_time_div_of_universal
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (μ : Measure Ω) (ν : Measure Ω')
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {T X : ℕ → Ω → ℝ} {G : Ω' → ℝ} {V : ℕ → ℝ}
    {kappa lambda rho : ℝ} (hkappa : 0 < kappa) (hlambda : 0 < lambda)
    (hXG : TendstoInDistribution X atTop G (fun _ => μ) ν)
    (hVpos : ∀ᶠ n : ℕ in atTop, 0 < V n)
    (hVlog : Tendsto (fun n => Real.log (V n) / Real.log (n : ℝ)) atTop (𝓝 rho))
    (hTX : ∀ n ω, X n ω =
      lambda * T n ω / (n : ℝ) - Real.log (kappa * V n)) :
    TendstoInMeasure μ (fun n ω => T n ω / ((n : ℝ) * Real.log (n : ℝ)))
      atTop (fun _ => rho / lambda) := by
  have hU := tendstoInMeasure_div_const_mul_log_of_tendstoInDistribution
    μ ν hXG hlambda.ne'
  have hD := tendsto_log_mul_div_const_mul_log (lambda := lambda)
    hkappa.ne' hVpos hVlog
  have hAdd := tendstoInMeasure_add_deterministic μ hU hD
  apply hAdd.congr' _ EventuallyEq.rfl
  filter_upwards [eventually_gt_atTop 1] with n hn
  exact Eventually.of_forall fun ω => by
    have hm : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_zero_of_lt hn)
    have hlog : Real.log (n : ℝ) ≠ 0 :=
      ne_of_gt (Real.log_pos (by exact_mod_cast hn))
    dsimp only
    rw [hTX n ω]
    field_simp [hlambda.ne', hm, hlog]
    ring

/-- **R24, newest-end time rate.**  Under the explicit universal weak-limit
input, `T/(m log m)` tends in probability to `rho/lambda`, for the source range
`1/2 < rho < 1`. -/
theorem tendstoInMeasure_newestEndTime_div
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (μ : Measure Ω) (ν : Measure Ω')
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {T X : ℕ → Ω → ℝ} {G : Ω' → ℝ} {p kappa lambda rho : ℝ}
    (_hp : 0 < p) (hkappa : 0 < kappa) (hlambda : 0 < lambda)
    (hroot : p * (Real.exp lambda - 1) = lambda)
    (hrho12 : 1 / 2 < rho) (hrho1 : rho < 1)
    (hXG : TendstoInDistribution X atTop G (fun _ => μ) ν)
    (hTX : ∀ n ω, X n ω =
      lambda * T n ω / (n : ℝ) -
        Real.log (kappa * newestEndWeight p lambda n ⌊(n : ℝ) ^ rho⌋₊)) :
    TendstoInMeasure μ (fun n ω => T n ω / ((n : ℝ) * Real.log (n : ℝ)))
      atTop (fun _ => rho / lambda) := by
  have hrho : 0 < rho := lt_trans (by norm_num) hrho12
  have hB : ∀ᶠ n : ℕ in atTop, 0 < (n : ℝ) ^ rho := by
    filter_upwards [eventually_gt_atTop 0] with n hn
    exact Real.rpow_pos_of_pos (by exact_mod_cast hn) _
  have hVpos := eventually_pos_of_tendsto_div_one hB
    (tendsto_newestEndWeight_div_rpow hlambda hroot hrho hrho1)
  exact tendstoInMeasure_time_div_of_universal μ ν hkappa hlambda hXG hVpos
    (tendsto_log_newestEndWeight_div_log hlambda hroot hrho hrho1) hTX

/-- **R24, oldest-end time rate.**  Under the same explicit universal
weak-limit input, `T/(m log m)` tends in probability to
`(2*rho - 1)/lambda`, for `1/2 < rho < 1`. -/
theorem tendstoInMeasure_oldestEndTime_div
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (μ : Measure Ω) (ν : Measure Ω')
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {T X : ℕ → Ω → ℝ} {G : Ω' → ℝ} {p kappa lambda rho : ℝ}
    (hp : 0 < p) (hkappa : 0 < kappa) (hlambda : 0 < lambda)
    (hrho12 : 1 / 2 < rho) (hrho1 : rho < 1)
    (hXG : TendstoInDistribution X atTop G (fun _ => μ) ν)
    (hTX : ∀ n ω, X n ω =
      lambda * T n ω / (n : ℝ) -
        Real.log (kappa * oldestEndWeight p lambda n ⌊(n : ℝ) ^ rho⌋₊)) :
    TendstoInMeasure μ (fun n ω => T n ω / ((n : ℝ) * Real.log (n : ℝ)))
      atTop (fun _ => (2 * rho - 1) / lambda) := by
  have hrho : 0 < rho := lt_trans (by norm_num) hrho12
  have hB : ∀ᶠ n : ℕ in atTop, 0 < (p / 2) * (n : ℝ) ^ (2 * rho - 1) := by
    filter_upwards [eventually_gt_atTop 0] with n hn
    exact mul_pos (by positivity) (Real.rpow_pos_of_pos (by exact_mod_cast hn) _)
  have hVpos := eventually_pos_of_tendsto_div_one hB
    (tendsto_oldestEndWeight_div_rpow hp hlambda hrho hrho1)
  exact tendstoInMeasure_time_div_of_universal μ ν hkappa hlambda hXG hVpos
    (tendsto_log_oldestEndWeight_div_log hp hlambda hrho hrho1) hTX

end Berw

#print axioms Berw.tendstoInMeasure_div_const_mul_log_of_tendstoInDistribution
#print axioms Berw.tendstoInMeasure_add_deterministic
#print axioms Berw.tendsto_log_mul_div_const_mul_log
#print axioms Berw.tendstoInMeasure_time_div_of_universal
#print axioms Berw.tendstoInMeasure_newestEndTime_div
#print axioms Berw.tendstoInMeasure_oldestEndTime_div
