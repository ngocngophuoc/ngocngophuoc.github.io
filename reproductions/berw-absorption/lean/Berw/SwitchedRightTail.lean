import Berw.SwitchedWindow
import Berw.R10Submission

/-!
# Right tail for the actual full-history / finite-window coupling

This file transports R9's survival estimate to the strict right-tail event.
All indices remain zero-based, as in `Berw.SwitchedWindow`.
-/

open scoped BigOperators ENNReal NNReal Topology unitInterval
open Filter MeasureTheory ProbabilityTheory Preorder Set

namespace Berw

set_option autoImplicit false
set_option maxHeartbeats 800000

local instance rightTailOptionFinMeasurableSpace (m : ℕ) :
    MeasurableSpace (Option (Fin m)) := Berw.optionFinSwitchMeasurableSpace m

local instance rightTailWindowMeasurableSpace (m : ℕ) (ι : Type*) :
    MeasurableSpace (Window m ι) := Berw.windowSwitchMeasurableSpace m ι

/-- The strict right-tail event is exactly survival past the manuscript's
observation deadline.  In particular, non-absorption (`absorptionTime = ⊤`)
belongs to the event. -/
lemma switchedRescaledAbsorption_gt_iff {p : I} {lam x : ℝ} {m : ℕ}
    (hlam : 0 < lam)
    (hx : 0 ≤ ((m + 1 : ℕ) : ℝ) / lam *
      (Real.log (((m + 1 : ℕ) : ℝ) ^ (p : ℝ)) + x))
    (ξ : ℕ → Window (m + 1) (Fin (m + 1))) :
    (x : WithTop ℝ) < switchedRescaledAbsorption p lam m ξ ↔
      (observationDeadline lam ((m + 1 : ℕ) : ℝ)
        (((m + 1 : ℕ) : ℝ) ^ (p : ℝ)) x : WithTop ℕ) < absorptionTime ξ := by
  rw [lt_iff_not_ge, lt_iff_not_ge]
  exact not_congr (rescaledDeathTime_le_coe_iff _ _ _ _ hlam (by positivity) hx _)

lemma measurableSet_switchedRescaledAbsorption_gt {p : I} {lam x : ℝ}
    {m : ℕ} (hlam : 0 < lam)
    (hx : 0 ≤ ((m + 1 : ℕ) : ℝ) / lam *
      (Real.log (((m + 1 : ℕ) : ℝ) ^ (p : ℝ)) + x)) :
    MeasurableSet {ξ : ℕ → Window (m + 1) (Fin (m + 1)) |
      (x : WithTop ℝ) < switchedRescaledAbsorption p lam m ξ} := by
  have hle := measurableSet_switchedRescaledAbsorption_le_neg
    (p := p) (lam := lam) (x := -x) (m := m) hlam (by simpa using hx)
  have hcompl := hle.compl
  convert hcompl using 1
  ext ξ
  simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, neg_neg, not_le]

/-- R9's survival event is the strict switched right-tail event almost surely
under every conditional continuation law. -/
lemma switchedWindowKernel_rightTail_real {p : I} {lam x : ℝ} {m : ℕ}
    (hlam : 0 < lam)
    (hx : 0 ≤ ((m + 1 : ℕ) : ℝ) / lam *
      (Real.log (((m + 1 : ℕ) : ℝ) ^ (p : ℝ)) + x)) (ω : FullPath) :
    (switchedWindowKernel p m ω).real {ξ |
      (x : WithTop ℝ) < switchedRescaledAbsorption p lam m ξ} =
    (trajectory (switchedInitialWindow m ω)
      (unitInterval.toNNReal p / ((m + 1 : ℕ) : NNReal))
      (birthParam_mul_le (unitInterval.toNNReal p) p.2.2)
      (observationDeadline lam ((m + 1 : ℕ) : ℝ)
        (((m + 1 : ℕ) : ℝ) ^ (p : ℝ)) x)).toMeasure.real
          {ξ | 0 < occupancy ξ} := by
  let n := observationDeadline lam ((m + 1 : ℕ) : ℝ)
    (((m + 1 : ℕ) : ℝ) ^ (p : ℝ)) x
  rw [switchedWindowKernel_apply, measureReal_def, measureReal_def]
  have hsets : {ξ : ℕ → Window (m + 1) (Fin (m + 1)) |
      (x : WithTop ℝ) < switchedRescaledAbsorption p lam m ξ} =ᵐ[
        berwPathMeasure (switchedInitialWindow m ω)
          (unitInterval.toNNReal p / ((m + 1 : ℕ) : NNReal))
          (birthParam_mul_le (unitInterval.toNNReal p) p.2.2)]
      {ξ | 0 < occupancy (ξ n)} := by
    filter_upwards [ae_isBERWPath_berwPathMeasure (switchedInitialWindow m ω)
      (unitInterval.toNNReal p / ((m + 1 : ℕ) : NNReal))
      (birthParam_mul_le (unitInterval.toNNReal p) p.2.2)] with ξ hξ
    apply propext
    change (x : WithTop ℝ) < switchedRescaledAbsorption p lam m ξ ↔
      0 < occupancy (ξ n)
    rw [switchedRescaledAbsorption_gt_iff hlam hx]
    change (n : WithTop ℕ) < absorptionTime ξ ↔ 0 < occupancy (ξ n)
    rw [lt_iff_not_ge, absorptionTime_le_nat_iff hξ n]
    exact Nat.pos_iff_ne_zero.symm
  rw [measure_congr hsets]
  have hmarg := berwPathMeasure_marginal (switchedInitialWindow m ω)
    (unitInterval.toNNReal p / ((m + 1 : ℕ) : NNReal))
    (birthParam_mul_le (unitInterval.toNNReal p) p.2.2) n
  rw [← hmarg]
  rw [Measure.map_apply (measurable_pi_apply n)
    (MeasurableSet.of_discrete : MeasurableSet
      {ξ : Window (m + 1) (Fin (m + 1)) | 0 < occupancy ξ})]
  rfl

/-- R9 transported to the actual strict switched right-tail event. -/
theorem switchedWindowKernel_rightTail_le_R9 {p : I}
    (hp₀ : 0 < (p : ℝ)) (hp₁ : (p : ℝ) < 1)
    {t lam x : ℝ} {m : ℕ} (hm : 1 ≤ m) (ht : 0 < t)
    (hroot : tiltSum ((p : ℝ) / ((m + 1 : ℕ) : ℝ)) (m + 1) t = 1)
    (hlam : 0 < lam) (hlamroot : (p : ℝ) * (Real.exp lam - 1) = lam)
    (hx : 0 ≤ ((m + 1 : ℕ) : ℝ) / lam *
      (Real.log (((m + 1 : ℕ) : ℝ) ^ (p : ℝ)) + x))
    (hmn : m + 1 ≤ observationDeadline lam ((m + 1 : ℕ) : ℝ)
      (((m + 1 : ℕ) : ℝ) ^ (p : ℝ)) x) (ω : FullPath) :
    (switchedWindowKernel p m ω).real {ξ |
      (x : WithTop ℝ) < switchedRescaledAbsorption p lam m ξ} ≤
    DupperUpperConst (p : ℝ) * windowWeight (p : ℝ) lam
      (switchedInitialWindow m ω) *
      (Real.exp (-t / ((m + 1 : ℕ) : ℝ))) ^
        observationDeadline lam ((m + 1 : ℕ) : ℝ)
          (((m + 1 : ℕ) : ℝ) ^ (p : ℝ)) x := by
  rw [switchedWindowKernel_rightTail_real hlam hx]
  exact R9_survival_bound (p := unitInterval.toNNReal p)
    (by exact_mod_cast hp₀) (by exact_mod_cast hp₁) hm ht hroot hlam hlamroot
    hmn (switchedInitialWindow m ω)

/-- Real strict right-tail probabilities on the common product space are the
preparation-average of the conditional continuation probabilities. -/
lemma switchedCouplingMeasure_rightTail_real {p : I} {lam x : ℝ}
    {m : ℕ} (hlam : 0 < lam)
    (hx : 0 ≤ ((m + 1 : ℕ) : ℝ) / lam *
      (Real.log (((m + 1 : ℕ) : ℝ) ^ (p : ℝ)) + x)) :
    (switchedCouplingMeasure p m).real {z |
      (x : WithTop ℝ) < switchedRescaledAbsorption p lam m z.2} =
      ∫ ω, (switchedWindowKernel p m ω).real {ξ |
        (x : WithTop ℝ) < switchedRescaledAbsorption p lam m ξ}
        ∂fullMeasure p := by
  let E : Set (FullPath × (ℕ → Window (m + 1) (Fin (m + 1)))) :=
    {z | (x : WithTop ℝ) < switchedRescaledAbsorption p lam m z.2}
  have hF : MeasurableSet {ξ : ℕ → Window (m + 1) (Fin (m + 1)) |
      (x : WithTop ℝ) < switchedRescaledAbsorption p lam m ξ} :=
    measurableSet_switchedRescaledAbsorption_gt hlam hx
  have hE : MeasurableSet E := measurable_snd hF
  have hint : Integrable (E.indicator (1 : (FullPath ×
      (ℕ → Window (m + 1) (Fin (m + 1)))) → ℝ))
      (switchedCouplingMeasure p m) := (integrable_const (1 : ℝ)).indicator hE
  change (switchedCouplingMeasure p m).real E = _
  calc
    (switchedCouplingMeasure p m).real E =
        ∫ z, E.indicator (1 : (FullPath ×
          (ℕ → Window (m + 1) (Fin (m + 1)))) → ℝ) z
          ∂switchedCouplingMeasure p m := by
      symm
      simpa using integral_indicator_one (μ := switchedCouplingMeasure p m) hE
    _ = ∫ ω, ∫ ξ, E.indicator (1 : (FullPath ×
          (ℕ → Window (m + 1) (Fin (m + 1)))) → ℝ) (ω, ξ)
        ∂switchedWindowKernel p m ω ∂fullMeasure p :=
      Measure.integral_compProd hint
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [] with ω
      change (∫ ξ, (Prod.mk ω ⁻¹' E).indicator (1 :
        (ℕ → Window (m + 1) (Fin (m + 1))) → ℝ) ξ
          ∂switchedWindowKernel p m ω) =
        (switchedWindowKernel p m ω).real (Prod.mk ω ⁻¹' E)
      exact integral_indicator_one (measurable_prodMk_left (x := ω) hE)

lemma switchedWindowWeight_nonneg {p : I} {lam : ℝ} {m : ℕ}
    (hp₀ : 0 < (p : ℝ)) (hlam : 0 < lam) (ω : FullPath) :
    0 ≤ windowWeight (p : ℝ) lam (switchedInitialWindow m ω) := by
  rw [windowWeight_switchedInitialWindow]
  exact Finset.sum_nonneg fun j _hj => mul_nonneg (Nat.cast_nonneg _)
    (weight_nonneg_of_nonneg hp₀.le hlam.le (by positivity))

lemma switchedWindowWeight_le_fullCount {p : I} {lam : ℝ} {m : ℕ}
    (hp₀ : 0 < (p : ℝ)) (hlam : 0 < lam)
    (hlamroot : (p : ℝ) * (Real.exp lam - 1) = lam) (ω : FullPath) :
    windowWeight (p : ℝ) lam (switchedInitialWindow m ω) ≤
      (fullCountAt (m + 1) ω : ℝ) := by
  rw [windowWeight_switchedInitialWindow, fullCountAt_eq_sum_range, Nat.cast_sum]
  apply Finset.sum_le_sum
  intro j hj
  have hjs : j + 1 ≤ m + 1 := by
    have := Finset.mem_range.mp hj
    omega
  have hs₀ : 0 ≤ (((j + 1 : ℕ) : ℝ) / (m + 1)) := by positivity
  have hs₁ : (((j + 1 : ℕ) : ℝ) / (m + 1)) ≤ 1 := by
    apply (div_le_one (by positivity)).2
    exact_mod_cast hjs
  have hw : weight (p : ℝ) lam (((j + 1 : ℕ) : ℝ) / (m + 1)) ≤ 1 := by
    calc
      _ ≤ weight (p : ℝ) lam 1 :=
        weight_mono_of_nonneg hp₀.le hlam.le hs₀ (by norm_num) hs₁
      _ = 1 := weight_one hlam.ne' hlamroot
  simpa using mul_le_mul_of_nonneg_left hw
    (Nat.cast_nonneg (stepBit (ω j)) : (0 : ℝ) ≤ stepBit (ω j))

lemma integrable_switchedWindowWeight {p : I} {lam : ℝ} {m : ℕ}
    (hp₀ : 0 < (p : ℝ)) (hlam : 0 < lam)
    (hlamroot : (p : ℝ) * (Real.exp lam - 1) = lam) :
    Integrable (fun ω => windowWeight (p : ℝ) lam
      (switchedInitialWindow m ω)) (fullMeasure p) := by
  apply integrable_of_stronglyMeasurable_bound
    (((measurable_of_countable fun η : Window (m + 1) (Fin (m + 1)) =>
      windowWeight (p : ℝ) lam η).comp
        (measurable_switchedInitialWindow m)).stronglyMeasurable)
  intro ω
  change ‖windowWeight (p : ℝ) lam (switchedInitialWindow m ω)‖ ≤
    (((m + 1 : ℕ) : ℝ))
  rw [Real.norm_eq_abs, abs_of_nonneg (switchedWindowWeight_nonneg hp₀ hlam ω)]
  apply (switchedWindowWeight_le_fullCount hp₀ hlam hlamroot ω).trans
  rw [fullCountAt_succ]
  exact_mod_cast prefixCount_le m ω

lemma integral_fullCountAt_succ {p : I}
    (hp₀ : 0 < (p : ℝ)) (hp₁ : (p : ℝ) < 1) (m : ℕ) :
    ∫ ω, (fullCountAt (m + 1) ω : ℝ) ∂fullMeasure p =
      initialMean (p : ℝ) 1 (m + 1) := by
  have heq : (fun ω => initialH 1 (prefixCount m ω)) =ᵐ[fullMeasure p]
      (fun ω => (fullCountAt (m + 1) ω : ℝ)) := by
    filter_upwards [prefixCount_pos_ae p m] with ω hω
    rw [initialH_one_order hω, fullCountAt_succ]
  rw [← integral_congr_ae heq]
  simpa using integral_initialH_prefix hp₀ hp₁ (by norm_num : (-1 : ℝ) < 1) m

lemma integral_switchedWindowWeight_le_initialMean {p : I} {lam : ℝ} {m : ℕ}
    (hp₀ : 0 < (p : ℝ)) (hp₁ : (p : ℝ) < 1)
    (hlam : 0 < lam) (hlamroot : (p : ℝ) * (Real.exp lam - 1) = lam) :
    (∫ ω, windowWeight (p : ℝ) lam (switchedInitialWindow m ω)
      ∂fullMeasure p) ≤ initialMean (p : ℝ) 1 (m + 1) := by
  rw [← integral_fullCountAt_succ hp₀ hp₁ m]
  apply integral_mono
  · exact integrable_switchedWindowWeight hp₀ hlam hlamroot
  · have heq : (fun ω => initialH 1 (prefixCount m ω)) =ᵐ[fullMeasure p]
        (fun ω => (fullCountAt (m + 1) ω : ℝ)) := by
      filter_upwards [prefixCount_pos_ae p m] with ω hω
      rw [initialH_one_order hω, fullCountAt_succ]
    exact (integrable_initialH_prefix p 1 m).congr heq
  · exact fun ω => switchedWindowWeight_le_fullCount hp₀ hlam hlamroot ω

/-- The full product-space R9 right-tail estimate, with the exact preparation
first moment.  No bound on the limiting law is assumed. -/
theorem switchedCouplingMeasure_rightTail_le_initialMean {p : I}
    (hp₀ : 0 < (p : ℝ)) (hp₁ : (p : ℝ) < 1)
    {t lam x : ℝ} {m : ℕ} (hm : 1 ≤ m) (ht : 0 < t)
    (hroot : tiltSum ((p : ℝ) / ((m + 1 : ℕ) : ℝ)) (m + 1) t = 1)
    (hlam : 0 < lam) (hlamroot : (p : ℝ) * (Real.exp lam - 1) = lam)
    (hx : 0 ≤ ((m + 1 : ℕ) : ℝ) / lam *
      (Real.log (((m + 1 : ℕ) : ℝ) ^ (p : ℝ)) + x))
    (hmn : m + 1 ≤ observationDeadline lam ((m + 1 : ℕ) : ℝ)
      (((m + 1 : ℕ) : ℝ) ^ (p : ℝ)) x) :
    (switchedCouplingMeasure p m).real {z |
      (x : WithTop ℝ) < switchedRescaledAbsorption p lam m z.2} ≤
    DupperUpperConst (p : ℝ) * initialMean (p : ℝ) 1 (m + 1) *
      (Real.exp (-t / ((m + 1 : ℕ) : ℝ))) ^
        observationDeadline lam ((m + 1 : ℕ) : ℝ)
          (((m + 1 : ℕ) : ℝ) ^ (p : ℝ)) x := by
  let r : ℝ := (Real.exp (-t / ((m + 1 : ℕ) : ℝ))) ^
    observationDeadline lam ((m + 1 : ℕ) : ℝ)
      (((m + 1 : ℕ) : ℝ) ^ (p : ℝ)) x
  let V : FullPath → ℝ := fun ω => windowWeight (p : ℝ) lam
    (switchedInitialWindow m ω)
  have hr : 0 ≤ r := by dsimp [r]; positivity
  have hVint : Integrable V (fullMeasure p) :=
    integrable_switchedWindowWeight hp₀ hlam hlamroot
  have hpoint (ω : FullPath) :
      (switchedWindowKernel p m ω).real {ξ |
        (x : WithTop ℝ) < switchedRescaledAbsorption p lam m ξ} ≤
        DupperUpperConst (p : ℝ) * V ω * r :=
    switchedWindowKernel_rightTail_le_R9 hp₀ hp₁ hm ht hroot hlam hlamroot hx hmn ω
  calc
    (switchedCouplingMeasure p m).real {z |
      (x : WithTop ℝ) < switchedRescaledAbsorption p lam m z.2} =
        ∫ ω, (switchedWindowKernel p m ω).real {ξ |
          (x : WithTop ℝ) < switchedRescaledAbsorption p lam m ξ}
          ∂fullMeasure p := switchedCouplingMeasure_rightTail_real hlam hx
    _ ≤ ∫ ω, DupperUpperConst (p : ℝ) * V ω * r ∂fullMeasure p := by
      apply integral_mono_of_nonneg
      · exact Filter.Eventually.of_forall fun _ => measureReal_nonneg
      · exact (hVint.const_mul (DupperUpperConst (p : ℝ))).mul_const r
      · exact Filter.Eventually.of_forall hpoint
    _ = (DupperUpperConst (p : ℝ) * r) * ∫ ω, V ω ∂fullMeasure p := by
      have hid : (fun ω => DupperUpperConst (p : ℝ) * V ω * r) =
          (fun ω => (DupperUpperConst (p : ℝ) * r) * V ω) := by
        funext ω
        ring
      rw [hid, integral_const_mul]
    _ ≤ (DupperUpperConst (p : ℝ) * r) * initialMean (p : ℝ) 1 (m + 1) := by
      apply mul_le_mul_of_nonneg_left
      · exact integral_switchedWindowWeight_le_initialMean hp₀ hp₁ hlam hlamroot
      · exact mul_nonneg (DupperUpperConst_pos (p : ℝ)).le hr
    _ = DupperUpperConst (p : ℝ) * initialMean (p : ℝ) 1 (m + 1) * r := by ring

/-- The right-tail power estimate in the manuscript's coordinates.  The finite
root is used directly: `t / lam ≥ θ`, while the proved root-gap bound controls
`M^(p * (1 - t/lam))` uniformly. -/
lemma R10_observationTime_pow_le_source {p t lam θ x : ℝ} {M : ℕ}
    (hp : 0 < p) (hp1 : p < 1) (hM : 2 ≤ M)
    (ht : 0 < t) (hroot : tiltSum (p / (M : ℝ)) M t = 1)
    (hlam : 0 < lam) (hlamroot : p * (Real.exp lam - 1) = lam)
    (hθ : θ * lam ≤ t) (hx : 0 ≤ x) :
    (Real.exp (-t / (M : ℝ))) ^
        R10.observationTime lam M ((M : ℝ) ^ p) x ≤
      ((M : ℝ) ^ p)⁻¹ * Real.exp (4 / (p * lam) + lam) *
        Real.exp (-θ * x) := by
  have hMpos : 0 < M := by omega
  have hMreal : (0 : ℝ) < M := by exact_mod_cast hMpos
  have hMone : (1 : ℝ) ≤ M := by exact_mod_cast (by omega : 1 ≤ M)
  have ha : 0 < (M : ℝ) ^ p := Real.rpow_pos_of_pos hMreal p
  have hlogM0 : 0 ≤ Real.log (M : ℝ) := Real.log_nonneg hMone
  have hlogM : Real.log (M : ℝ) ≤ M := by
    have h := Real.log_le_sub_one_of_pos hMreal
    linarith
  have hloga : Real.log ((M : ℝ) ^ p) = p * Real.log (M : ℝ) :=
    Real.log_rpow hMreal p
  have hloga0 : 0 ≤ Real.log ((M : ℝ) ^ p) := by
    rw [hloga]
    exact mul_nonneg hp.le hlogM0
  have hL : 0 ≤ Real.log ((M : ℝ) ^ p) + x := add_nonneg hloga0 hx
  obtain ⟨hgap0, hgap⟩ := finite_tilt_gap_const hp hp1 hlam hlamroot
    hMpos ht hroot
  have htl : t ≤ lam := by linarith
  obtain ⟨hδ0, hδ⟩ := R10.exponentError_nonneg_and_le
    (a := (M : ℝ) ^ p) (x := x) hMpos hlam ht.le htl hL
  have hcoef0 : 0 ≤ 1 - t / lam := by
    have : t / lam ≤ 1 := (div_le_one hlam).2 htl
    linarith
  have hgaplam : (lam - t) / lam ≤ (4 / (p ^ 2 * (M : ℝ))) / lam :=
    div_le_div_of_nonneg_right hgap hlam.le
  have hcoefid : 1 - t / lam = (lam - t) / lam := by
    field_simp [hlam.ne']
  have hlog_bound : (1 - t / lam) * Real.log ((M : ℝ) ^ p) ≤
      4 / (p * lam) := by
    calc
      (1 - t / lam) * Real.log ((M : ℝ) ^ p) =
          ((lam - t) / lam) * (p * Real.log (M : ℝ)) := by rw [hcoefid, hloga]
      _ ≤ ((4 / (p ^ 2 * (M : ℝ))) / lam) * (p * Real.log (M : ℝ)) := by
        exact mul_le_mul_of_nonneg_right hgaplam (mul_nonneg hp.le hlogM0)
      _ = (4 * Real.log (M : ℝ)) / (p * lam * (M : ℝ)) := by
        field_simp [hp.ne', hlam.ne', hMreal.ne']
      _ ≤ (4 * (M : ℝ)) / (p * lam * (M : ℝ)) := by
        apply div_le_div_of_nonneg_right _ (by positivity : 0 ≤ p * lam * (M : ℝ))
        exact mul_le_mul_of_nonneg_left hlogM (by norm_num)
      _ = 4 / (p * lam) := by
        field_simp [hp.ne', hlam.ne', hMreal.ne']
  have htM : t / (M : ℝ) ≤ lam := by
    apply (div_le_iff₀ hMreal).2
    nlinarith
  have hθx : θ * x ≤ (t / lam) * x := by
    apply mul_le_mul_of_nonneg_right _ hx
    exact (le_div_iff₀ hlam).2 hθ
  have hexponent : -x + R10.exponentError t lam M ((M : ℝ) ^ p) x ≤
      -θ * x + 4 / (p * lam) + lam := by
    calc
      -x + R10.exponentError t lam M ((M : ℝ) ^ p) x ≤
          -x + ((1 - t / lam) * (Real.log ((M : ℝ) ^ p) + x) +
            t / (M : ℝ)) := add_le_add (le_refl (-x)) hδ
      _ = -(t / lam) * x + (1 - t / lam) * Real.log ((M : ℝ) ^ p) +
          t / (M : ℝ) := by ring
      _ ≤ -θ * x + 4 / (p * lam) + lam := by linarith
  rw [R10.observationTime_pow_eq ha hMpos]
  calc
    ((M : ℝ) ^ p)⁻¹ * Real.exp (-x) *
        Real.exp (R10.exponentError t lam M ((M : ℝ) ^ p) x) =
        ((M : ℝ) ^ p)⁻¹ * Real.exp
          (-x + R10.exponentError t lam M ((M : ℝ) ^ p) x) := by
      rw [Real.exp_add]
      ring
    _ ≤ ((M : ℝ) ^ p)⁻¹ * Real.exp (-θ * x + 4 / (p * lam) + lam) := by
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexponent)
        (inv_nonneg.mpr ha.le)
    _ = ((M : ℝ) ^ p)⁻¹ * Real.exp (4 / (p * lam) + lam) *
        Real.exp (-θ * x) := by
      rw [show -θ * x + 4 / (p * lam) + lam =
        (4 / (p * lam) + lam) + -θ * x by ring, Real.exp_add]
      ring

lemma le_R10_observationTime_of_log {p t lam x : ℝ} {M : ℕ}
    (hp : 0 < p) (hp1 : p < 1) (hM : 2 ≤ M)
    (ht : 0 < t) (hroot : tiltSum (p / (M : ℝ)) M t = 1)
    (hlam : 0 < lam) (hlamroot : p * (Real.exp lam - 1) = lam)
    (hlog : lam ≤ p * Real.log (M : ℝ)) (hx : 0 ≤ x) :
    M ≤ R10.observationTime lam M ((M : ℝ) ^ p) x := by
  have hMreal : (0 : ℝ) < M := by exact_mod_cast (by omega : 0 < M)
  have hloga : Real.log ((M : ℝ) ^ p) = p * Real.log (M : ℝ) :=
    Real.log_rpow hMreal p
  obtain ⟨hgap0, hgap⟩ := finite_tilt_gap_const hp hp1 hlam hlamroot
    (by omega : 0 < M) ht hroot
  have htl : t ≤ lam := by linarith
  apply Nat.le_floor
  change (M : ℝ) ≤ (M : ℝ) / lam * (Real.log ((M : ℝ) ^ p) + x)
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ hlam).2
  apply mul_le_mul_of_nonneg_left _ hMreal.le
  rw [hloga]
  linarith

/-- **Eventual uniform R18 right-tail bound on the actual switched coupling.**
The continuous root `lam` is fixed; the statement is uniform over every finite
root `t`, every `m` beyond the explicit cutoff, and every `x ≥ 0`. -/
theorem exists_uniform_switched_rightAbsorption_bound {p : I}
    (hp₀ : 0 < (p : ℝ)) (hp₁ : (p : ℝ) < 1)
    {θ : ℝ} (hθ₀ : 0 < θ) (hθ₁ : θ < 1)
    {lam : ℝ} (hlam : 0 < lam)
    (hlamroot : (p : ℝ) * (Real.exp lam - 1) = lam) :
    ∃ K m₀, 0 ≤ K ∧ ∀ {t x : ℝ} {m : ℕ},
      m₀ ≤ m → 0 < t →
      tiltSum ((p : ℝ) / ((m + 1 : ℕ) : ℝ)) (m + 1) t = 1 →
      0 ≤ x →
      (switchedCouplingMeasure p m).real {z |
        (x : WithTop ℝ) < switchedRescaledAbsorption p lam m z.2} ≤
        K * Real.exp (-θ * x) := by
  have hloglim : Tendsto (fun M : ℕ => (p : ℝ) * Real.log (M : ℝ)) atTop atTop :=
    Filter.Tendsto.const_mul_atTop hp₀
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have hdenlim : Tendsto (fun M : ℕ => (p : ℝ) ^ 2 * (M : ℝ)) atTop atTop :=
    Filter.Tendsto.const_mul_atTop (sq_pos_of_pos hp₀) tendsto_natCast_atTop_atTop
  have hgaplim : Tendsto (fun M : ℕ => 4 / ((p : ℝ) ^ 2 * (M : ℝ)))
      atTop (𝓝 0) := hdenlim.const_div_atTop 4
  have hlogevent : ∀ᶠ M : ℕ in atTop, lam ≤ (p : ℝ) * Real.log (M : ℝ) :=
    tendsto_atTop.1 hloglim lam
  have hgapevent : ∀ᶠ M : ℕ in atTop,
      4 / ((p : ℝ) ^ 2 * (M : ℝ)) < (1 - θ) * lam := by
    exact (tendsto_order.1 hgaplim).2 _ (mul_pos (sub_pos.mpr hθ₁) hlam)
  obtain ⟨m₀, hm₀⟩ := eventually_atTop.1
    (hlogevent.and (hgapevent.and (eventually_ge_atTop 2)))
  obtain ⟨c, C, hc, hC, hmean⟩ := exists_initialMean_div_rpow_bounds
    hp₀ hp₁ (by norm_num : (-1 : ℝ) < 1)
  let K : ℝ := DupperUpperConst (p : ℝ) * C *
    Real.exp (4 / ((p : ℝ) * lam) + lam)
  have hK : 0 ≤ K := by
    dsimp [K]
    exact mul_nonneg (mul_nonneg (DupperUpperConst_pos _).le hC.le)
      (Real.exp_pos _).le
  refine ⟨K, m₀, hK, ?_⟩
  intro t x m hm htm hroot hx
  let M : ℕ := m + 1
  obtain ⟨hlargeM, hgapM, hMtwo⟩ := hm₀ M (by dsimp [M]; omega)
  have hMpos : 0 < M := by omega
  have hMreal : (0 : ℝ) < M := by exact_mod_cast hMpos
  have ha : 0 < (M : ℝ) ^ (p : ℝ) := Real.rpow_pos_of_pos hMreal _
  obtain ⟨hgap0, hgap⟩ := finite_tilt_gap_const hp₀ hp₁ hlam hlamroot
    hMpos htm hroot
  have htl : t ≤ lam := by linarith
  have hθroot : θ * lam ≤ t := by
    have hgaple : 4 / ((p : ℝ) ^ 2 * (M : ℝ)) ≤ (1 - θ) * lam := hgapM.le
    linarith
  have hmnR : M ≤ R10.observationTime lam M ((M : ℝ) ^ (p : ℝ)) x :=
    le_R10_observationTime_of_log hp₀ hp₁ hMtwo htm hroot hlam hlamroot
      hlargeM hx
  have hmn : m + 1 ≤ observationDeadline lam ((m + 1 : ℕ) : ℝ)
      (((m + 1 : ℕ) : ℝ) ^ (p : ℝ)) x := by
    simpa only [M, observationDeadline, R10.observationTime,
      R10.observationTimeReal] using hmnR
  have hlogscale : 0 ≤ Real.log (((m + 1 : ℕ) : ℝ) ^ (p : ℝ)) := by
    have hloga : Real.log (((m + 1 : ℕ) : ℝ) ^ (p : ℝ)) =
        (p : ℝ) * Real.log (((m + 1 : ℕ) : ℝ)) :=
      Real.log_rpow (by positivity) _
    rw [hloga]
    exact mul_nonneg hp₀.le (Real.log_natCast_nonneg (m + 1))
  have hdeadline_nonneg : 0 ≤ ((m + 1 : ℕ) : ℝ) / lam *
      (Real.log (((m + 1 : ℕ) : ℝ) ^ (p : ℝ)) + x) :=
    mul_nonneg (div_nonneg (by positivity) hlam.le) (add_nonneg hlogscale hx)
  have hbase := switchedCouplingMeasure_rightTail_le_initialMean
    hp₀ hp₁ (by omega : 1 ≤ m) htm hroot hlam hlamroot hdeadline_nonneg hmn
  have hpowR := R10_observationTime_pow_le_source hp₀ hp₁ hMtwo htm hroot
    hlam hlamroot hθroot hx
  have hpow : (Real.exp (-t / ((m + 1 : ℕ) : ℝ))) ^
      observationDeadline lam ((m + 1 : ℕ) : ℝ)
        (((m + 1 : ℕ) : ℝ) ^ (p : ℝ)) x ≤
      ((((m + 1 : ℕ) : ℝ) ^ (p : ℝ))⁻¹) *
        Real.exp (4 / ((p : ℝ) * lam) + lam) * Real.exp (-θ * x) := by
    simpa only [M, observationDeadline, R10.observationTime,
      R10.observationTimeReal] using hpowR
  have hmeanM : initialMean (p : ℝ) 1 M ≤ C * (M : ℝ) ^ (p : ℝ) := by
    have h := (hmean (n := M) (by omega)).2
    rw [mul_one] at h
    exact (div_le_iff₀ ha).1 h
  have hr : 0 ≤ (Real.exp (-t / ((m + 1 : ℕ) : ℝ))) ^
      observationDeadline lam ((m + 1 : ℕ) : ℝ)
        (((m + 1 : ℕ) : ℝ) ^ (p : ℝ)) x := by positivity
  calc
    (switchedCouplingMeasure p m).real {z |
      (x : WithTop ℝ) < switchedRescaledAbsorption p lam m z.2} ≤
        DupperUpperConst (p : ℝ) * initialMean (p : ℝ) 1 (m + 1) *
          (Real.exp (-t / ((m + 1 : ℕ) : ℝ))) ^
            observationDeadline lam ((m + 1 : ℕ) : ℝ)
              (((m + 1 : ℕ) : ℝ) ^ (p : ℝ)) x := hbase
    _ ≤ DupperUpperConst (p : ℝ) * (C * (M : ℝ) ^ (p : ℝ)) *
          (Real.exp (-t / ((m + 1 : ℕ) : ℝ))) ^
            observationDeadline lam ((m + 1 : ℕ) : ℝ)
              (((m + 1 : ℕ) : ℝ) ^ (p : ℝ)) x := by
      apply mul_le_mul_of_nonneg_right _ hr
      exact mul_le_mul_of_nonneg_left hmeanM (DupperUpperConst_pos _).le
    _ ≤ DupperUpperConst (p : ℝ) * (C * (M : ℝ) ^ (p : ℝ)) *
        ((((M : ℝ) ^ (p : ℝ))⁻¹) * Real.exp (4 / ((p : ℝ) * lam) + lam) *
          Real.exp (-θ * x)) := by
      apply mul_le_mul_of_nonneg_left hpow
      exact mul_nonneg (DupperUpperConst_pos _).le (mul_nonneg hC.le ha.le)
    _ = K * Real.exp (-θ * x) := by
      dsimp [K]
      field_simp [ha.ne']

/-- Root-free form of the eventual switched right-tail estimate. -/
theorem exists_uniform_switched_rightAbsorption_bound_rootFree {p : I}
    (hp₀ : 0 < (p : ℝ)) (hp₁ : (p : ℝ) < 1)
    {θ : ℝ} (hθ₀ : 0 < θ) (hθ₁ : θ < 1)
    {lam : ℝ} (hlam : 0 < lam)
    (hlamroot : (p : ℝ) * (Real.exp lam - 1) = lam) :
    ∃ K m₀, 0 ≤ K ∧ ∀ {x : ℝ} {m : ℕ},
      m₀ ≤ m → 0 ≤ x →
      (switchedCouplingMeasure p m).real {z |
        (x : WithTop ℝ) < switchedRescaledAbsorption p lam m z.2} ≤
        K * Real.exp (-θ * x) := by
  obtain ⟨K, m₀, hK, hbound⟩ := exists_uniform_switched_rightAbsorption_bound
    hp₀ hp₁ hθ₀ hθ₁ hlam hlamroot
  refine ⟨K, m₀ + 2, hK, ?_⟩
  intro x m hm hx
  obtain ⟨t, ht, hroot, hgap0, hgap⟩ := exists_discrete_root_eq_approx
    hp₀ hp₁ hlam hlamroot (by omega : 2 ≤ m + 1)
  exact hbound (by omega) ht hroot hx

/-- The R18 right-tail corollary with its continuous rate constructed from
`p`, rather than supplied as an additional premise. -/
theorem exists_uniform_switched_rightAbsorption_bound_canonical {p : I}
    (hp₀ : 0 < (p : ℝ)) (hp₁ : (p : ℝ) < 1)
    {θ : ℝ} (hθ₀ : 0 < θ) (hθ₁ : θ < 1) :
    ∃ lam K m₀, 0 < lam ∧ (p : ℝ) * (Real.exp lam - 1) = lam ∧
      0 ≤ K ∧ ∀ {x : ℝ} {m : ℕ},
        m₀ ≤ m → 0 ≤ x →
        (switchedCouplingMeasure p m).real {z |
          (x : WithTop ℝ) < switchedRescaledAbsorption p lam m z.2} ≤
          K * Real.exp (-θ * x) := by
  obtain ⟨lam, hlam, hbdd, hweight⟩ := exists_weight_one hp₀ hp₁
  have hlamroot : (p : ℝ) * (Real.exp lam - 1) = lam :=
    (weight_one_iff hlam.ne').mp hweight
  obtain ⟨K, m₀, hK, hbound⟩ :=
    exists_uniform_switched_rightAbsorption_bound_rootFree
      hp₀ hp₁ hθ₀ hθ₁ hlam hlamroot
  exact ⟨lam, K, m₀, hlam, hlamroot, hK, hbound⟩

end Berw
