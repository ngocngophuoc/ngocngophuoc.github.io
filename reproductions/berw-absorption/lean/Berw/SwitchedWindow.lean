import Berw.R18FullHistory
import Berw.GlobalAbsorption
import Berw.TheoremCProcess
import Berw.FullEmpirical
import Berw.TheoremCStep1

/-!
# The full-history / finite-window switch

The first `m + 1` bits of the full-memory BERW are the initial binary window.
Fresh later choices have the canonical labelled-window law.  All indices are
zero-based internally, so the source memory length `m` is `m + 1` here.
-/

open scoped BigOperators ENNReal NNReal Topology unitInterval
open Filter MeasureTheory ProbabilityTheory Preorder Set

namespace Berw

set_option autoImplicit false

local instance optionFinSwitchMeasurableSpace (m : ℕ) :
    MeasurableSpace (Option (Fin m)) := ⊤

local instance windowSwitchMeasurableSpace (m : ℕ) (ι : Type*) :
    MeasurableSpace (Window m ι) := ⊤

/-- The finite binary prefix used at the switch. -/
def switchedInitialBits (m : ℕ) (ω : FullPath) : Fin (m + 1) → Bool :=
  fun j => ω j.1

/-- The initial window, with distinct labels given by physical positions. -/
def switchedInitialWindow (m : ℕ) (ω : FullPath) : Window (m + 1) (Fin (m + 1)) :=
  initialWindow (switchedInitialBits m ω)

lemma measurable_switchedInitialBits (m : ℕ) :
    Measurable (switchedInitialBits m) := by
  apply measurable_pi_lambda
  intro j
  exact measurable_pi_apply j.1

lemma measurable_switchedInitialWindow (m : ℕ) :
    Measurable (switchedInitialWindow m) := by
  exact (measurable_of_countable initialWindow).comp (measurable_switchedInitialBits m)

section SwitchedLaw

variable (p : I) (m : ℕ)

/-- On a finite binary prefix, the fresh post-switch path law is a kernel
because the prefix space is countable. -/
noncomputable def switchedWindowPrefixKernel :
    Kernel (Fin (m + 1) → Bool) (ℕ → Window (m + 1) (Fin (m + 1))) := by
  classical
  exact Kernel.ofFunOfCountable fun η =>
    berwPathMeasure (initialWindow η)
      (unitInterval.toNNReal p / ((m + 1 : ℕ) : NNReal))
      (birthParam_mul_le (unitInterval.toNNReal p) p.2.2)

instance : IsMarkovKernel (switchedWindowPrefixKernel p m) := by
  classical
  constructor
  intro η
  change IsProbabilityMeasure
    (berwPathMeasure (initialWindow η)
      (unitInterval.toNNReal p / ((m + 1 : ℕ) : NNReal))
      (birthParam_mul_le (unitInterval.toNNReal p) p.2.2))
  infer_instance

/-- Pull the finite-prefix kernel back to the full-history probability space. -/
noncomputable def switchedWindowKernel :
    Kernel FullPath (ℕ → Window (m + 1) (Fin (m + 1))) :=
  (switchedWindowPrefixKernel p m).comp
    (Kernel.deterministic (switchedInitialBits m) (measurable_switchedInitialBits m))

instance : IsMarkovKernel (switchedWindowKernel p m) := by
  unfold switchedWindowKernel
  infer_instance

lemma switchedWindowKernel_apply (ω : FullPath) :
    switchedWindowKernel p m ω =
      berwPathMeasure (switchedInitialWindow m ω)
        (unitInterval.toNNReal p / ((m + 1 : ℕ) : NNReal))
        (birthParam_mul_le (unitInterval.toNNReal p) p.2.2) := by
  unfold switchedWindowKernel
  rw [Kernel.comp_apply, Kernel.deterministic_apply,
    Measure.dirac_bind (switchedWindowPrefixKernel p m).measurable]
  rfl

/-- A common probability space for the entire preparation history and the
fresh finite-window continuation. -/
noncomputable def switchedCouplingMeasure :
    Measure (FullPath × (ℕ → Window (m + 1) (Fin (m + 1)))) :=
  (fullMeasure p) ⊗ₘ switchedWindowKernel p m

instance : IsProbabilityMeasure (switchedCouplingMeasure p m) := by
  unfold switchedCouplingMeasure
  infer_instance

end SwitchedLaw

/-- The initial occupancy is precisely the number of ones in the preparation
prefix. -/
lemma occupancy_switchedInitialWindow (m : ℕ) (ω : FullPath) :
    occupancy (switchedInitialWindow m ω) = fullCountAt (m + 1) ω := by
  classical
  let f : ℕ → ℕ := fun j => stepBit (ω j)
  rw [fullCountAt_eq_sum_range]
  unfold occupancy switchedInitialWindow initialWindow switchedInitialBits
  calc
    _ = ∑ j : Fin (m + 1), f j.1 := by
      apply Finset.sum_congr rfl
      intro j _hj
      cases h : ω j.1 <;> simp [h, f, stepBit]
    _ = ∑ j ∈ Finset.range (m + 1), f j := Fin.sum_univ_eq_sum_range f (m + 1)
    _ = _ := rfl

/-- Positional weights of the switched initial window in zero-based range
coordinates. -/
lemma windowWeight_switchedInitialWindow (p lam : ℝ) (m : ℕ) (ω : FullPath) :
    windowWeight p lam (switchedInitialWindow m ω) =
      ∑ j ∈ Finset.range (m + 1), (stepBit (ω j) : ℝ) *
        weight p lam (((j + 1 : ℕ) : ℝ) / (m + 1)) := by
  classical
  let f : ℕ → ℝ := fun j => (stepBit (ω j) : ℝ) *
    weight p lam (((j + 1 : ℕ) : ℝ) / (m + 1))
  unfold windowWeight switchedInitialWindow initialWindow switchedInitialBits
  calc
    _ = ∑ j : Fin (m + 1), f j.1 := by
      apply Finset.sum_congr rfl
      intro j _hj
      cases h : ω j.1 <;> simp [h, f, stepBit]
    _ = ∑ j ∈ Finset.range (m + 1), f j := Fin.sum_univ_eq_sum_range f (m + 1)
    _ = _ := rfl

/-- The number of ones between two full-history times is the sum on the
corresponding half-open index interval. -/
lemma fullCountAt_sub_eq_sum_Ico {L M : ℕ} (hLM : L ≤ M) (ω : FullPath) :
    fullCountAt M ω - fullCountAt L ω =
      ∑ j ∈ Finset.Ico L M, stepBit (ω j) := by
  rw [fullCountAt_eq_sum_range, fullCountAt_eq_sum_range]
  have h := Finset.sum_range_add_sum_Ico (fun j => stepBit (ω j)) hLM
  omega

lemma weight_nonneg_of_nonneg {p lam s : ℝ} (hp : 0 ≤ p) (hlam : 0 ≤ lam)
    (hs : 0 ≤ s) : 0 ≤ weight p lam s :=
  (mul_nonneg hp hs).trans (mul_le_weight_of_nonneg hp hlam hs)

/-- Positional weight is nondecreasing on the nonnegative half-line. -/
lemma weight_mono_of_nonneg {p lam : ℝ} (hp : 0 ≤ p) (hlam : 0 ≤ lam) :
    MonotoneOn (weight p lam) (Set.Ici 0) := by
  intro s hs t _ht hst
  by_cases hzero : lam = 0
  · subst lam
    simpa [weight] using mul_le_mul_of_nonneg_left hst hp
  · have hlampos : 0 < lam := lt_of_le_of_ne hlam (Ne.symm hzero)
    rw [weight_eq_closed_form hzero, weight_eq_closed_form hzero]
    apply div_le_div_of_nonneg_right _ hlampos.le
    apply mul_le_mul_of_nonneg_left _ hp
    exact sub_le_sub_right (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left hst hlam)) 1

/-- Every one after time `L` has weight at least `weight p lam s`, provided
that position threshold lies below `(L+1)/M`.  Summing gives the switched
initial-weight lower bound with natural subtraction in the count. -/
lemma weight_mul_fullCountAt_sub_le_windowWeight {p lam s : ℝ}
    (hp : 0 ≤ p) (hlam : 0 ≤ lam) (hs : 0 ≤ s)
    {L M : ℕ} (hLM : L < M)
    (hsM : s ≤ ((L + 1 : ℕ) : ℝ) / M) (ω : FullPath) :
    weight p lam s * ((fullCountAt M ω - fullCountAt L ω : ℕ) : ℝ) ≤
      ∑ j ∈ Finset.range M, (stepBit (ω j) : ℝ) *
        weight p lam (((j + 1 : ℕ) : ℝ) / M) := by
  classical
  have hMpos : 0 < M := by omega
  have hweight (j : ℕ) (hj : j ∈ Finset.Ico L M) :
      weight p lam s ≤ weight p lam (((j + 1 : ℕ) : ℝ) / M) := by
    apply weight_mono_of_nonneg hp hlam hs
    · change 0 ≤ (((j + 1 : ℕ) : ℝ) / M)
      positivity
    · apply hsM.trans
      have hLj : L ≤ j := (Finset.mem_Ico.mp hj).1
      gcongr
  rw [fullCountAt_sub_eq_sum_Ico hLM.le ω, Nat.cast_sum, Finset.mul_sum]
  calc
    (∑ j ∈ Finset.Ico L M, weight p lam s * (stepBit (ω j) : ℝ)) ≤
        ∑ j ∈ Finset.Ico L M, (stepBit (ω j) : ℝ) *
          weight p lam (((j + 1 : ℕ) : ℝ) / M) := by
      apply Finset.sum_le_sum
      intro j hj
      have hw := hweight j hj
      calc
        weight p lam s * (stepBit (ω j) : ℝ) =
            (stepBit (ω j) : ℝ) * weight p lam s := mul_comm _ _
        _ ≤ (stepBit (ω j) : ℝ) * weight p lam (((j + 1 : ℕ) : ℝ) / M) :=
          mul_le_mul_of_nonneg_left (by
            simpa only [Nat.cast_add, Nat.cast_one] using hw) (Nat.cast_nonneg _)
    _ ≤ ∑ j ∈ Finset.range M, (stepBit (ω j) : ℝ) *
          weight p lam (((j + 1 : ℕ) : ℝ) / M) := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro j hj
        exact Finset.mem_range.mpr (Finset.mem_Ico.mp hj).2
      · intro j _hj _hnot
        exact mul_nonneg (Nat.cast_nonneg _)
          (weight_nonneg_of_nonneg hp hlam (by positivity))

/-- **The switched-window weight domination used in Lemma 5.3.**  The source
memory length is `m+1`, and its lower cutoff is `floor ((m+1)/2)`. -/
theorem switched_weight_ge_half_increment {p lam : ℝ}
    (hp : 0 ≤ p) (hlam : 0 ≤ lam) {m : ℕ} (hm : 1 ≤ m) (ω : FullPath) :
    weight p lam (1 / 2 : ℝ) *
        ((fullCountAt (m + 1) ω - fullCountAt ((m + 1) / 2) ω : ℕ) : ℝ) ≤
      windowWeight p lam (switchedInitialWindow m ω) := by
  have hMpos : (0 : ℝ) < m + 1 := by positivity
  have hfrac : (1 / 2 : ℝ) ≤ ((((m + 1) / 2 + 1 : ℕ) : ℝ) / (m + 1)) := by
    rw [le_div_iff₀ hMpos]
    have hnat : m + 1 ≤ 2 * ((m + 1) / 2 + 1) := by omega
    have hreal : (m + 1 : ℝ) ≤ 2 * ((((m + 1) / 2 + 1 : ℕ) : ℝ)) := by
      exact_mod_cast hnat
    norm_num only [Nat.cast_add, Nat.cast_one] at hreal ⊢
    nlinarith
  have hbound := weight_mul_fullCountAt_sub_le_windowWeight
    (s := (1 / 2 : ℝ)) hp hlam (by norm_num)
    (L := (m + 1) / 2) (M := m + 1) (by omega)
    (by simpa only [Nat.cast_add, Nat.cast_one] using hfrac) ω
  rw [windowWeight_switchedInitialWindow]
  simpa only [Nat.cast_add, Nat.cast_one] using hbound

/-- The source fluctuation `L_m`: the continuation's absorption time is `T =
τ_m-m`, and the scale is `m^p`.  It is extended because a general path need
not absorb. -/
noncomputable def switchedRescaledAbsorption (p : I) (lam : ℝ) (m : ℕ)
    (ξ : ℕ → Window (m + 1) (Fin (m + 1))) : WithTop ℝ :=
  rescaledDeathTime lam ((m + 1 : ℕ) : ℝ) (((m + 1 : ℕ) : ℝ) ^ (p : ℝ))
    (absorptionTime ξ)

/-- Finite deadlines for total absorption are measurable on the full path
space, without any update or almost-sure-absorption hypothesis. -/
lemma measurableSet_absorptionTime_le_nat {m : ℕ} (n : ℕ) :
    MeasurableSet {ξ : ℕ → Window (m + 1) (Fin (m + 1)) |
      absorptionTime ξ ≤ (n : WithTop ℕ)} := by
  have hmeas (j : ℕ) : MeasurableSet
      {ξ : ℕ → Window (m + 1) (Fin (m + 1)) | occupancy (ξ j) = 0} := by
    exact (measurable_of_finite (fun η : Window (m + 1) (Fin (m + 1)) =>
      occupancy η)).comp (measurable_pi_apply j) (MeasurableSet.singleton 0)
  have hset : {ξ : ℕ → Window (m + 1) (Fin (m + 1)) |
      absorptionTime ξ ≤ (n : WithTop ℕ)} =
      ⋃ j ∈ Finset.range (n + 1), {ξ | occupancy (ξ j) = 0} := by
    ext ξ
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_range, exists_prop]
    calc
      _ ↔ ∃ j ≤ n, occupancy (ξ j) ∈ ({0} : Set ℕ) :=
        MeasureTheory.hittingAfter_bot_le_iff
      _ ↔ _ := by
        constructor
        · rintro ⟨j, hj, hzero⟩
          exact ⟨j, by omega, hzero⟩
        · rintro ⟨j, hj, hzero⟩
          exact ⟨j, by omega, hzero⟩
  rw [hset]
  exact Finset.measurableSet_biUnion _ fun j _hj => hmeas j

/-- The finite-height `L_m` event is exactly the absorption deadline event. -/
lemma switchedRescaledAbsorption_le_neg_iff {p : I} {lam x : ℝ} {m : ℕ}
    (hlam : 0 < lam)
    (hx : 0 ≤ ((m + 1 : ℕ) : ℝ) / lam *
      (Real.log (((m + 1 : ℕ) : ℝ) ^ (p : ℝ)) + -x))
    (ξ : ℕ → Window (m + 1) (Fin (m + 1))) :
    switchedRescaledAbsorption p lam m ξ ≤ ((-x : ℝ) : WithTop ℝ) ↔
      absorptionTime ξ ≤
        (observationDeadline lam ((m + 1 : ℕ) : ℝ)
          (((m + 1 : ℕ) : ℝ) ^ (p : ℝ)) (-x) : WithTop ℕ) := by
  exact rescaledDeathTime_le_coe_iff _ _ _ _ hlam (by positivity) hx _

lemma measurableSet_switchedRescaledAbsorption_le_neg {p : I} {lam x : ℝ}
    {m : ℕ} (hlam : 0 < lam)
    (hx : 0 ≤ ((m + 1 : ℕ) : ℝ) / lam *
      (Real.log (((m + 1 : ℕ) : ℝ) ^ (p : ℝ)) + -x)) :
    MeasurableSet {ξ : ℕ → Window (m + 1) (Fin (m + 1)) |
      switchedRescaledAbsorption p lam m ξ ≤ ((-x : ℝ) : WithTop ℝ)} := by
  have hset : {ξ : ℕ → Window (m + 1) (Fin (m + 1)) |
      switchedRescaledAbsorption p lam m ξ ≤ ((-x : ℝ) : WithTop ℝ)} =
      {ξ | absorptionTime ξ ≤
        (observationDeadline lam ((m + 1 : ℕ) : ℝ)
          (((m + 1 : ℕ) : ℝ) ^ (p : ℝ)) (-x) : WithTop ℕ)} := by
    ext ξ
    exact switchedRescaledAbsorption_le_neg_iff hlam hx ξ
  rw [hset]
  exact measurableSet_absorptionTime_le_nat _

/-- R9's occupancy event is the total-absorption event almost surely under
every conditional switched path law. -/
lemma switchedWindowKernel_absorption_real (p : I) (m n : ℕ) (ω : FullPath) :
    (switchedWindowKernel p m ω).real {ξ | absorptionTime ξ ≤ (n : WithTop ℕ)} =
      (trajectory (switchedInitialWindow m ω)
        (unitInterval.toNNReal p / ((m + 1 : ℕ) : NNReal))
        (birthParam_mul_le (unitInterval.toNNReal p) p.2.2) n).toMeasure.real
          {ξ | occupancy ξ = 0} := by
  rw [switchedWindowKernel_apply, measureReal_def, measureReal_def]
  have hsets : {ξ : ℕ → Window (m + 1) (Fin (m + 1)) |
      absorptionTime ξ ≤ (n : WithTop ℕ)} =ᵐ[
        berwPathMeasure (switchedInitialWindow m ω)
          (unitInterval.toNNReal p / ((m + 1 : ℕ) : NNReal))
          (birthParam_mul_le (unitInterval.toNNReal p) p.2.2)]
      {ξ | occupancy (ξ n) = 0} := by
    filter_upwards [ae_isBERWPath_berwPathMeasure (switchedInitialWindow m ω)
      (unitInterval.toNNReal p / ((m + 1 : ℕ) : NNReal))
      (birthParam_mul_le (unitInterval.toNNReal p) p.2.2)] with ξ hξ
    exact propext (absorptionTime_le_nat_iff hξ n)
  rw [measure_congr hsets]
  have hmarg := berwPathMeasure_marginal (switchedInitialWindow m ω)
    (unitInterval.toNNReal p / ((m + 1 : ℕ) : NNReal))
    (birthParam_mul_le (unitInterval.toNNReal p) p.2.2) n
  rw [← hmarg]
  rw [Measure.map_apply (measurable_pi_apply n)
    (MeasurableSet.of_discrete : MeasurableSet
      {ξ : Window (m + 1) (Fin (m + 1)) | occupancy ξ = 0})]
  rfl

/-- The switched `L_m ≤ -x` probability is R9's genuine finite-time occupancy
probability. -/
lemma switchedWindowKernel_rescaledAbsorption_real {p : I} {lam x : ℝ} {m : ℕ}
    (hlam : 0 < lam)
    (hx : 0 ≤ ((m + 1 : ℕ) : ℝ) / lam *
      (Real.log (((m + 1 : ℕ) : ℝ) ^ (p : ℝ)) + -x)) (ω : FullPath) :
    (switchedWindowKernel p m ω).real {ξ |
      switchedRescaledAbsorption p lam m ξ ≤ ((-x : ℝ) : WithTop ℝ)} =
    (switchedWindowKernel p m ω).real {ξ | absorptionTime ξ ≤
      (observationDeadline lam ((m + 1 : ℕ) : ℝ)
        (((m + 1 : ℕ) : ℝ) ^ (p : ℝ)) (-x) : WithTop ℕ)} := by
  rw [measureReal_def, measureReal_def]
  congr 1
  apply measure_congr
  filter_upwards [] with ξ
  exact propext (switchedRescaledAbsorption_le_neg_iff hlam hx ξ)

/-- R9 transported to the actual finite-height switched absorption event. -/
theorem switchedWindowKernel_rescaledAbsorption_le_R9 {p : I}
    (hp₀ : 0 < (p : ℝ)) (hp₁ : (p : ℝ) < 1)
    {t lam x : ℝ} {m : ℕ} (ht : 0 < t)
    (hroot : tiltSum ((p : ℝ) / ((m + 1 : ℕ) : ℝ)) (m + 1) t = 1)
    (hlam : 0 < lam) (hlamroot : (p : ℝ) * (Real.exp lam - 1) = lam)
    (hx : 0 ≤ ((m + 1 : ℕ) : ℝ) / lam *
      (Real.log (((m + 1 : ℕ) : ℝ) ^ (p : ℝ)) + -x)) (ω : FullPath) :
    (switchedWindowKernel p m ω).real {ξ |
      switchedRescaledAbsorption p lam m ξ ≤ ((-x : ℝ) : WithTop ℝ)} ≤
    Real.exp (-(R9LowerConst (p : ℝ) *
      windowWeight (p : ℝ) lam (switchedInitialWindow m ω) *
      (Real.exp (-t / ((m + 1 : ℕ) : ℝ))) ^
        observationDeadline lam ((m + 1 : ℕ) : ℝ)
          (((m + 1 : ℕ) : ℝ) ^ (p : ℝ)) (-x))) := by
  rw [switchedWindowKernel_rescaledAbsorption_real hlam hx,
    switchedWindowKernel_absorption_real]
  exact R9_absorption_bound (p := unitInterval.toNNReal p)
    (by exact_mod_cast hp₀) (by exact_mod_cast hp₁) ht hroot hlam hlamroot
    (switchedInitialWindow m ω)

/-- Real absorption probabilities on the common product space are exactly the
preparation-average of the conditional continuation probabilities. -/
lemma switchedCouplingMeasure_rescaledAbsorption_real {p : I} {lam x : ℝ}
    {m : ℕ} (hlam : 0 < lam)
    (hx : 0 ≤ ((m + 1 : ℕ) : ℝ) / lam *
      (Real.log (((m + 1 : ℕ) : ℝ) ^ (p : ℝ)) + -x)) :
    (switchedCouplingMeasure p m).real {z |
      switchedRescaledAbsorption p lam m z.2 ≤ ((-x : ℝ) : WithTop ℝ)} =
      ∫ ω, (switchedWindowKernel p m ω).real {ξ |
        switchedRescaledAbsorption p lam m ξ ≤ ((-x : ℝ) : WithTop ℝ)}
        ∂fullMeasure p := by
  let E : Set (FullPath × (ℕ → Window (m + 1) (Fin (m + 1)))) :=
    {z | switchedRescaledAbsorption p lam m z.2 ≤ ((-x : ℝ) : WithTop ℝ)}
  have hF : MeasurableSet {ξ : ℕ → Window (m + 1) (Fin (m + 1)) |
      switchedRescaledAbsorption p lam m ξ ≤ ((-x : ℝ) : WithTop ℝ)} :=
    measurableSet_switchedRescaledAbsorption_le_neg hlam hx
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

/-- Pointwise on the preparation path, combine R9 with the second-half
positional-weight domination. -/
lemma switchedWindowKernel_rescaledAbsorption_le_exp_increment {p : I}
    (hp₀ : 0 < (p : ℝ)) (hp₁ : (p : ℝ) < 1)
    {t lam x u : ℝ} {m : ℕ} (hm : 1 ≤ m) (ht : 0 < t)
    (hroot : tiltSum ((p : ℝ) / ((m + 1 : ℕ) : ℝ)) (m + 1) t = 1)
    (hlam : 0 < lam) (hlamroot : (p : ℝ) * (Real.exp lam - 1) = lam)
    (hx : 0 ≤ ((m + 1 : ℕ) : ℝ) / lam *
      (Real.log (((m + 1 : ℕ) : ℝ) ^ (p : ℝ)) + -x))
    (hu : 0 ≤ u)
    (hur : u ≤ (Real.exp (-t / ((m + 1 : ℕ) : ℝ))) ^
      observationDeadline lam ((m + 1 : ℕ) : ℝ)
        (((m + 1 : ℕ) : ℝ) ^ (p : ℝ)) (-x)) (ω : FullPath) :
    (switchedWindowKernel p m ω).real {ξ |
      switchedRescaledAbsorption p lam m ξ ≤ ((-x : ℝ) : WithTop ℝ)} ≤
    Real.exp (-(R9LowerConst (p : ℝ) * (weight (p : ℝ) lam (1 / 2 : ℝ) * u)) *
      ((fullCountAt (m + 1) ω - fullCountAt ((m + 1) / 2) ω : ℕ) : ℝ)) := by
  let c : ℝ := R9LowerConst (p : ℝ)
  let w : ℝ := weight (p : ℝ) lam (1 / 2 : ℝ)
  let r : ℝ := (Real.exp (-t / ((m + 1 : ℕ) : ℝ))) ^
    observationDeadline lam ((m + 1 : ℕ) : ℝ)
      (((m + 1 : ℕ) : ℝ) ^ (p : ℝ)) (-x)
  let D : ℝ := ((fullCountAt (m + 1) ω - fullCountAt ((m + 1) / 2) ω : ℕ) : ℝ)
  let V : ℝ := windowWeight (p : ℝ) lam (switchedInitialWindow m ω)
  have hc : 0 ≤ c := (R9LowerConst_pos hp₀ hp₁).le
  have hw : 0 ≤ w := weight_nonneg_of_nonneg hp₀.le hlam.le (by norm_num)
  have hD : 0 ≤ D := Nat.cast_nonneg _
  have hr : 0 ≤ r := by dsimp [r]; positivity
  have hVD : w * D ≤ V := switched_weight_ge_half_increment hp₀.le hlam.le hm ω
  have hV : 0 ≤ V := (mul_nonneg hw hD).trans hVD
  have hmain := switchedWindowKernel_rescaledAbsorption_le_R9
    hp₀ hp₁ ht hroot hlam hlamroot hx ω
  apply hmain.trans
  apply Real.exp_le_exp.mpr
  have hmul : c * (w * u) * D ≤ c * V * r := by
    calc
      c * (w * u) * D = (c * (w * D)) * u := by ring
      _ ≤ (c * V) * r := by
        apply mul_le_mul
        · exact mul_le_mul_of_nonneg_left hVD hc
        · exact hur
        · exact hu
        · exact mul_nonneg hc hV
      _ = c * V * r := by ring
  dsimp only [c, w, r, D, V] at hmul
  nlinarith [hmul]


/-- **A uniform finite left-tail estimate on the actual switched coupling.**
This is the R9+R18 left-tail block of Lemma 5.3.  It deliberately keeps the
finite cutoff and the power lower bound on `r^n` explicit; it does not assert
the later asymptotic simplification of the R18 rate. -/
theorem exists_uniform_switched_leftAbsorption_bound {p : I}
    (hp₀ : 0 < (p : ℝ)) (hp₁ : (p : ℝ) < 1)
    {θ : ℝ} (hθ₀ : 0 < θ) (hθ₁ : θ < 1) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {t lam x u : ℝ} {m : ℕ},
      3 ≤ m → 0 < t →
      tiltSum ((p : ℝ) / ((m + 1 : ℕ) : ℝ)) (m + 1) t = 1 →
      0 < lam → (p : ℝ) * (Real.exp lam - 1) = lam →
      0 ≤ ((m + 1 : ℕ) : ℝ) / lam *
        (Real.log (((m + 1 : ℕ) : ℝ) ^ (p : ℝ)) + -x) →
      0 < u → u ≤ 1 →
      u ≤ (Real.exp (-t / ((m + 1 : ℕ) : ℝ))) ^
        observationDeadline lam ((m + 1 : ℕ) : ℝ)
          (((m + 1 : ℕ) : ℝ) ^ (p : ℝ)) (-x) →
      (switchedCouplingMeasure p m).real {z |
        switchedRescaledAbsorption p lam m z.2 ≤ ((-x : ℝ) : WithTop ℝ)} ≤
      K * (R18Rate p (R9LowerConst (p : ℝ))
        (weight (p : ℝ) lam (1 / 2 : ℝ) * u) ((m + 1) / 2) (m + 1)) ^ (-θ) *
        ((((m + 1) / 2 : ℕ) : ℝ) ^ (p : ℝ)) ^ (-θ) := by
  obtain ⟨K, hK, hbound⟩ := exists_uniform_R18_increment_bound hp₀ hp₁ hθ₀ hθ₁
  refine ⟨K, hK, ?_⟩
  intro t lam x u m hm ht hroot hlam hlamroot hx hu hu₁ hur
  let M : ℕ := m + 1
  let L : ℕ := M / 2
  let c : ℝ := R9LowerConst (p : ℝ)
  let w : ℝ := weight (p : ℝ) lam (1 / 2 : ℝ)
  let F : FullPath → ℝ := fun ω => Real.exp (-(c * (w * u)) *
    ((fullCountAt M ω - fullCountAt L ω : ℕ) : ℝ))
  have hM : 4 ≤ M := by omega
  have hL : 1 ≤ L := by dsimp [L]; omega
  have hLM : L < M := by dsimp [L]; omega
  have hc : 0 < c := R9LowerConst_pos hp₀ hp₁
  have hw : 0 < w := by
    apply (mul_pos hp₀ (by norm_num : (0 : ℝ) < 1 / 2)).trans_le
    exact mul_le_weight_of_nonneg hp₀.le hlam.le (by norm_num)
  have hwle : w ≤ 1 := by
    calc
      w ≤ weight (p : ℝ) lam 1 := by
        apply weight_mono_of_nonneg hp₀.le hlam.le (by norm_num : (0 : ℝ) ≤ 1 / 2)
        · norm_num
        · norm_num
      _ = 1 := weight_one hlam.ne' hlamroot
  have hwu : 0 < w * u := mul_pos hw hu
  have hwu₁ : w * u ≤ 1 := by
    calc
      w * u ≤ 1 * 1 := mul_le_mul hwle hu₁ hu.le zero_le_one
      _ = 1 := one_mul 1
  have hcount (N : ℕ) (hN : 1 ≤ N) (ω : FullPath) :
      fullCountAt N ω = prefixCount (N - 1) ω := by
    simpa only [Nat.sub_add_cancel hN] using fullCountAt_succ (N - 1) ω
  have hFeq : F = expFuture (L - 1) (M - 1) (c * (w * u)) := by
    funext ω
    dsimp [F, expFuture, futureCount]
    rw [hcount M (by omega) ω, hcount L hL ω]
  have hFint : Integrable F (fullMeasure p) := by
    rw [hFeq]
    exact integrable_expFuture p (mul_nonneg hc.le (mul_nonneg hw.le hu.le))
      (by omega : L - 1 ≤ M - 1)
  have hR := hbound (c := c) (u := w * u) hc hwu hwu₁ hL hLM
  calc
    (switchedCouplingMeasure p m).real {z |
      switchedRescaledAbsorption p lam m z.2 ≤ ((-x : ℝ) : WithTop ℝ)} =
        ∫ ω, (switchedWindowKernel p m ω).real {ξ |
          switchedRescaledAbsorption p lam m ξ ≤ ((-x : ℝ) : WithTop ℝ)}
          ∂fullMeasure p := switchedCouplingMeasure_rescaledAbsorption_real hlam hx
    _ ≤ ∫ ω, F ω ∂fullMeasure p := by
      apply integral_mono_of_nonneg
      · exact Filter.Eventually.of_forall fun _ => measureReal_nonneg
      · exact hFint
      · exact Filter.Eventually.of_forall fun ω =>
          switchedWindowKernel_rescaledAbsorption_le_exp_increment
            hp₀ hp₁ (by omega) ht hroot hlam hlamroot hx hu.le hur ω
    _ ≤ K * (R18Rate p c (w * u) L M) ^ (-θ) *
        (((L : ℝ) ^ (p : ℝ)) ^ (-θ)) := hR

end Berw
