import Berw.ActualActivity
import Berw.FullEmpirical
import Berw.FullUI
import Berw.FullMGF

/-!
# R17 after the random full-history switch

The physical window has `m + 1` slots.  `switchedWindow m ω` is exactly
`(Y_1, ..., Y_{m+1})` in the source's zero-based implementation.  No observed
set or thinned set is used here: every initially active label is retained.
-/

namespace Berw.R17

open scoped BigOperators ENNReal NNReal Topology unitInterval BoundedContinuousFunction
open Filter MeasureTheory ProbabilityTheory Set
open Berw

set_option autoImplicit false
set_option maxHeartbeats 800000

/-- The genuine initial labelled window read from a full-history path. -/
def switchedWindow (m : ℕ) (ω : FullPath) :
    Window (m + 1) (Fin (m + 1)) :=
  initialWindow (fun j => ω j.1)

/-- Its binary projection is the full-history prefix itself. -/
lemma binaryWindow_switchedWindow (m : ℕ) (ω : FullPath) :
    binaryWindow (switchedWindow m ω) = (fun j : Fin (m + 1) => ω j.1) := by
  funext j
  cases h : ω j.1 <;> simp [switchedWindow, initialWindow, binaryWindow, h]

lemma remainingWeight_switchedWindow (m : ℕ) (ω : FullPath) :
    remainingWeight (binaryWindow (switchedWindow m ω)) =
      ∑ j : Fin (m + 1), (j.1 + 1) * stepBit (ω j.1) := by
  rw [binaryWindow_switchedWindow]
  unfold remainingWeight
  apply Finset.sum_congr rfl
  intro j _hj
  cases h : ω j.1 <;> simp [stepBit, h]

/-- The bounded continuous position test on the unit interval. -/
noncomputable def positionTest : I →ᵇ ℝ :=
  BoundedContinuousFunction.mkOfCompact ⟨fun s => (s : ℝ), continuous_subtype_val⟩

/-- Exact first moment of the actual full-history empirical measure. -/
lemma integral_position_empiricalMeasure (p : I) (m : ℕ) (ω : FullPath) :
    (∫ s, positionTest s ∂(empiricalMeasure p (m + 1) ω : Measure I)) =
      (remainingWeight (binaryWindow (switchedWindow m ω)) : ℝ) /
        (((m + 1 : ℕ) : ℝ) * (((m + 1 : ℕ) : ℝ) ^ (p : ℝ))) := by
  classical
  rw [remainingWeight_switchedWindow]
  change (∫ s, positionTest s ∂(∑ j : Fin (m + 1),
    (((stepBit (ω j.1) : ℕ) : ℝ≥0) * empiricalWeight p (m + 1)) •
      Measure.dirac (empiricalPoint j))) = _
  rw [integral_finsetSum_measure
    (fun j _hj => BoundedContinuousFunction.integrable _ positionTest)]
  simp only [integral_smul_nnreal_measure, integral_dirac, smul_eq_mul]
  rw [Nat.cast_sum, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro j _hj
  have hm : (0 : ℝ) < (m + 1 : ℕ) := by positivity
  have hpoint : positionTest (empiricalPoint j) =
      (((j.1 + 1 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ)) := by
    simp only [positionTest, BoundedContinuousFunction.mkOfCompact_apply,
      ContinuousMap.coe_mk, empiricalPoint]
    norm_cast
  rw [hpoint, NNReal.smul_def, smul_eq_mul]
  simp only [NNReal.coe_mul, NNReal.coe_natCast, empiricalWeight, NNReal.coe_mk,
    Nat.cast_mul]
  change ((stepBit (ω j.1) : ℝ) * (((m + 1 : ℕ) : ℝ) ^ (p : ℝ))⁻¹) *
      (((j.1 + 1 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ)) =
    (((j.1 + 1 : ℕ) : ℝ) * (stepBit (ω j.1) : ℝ)) /
      (((m + 1 : ℕ) : ℝ) * (((m + 1 : ℕ) : ℝ) ^ (p : ℝ)))
  field_simp [ne_of_gt hm, ne_of_gt (Real.rpow_pos_of_pos hm (p : ℝ))]

/-- The first moment of the limiting empirical profile. -/
lemma integral_position_profileBaseMeasure {p : I} (hp : 0 < (p : ℝ)) :
    (∫ s, positionTest s ∂(profileBaseMeasure hp : Measure I)) =
      (p : ℝ) / ((p : ℝ) + 1) := by
  have hdens : AEMeasurable (fun s : I => ENNReal.ofReal (profileDensity p s)) volume :=
    (integrable_profileDensity hp).1.aemeasurable.ennreal_ofReal
  rw [show (profileBaseMeasure hp : Measure I) =
    volume.withDensity (fun s => ENNReal.ofReal (profileDensity p s)) from rfl]
  rw [integral_withDensity_eq_integral_toReal_smul₀ hdens
    (Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))]
  have hfun : (fun s : I => (ENNReal.ofReal (profileDensity p s)).toReal • positionTest s) =
      (fun s : I => (p : ℝ) * (s : ℝ) ^ (p : ℝ)) := by
    funext s
    simp only [profileDensity, positionTest, BoundedContinuousFunction.coe_mk,
      ContinuousMap.coe_mk, smul_eq_mul]
    rw [ENNReal.toReal_ofReal (mul_nonneg hp.le (Real.rpow_nonneg s.2.1 _))]
    by_cases hs : (s : ℝ) = 0
    · simp [hs, ne_of_gt hp]
    · have hspos : 0 < (s : ℝ) := lt_of_le_of_ne s.2.1 (Ne.symm hs)
      change (p : ℝ) * (s : ℝ) ^ ((p : ℝ) - 1) * (s : ℝ) =
        (p : ℝ) * (s : ℝ) ^ (p : ℝ)
      have hpow : (s : ℝ) ^ ((p : ℝ) - 1) * (s : ℝ) =
          (s : ℝ) ^ (p : ℝ) := by
        calc
          (s : ℝ) ^ ((p : ℝ) - 1) * (s : ℝ) =
              (s : ℝ) ^ ((p : ℝ) - 1) * (s : ℝ) ^ (1 : ℝ) := by rw [Real.rpow_one]
          _ = (s : ℝ) ^ (((p : ℝ) - 1) + 1) := (Real.rpow_add hspos _ _).symm
          _ = (s : ℝ) ^ (p : ℝ) := by ring_nf
      rw [mul_assoc, hpow]
  rw [hfun]
  change (∫ s : I, (p : ℝ) * (s : ℝ) ^ (p : ℝ)
    ∂(Measure.comap Subtype.val volume)) = _
  calc
    (∫ s : I, (p : ℝ) * (s : ℝ) ^ (p : ℝ)
        ∂(Measure.comap Subtype.val volume)) =
        ∫ x in Set.Icc (0 : ℝ) 1, (p : ℝ) * x ^ (p : ℝ) :=
      integral_subtype_comap measurableSet_Icc (fun x : ℝ => (p : ℝ) * x ^ (p : ℝ))
    _ = (p : ℝ) / ((p : ℝ) + 1) := by
      rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
        intervalIntegral.integral_const_mul,
        integral_rpow (Or.inl (by linarith : (-1 : ℝ) < (p : ℝ)))]
      have hzero : (0 : ℝ) ^ ((p : ℝ) + 1) = 0 :=
        Real.zero_rpow (by linarith)
      rw [Real.one_rpow, hzero, sub_zero]
      field_simp [ne_of_gt hp]

lemma integral_position_profileLimitMeasure {p : I} (hp : 0 < (p : ℝ))
    {Z : ℝ} (hZ : 0 ≤ Z) :
    (∫ s, positionTest s ∂(profileLimitMeasure hp Z : Measure I)) =
      Z * ((p : ℝ) / ((p : ℝ) + 1)) := by
  rw [show (profileLimitMeasure hp Z : Measure I) =
    (Real.toNNReal Z : ℝ≥0) • (profileBaseMeasure hp : Measure I) from rfl,
    integral_smul_nnreal_measure, integral_position_profileBaseMeasure hp]
  simp only [NNReal.smul_def, Real.coe_toNNReal Z hZ, smul_eq_mul, mul_comm]

/-- Pathwise convergence of the normalized initial remaining lifetime. -/
lemma tendsto_integral_position_empiricalMeasure {p : I}
    (hp₀ : 0 < (p : ℝ)) (hp₁ : (p : ℝ) < 1) {ω : FullPath}
    (hμ : Tendsto (fun m => empiricalMeasure p m ω) atTop
      (𝓝 (profileLimitMeasure hp₀ (fullLimit p ω))))
    (hZ : 0 ≤ fullLimit p ω) :
    Tendsto (fun m => ∫ s, positionTest s
      ∂(empiricalMeasure p (m + 1) ω : Measure I)) atTop
      (𝓝 (fullLimit p ω * ((p : ℝ) / ((p : ℝ) + 1)))) := by
  have h := (FiniteMeasure.tendsto_iff_forall_integral_tendsto.1 hμ positionTest).comp
    (tendsto_add_atTop_nat 1)
  simpa only [Function.comp_def, integral_position_profileLimitMeasure hp₀ hZ] using h

/-- Almost sure convergence of the normalized initial remaining lifetime on
preparation paths for which the empirical profile converges. -/
lemma ae_tendsto_integral_position_empiricalMeasure {p : I}
    (hp₀ : 0 < (p : ℝ)) (hp₁ : (p : ℝ) < 1) :
    ∀ᵐ ω ∂fullMeasure p, Tendsto (fun m => ∫ s, positionTest s
      ∂(empiricalMeasure p (m + 1) ω : Measure I)) atTop
      (𝓝 (fullLimit p ω * ((p : ℝ) / ((p : ℝ) + 1)))) := by
  filter_upwards [ae_tendsto_empiricalMeasure hp₀ hp₁,
    fullLimit_nonneg_ae hp₀ hp₁] with ω hω hZ
  exact tendsto_integral_position_empiricalMeasure hp₀ hp₁ hω hZ

local instance parentChoiceMeasurableSpaceR17 (m : ℕ) :
    MeasurableSpace (ParentChoice m) := ⊤

/-- The exact conditional BERW choice law associated with a specified initial
window. -/
noncomputable def choiceMeasureOfWindow (p : I) (m : ℕ) :
    Window (m + 1) (Fin (m + 1)) → Measure (ℕ → ParentChoice m) :=
  fun η => choiceTrajectoryMeasure η
    (unitInterval.toNNReal p / ((m + 1 : ℕ) : NNReal))
    (birthParam_mul_le (unitInterval.toNNReal p)
      (by exact_mod_cast p.2.2) (m := m))

instance (p : I) (m : ℕ) (η : Window (m + 1) (Fin (m + 1))) :
    IsProbabilityMeasure (choiceMeasureOfWindow p m η) := by
  unfold choiceMeasureOfWindow
  infer_instance

/-- The exact conditional BERW choice law after the full-history switch. -/
noncomputable def switchedChoiceMeasure (p : I) (m : ℕ) (ω : FullPath) :
    Measure (ℕ → ParentChoice m) :=
  choiceMeasureOfWindow p m (switchedWindow m ω)

instance (p : I) (m : ℕ) (ω : FullPath) :
    IsProbabilityMeasure (switchedChoiceMeasure p m ω) := by
  unfold switchedChoiceMeasure
  infer_instance

/-- The actual later-birth count, before normalization. -/
noncomputable def laterBirths (p : I) (m : ℕ)
    (z : FullPath × (ℕ → ParentChoice m)) : ℝ :=
  infiniteBirths (pathBirth (switchedWindow m z.1) z.2)

lemma switched_later_memLp {p : I} (hp₀ : 0 < (p : ℝ)) (hp₁ : (p : ℝ) < 1)
    (m : ℕ) (ω : FullPath) :
    MemLp (fun c => infiniteBirths (pathBirth (switchedWindow m ω) c)) 2
      (switchedChoiceMeasure p m ω) := by
  have hp₀N : 0 < unitInterval.toNNReal p := by exact_mod_cast hp₀
  have hp₁N : unitInterval.toNNReal p < 1 := by exact_mod_cast hp₁
  exact (actual_activity_mean_variance hp₀N hp₁N (switchedWindow m ω)).1

lemma switched_later_integral {p : I} (hp₀ : 0 < (p : ℝ)) (hp₁ : (p : ℝ) < 1)
    (m : ℕ) (ω : FullPath) :
    (∫ c, infiniteBirths (pathBirth (switchedWindow m ω) c)
      ∂(switchedChoiceMeasure p m ω)) =
      (p : ℝ) * (remainingWeight (binaryWindow (switchedWindow m ω)) : ℝ) /
        ((m + 1) * (1 - (p : ℝ))) := by
  have hp₀N : 0 < unitInterval.toNNReal p := by exact_mod_cast hp₀
  have hp₁N : unitInterval.toNNReal p < 1 := by exact_mod_cast hp₁
  exact (actual_activity_mean_variance hp₀N hp₁N (switchedWindow m ω)).2.1

lemma switched_later_variance {p : I} (hp₀ : 0 < (p : ℝ)) (hp₁ : (p : ℝ) < 1)
    (m : ℕ) (ω : FullPath) :
    variance (fun c => infiniteBirths (pathBirth (switchedWindow m ω) c))
      (switchedChoiceMeasure p m ω) ≤
      (∫ c, infiniteBirths (pathBirth (switchedWindow m ω) c)
        ∂(switchedChoiceMeasure p m ω)) / (1 - (p : ℝ)) ^ 2 := by
  have hp₀N : 0 < unitInterval.toNNReal p := by exact_mod_cast hp₀
  have hp₁N : unitInterval.toNNReal p < 1 := by exact_mod_cast hp₁
  exact (actual_activity_mean_variance hp₀N hp₁N (switchedWindow m ω)).2.2.1


/-- The initial window is measurable: it depends only on the first `m + 1`
coordinates of the preparation path. -/
lemma measurable_switchedWindow (m : ℕ) : Measurable (switchedWindow m) := by
  classical
  unfold switchedWindow initialWindow
  apply measurable_pi_lambda
  intro j
  exact (measurable_of_countable
    (fun b : Bool => if b then some j else none)).comp (measurable_pi_apply j.1)

lemma measurableSet_windowCylinder (m : ℕ) (η : Window (m + 1) (Fin (m + 1))) :
    MeasurableSet (switchedWindow m ⁻¹' {η}) :=
  measurable_switchedWindow m (measurableSet_singleton η)

/-- A genuine common probability space for the full preparation history and
all later parent choices.  Conditioning on the initial window is implemented
by the finite cylinder mixture, not by an independent-window approximation. -/
noncomputable def switchedMeasure (p : I) (m : ℕ) :
    Measure (FullPath × (ℕ → ParentChoice m)) :=
  ∑ η : Window (m + 1) (Fin (m + 1)),
    ((fullMeasure p).restrict (switchedWindow m ⁻¹' {η})).prod
      (choiceMeasureOfWindow p m η)

instance (p : I) (m : ℕ) : IsProbabilityMeasure (switchedMeasure p m) := by
  apply isProbabilityMeasure_iff_real.2
  have hterm (η : Window (m + 1) (Fin (m + 1))) :
      (((fullMeasure p).restrict (switchedWindow m ⁻¹' {η})).prod
        (choiceMeasureOfWindow p m η)).real Set.univ =
        (fullMeasure p).real (switchedWindow m ⁻¹' {η}) := by
    rw [← Set.univ_prod_univ, measureReal_prod_prod]
    simp [Measure.real]
  unfold switchedMeasure
  simp only [Measure.real, Measure.coe_finsetSum, Finset.sum_apply]
  rw [ENNReal.toReal_sum (fun η _hη => measure_ne_top _ _)]
  change (∑ η : Window (m + 1) (Fin (m + 1)),
    (((fullMeasure p).restrict (switchedWindow m ⁻¹' {η})).prod
      (choiceMeasureOfWindow p m η)).real Set.univ) = 1
  simp_rw [hterm]
  rw [sum_measureReal_preimage_singleton (μ := fullMeasure p) Finset.univ
    (fun η _hη => measurableSet_windowCylinder m η)]
  simp


/-- The total post-switch birth count, normalized by the physical time scale
`D = (m+1)^p`. -/
noncomputable def scaledBirthsOfWindow (p : I) (m : ℕ)
    (η : Window (m + 1) (Fin (m + 1))) (c : ℕ → ParentChoice m) : ℝ :=
  (((m + 1 : ℕ) : ℝ) ^ (p : ℝ))⁻¹ * infiniteBirths (pathBirth η c)

/-- Its exact conditional mean under the actual window BERW law. -/
noncomputable def scaledMeanOfWindow (p : I) (m : ℕ)
    (η : Window (m + 1) (Fin (m + 1))) : ℝ :=
  ∫ c, scaledBirthsOfWindow p m η c ∂(choiceMeasureOfWindow p m η)

/-- Centered later-birth fluctuations on a fixed initial window. -/
def windowDeviationSet (p : I) (m : ℕ)
    (η : Window (m + 1) (Fin (m + 1))) (ε : ℝ) : Set (ℕ → ParentChoice m) :=
  {c | ε ≤ |scaledBirthsOfWindow p m η c - scaledMeanOfWindow p m η|}

/-- The same fluctuations on the common preparation/later-choice space. -/
def switchedDeviationSet (p : I) (m : ℕ) (ε : ℝ) :
    Set (FullPath × (ℕ → ParentChoice m)) :=
  {z | ε ≤ |scaledBirthsOfWindow p m (switchedWindow m z.1) z.2 -
    scaledMeanOfWindow p m (switchedWindow m z.1)|}

lemma infiniteBirths_nonneg (birth : ℕ → Bool) : 0 ≤ infiniteBirths birth := by
  unfold infiniteBirths
  exact tsum_nonneg (fun s => by positivity)

lemma integral_infiniteBirths_nonneg {m : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (η : Window (m + 1) ι) (μ : Measure (ℕ → ParentChoice m)) :
    0 ≤ ∫ c, infiniteBirths (pathBirth η c) ∂μ := by
  exact integral_nonneg (fun c => infiniteBirths_nonneg _)

/-- The actual fixed-window R17 fluctuation estimate at the normalization used
in Proposition `prop:activity`. -/
lemma measureReal_windowDeviationSet_le {p : I} (hp₀ : 0 < (p : ℝ))
    (hp₁ : (p : ℝ) < 1) (m : ℕ) (η : Window (m + 1) (Fin (m + 1)))
    {ε : ℝ} (hε : 0 < ε) :
    (choiceMeasureOfWindow p m η).real (windowDeviationSet p m η ε) ≤
      (∫ c, infiniteBirths (pathBirth η c) ∂(choiceMeasureOfWindow p m η)) /
        ((1 - (p : ℝ)) ^ 2 * (((m + 1 : ℕ) : ℝ) ^ (p : ℝ)) ^ 2 * ε ^ 2) := by
  have hp₀N : 0 < unitInterval.toNNReal p := by exact_mod_cast hp₀
  have hp₁N : unitInterval.toNNReal p < 1 := by exact_mod_cast hp₁
  have hp10 : 0 < 1 - (p : ℝ) := sub_pos.mpr hp₁
  have hm : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
  have hD : 0 < ((m + 1 : ℕ) : ℝ) ^ (p : ℝ) := Real.rpow_pos_of_pos hm _
  let ν := choiceMeasureOfWindow p m η
  let N : (ℕ → ParentChoice m) → ℝ := fun c => infiniteBirths (pathBirth η c)
  have hmom := actual_activity_mean_variance hp₀N hp₁N η
  have hmem : MemLp N 2 ν := hmom.1
  have hvar : variance N ν ≤ (∫ c, N c ∂ν) / (1 - (p : ℝ)) ^ 2 := hmom.2.2.1
  have hcheb := meas_ge_le_variance_div_sq (hmem.const_mul
    ((((m + 1 : ℕ) : ℝ) ^ (p : ℝ)))⁻¹) hε
  have hratio : 0 ≤ (∫ c, N c ∂ν) /
      ((1 - (p : ℝ)) ^ 2 * (((m + 1 : ℕ) : ℝ) ^ (p : ℝ)) ^ 2 * ε ^ 2) := by
    have hN : 0 ≤ ∫ c, N c ∂ν := integral_nonneg (fun c => infiniteBirths_nonneg _)
    positivity
  have hbound :
      ν {c | ε ≤ |(fun c => ((((m + 1 : ℕ) : ℝ) ^ (p : ℝ)))⁻¹ * N c) c -
        ∫ c, ((((m + 1 : ℕ) : ℝ) ^ (p : ℝ)))⁻¹ * N c ∂ν|} ≤
        ENNReal.ofReal ((∫ c, N c ∂ν) /
          ((1 - (p : ℝ)) ^ 2 * (((m + 1 : ℕ) : ℝ) ^ (p : ℝ)) ^ 2 * ε ^ 2)) := by
    calc
      _ ≤ ENNReal.ofReal (variance (fun c =>
          ((((m + 1 : ℕ) : ℝ) ^ (p : ℝ)))⁻¹ * N c) ν / ε ^ 2) := hcheb
      _ = ENNReal.ofReal ((((((m + 1 : ℕ) : ℝ) ^ (p : ℝ)))⁻¹) ^ 2 *
          variance N ν / ε ^ 2) := by rw [variance_const_mul]
      _ ≤ ENNReal.ofReal ((((((m + 1 : ℕ) : ℝ) ^ (p : ℝ)))⁻¹) ^ 2 *
          ((∫ c, N c ∂ν) / (1 - (p : ℝ)) ^ 2) / ε ^ 2) := by
        apply ENNReal.ofReal_le_ofReal
        have hfac : 0 ≤ (((((m + 1 : ℕ) : ℝ) ^ (p : ℝ)))⁻¹) ^ 2 / ε ^ 2 := by positivity
        have hfac' : 0 ≤ (((((m + 1 : ℕ) : ℝ) ^ (p : ℝ)))⁻¹) ^ 2 := by positivity
        calc
          (((((m + 1 : ℕ) : ℝ) ^ (p : ℝ)))⁻¹) ^ 2 * variance N ν / ε ^ 2 =
              ((((((m + 1 : ℕ) : ℝ) ^ (p : ℝ)))⁻¹) ^ 2 / ε ^ 2) * variance N ν := by ring
          _ ≤ ((((((m + 1 : ℕ) : ℝ) ^ (p : ℝ)))⁻¹) ^ 2 / ε ^ 2) *
              ((∫ c, N c ∂ν) / (1 - (p : ℝ)) ^ 2) :=
            mul_le_mul_of_nonneg_left hvar hfac
          _ = (((((m + 1 : ℕ) : ℝ) ^ (p : ℝ)))⁻¹) ^ 2 *
              ((∫ c, N c ∂ν) / (1 - (p : ℝ)) ^ 2) / ε ^ 2 := by ring
      _ = ENNReal.ofReal ((∫ c, N c ∂ν) /
          ((1 - (p : ℝ)) ^ 2 * (((m + 1 : ℕ) : ℝ) ^ (p : ℝ)) ^ 2 * ε ^ 2)) := by
        congr 1
        field_simp [ne_of_gt hp10, ne_of_gt hD, ne_of_gt hε]
  have hreal := (ENNReal.toReal_le_toReal (measure_ne_top _ _)
    ENNReal.ofReal_ne_top).2 hbound
  rw [ENNReal.toReal_ofReal hratio] at hreal
  exact hreal


/-- Exact cylinder decomposition of a centered later-fluctuation event. -/
lemma switchedMeasure_real_deviationSet (p : I) (m : ℕ) (ε : ℝ) :
    (switchedMeasure p m).real (switchedDeviationSet p m ε) =
      ∑ η : Window (m + 1) (Fin (m + 1)),
        (fullMeasure p).real (switchedWindow m ⁻¹' {η}) *
          (choiceMeasureOfWindow p m η).real (windowDeviationSet p m η ε) := by
  unfold switchedMeasure
  simp only [Measure.real, Measure.coe_finsetSum, Finset.sum_apply]
  rw [ENNReal.toReal_sum (fun η _hη => measure_ne_top _ _)]
  apply Finset.sum_congr rfl
  intro η _hη
  have hcyl : MeasurableSet ((switchedWindow m ⁻¹' {η}) ×ˢ (Set.univ : Set (ℕ → ParentChoice m))) :=
    (measurableSet_windowCylinder m η).prod MeasurableSet.univ
  have hset : switchedDeviationSet p m ε ∩
      ((switchedWindow m ⁻¹' {η}) ×ˢ (Set.univ : Set (ℕ → ParentChoice m))) =
      (switchedWindow m ⁻¹' {η}) ×ˢ windowDeviationSet p m η ε := by
    ext z
    simp only [switchedDeviationSet, windowDeviationSet, Set.mem_setOf_eq,
      Set.mem_inter_iff, Set.mem_prod, Set.mem_univ, and_true, Set.mem_preimage,
      Set.mem_singleton_iff]
    constructor
    · rintro ⟨hz, hη⟩
      exact ⟨hη, by simpa only [hη] using hz⟩
    · rintro ⟨hη, hz⟩
      exact ⟨by simpa only [hη] using hz, hη⟩
  change (((((fullMeasure p).restrict (switchedWindow m ⁻¹' {η})).prod
    (choiceMeasureOfWindow p m η)) (switchedDeviationSet p m ε)).toReal) = _
  rw [Measure.restrict_prod_eq_prod_univ, Measure.restrict_apply' hcyl, hset]
  exact measureReal_prod_prod (μ := fullMeasure p) (ν := choiceMeasureOfWindow p m η) _ _

/-- Integration of a function constant on each initial-window fiber. -/
lemma integral_window_fiber (p : I) (m : ℕ)
    (F : Window (m + 1) (Fin (m + 1)) → ℝ) :
    (∫ ω, F (switchedWindow m ω) ∂(fullMeasure p)) =
      ∑ η : Window (m + 1) (Fin (m + 1)),
        (fullMeasure p).real (switchedWindow m ⁻¹' {η}) * F η := by
  classical
  have hmeas : Measurable (fun ω => F (switchedWindow m ω)) :=
    (measurable_of_countable F).comp (measurable_switchedWindow m)
  obtain ⟨C, hC⟩ := Finite.exists_le
    (fun η : Window (m + 1) (Fin (m + 1)) => ‖F η‖)
  have hint : Integrable (fun ω => F (switchedWindow m ω)) (fullMeasure p) :=
    MemLp.integrable (q := 1) le_rfl (MemLp.of_bound hmeas.aestronglyMeasurable C
      (Eventually.of_forall (fun ω => hC (switchedWindow m ω))))
  have hsum : (∑ η : Window (m + 1) (Fin (m + 1)),
      (fullMeasure p).restrict (switchedWindow m ⁻¹' {η})) = fullMeasure p := by
    ext s hs
    simp only [Measure.coe_finsetSum, Finset.sum_apply]
    simp_rw [Measure.restrict_apply hs]
    rw [← measure_biUnion_finset
      (fun i _hi j _hj hij => by
        apply Set.disjoint_left.2
        intro ω hωi hωj
        simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff] at hωi hωj
        exact hij (hωi.2.symm.trans hωj.2))
      (fun η _hη => hs.inter (measurableSet_windowCylinder m η))]
    congr 1
    ext ω
    simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff]
    constructor
    · rintro ⟨η, _hη, hωs, _hηω⟩
      exact hωs
    · intro hωs
      exact ⟨switchedWindow m ω, Finset.mem_univ _, hωs, rfl⟩
  calc
    (∫ ω, F (switchedWindow m ω) ∂(fullMeasure p)) =
        ∫ ω, F (switchedWindow m ω) ∂(∑ η : Window (m + 1) (Fin (m + 1)),
          (fullMeasure p).restrict (switchedWindow m ⁻¹' {η})) := by rw [hsum]
    _ = ∑ η : Window (m + 1) (Fin (m + 1)),
        ∫ ω, F (switchedWindow m ω)
          ∂((fullMeasure p).restrict (switchedWindow m ⁻¹' {η})) := by
      apply integral_finsetSum_measure
      intro η _hη
      exact hint.restrict
    _ = ∑ η : Window (m + 1) (Fin (m + 1)),
        (fullMeasure p).real (switchedWindow m ⁻¹' {η}) * F η := by
      apply Finset.sum_congr rfl
      intro η _hη
      calc
        (∫ ω, F (switchedWindow m ω)
            ∂((fullMeasure p).restrict (switchedWindow m ⁻¹' {η}))) =
            ∫ _ω, F η ∂((fullMeasure p).restrict (switchedWindow m ⁻¹' {η})) := by
          apply integral_congr_ae
          filter_upwards [ae_restrict_mem (measurableSet_windowCylinder m η)] with ω hω
          simp only [Set.mem_preimage, Set.mem_singleton_iff] at hω
          rw [hω]
        _ = (fullMeasure p).real (switchedWindow m ⁻¹' {η}) * F η := by
          rw [integral_const, measureReal_restrict_apply_univ]
          simp [smul_eq_mul]


/-- Unnormalized conditional mean on each initial window. -/
noncomputable def meanOfWindow (p : I) (m : ℕ)
    (η : Window (m + 1) (Fin (m + 1))) : ℝ :=
  ∫ c, infiniteBirths (pathBirth η c) ∂(choiceMeasureOfWindow p m η)

lemma choiceOfWindow_integral {p : I} (hp₀ : 0 < (p : ℝ)) (hp₁ : (p : ℝ) < 1)
    (m : ℕ) (η : Window (m + 1) (Fin (m + 1))) :
    meanOfWindow p m η = (p : ℝ) * (remainingWeight (binaryWindow η) : ℝ) /
      ((m + 1) * (1 - (p : ℝ))) := by
  have hp₀N : 0 < unitInterval.toNNReal p := by exact_mod_cast hp₀
  have hp₁N : unitInterval.toNNReal p < 1 := by exact_mod_cast hp₁
  exact (actual_activity_mean_variance hp₀N hp₁N η).2.1

/-- The cylinder-averaged conditional later-birth mean. -/
noncomputable def averageMean (p : I) (m : ℕ) : ℝ :=
  ∑ η : Window (m + 1) (Fin (m + 1)),
    (fullMeasure p).real (switchedWindow m ⁻¹' {η}) * meanOfWindow p m η

lemma averageMean_eq_integral {p : I} (hp₀ : 0 < (p : ℝ)) (hp₁ : (p : ℝ) < 1)
    (m : ℕ) :
    averageMean p m = (p : ℝ) / ((m + 1) * (1 - (p : ℝ))) *
      ∫ ω, (remainingWeight (binaryWindow (switchedWindow m ω)) : ℝ) ∂(fullMeasure p) := by
  unfold averageMean
  simp_rw [choiceOfWindow_integral hp₀ hp₁]
  rw [integral_window_fiber p m (fun η => (remainingWeight (binaryWindow η) : ℝ))]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro η _hη
  ring

lemma countOnes_switchedWindow (m : ℕ) (ω : FullPath) :
    countOnes (binaryWindow (switchedWindow m ω)) = prefixCount m ω := by
  rw [binaryWindow_switchedWindow]
  unfold countOnes prefixCount
  rw [← Fin.sum_univ_eq_sum_range (fun j => stepBit (ω j)) (m + 1)]
  apply Finset.sum_congr rfl
  intro j hj
  cases h : ω j <;> simp [stepBit, h]

lemma remainingWeight_switchedWindow_le (m : ℕ) (ω : FullPath) :
    (remainingWeight (binaryWindow (switchedWindow m ω)) : ℝ) ≤
      (m + 1) * (prefixCount m ω : ℝ) := by
  rw [← countOnes_switchedWindow]
  exact remainingWeight_le_succ_mul_countOnes_real _

/-- Uniform averaged fluctuation estimate, expressed using any available bound
for the normalized initial prefix's first moment. -/
lemma switchedDeviation_le_of_prefixBound {p : I} (hp₀ : 0 < (p : ℝ))
    (hp₁ : (p : ℝ) < 1) (m : ℕ) {ε K : ℝ} (hε : 0 < ε) (hK : 0 ≤ K)
    (hbound : (∫ ω, prefixRpow p 1 m ω ∂(fullMeasure p)) ≤ K) :
    (switchedMeasure p m).real (switchedDeviationSet p m ε) ≤
      (p : ℝ) * K / ((1 - (p : ℝ)) ^ 3 * (((m + 1 : ℕ) : ℝ) ^ (p : ℝ)) * ε ^ 2) := by
  have hp10 : 0 < 1 - (p : ℝ) := sub_pos.mpr hp₁
  have hm : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
  have hD : 0 < ((m + 1 : ℕ) : ℝ) ^ (p : ℝ) := Real.rpow_pos_of_pos hm _
  have htail1 :
      (switchedMeasure p m).real (switchedDeviationSet p m ε) ≤ averageMean p m /
        ((1 - (p : ℝ)) ^ 2 * (((m + 1 : ℕ) : ℝ) ^ (p : ℝ)) ^ 2 * ε ^ 2) := by
    rw [switchedMeasure_real_deviationSet]
    calc
      _ ≤ ∑ η : Window (m + 1) (Fin (m + 1)),
          (fullMeasure p).real (switchedWindow m ⁻¹' {η}) *
            (meanOfWindow p m η /
              ((1 - (p : ℝ)) ^ 2 * (((m + 1 : ℕ) : ℝ) ^ (p : ℝ)) ^ 2 * ε ^ 2)) := by
        apply Finset.sum_le_sum
        intro η _hη
        exact mul_le_mul_of_nonneg_left (measureReal_windowDeviationSet_le hp₀ hp₁ m η hε)
          measureReal_nonneg
      _ = averageMean p m /
          ((1 - (p : ℝ)) ^ 2 * (((m + 1 : ℕ) : ℝ) ^ (p : ℝ)) ^ 2 * ε ^ 2) := by
        unfold averageMean
        rw [Finset.sum_div]
        apply Finset.sum_congr rfl
        intro η _hη
        ring
  have hWmeas : Measurable (fun ω =>
      (remainingWeight (binaryWindow (switchedWindow m ω)) : ℝ)) := by
    exact (measurable_of_countable
      (fun η : Window (m + 1) (Fin (m + 1)) =>
        (remainingWeight (binaryWindow η) : ℝ))).comp (measurable_switchedWindow m)
  obtain ⟨C, hC⟩ := Finite.exists_le
    (fun η : Window (m + 1) (Fin (m + 1)) =>
      ‖(remainingWeight (binaryWindow η) : ℝ)‖)
  have hWint : Integrable (fun ω =>
      (remainingWeight (binaryWindow (switchedWindow m ω)) : ℝ)) (fullMeasure p) :=
    MemLp.integrable (q := 1) le_rfl (MemLp.of_bound hWmeas.aestronglyMeasurable C
      (Eventually.of_forall (fun ω => hC (switchedWindow m ω))))
  have hSint : Integrable (fun ω => (prefixCount m ω : ℝ)) (fullMeasure p) := by
    apply MemLp.integrable (q := 1) le_rfl
    apply MemLp.of_bound (stronglyMeasurable_prefixCount_real m).aestronglyMeasurable
      ((m + 1 : ℕ) : ℝ)
    filter_upwards with ω
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
    exact_mod_cast prefixCount_le m ω
  have hWS : (∫ ω, (remainingWeight (binaryWindow (switchedWindow m ω)) : ℝ)
      ∂(fullMeasure p)) ≤ (m + 1) * ∫ ω, (prefixCount m ω : ℝ) ∂(fullMeasure p) := by
    rw [← integral_const_mul]
    exact integral_mono hWint (hSint.const_mul _)
      (fun ω => remainingWeight_switchedWindow_le m ω)
  have hPre : (∫ ω, (prefixCount m ω : ℝ) ∂(fullMeasure p)) /
      (((m + 1 : ℕ) : ℝ) ^ (p : ℝ)) =
        ∫ ω, prefixRpow p 1 m ω ∂(fullMeasure p) := by
    simp only [prefixRpow, Real.rpow_one, integral_div]
  have hWnorm : (∫ ω, (remainingWeight (binaryWindow (switchedWindow m ω)) : ℝ)
      ∂(fullMeasure p)) / (((m + 1 : ℕ) : ℝ) * (((m + 1 : ℕ) : ℝ) ^ (p : ℝ))) ≤ K := by
    calc
      _ ≤ (∫ ω, (prefixCount m ω : ℝ) ∂(fullMeasure p)) /
          (((m + 1 : ℕ) : ℝ) ^ (p : ℝ)) := by
        apply (div_le_iff₀ (mul_pos hm hD)).2
        calc
          _ ≤ (m + 1) * ∫ ω, (prefixCount m ω : ℝ) ∂(fullMeasure p) := hWS
          _ = ((∫ ω, (prefixCount m ω : ℝ) ∂(fullMeasure p)) /
              (((m + 1 : ℕ) : ℝ) ^ (p : ℝ)) * 
              (((m + 1 : ℕ) : ℝ) * (((m + 1 : ℕ) : ℝ) ^ (p : ℝ)))) := by
            field_simp [ne_of_gt hm, ne_of_gt hD] <;> push_cast <;> ring
      _ = ∫ ω, prefixRpow p 1 m ω ∂(fullMeasure p) := hPre
      _ ≤ K := hbound
  calc
    _ ≤ averageMean p m /
        ((1 - (p : ℝ)) ^ 2 * (((m + 1 : ℕ) : ℝ) ^ (p : ℝ)) ^ 2 * ε ^ 2) := htail1
    _ = ((p : ℝ) / ((1 - (p : ℝ)) ^ 3 * (((m + 1 : ℕ) : ℝ) ^ (p : ℝ)) * ε ^ 2)) *
        ((∫ ω, (remainingWeight (binaryWindow (switchedWindow m ω)) : ℝ)
          ∂(fullMeasure p)) / (((m + 1 : ℕ) : ℝ) * (((m + 1 : ℕ) : ℝ) ^ (p : ℝ)))) := by
      rw [averageMean_eq_integral hp₀ hp₁]
      field_simp [ne_of_gt hp10, ne_of_gt hD, ne_of_gt hm, ne_of_gt hε] <;> push_cast <;> ring
    _ ≤ ((p : ℝ) / ((1 - (p : ℝ)) ^ 3 * (((m + 1 : ℕ) : ℝ) ^ (p : ℝ)) * ε ^ 2)) * K := by
      apply mul_le_mul_of_nonneg_left hWnorm
      positivity
    _ = (p : ℝ) * K /
        ((1 - (p : ℝ)) ^ 3 * (((m + 1 : ℕ) : ℝ) ^ (p : ℝ)) * ε ^ 2) := by ring



/-- R23 supplies a uniform first-moment bound, so the centered later-birth
fluctuation probability vanishes at the explicit rate `(m+1)^(-p)`. -/
lemma tendsto_switchedDeviation {p : I} (hp₀ : 0 < (p : ℝ)) (hp₁ : (p : ℝ) < 1)
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun m => (switchedMeasure p m).real (switchedDeviationSet p m ε)) atTop
      (𝓝 0) := by
  obtain ⟨K, hK, _hInt, hbound⟩ := exists_prefixRpow_integral_bound hp₀ hp₁
    (t := (1 : ℝ)) (by norm_num)
  have hp10 : 0 < 1 - (p : ℝ) := sub_pos.mpr hp₁
  have hD : Tendsto (fun m => (((m + 1 : ℕ) : ℝ) ^ (p : ℝ))) atTop atTop := by
    apply (tendsto_rpow_atTop hp₀).comp
    exact tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
  let A : ℝ := (p : ℝ) * K / ((1 - (p : ℝ)) ^ 3 * ε ^ 2)
  have hzero : Tendsto (fun m => A / (((m + 1 : ℕ) : ℝ) ^ (p : ℝ))) atTop (𝓝 0) := by
    have h := (tendsto_inv_atTop_zero.comp hD).const_mul A
    simpa only [Function.comp_def, div_eq_mul_inv, mul_zero] using h
  have hright : Tendsto (fun m => (p : ℝ) * K /
      ((1 - (p : ℝ)) ^ 3 * (((m + 1 : ℕ) : ℝ) ^ (p : ℝ)) * ε ^ 2)) atTop (𝓝 0) := by
    convert hzero using 1
    funext m
    dsimp only [A]
    have hm : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
    have hDm : 0 < ((m + 1 : ℕ) : ℝ) ^ (p : ℝ) := Real.rpow_pos_of_pos hm _
    field_simp [ne_of_gt hp10, ne_of_gt hε, ne_of_gt hDm]
  exact squeeze_zero (fun _ => measureReal_nonneg)
    (fun m => switchedDeviation_le_of_prefixBound hp₀ hp₁ m hε hK (hbound m)) hright


/-- The initial-window restrictions partition the actual full-history law. -/
lemma sum_windowRestrictions (p : I) (m : ℕ) :
    (∑ η : Window (m + 1) (Fin (m + 1)),
      (fullMeasure p).restrict (switchedWindow m ⁻¹' {η})) = fullMeasure p := by
  ext s hs
  simp only [Measure.coe_finsetSum, Finset.sum_apply]
  simp_rw [Measure.restrict_apply hs]
  rw [← measure_biUnion_finset
    (fun i _hi j _hj hij => by
      apply Set.disjoint_left.2
      intro ω hωi hωj
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff] at hωi hωj
      exact hij (hωi.2.symm.trans hωj.2))
    (fun η _hη => hs.inter (measurableSet_windowCylinder m η))]
  congr 1
  ext ω
  simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff]
  constructor
  · rintro ⟨η, _hη, hωs, _hηω⟩
    exact hωs
  · intro hωs
    exact ⟨switchedWindow m ω, Finset.mem_univ _, hωs, rfl⟩

/-- The first marginal of the switched joint law is exactly the actual R23
full-history law. -/
lemma map_fst_switchedMeasure (p : I) (m : ℕ) :
    Measure.map Prod.fst (switchedMeasure p m) = fullMeasure p := by
  unfold switchedMeasure
  rw [Measure.map_finset_sum' measurable_fst.aemeasurable]
  calc
    (∑ η : Window (m + 1) (Fin (m + 1)), Measure.map Prod.fst
      (((fullMeasure p).restrict (switchedWindow m ⁻¹' {η})).prod
        (choiceMeasureOfWindow p m η))) =
        ∑ η : Window (m + 1) (Fin (m + 1)),
          (fullMeasure p).restrict (switchedWindow m ⁻¹' {η}) := by
      apply Finset.sum_congr rfl
      intro η _hη
      rw [Measure.map_fst_prod, measure_univ, one_smul]
    _ = fullMeasure p := sum_windowRestrictions p m


/-- The random limiting normalized total activity, carried by the preparation
coordinate. -/
noncomputable def preparationTarget (p : I) (ω : FullPath) : ℝ :=
  fullLimit p ω / (1 - (p : ℝ) ^ 2)

/-- Initial ones plus the exact conditional mean of the later ones, all at
SCALE `D = (m+1)^p`. -/
noncomputable def conditionalMeanTotal (p : I) (m : ℕ) (ω : FullPath) : ℝ :=
  (prefixCount m ω : ℝ) / (((m + 1 : ℕ) : ℝ) ^ (p : ℝ)) +
    scaledMeanOfWindow p m (switchedWindow m ω)

lemma conditionalMeanTotal_eq {p : I} (hp₀ : 0 < (p : ℝ)) (hp₁ : (p : ℝ) < 1)
    (m : ℕ) (ω : FullPath) :
    conditionalMeanTotal p m ω = prefixRpow p 1 m ω +
      (p : ℝ) / (1 - (p : ℝ)) *
        ∫ s, positionTest s ∂(empiricalMeasure p (m + 1) ω : Measure I) := by
  have hp10 : 0 < 1 - (p : ℝ) := sub_pos.mpr hp₁
  have hm : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
  have hD : 0 < ((m + 1 : ℕ) : ℝ) ^ (p : ℝ) := Real.rpow_pos_of_pos hm _
  unfold conditionalMeanTotal scaledMeanOfWindow scaledBirthsOfWindow
  rw [integral_const_mul]
  change (prefixCount m ω : ℝ) / (((m + 1 : ℕ) : ℝ) ^ (p : ℝ)) +
      (((m + 1 : ℕ) : ℝ) ^ (p : ℝ))⁻¹ *
        meanOfWindow p m (switchedWindow m ω) = _
  rw [choiceOfWindow_integral hp₀ hp₁,
    integral_position_empiricalMeasure]
  simp only [prefixRpow, Real.rpow_one]
  field_simp [ne_of_gt hp10, ne_of_gt hm, ne_of_gt hD] <;> push_cast <;> ring

lemma measurable_conditionalMeanTotal (p : I) (m : ℕ) :
    Measurable (conditionalMeanTotal p m) := by
  apply Measurable.add
  · exact (stronglyMeasurable_prefixCount_real m).measurable.div_const _
  · exact (measurable_of_countable (scaledMeanOfWindow p m)).comp
      (measurable_switchedWindow m)

lemma measurable_preparationTarget (p : I) : Measurable (preparationTarget p) := by
  exact (stronglyMeasurable_fullLimit p).measurable.div_const _

/-- The deterministic component in Proposition `prop:activity`, now carrying
all initially active labels and the exact later conditional mean. -/
lemma ae_tendsto_conditionalMeanTotal {p : I} (hp₀ : 0 < (p : ℝ)) (hp₁ : (p : ℝ) < 1) :
    ∀ᵐ ω ∂fullMeasure p, Tendsto (fun m => conditionalMeanTotal p m ω) atTop
      (𝓝 (preparationTarget p ω)) := by
  filter_upwards [ae_tendsto_prefixCount_div_rpow hp₀ hp₁,
    ae_tendsto_integral_position_empiricalMeasure hp₀ hp₁] with ω hU hT
  have hsum := hU.add (hT.const_mul ((p : ℝ) / (1 - (p : ℝ))))
  have hfun : (fun m => conditionalMeanTotal p m ω) =
      (fun m => prefixRpow p 1 m ω + (p : ℝ) / (1 - (p : ℝ)) *
        (∫ s, positionTest s ∂(empiricalMeasure p (m + 1) ω : Measure I))) := by
    funext m
    exact conditionalMeanTotal_eq hp₀ hp₁ m ω
  have hp10 : 0 < 1 - (p : ℝ) := sub_pos.mpr hp₁
  have hp1p : (p : ℝ) + 1 ≠ 0 := by linarith
  have hsq : 1 - (p : ℝ) ^ 2 ≠ 0 := by nlinarith
  have hval : preparationTarget p ω = fullLimit p ω +
      (p : ℝ) / (1 - (p : ℝ)) *
        (fullLimit p ω * ((p : ℝ) / ((p : ℝ) + 1))) := by
    unfold preparationTarget
    field_simp [ne_of_gt hp10, hp1p, hsq]
    ring
  rw [hfun, hval]
  simpa only [prefixRpow, Real.rpow_one] using hsum


/-- The actual total number of ones through infinite time, including every
one in the initial full-history window. -/
noncomputable def normalizedTotalActivity (p : I) (m : ℕ)
    (z : FullPath × (ℕ → ParentChoice m)) : ℝ :=
  (prefixCount m z.1 : ℝ) / (((m + 1 : ℕ) : ℝ) ^ (p : ℝ)) +
    scaledBirthsOfWindow p m (switchedWindow m z.1) z.2

/-- Full-history mean fluctuation, viewed on the preparation space. -/
def preparationDeviationSet (p : I) (m : ℕ) (ε : ℝ) : Set FullPath :=
  {ω | ε ≤ |conditionalMeanTotal p m ω - preparationTarget p ω|}

/-- The same event pulled back to the switched product space. -/
def meanDeviationSet (p : I) (m : ℕ) (ε : ℝ) :
    Set (FullPath × (ℕ → ParentChoice m)) :=
  Prod.fst ⁻¹' preparationDeviationSet p m ε

/-- Actual total-activity deviation from its random full-history limit. -/
def totalDeviationSet (p : I) (m : ℕ) (ε : ℝ) :
    Set (FullPath × (ℕ → ParentChoice m)) :=
  {z | ε ≤ |normalizedTotalActivity p m z - preparationTarget p z.1|}

lemma measurableSet_preparationDeviationSet (p : I) (m : ℕ) (ε : ℝ) :
    MeasurableSet (preparationDeviationSet p m ε) := by
  exact measurableSet_le measurable_const
    (((measurable_conditionalMeanTotal p m).sub
      (measurable_preparationTarget p)).abs)

lemma switchedMeasure_real_meanDeviationSet (p : I) (m : ℕ) (ε : ℝ) :
    (switchedMeasure p m).real (meanDeviationSet p m ε) =
      (fullMeasure p).real (preparationDeviationSet p m ε) := by
  unfold meanDeviationSet
  rw [← map_measureReal_apply measurable_fst (measurableSet_preparationDeviationSet p m ε),
    map_fst_switchedMeasure]

lemma tendsto_meanDeviation {p : I} (hp₀ : 0 < (p : ℝ)) (hp₁ : (p : ℝ) < 1)
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun m => (switchedMeasure p m).real (meanDeviationSet p m ε)) atTop
      (𝓝 0) := by
  have hmeas (m : ℕ) : AEStronglyMeasurable (conditionalMeanTotal p m) (fullMeasure p) :=
    (measurable_conditionalMeanTotal p m).aestronglyMeasurable
  have h := tendstoInMeasure_of_tendsto_ae hmeas
    (ae_tendsto_conditionalMeanTotal hp₀ hp₁)
  have hreal := tendstoInMeasure_iff_measureReal_dist.1 h ε hε
  exact (by
    simpa only [switchedMeasure_real_meanDeviationSet,
      preparationDeviationSet, Real.dist_eq] using hreal)

/-- Only one of the centered later-birth error and the full-history mean error
can be needed for a total-activity failure. -/
lemma totalDeviation_subset (p : I) (m : ℕ) {ε : ℝ} (hε : 0 < ε) :
    totalDeviationSet p m ε ⊆
      switchedDeviationSet p m (ε / 2) ∪ meanDeviationSet p m (ε / 2) := by
  intro z hz
  by_cases hA : ε / 2 ≤
      |scaledBirthsOfWindow p m (switchedWindow m z.1) z.2 -
        scaledMeanOfWindow p m (switchedWindow m z.1)|
  · exact Or.inl hA
  by_cases hB : ε / 2 ≤
      |conditionalMeanTotal p m z.1 - preparationTarget p z.1|
  · exact Or.inr hB
  have hAlt : |scaledBirthsOfWindow p m (switchedWindow m z.1) z.2 -
      scaledMeanOfWindow p m (switchedWindow m z.1)| < ε / 2 := lt_of_not_ge hA
  have hBlt : |conditionalMeanTotal p m z.1 - preparationTarget p z.1| < ε / 2 :=
    lt_of_not_ge hB
  have hid : normalizedTotalActivity p m z - preparationTarget p z.1 =
      (scaledBirthsOfWindow p m (switchedWindow m z.1) z.2 -
        scaledMeanOfWindow p m (switchedWindow m z.1)) +
      (conditionalMeanTotal p m z.1 - preparationTarget p z.1) := by
    unfold normalizedTotalActivity conditionalMeanTotal
    ring
  change ε ≤ |normalizedTotalActivity p m z - preparationTarget p z.1| at hz
  have htri : |normalizedTotalActivity p m z - preparationTarget p z.1| ≤
      |scaledBirthsOfWindow p m (switchedWindow m z.1) z.2 -
        scaledMeanOfWindow p m (switchedWindow m z.1)| +
      |conditionalMeanTotal p m z.1 - preparationTarget p z.1| := by
    rw [hid]
    exact abs_add_le _ _
  linarith

/-- **R17 for the genuine switched BERW.**  For every fixed positive `ε`, the
probability that normalized total activity is at least `ε` away from its
full-history limit tends to zero.  The probability spaces vary with `m` in the
usual switched-window formulation; they are constructed explicitly by
`switchedMeasure`, not identified by a packaging assumption. -/
theorem r17_normalized_totalActivity_tendsto_probability {p : I}
    (hp₀ : 0 < (p : ℝ)) (hp₁ : (p : ℝ) < 1) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun m => (switchedMeasure p m).real (totalDeviationSet p m ε)) atTop
      (𝓝 0) := by
  have hcenter := tendsto_switchedDeviation hp₀ hp₁ (half_pos hε)
  have hmean := tendsto_meanDeviation hp₀ hp₁ (half_pos hε)
  have hsum := hcenter.add hmean
  rw [add_zero] at hsum
  apply squeeze_zero (fun _ => measureReal_nonneg) ?_ hsum
  intro m
  calc
    (switchedMeasure p m).real (totalDeviationSet p m ε) ≤
        (switchedMeasure p m).real
          (switchedDeviationSet p m (ε / 2) ∪ meanDeviationSet p m (ε / 2)) :=
      measureReal_mono (totalDeviation_subset p m hε)
    _ ≤ (switchedMeasure p m).real (switchedDeviationSet p m (ε / 2)) +
        (switchedMeasure p m).real (meanDeviationSet p m (ε / 2)) :=
      measureReal_union_le _ _
