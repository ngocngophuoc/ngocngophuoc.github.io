import Berw.TheoremCProcess
import Berw.MultivariateObservation

/-!
# Actual joint observation laws on canonical BERW paths

`MultivariateObservation` records observations in a finite PMF.  Here we prove
that this PMF is the law of the deterministic observation state read from the
canonical infinite BERW path `berwPathMeasure`.
-/

namespace Berw

open scoped BigOperators
open MeasureTheory ProbabilityTheory Set Filter Preorder

set_option autoImplicit false
set_option maxHeartbeats 800000

section PathObservations

variable {m : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]

local instance windowObservationPathMeasurableSpace (m : ℕ) (ι : Type*) :
    MeasurableSpace (Window m ι) := ⊤

local instance observationStatePathMeasurableSpace (m : ℕ) (ι : Type*) :
    MeasurableSpace (ObservationState m ι) := ⊤

/-- State read from a path prefix: current window and each count whose
observation deadline lies strictly before the current time. -/
noncomputable def prefixObservationState (n : ι → ℕ) (s : ℕ)
    (x : Π _i : Finset.Iic s, Window (m + 1) ι) : ObservationState m ι :=
  (x ⟨s, Finset.mem_Iic.mpr le_rfl⟩, fun i =>
    if h : n i < s then
      ⟨familyCount (x ⟨n i, Finset.mem_Iic.mpr (Nat.le_of_lt h)⟩) i, by
        have hle := familyCount_le (x ⟨n i, Finset.mem_Iic.mpr (Nat.le_of_lt h)⟩) i
        omega⟩
    else 0)

/-- The observation state read from a full chronological path. -/
noncomputable def pathObservationState (n : ι → ℕ) (s : ℕ)
    (ξ : ℕ → Window (m + 1) ι) : ObservationState m ι :=
  prefixObservationState n s (frestrictLe s ξ)

/-- At time zero no deadline has yet been recorded. -/
lemma pathObservationState_zero (n : ι → ℕ) (ξ : ℕ → Window (m + 1) ι) :
    pathObservationState n 0 ξ = (ξ 0, fun _ => 0) := by
  apply Prod.ext
  · rfl
  · funext i
    simp [pathObservationState, prefixObservationState]

/-- The recorded states obey exactly the same deterministic recursion as
`observationStep`: record the current deadline, then append the next window. -/
lemma pathObservationState_succ (n : ι → ℕ) (s : ℕ)
    (ξ : ℕ → Window (m + 1) ι) :
    pathObservationState n (s + 1) ξ =
      (ξ (s + 1), recordCounts n s (pathObservationState n s ξ).2
        (pathObservationState n s ξ).1) := by
  apply Prod.ext
  · rfl
  · funext i
    by_cases hlt : n i < s
    · have hlt' : n i < s + 1 := by omega
      have hne : n i ≠ s := by omega
      have hle : n i ≤ s := Nat.le_of_lt hlt
      simp [pathObservationState, prefixObservationState, recordCounts, hlt, hle, hne]
    · by_cases heq : n i = s
      · have hlt' : n i < s + 1 := by omega
        simp [pathObservationState, prefixObservationState, recordCounts, heq]
      · have hgt : ¬n i < s + 1 := by omega
        have hns : ¬n i ≤ s := by omega
        simp [pathObservationState, prefixObservationState, recordCounts, hlt, heq, hns]

/-- Successor law for observations read from the canonical path.  This is the
compProd form of the actual BERW Markov property, before identifying the
successor with `observationTrajectory`. -/
lemma berwPathMeasure_observation_succ (η : Window (m + 1) ι) (b : NNReal)
    (hb : ((m + 1 : ℕ) : NNReal) * b ≤ 1) (n : ι → ℕ) (s : ℕ) :
    (berwPathMeasure η b hb).map (pathObservationState n (s + 1)) =
      ((berwPathMeasure η b hb).map (pathObservationState n s)).bind
        (fun st => (step st.1 b hb).toMeasure.map
          (fun next => (next, recordCounts n s st.2 st.1))) := by
  classical
  let μ := berwPathMeasure η b hb
  let Q : (Π _i : Finset.Iic s, Window (m + 1) ι) × Window (m + 1) ι →
      ObservationState m ι := fun z =>
    (z.2, recordCounts n s (prefixObservationState n s z.1).2
      (prefixObservationState n s z.1).1)
  have hQ : Measurable Q := measurable_of_finite _
  have hrec : pathObservationState n (s + 1) = fun ξ =>
      Q (frestrictLe s ξ, ξ (s + 1)) := by
    funext ξ
    rw [pathObservationState_succ]
    rfl
  have hprev : μ.map (pathObservationState n s) =
      (μ.map (frestrictLe s)).map (prefixObservationState n s) := by
    exact (Measure.map_map (measurable_of_finite _) (by fun_prop)).symm
  have hjoint := Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure
    (X := fun _ : ℕ => Window (m + 1) ι)
    (μ₀ := Measure.dirac η) (κ := berwStepKernel b hb) (a := s)
  calc
    μ.map (pathObservationState n (s + 1)) =
        (μ.map (fun ξ => (frestrictLe s ξ, ξ (s + 1)))).map Q := by
      rw [Measure.map_map hQ (by fun_prop), hrec]
      rfl
    _ = (μ.map (frestrictLe s) ⊗ₘ berwStepKernel b hb s).map Q := by
      exact congrArg (fun ν => ν.map Q) hjoint.symm
    _ = (μ.map (pathObservationState n s)).bind
        (fun st => (step st.1 b hb).toMeasure.map
          (fun next => (next, recordCounts n s st.2 st.1))) := by
      rw [hprev]
      ext S hS
      rw [Measure.map_apply hQ hS, Measure.compProd_apply (hQ hS),
        Measure.bind_apply hS (measurable_of_countable _).aemeasurable]
      simp_rw [Measure.map_apply (measurable_of_finite _) hS]
      rw [lintegral_map (μ := μ.map (frestrictLe s))
        (measurable_of_finite _) (measurable_of_finite _)]
      rfl

/-- PMF successor of the observation augmentation, written with the same
measure bind as for the canonical path. -/
lemma observationTrajectory_toMeasure_succ (η : Window (m + 1) ι) (b : NNReal)
    (hb : ((m + 1 : ℕ) : NNReal) * b ≤ 1) (n : ι → ℕ) (s : ℕ) :
    (observationTrajectory η b hb n (s + 1)).toMeasure =
      (observationTrajectory η b hb n s).toMeasure.bind
        (fun st => (step st.1 b hb).toMeasure.map
          (fun next => (next, recordCounts n s st.2 st.1))) := by
  classical
  rw [observationTrajectory_succ]
  ext S hS
  rw [PMF.toMeasure_bind_apply _ _ S hS, tsum_fintype,
    Measure.bind_apply hS (measurable_of_countable _).aemeasurable,
    lintegral_fintype]
  apply Finset.sum_congr rfl
  intro st hst
  rw [PMF.toMeasure_apply_singleton _ st (measurableSet_singleton st)]
  have hstep : (observationStep n s b hb st).toMeasure S =
      (step st.1 b hb).toMeasure.map
        (fun next => (next, recordCounts n s st.2 st.1)) S := by
    unfold observationStep
    rw [← PMF.toMeasure_map (p := step st.1 b hb)
      (f := fun next => (next, recordCounts n s st.2 st.1))
      (measurable_of_finite _)]
  rw [hstep]
  exact mul_comm _ _

lemma berwPathMeasure_observation_zero (η : Window (m + 1) ι) (b : NNReal)
    (hb : ((m + 1 : ℕ) : NNReal) * b ≤ 1) (n : ι → ℕ) :
    (berwPathMeasure η b hb).map (pathObservationState n 0) =
      (observationTrajectory η b hb n 0).toMeasure := by
  classical
  let init : Window (m + 1) ι → ObservationState m ι := fun ξ => (ξ, fun _ => 0)
  have hinit : Measurable init := measurable_of_finite _
  calc
    (berwPathMeasure η b hb).map (pathObservationState n 0) =
        ((berwPathMeasure η b hb).map (fun ξ => ξ 0)).map init := by
      rw [Measure.map_map hinit (by fun_prop)]
      apply congrArg (fun f : (ℕ → Window (m + 1) ι) → ObservationState m ι =>
        (berwPathMeasure η b hb).map f)
      funext ξ
      exact pathObservationState_zero n ξ
    _ = (Measure.dirac η).map init := by rw [berwPathMeasure_zero]
    _ = (observationTrajectory η b hb n 0).toMeasure := by
      rw [Measure.map_dirac' hinit, observationTrajectory_zero, PMF.toMeasure_pure]

/-- **Full joint-law identification.**  The distinct-time observation PMF is
exactly the distribution of the observations read from one actual BERW path. -/
theorem berwPathMeasure_observation (η : Window (m + 1) ι) (b : NNReal)
    (hb : ((m + 1 : ℕ) : NNReal) * b ≤ 1) (n : ι → ℕ) (s : ℕ) :
    (berwPathMeasure η b hb).map (pathObservationState n s) =
      (observationTrajectory η b hb n s).toMeasure := by
  induction s with
  | zero => exact berwPathMeasure_observation_zero η b hb n
  | succ s ih =>
      rw [berwPathMeasure_observation_succ, ih, observationTrajectory_toMeasure_succ]

/-- At a dominating horizon, the recorded product is literally the joint PGF
monomial evaluated on the canonical path. -/
lemma observedProduct_on_path (n : ι → ℕ) (z : ι → ℝ)
    (H : ℕ) (hH : ∀ i, n i ≤ H) (ξ : ℕ → Window (m + 1) ι) :
    observedProduct n z H (pathObservationState n H ξ) =
      ∏ i, z i ^ familyCount (ξ (n i)) i := by
  classical
  unfold observedProduct pastObservationProduct dueObservationProduct
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i hi
  by_cases heq : n i = H
  · have hnlt : ¬n i < H := by omega
    simp [pathObservationState, prefixObservationState, heq, hnlt]
  · have hle := hH i
    have hlt : n i < H := by omega
    simp [pathObservationState, prefixObservationState, heq, hlt]

/-- Measurable structure of the observation state read from the path. -/
lemma measurable_pathObservationState (n : ι → ℕ) (s : ℕ) :
    Measurable (pathObservationState n s :
      (ℕ → Window (m + 1) ι) → ObservationState m ι) := by
  exact (measurable_of_finite _).comp (by fun_prop)

/-- The actual joint observation product on the canonical path has exactly the
expectation studied by `trajectory_multivariate_pgf_comparison`. -/
lemma berwPathMeasure_integral_jointProduct (η : Window (m + 1) ι) (b : NNReal)
    (hb : ((m + 1 : ℕ) : NNReal) * b ≤ 1) (n : ι → ℕ) (z : ι → ℝ)
    (H : ℕ) (hH : ∀ i, n i ≤ H) :
    (∫ ξ, ∏ i, z i ^ familyCount (ξ (n i)) i ∂berwPathMeasure η b hb) =
      ∫ st, observedProduct n z H st ∂(observationTrajectory η b hb n H).toMeasure := by
  classical
  calc
    (∫ ξ, ∏ i, z i ^ familyCount (ξ (n i)) i ∂berwPathMeasure η b hb) =
        ∫ st, observedProduct n z H st
          ∂(berwPathMeasure η b hb).map (pathObservationState n H) := by
      rw [integral_map (measurable_pathObservationState n H).aemeasurable
        (measurable_of_finite _).aestronglyMeasurable]
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun ξ => (observedProduct_on_path n z H hH ξ).symm
    _ = ∫ st, observedProduct n z H st ∂(observationTrajectory η b hb n H).toMeasure := by
      rw [berwPathMeasure_observation]

/-- R5 stated directly for the joint observations of the actual canonical
path, with no augmented-process expectation left in the middle expression. -/
theorem berwPathMeasure_multivariate_pgf_comparison
    (η : Window (m + 1) ι) (b : NNReal)
    (hb : ((m + 1 : ℕ) : NNReal) * b ≤ 1) (n : ι → ℕ) {z : ι → ℝ}
    (hz₀ : ∀ i, 0 ≤ z i) (hz₁ : ∀ i, z i ≤ 1) (H : ℕ)
    (hH : ∀ i, n i ≤ H) :
    0 ≤ independentRemaining (b : ℝ) n z 0 η -
        (∫ ξ, ∏ i, z i ^ familyCount (ξ (n i)) i ∂berwPathMeasure η b hb) ∧
      independentRemaining (b : ℝ) n z 0 η -
        (∫ ξ, ∏ i, z i ^ familyCount (ξ (n i)) i ∂berwPathMeasure η b hb) ≤
        ∑ s ∈ Finset.range H, ∫ ξ, observationActivity (b : ℝ) n z s ξ ^ 2
          ∂(trajectory η b hb s).toMeasure := by
  rw [berwPathMeasure_integral_jointProduct η b hb n z H hH]
  exact trajectory_multivariate_pgf_comparison η b hb n hz₀ hz₁ H hH

/-- Joint extinction by prescribed finite deadlines. -/
def jointDeadlineExtinction (n : ι → ℕ) : Set (ℕ → Window (m + 1) ι) :=
  {ξ | ∀ i, familyDeath ξ i ≤ (n i : WithTop ℕ)}

/-- Joint vanishing of the actual observed family counts. -/
def jointDeadlineZero (n : ι → ℕ) : Set (ℕ → Window (m + 1) ι) :=
  {ξ | ∀ i, familyCount (ξ (n i)) i = 0}

lemma measurableSet_jointDeadlineZero (n : ι → ℕ) :
    MeasurableSet (jointDeadlineZero n :
      Set (ℕ → Window (m + 1) ι)) := by
  have hcount : ∀ i, Measurable (fun ξ : ℕ → Window (m + 1) ι =>
      familyCount (ξ (n i)) i) := by
    intro i
    have hw : Measurable (fun ξ : ℕ → Window (m + 1) ι => ξ (n i)) := by
      fun_prop
    exact (measurable_of_countable (fun w : Window (m + 1) ι =>
      familyCount w i)).comp hw
  unfold jointDeadlineZero
  simp only [Set.setOf_forall]
  exact MeasurableSet.iInter fun i => hcount i (measurableSet_singleton 0)

/-- On actual BERW paths, the two finite-deadline events coincide. -/
lemma jointDeadlineExtinction_ae_eq_zero (η : Window (m + 1) ι) (b : NNReal)
    (hb : ((m + 1 : ℕ) : NNReal) * b ≤ 1) (n : ι → ℕ) :
    (jointDeadlineExtinction n : Set (ℕ → Window (m + 1) ι)) =ᵐ[berwPathMeasure η b hb]
      jointDeadlineZero n := by
  filter_upwards [ae_isBERWPath_berwPathMeasure η b hb] with ξ hξ
  apply propext
  change (∀ i, familyDeath ξ i ≤ (n i : WithTop ℕ)) ↔
    ∀ i, familyCount (ξ (n i)) i = 0
  exact forall_congr' fun i => familyDeath_le_nat_iff hξ i (n i)

lemma zeroPow_familyCount_prod_eq_indicator (n : ι → ℕ)
    (ξ : ℕ → Window (m + 1) ι) :
    (∏ i, (0 : ℝ) ^ familyCount (ξ (n i)) i) =
      (jointDeadlineZero n).indicator (1 : (ℕ → Window (m + 1) ι) → ℝ) ξ := by
  classical
  by_cases h : ∀ i, familyCount (ξ (n i)) i = 0
  · have hmem : ξ ∈ jointDeadlineZero n := h
    rw [Set.indicator_of_mem hmem]
    apply Finset.prod_eq_one
    intro i hi
    simp [h i]
  · have hmem : ξ ∉ jointDeadlineZero n := h
    rw [Set.indicator_of_notMem hmem]
    push_neg at h
    obtain ⟨i, hi⟩ := h
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    exact zero_pow hi

/-- Exact zero-argument joint PGF: the probability that all observed family
counts vanish. -/
lemma integral_zeroPow_familyCount (η : Window (m + 1) ι) (b : NNReal)
    (hb : ((m + 1 : ℕ) : NNReal) * b ≤ 1) (n : ι → ℕ) :
    (∫ ξ, ∏ i, (0 : ℝ) ^ familyCount (ξ (n i)) i ∂berwPathMeasure η b hb) =
      (berwPathMeasure η b hb).real (jointDeadlineZero n) := by
  classical
  calc
    (∫ ξ, ∏ i, (0 : ℝ) ^ familyCount (ξ (n i)) i ∂berwPathMeasure η b hb) =
        ∫ ξ, (jointDeadlineZero n).indicator
          (1 : (ℕ → Window (m + 1) ι) → ℝ) ξ ∂berwPathMeasure η b hb := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun ξ => zeroPow_familyCount_prod_eq_indicator n ξ
    _ = (berwPathMeasure η b hb).real (jointDeadlineZero n) :=
      integral_indicator_one (measurableSet_jointDeadlineZero n)

/-- **Actual joint void probability.**  The zero-argument multitime PGF is the
probability of the family-extinction event used by the marked point process. -/
theorem berwPathMeasure_jointExtinction_real (η : Window (m + 1) ι) (b : NNReal)
    (hb : ((m + 1 : ℕ) : NNReal) * b ≤ 1) (n : ι → ℕ) :
    (berwPathMeasure η b hb).real (jointDeadlineExtinction n) =
      ∫ ξ, ∏ i, (0 : ℝ) ^ familyCount (ξ (n i)) i ∂berwPathMeasure η b hb := by
  rw [integral_zeroPow_familyCount]
  exact measureReal_congr (jointDeadlineExtinction_ae_eq_zero η b hb n)

/-- R5 for the actual marked-process void probability at arbitrary finite
observation deadlines. -/
theorem berwPathMeasure_jointExtinction_comparison
    (η : Window (m + 1) ι) (b : NNReal)
    (hb : ((m + 1 : ℕ) : NNReal) * b ≤ 1) (n : ι → ℕ) (H : ℕ)
    (hH : ∀ i, n i ≤ H) :
    0 ≤ independentRemaining (b : ℝ) n (fun _ => 0) 0 η -
        (berwPathMeasure η b hb).real (jointDeadlineExtinction n) ∧
      independentRemaining (b : ℝ) n (fun _ => 0) 0 η -
        (berwPathMeasure η b hb).real (jointDeadlineExtinction n) ≤
        ∑ s ∈ Finset.range H, ∫ ξ,
          observationActivity (b : ℝ) n (fun _ => 0) s ξ ^ 2
            ∂(trajectory η b hb s).toMeasure := by
  have h := berwPathMeasure_multivariate_pgf_comparison η b hb n
    (z := fun _ => 0) (fun _ => le_rfl) (fun _ => zero_le_one) H hH
  rwa [← berwPathMeasure_jointExtinction_real η b hb n] at h

end PathObservations

end Berw

