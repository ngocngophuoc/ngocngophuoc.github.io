import Berw.ActivityLimit
import Berw.TrajectoryMean
import Berw.TrajectorySecondMoment
import Berw.R8Activity

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace Berw

open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators ENNReal Topology

-- The proof uses only standard Mathlib probability constructions.

/-- In the subcritical regime, the exact mean occupancies of the finite BERW
trajectory have a uniformly bounded sequence of partial sums. -/
lemma sum_remainingMean_range_le_subcritical {m : ℕ} {ι : Type*} [Fintype ι]
    {p : NNReal} (hp0 : 0 < p) (hp1 : p < 1)
    (η : Window (m + 1) ι) (N : ℕ) :
    (∑ s ∈ Finset.range N,
      remainingMean ((p : ℝ) / ((m + 1 : ℕ) : ℝ)) s η) ≤
      (∑ j : Fin (m + 1), if (η j).isSome then
        ((j.val + 1 : ℕ) : ℝ) * (1 - (p : ℝ))⁻¹ else 0) := by
  have hp0R : (0 : ℝ) < p := by exact_mod_cast hp0
  have hp1R : (p : ℝ) < 1 := by exact_mod_cast hp1
  unfold remainingMean
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro j _hj
  by_cases hj : (η j).isSome
  · simp only [hj, ↓reduceIte]
    exact sum_D_range_le_lifetime hp0R hp1R (Nat.succ_pos m) N (j.val + 1)
  · simp [hj]

/-- Summable expected activity for the exact PMF trajectory, before choosing
an infinite-horizon coupling. -/
lemma summable_remainingMean_subcritical {m : ℕ} {ι : Type*} [Fintype ι]
    {p : NNReal} (hp0 : 0 < p) (hp1 : p < 1)
    (η : Window (m + 1) ι) :
    Summable (fun n => remainingMean ((p : ℝ) / ((m + 1 : ℕ) : ℝ)) n η) := by
  apply summable_of_sum_range_le
    (c := ∑ j : Fin (m + 1), if (η j).isSome then
      ((j.val + 1 : ℕ) : ℝ) * (1 - (p : ℝ))⁻¹ else 0)
  · intro n
    apply remainingMean_nonneg
    positivity
  · exact sum_remainingMean_range_le_subcritical hp0 hp1 η

/-! ## A canonical filtered process on parent-choice sequences -/

/-- A parent choice for a window of length `m + 1`. -/
abbrev ParentChoice (m : ℕ) := Option (Fin (m + 1))

local instance parentChoiceMeasurableSpace (m : ℕ) :
    MeasurableSpace (ParentChoice m) := ⊤

local instance windowMeasurableSpaceActual (m : ℕ) (ι : Type*) :
    MeasurableSpace (Window m ι) := ⊤

/-- The state after `n` updates. Coordinate zero is a dummy choice; the
choice producing the state at time `s + 1` is coordinate `s + 1`. -/
def pathWindow {m : ℕ} {ι : Type*} (η : Window (m + 1) ι)
    (c : ℕ → ParentChoice m) : ℕ → Window (m + 1) ι
  | 0 => η
  | n + 1 => advance (pathWindow η c n) (c (n + 1))

@[simp] lemma pathWindow_zero {m : ℕ} {ι : Type*} (η : Window (m + 1) ι)
    (c : ℕ → ParentChoice m) : pathWindow η c 0 = η := rfl

@[simp] lemma pathWindow_succ {m : ℕ} {ι : Type*} (η : Window (m + 1) ι)
    (c : ℕ → ParentChoice m) (n : ℕ) :
    pathWindow η c (n + 1) = advance (pathWindow η c n) (c (n + 1)) := rfl

/-- The birth indicator at update `n`. -/
def pathBirth {m : ℕ} {ι : Type*} (η : Window (m + 1) ι)
    (c : ℕ → ParentChoice m) (n : ℕ) : Bool :=
  (copiedLabel (pathWindow η c n) (c (n + 1))).isSome

lemma pathWindow_congr {m : ℕ} {ι : Type*} (η : Window (m + 1) ι)
    (c d : ℕ → ParentChoice m) {n : ℕ}
    (h : ∀ k, k ≤ n → c k = d k) : pathWindow η c n = pathWindow η d n := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [pathWindow_succ, pathWindow_succ,
        ih (fun k hk => h k (hk.trans (Nat.le_succ n))), h (n + 1) le_rfl]

/-- A default infinite extension of a finite choice history. -/
def extendChoices {m : ℕ} {n : ℕ}
    (x : Π _i : Finset.Iic n, ParentChoice m) : ℕ → ParentChoice m :=
  fun k => if hk : k ∈ Finset.Iic n then x ⟨k, hk⟩ else none

/-- The state determined by a finite choice history. -/
def historyWindow {m : ℕ} {ι : Type*} (η : Window (m + 1) ι) {n : ℕ}
    (x : Π _i : Finset.Iic n, ParentChoice m) : Window (m + 1) ι :=
  pathWindow η (extendChoices x) n

lemma historyWindow_frestrictLe {m : ℕ} {ι : Type*} (η : Window (m + 1) ι)
    (c : ℕ → ParentChoice m) (n : ℕ) :
    historyWindow η (Preorder.frestrictLe n c) = pathWindow η c n := by
  unfold historyWindow
  apply pathWindow_congr
  intro k hk
  simp [extendChoices, Preorder.frestrictLe_apply, Finset.mem_Iic.mpr hk]

lemma pathWindow_updateFinset {m : ℕ} {ι : Type*} (η : Window (m + 1) ι)
    {n : ℕ} (x : Π _i : Finset.Iic n, ParentChoice m)
    (y : ℕ → ParentChoice m) :
    pathWindow η (Function.updateFinset y (Finset.Iic n) x) n = historyWindow η x := by
  unfold historyWindow
  apply pathWindow_congr
  intro k hk
  simp [Function.updateFinset, extendChoices, hk]

/-- Finite-history test functions are measurable with respect to the
canonical filtration. -/
lemma measurable_piLE_of_comp_frestrictLe {m : ℕ} {n : ℕ} {Z : Type*}
    [MeasurableSpace Z] (G : (Π _i : Finset.Iic n, ParentChoice m) → Z)
    {f : (ℕ → ParentChoice m) → Z}
    (hf : f = G ∘ Preorder.frestrictLe n) :
    Measurable[Filtration.piLE n] f := by
  rw [Filtration.piLE_eq_comap_frestrictLe, hf]
  exact (measurable_of_countable G).comp (comap_measurable _)

lemma measurable_pathWindow {m : ℕ} {ι : Type*} [Fintype ι]
    (η : Window (m + 1) ι) (n : ℕ) :
    Measurable[Filtration.piLE n] (fun c => pathWindow η c n) := by
  apply measurable_piLE_of_comp_frestrictLe
    (fun x => historyWindow η x)
  funext c
  exact (historyWindow_frestrictLe η c n).symm

lemma measurable_pathWindow_test {m : ℕ} {ι : Type*} [Fintype ι]
    (η : Window (m + 1) ι) (n : ℕ) (F : Window (m + 1) ι → ℝ) :
    Measurable[Filtration.piLE n] (fun c => F (pathWindow η c n)) := by
  apply measurable_piLE_of_comp_frestrictLe
    (fun x => F (historyWindow η x))
  funext c
  rw [Function.comp_apply, historyWindow_frestrictLe]

lemma measurable_pathNext_test {m : ℕ} {ι : Type*} [Fintype ι]
    (η : Window (m + 1) ι) (n : ℕ) (F : Window (m + 1) ι → ParentChoice m → ℝ) :
    Measurable[Filtration.piLE (n + 1)]
      (fun c => F (pathWindow η c n) (c (n + 1))) := by
  apply measurable_piLE_of_comp_frestrictLe
    (fun x => F (pathWindow η (extendChoices x) n) (x ⟨n + 1, Finset.mem_Iic.mpr le_rfl⟩))
  funext c
  simp only [Function.comp_apply, Preorder.frestrictLe_apply]
  congr 1
  apply pathWindow_congr
  intro k hk
  simp [extendChoices, Finset.mem_Iic.mpr (hk.trans (Nat.le_succ n))]

/-- The Markov kernel for the next parent choice. -/
noncomputable def berwChoiceKernel {m : ℕ} {ι : Type*} [Fintype ι]
    (η : Window (m + 1) ι) (b : NNReal)
    (hb : ((m + 1 : ℕ) : NNReal) * b ≤ 1) (n : ℕ) :
    Kernel (Π _i : Finset.Iic n, ParentChoice m) (ParentChoice m) :=
  Kernel.ofFunOfCountable (fun x => (choice (historyWindow η x) b hb).toMeasure)

instance {m : ℕ} {ι : Type*} [Fintype ι]
    (η : Window (m + 1) ι) (b : NNReal)
    (hb : ((m + 1 : ℕ) : NNReal) * b ≤ 1) (n : ℕ) :
    IsMarkovKernel (berwChoiceKernel η b hb n) := by
  constructor
  intro x
  change IsProbabilityMeasure (choice (historyWindow η x) b hb).toMeasure
  infer_instance

/-- Ionescu--Tulcea's probability measure on the infinite parent-choice
sequence, started with the dummy choice `none`. -/
noncomputable def choiceTrajectoryMeasure {m : ℕ} {ι : Type*} [Fintype ι]
    (η : Window (m + 1) ι) (b : NNReal)
    (hb : ((m + 1 : ℕ) : NNReal) * b ≤ 1) : Measure (ℕ → ParentChoice m) :=
  Kernel.traj (berwChoiceKernel η b hb) 0 (fun _ => none)

instance {m : ℕ} {ι : Type*} [Fintype ι]
    (η : Window (m + 1) ι) (b : NNReal)
    (hb : ((m + 1 : ℕ) : NNReal) * b ≤ 1) :
    IsProbabilityMeasure (choiceTrajectoryMeasure η b hb) := by
  unfold choiceTrajectoryMeasure
  infer_instance

lemma memLp_pathWindow_test {m : ℕ} {ι : Type*} [Fintype ι]
    (η : Window (m + 1) ι) (b : NNReal)
    (hb : ((m + 1 : ℕ) : NNReal) * b ≤ 1) (n : ℕ)
    (F : Window (m + 1) ι → ℝ) (q : ENNReal) :
    MemLp (fun c => F (pathWindow η c n)) q (choiceTrajectoryMeasure η b hb) := by
  obtain ⟨C, hC⟩ := Finite.exists_le (fun ξ : Window (m + 1) ι => ‖F ξ‖)
  exact MemLp.of_bound
    (((measurable_pathWindow_test η n F).mono
      (Filtration.piLE.le n) le_rfl).stronglyMeasurable.aestronglyMeasurable)
    C (Filter.Eventually.of_forall (fun c => hC (pathWindow η c n)))

lemma memLp_pathNext_test {m : ℕ} {ι : Type*} [Fintype ι]
    (η : Window (m + 1) ι) (b : NNReal)
    (hb : ((m + 1 : ℕ) : NNReal) * b ≤ 1) (n : ℕ)
    (F : Window (m + 1) ι → ParentChoice m → ℝ) (q : ENNReal) :
    MemLp (fun c => F (pathWindow η c n) (c (n + 1))) q
      (choiceTrajectoryMeasure η b hb) := by
  obtain ⟨C, hC⟩ := Finite.exists_le
    (fun z : Window (m + 1) ι × ParentChoice m => ‖F z.1 z.2‖)
  exact MemLp.of_bound
    (((measurable_pathNext_test η n F).mono
      (Filtration.piLE.le (n + 1)) le_rfl).stronglyMeasurable.aestronglyMeasurable)
    C (Filter.Eventually.of_forall (fun c => hC (pathWindow η c n, c (n + 1))))

/-- The next choice has exactly the physical-slot BERW law conditionally on
all choices which determine the current window. -/
lemma condExp_pathNext_test {m : ℕ} {ι : Type*} [Fintype ι]
    (η : Window (m + 1) ι) (b : NNReal)
    (hb : ((m + 1 : ℕ) : NNReal) * b ≤ 1) (n : ℕ)
    (F : Window (m + 1) ι → ParentChoice m → ℝ) :
    (choiceTrajectoryMeasure η b hb)[
      fun c => F (pathWindow η c n) (c (n + 1)) |
        Filtration.piLE (X := fun _ : ℕ => ParentChoice m) n] =ᵐ[
        choiceTrajectoryMeasure η b hb]
      fun c => ∫ a, F (pathWindow η c n) a
        ∂(choice (pathWindow η c n) b hb).toMeasure := by
  have hInt : Integrable (fun c => F (pathWindow η c n) (c (n + 1)))
      (choiceTrajectoryMeasure η b hb) :=
    (memLp_pathNext_test η b hb n F 1).integrable (by norm_num)
  refine (Kernel.condExp_traj (X := fun _ : ℕ => ParentChoice m)
    (κ := berwChoiceKernel η b hb) (x₀ := fun _ => none)
    (Nat.zero_le n) hInt).trans ?_
  filter_upwards with c
  let x : Π _i : Finset.Iic n, ParentChoice m := Preorder.frestrictLe n c
  have hmeas : AEStronglyMeasurable
      (fun y => F (pathWindow η y n) (y (n + 1)))
      (Kernel.traj (berwChoiceKernel η b hb) n x) :=
    (((measurable_pathNext_test η n F).mono
      (Filtration.piLE.le (n + 1)) le_rfl).stronglyMeasurable.aestronglyMeasurable)
  rw [Kernel.integral_traj (X := fun _ : ℕ => ParentChoice m) x hmeas]
  simp_rw [pathWindow_updateFinset]
  have hnext (y : ℕ → ParentChoice m) :
      Function.updateFinset y (Finset.Iic n) x (n + 1) = y (n + 1) := by
    simp [Function.updateFinset]
  simp_rw [hnext]
  rw [← MeasureTheory.integral_map (measurable_pi_apply (n + 1)).aemeasurable
    (measurable_of_finite _).stronglyMeasurable.aestronglyMeasurable]
  have hmap :
      Measure.map (fun y : ℕ → ParentChoice m => y (n + 1))
        (Kernel.traj (berwChoiceKernel η b hb) n x) =
        (choice (historyWindow η x) b hb).toMeasure := by
    rw [← Kernel.map_apply
      (Kernel.traj (X := fun _ : ℕ => ParentChoice m) (berwChoiceKernel η b hb) n)
      (measurable_pi_apply (n + 1)) x]
    change ((Kernel.traj (berwChoiceKernel η b hb) n).map
      (fun y : ℕ → ParentChoice m => y (n + 1))) x = _
    rw [Kernel.map_traj_succ_self (X := fun _ : ℕ => ParentChoice m)
      (κ := berwChoiceKernel η b hb)]
    rfl
  rw [hmap]
  change (∫ a, F (historyWindow η x) a
    ∂(choice (historyWindow η x) b hb).toMeasure) = _
  rw [show historyWindow η x = pathWindow η c n from historyWindow_frestrictLe η c n]

/-- Every marginal of the canonical infinite process is exactly the finite
PMF trajectory studied in `TrajectoryMean` and `TrajectorySecondMoment`. -/
lemma integral_pathWindow_test {m : ℕ} {ι : Type*} [Fintype ι]
    (η : Window (m + 1) ι) (b : NNReal)
    (hb : ((m + 1 : ℕ) : NNReal) * b ≤ 1) (n : ℕ)
    (F : Window (m + 1) ι → ℝ) :
    (∫ c, F (pathWindow η c n) ∂(choiceTrajectoryMeasure η b hb)) =
      ∫ ξ, F ξ ∂(trajectory η b hb n).toMeasure := by
  classical
  induction n generalizing F with
  | zero => simp [PMF.toMeasure_pure]
  | succ n ih =>
      let G : Window (m + 1) ι → ℝ := fun ξ =>
        ∫ ξ', F ξ' ∂(step ξ b hb).toMeasure
      calc
        (∫ c, F (pathWindow η c (n + 1)) ∂(choiceTrajectoryMeasure η b hb)) =
            ∫ c, F (advance (pathWindow η c n) (c (n + 1)))
              ∂(choiceTrajectoryMeasure η b hb) := by rfl
        _ = ∫ c, ((choiceTrajectoryMeasure η b hb)[
              fun c => F (advance (pathWindow η c n) (c (n + 1))) |
                Filtration.piLE (X := fun _ : ℕ => ParentChoice m) n] c)
              ∂(choiceTrajectoryMeasure η b hb) :=
          (integral_condExp (Filtration.piLE.le n)).symm
        _ = ∫ c, (∫ a, F (advance (pathWindow η c n) a)
              ∂(choice (pathWindow η c n) b hb).toMeasure)
              ∂(choiceTrajectoryMeasure η b hb) := by
          apply integral_congr_ae
          exact condExp_pathNext_test η b hb n (fun ξ a => F (advance ξ a))
        _ = ∫ c, G (pathWindow η c n) ∂(choiceTrajectoryMeasure η b hb) := by
          apply integral_congr_ae
          exact Filter.Eventually.of_forall (fun c => (integral_step _ b hb F).symm)
        _ = ∫ ξ, G ξ ∂(trajectory η b hb n).toMeasure := ih G
        _ = ∫ ξ, F ξ ∂(trajectory η b hb (n + 1)).toMeasure := by
          rw [trajectory_succ, PMF.integral_bind_fintype]

/-- The actual infinite-process occupancy mean is the exact `remainingMean`
from the finite PMF trajectory. -/
lemma integral_occupancy_pathWindow {m : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (η : Window (m + 1) ι) (b : NNReal)
    (hb : ((m + 1 : ℕ) : NNReal) * b ≤ 1) (n : ℕ) :
    (∫ c, (occupancy (pathWindow η c n) : ℝ) ∂(choiceTrajectoryMeasure η b hb)) =
      remainingMean (b : ℝ) n η := by
  calc
    (∫ c, (occupancy (pathWindow η c n) : ℝ) ∂(choiceTrajectoryMeasure η b hb)) =
        ∫ ξ, (occupancy ξ : ℝ) ∂(trajectory η b hb n).toMeasure :=
      integral_pathWindow_test η b hb n (fun ξ => (occupancy ξ : ℝ))
    _ = remainingMean (b : ℝ) n η := trajectory_mean η b hb n

/-- Expected activity is summable on the actual filtered BERW process. -/
lemma summable_expected_occupancy_choiceTrajectory {m : ℕ} {ι : Type*}
    [Fintype ι] [DecidableEq ι] {p : NNReal} (hp0 : 0 < p) (hp1 : p < 1)
    (η : Window (m + 1) ι) :
    let b : NNReal := p / ((m + 1 : ℕ) : NNReal)
    let hb := birthParam_mul_le p hp1.le (m := m)
    Summable (fun n => ∫ c, (occupancy (pathWindow η c n) : ℝ)
      ∂(choiceTrajectoryMeasure η b hb)) := by
  let b : NNReal := p / ((m + 1 : ℕ) : NNReal)
  let hb := birthParam_mul_le p hp1.le (m := m)
  apply (summable_remainingMean_subcritical hp0 hp1 η).congr
  intro n
  rw [integral_occupancy_pathWindow]
  simp

/-- Forgetting family labels yields the binary window used in R17. -/
def binaryWindow {m : ℕ} {ι : Type*} (ξ : Window (m + 1) ι) : BinaryWindow m :=
  fun j => (ξ j).isSome

lemma countOnes_binaryWindow {m : ℕ} {ι : Type*} (ξ : Window (m + 1) ι) :
    countOnes (binaryWindow ξ) = occupancy ξ := by
  unfold countOnes occupancy binaryWindow
  apply Finset.sum_congr rfl
  intro j _hj
  by_cases hj : (ξ j).isSome <;> simp [hj]

/-- Forgetting labels commutes with the physical update, including the fact
that copying is selected before the oldest slot is deleted. -/
lemma binaryWindow_advance {m : ℕ} {ι : Type*} (ξ : Window (m + 1) ι)
    (c : ParentChoice m) :
    binaryWindow (advance ξ c) =
      shiftWindow (binaryWindow ξ) (copiedLabel ξ c).isSome := by
  funext k
  refine Fin.lastCases (motive := fun k => binaryWindow (advance ξ c) k =
    shiftWindow (binaryWindow ξ) (copiedLabel ξ c).isSome k) ?_ (fun j => ?_) k
  · simp [binaryWindow, shiftWindow, advance]
  · simp [binaryWindow, shiftWindow, advance, Fin.tail_def]

lemma pathBirth_toNat_copiedOne {m : ℕ} {ι : Type*} (η : Window (m + 1) ι)
    (c : ℕ → ParentChoice m) (n : ℕ) :
    (((pathBirth η c n).toNat : ℝ)) =
      (copiedOne (pathWindow η c n) (c (n + 1)) : ℝ) := by
  unfold pathBirth copiedOne
  by_cases h : (copiedLabel (pathWindow η c n) (c (n + 1))).isSome <;> simp [h]

lemma binary_pathWindow_step {m : ℕ} {ι : Type*} (η : Window (m + 1) ι)
    (c : ℕ → ParentChoice m) (n : ℕ) :
    binaryWindow (pathWindow η c (n + 1)) =
      shiftWindow (binaryWindow (pathWindow η c n)) (pathBirth η c n) := by
  exact binaryWindow_advance _ _

/-- The exact Bernoulli conditional mean on the actual choice filtration. -/
lemma condExp_pathBirth {m : ℕ} {ι : Type*} [Fintype ι]
    (η : Window (m + 1) ι) (b : NNReal)
    (hb : ((m + 1 : ℕ) : NNReal) * b ≤ 1) (n : ℕ) :
    (choiceTrajectoryMeasure η b hb)[
      fun c => (((pathBirth η c n).toNat : ℝ)) |
        Filtration.piLE (X := fun _ : ℕ => ParentChoice m) n] =ᵐ[
        choiceTrajectoryMeasure η b hb]
      fun c => (b : ℝ) * (occupancy (pathWindow η c n) : ℝ) := by
  have hleft : (fun c => (((pathBirth η c n).toNat : ℝ))) =
      (fun c => (copiedOne (pathWindow η c n) (c (n + 1)) : ℝ)) := by
    funext c
    exact pathBirth_toNat_copiedOne η c n
  rw [hleft]
  have h := condExp_pathNext_test η b hb n
    (fun ξ a => (copiedOne ξ a : ℝ))
  filter_upwards [h] with c hc
  rw [hc, integral_copiedOne, mul_comm]

lemma measurable_pathBirth {m : ℕ} {ι : Type*} [Fintype ι]
    (η : Window (m + 1) ι) (n : ℕ) :
    Measurable[Filtration.piLE (n + 1)]
      (fun c => (((pathBirth η c n).toNat : ℝ))) := by
  simpa only [pathBirth_toNat_copiedOne] using
    (measurable_pathNext_test η n (fun ξ a => (copiedOne ξ a : ℝ)))

lemma memLp_pathBirth {m : ℕ} {ι : Type*} [Fintype ι]
    (η : Window (m + 1) ι) (b : NNReal)
    (hb : ((m + 1 : ℕ) : NNReal) * b ≤ 1) (n : ℕ) (q : ENNReal) :
    MemLp (fun c => (((pathBirth η c n).toNat : ℝ))) q
      (choiceTrajectoryMeasure η b hb) := by
  simpa only [pathBirth_toNat_copiedOne] using
    (memLp_pathNext_test η b hb n (fun ξ a => (copiedOne ξ a : ℝ)) q)

/-- R17 for the actual BERW trajectory, on its explicitly constructed filtered
probability space. No activity-summability, conditional-law or absorption
hypothesis remains in the statement. -/
lemma actual_activity_mean_variance {m : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {p : NNReal} (hp0 : 0 < p) (hp1 : p < 1) (η : Window (m + 1) ι) :
    let b : NNReal := p / ((m + 1 : ℕ) : NNReal)
    let hb := birthParam_mul_le p hp1.le (m := m)
    MemLp (fun c => infiniteBirths (pathBirth η c)) 2
        (choiceTrajectoryMeasure η b hb) ∧
      (∫ c, infiniteBirths (pathBirth η c) ∂(choiceTrajectoryMeasure η b hb)) =
        (p : ℝ) * (remainingWeight (binaryWindow η) : ℝ) /
          ((m + 1) * (1 - (p : ℝ))) ∧
      variance (fun c => infiniteBirths (pathBirth η c))
        (choiceTrajectoryMeasure η b hb) ≤
        (∫ c, infiniteBirths (pathBirth η c) ∂(choiceTrajectoryMeasure η b hb)) /
          (1 - (p : ℝ)) ^ 2 ∧
      Tendsto (fun n => eLpNorm
        ((∑ s ∈ Finset.range n,
          ((fun c => (((pathBirth η c s).toNat : ℝ))) -
            fun c => (p : ℝ) / (m + 1) *
              (countOnes (binaryWindow (pathWindow η c s)) : ℝ))) -
          fun c => (1 - (p : ℝ)) * (infiniteBirths (pathBirth η c) -
            ∫ ξ, infiniteBirths (pathBirth η ξ) ∂(choiceTrajectoryMeasure η b hb)))
          2 (choiceTrajectoryMeasure η b hb)) atTop (𝓝 0) := by
  let b : NNReal := p / ((m + 1 : ℕ) : NNReal)
  let hb := birthParam_mul_le p hp1.le (m := m)
  have hp1R : (p : ℝ) < 1 := by exact_mod_cast hp1
  have hX : ∀ s, MemLp (fun c => (((pathBirth η c s).toNat : ℝ))) 2
      (choiceTrajectoryMeasure η b hb) := fun s => memLp_pathBirth η b hb s 2
  have hA : ∀ s, MemLp
      (fun c => (countOnes (binaryWindow (pathWindow η c s)) : ℝ)) 2
      (choiceTrajectoryMeasure η b hb) := by
    intro s
    simpa only [countOnes_binaryWindow] using
      (memLp_pathWindow_test η b hb s (fun ξ => (occupancy ξ : ℝ)) 2)
  have hXadapted : ∀ s, AEStronglyMeasurable[Filtration.piLE (s + 1)]
      (fun c => (((pathBirth η c s).toNat : ℝ)))
      (choiceTrajectoryMeasure η b hb) := by
    intro s
    exact (measurable_pathBirth η s).stronglyMeasurable.aestronglyMeasurable
  have hAadapted : ∀ s, AEStronglyMeasurable[Filtration.piLE s]
      (fun c => (countOnes (binaryWindow (pathWindow η c s)) : ℝ))
      (choiceTrajectoryMeasure η b hb) := by
    intro s
    simpa only [countOnes_binaryWindow] using
      (measurable_pathWindow_test η s (fun ξ => (occupancy ξ : ℝ))).stronglyMeasurable.aestronglyMeasurable
  have hcond : ∀ s, (choiceTrajectoryMeasure η b hb)[
      fun c => (((pathBirth η c s).toNat : ℝ)) | Filtration.piLE s] =ᵐ[
        choiceTrajectoryMeasure η b hb]
      fun c => (p : ℝ) / (m + 1) *
        (countOnes (binaryWindow (pathWindow η c s)) : ℝ) := by
    intro s
    simpa only [countOnes_binaryWindow, b, NNReal.coe_div, NNReal.coe_add,
      NNReal.coe_one, NNReal.coe_natCast, Nat.cast_add, Nat.cast_one] using
      (condExp_pathBirth η b hb s)
  have hAsum : Summable (fun s =>
      ∫ c, (countOnes (binaryWindow (pathWindow η c s)) : ℝ)
        ∂(choiceTrajectoryMeasure η b hb)) := by
    simpa only [countOnes_binaryWindow] using
      (summable_expected_occupancy_choiceTrajectory hp0 hp1 η)
  exact activity_mean_variance_of_summable
    (μ := choiceTrajectoryMeasure η b hb)
    (Filtration.piLE (X := fun _ : ℕ => ParentChoice m))
    (fun c s => binaryWindow (pathWindow η c s)) (pathBirth η) (binaryWindow η)
    (p : ℝ) hp1R (fun c s => binary_pathWindow_step η c s) (fun _c => rfl)
    hX hA hXadapted hAadapted hcond hAsum

end Berw
