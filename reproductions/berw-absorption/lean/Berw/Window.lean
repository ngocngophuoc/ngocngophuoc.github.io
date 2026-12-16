import Mathlib

/-!
# A finite labelled model for the BERW restricted-memory update

A `Window m ι` lists the labels in the memory, from oldest to newest; `none`
is a zero and `some i` is a one belonging to family `i`.  The update kernel
below samples a physical slot, not a label.  Thus several slots carrying the
same label correctly have several chances to be copied.
-/

namespace Berw

open scoped BigOperators
open MeasureTheory

/-- A memory window ordered from oldest to newest. -/
abbrev Window (m : ℕ) (ι : Type*) := Fin m → Option ι

/-- The number of ones in a window. -/
def occupancy {m : ℕ} {ι : Type*} (η : Window m ι) : ℕ :=
  ∑ j, if (η j).isSome then 1 else 0

lemma occupancy_le {m : ℕ} {ι : Type*} (η : Window m ι) : occupancy η ≤ m := by
  unfold occupancy
  calc
    (∑ j : Fin m, if (η j).isSome then 1 else 0) ≤ ∑ _j : Fin m, 1 := by
      apply Finset.sum_le_sum
      intro j _hj
      split <;> simp
    _ = m := by simp

/-- The label selected for copying; selection precedes removal. -/
def copiedLabel {m : ℕ} {ι : Type*} (η : Window m ι) : Option (Fin m) → Option ι
  | none => none
  | some j => η j

/-- One labelled update of a window of length `m + 1`. -/
def advance {m : ℕ} {ι : Type*} (η : Window (m + 1) ι) (c : Option (Fin (m + 1))) :
    Window (m + 1) ι :=
  fun k => Fin.lastCases (copiedLabel η c) (fun j => η j.succ) k

/-- The unnormalised finite mass function for parent choice.  Every occupied
slot has mass `b`; an unoccupied slot has zero mass; the remaining mass is
assigned to appending a zero. -/
def choiceMass {m : ℕ} {ι : Type*} (η : Window m ι) (b : NNReal) :
    Option (Fin m) → NNReal
  | none => 1 - (occupancy η : NNReal) * b
  | some j => if (η j).isSome then b else 0

lemma occupancy_mul_le {m : ℕ} {ι : Type*} (η : Window m ι) (b : NNReal)
    (hb : (m : NNReal) * b ≤ 1) : (occupancy η : NNReal) * b ≤ 1 := by
  apply le_trans ?_ hb
  gcongr
  exact_mod_cast occupancy_le η

lemma sum_choiceMass_some {m : ℕ} {ι : Type*} (η : Window m ι) (b : NNReal) :
    (∑ j : Fin m, choiceMass η b (some j)) = (occupancy η : NNReal) * b := by
  classical
  simp only [choiceMass]
  rw [Finset.sum_ite]
  simp [occupancy, nsmul_eq_mul, mul_comm]

lemma sum_choiceMass {m : ℕ} {ι : Type*} (η : Window m ι) (b : NNReal)
    (hb : (m : NNReal) * b ≤ 1) : ∑ c, choiceMass η b c = 1 := by
  rw [Fintype.sum_option, sum_choiceMass_some]
  exact tsub_add_cancel_of_le (occupancy_mul_le η b hb)

/-- The exact one-step parent-choice law. -/
noncomputable def choice {m : ℕ} {ι : Type*} (η : Window m ι) (b : NNReal)
    (hb : (m : NNReal) * b ≤ 1) : PMF (Option (Fin m)) :=
  PMF.ofFintype (fun c => (choiceMass η b c : ENNReal)) (by
    have h := congrArg (fun x : NNReal => (x : ENNReal)) (sum_choiceMass η b hb)
    simpa only [ENNReal.ofNNReal_finsetSum, ENNReal.coe_one] using h)

@[simp] lemma choice_apply_none {m : ℕ} {ι : Type*} (η : Window m ι) (b : NNReal)
    (hb : (m : NNReal) * b ≤ 1) :
    choice η b hb none = 1 - (occupancy η : ENNReal) * b := by
  simp [choice, choiceMass, ENNReal.coe_sub]

@[simp] lemma choice_apply_some {m : ℕ} {ι : Type*} (η : Window m ι) (b : NNReal)
    (hb : (m : NNReal) * b ≤ 1) (j : Fin m) :
    choice η b hb (some j) = if (η j).isSome then (b : ENNReal) else 0 := by
  classical
  by_cases hj : (η j).isSome <;> simp [choice, choiceMass, hj]

/-- The Markov transition kernel on finite labelled windows. -/
noncomputable def step {m : ℕ} {ι : Type*} (η : Window (m + 1) ι) (b : NNReal)
    (hb : ((m + 1 : ℕ) : NNReal) * b ≤ 1) : PMF (Window (m + 1) ι) :=
  (choice η b hb).map (advance η)

/-- Iterating the one-step kernel gives the finite-window process started at
an arbitrary deterministic labelled window. -/
noncomputable def trajectory {m : ℕ} {ι : Type*} (η : Window (m + 1) ι) (b : NNReal)
    (hb : ((m + 1 : ℕ) : NNReal) * b ≤ 1) : ℕ → PMF (Window (m + 1) ι)
  | 0 => PMF.pure η
  | n + 1 => (trajectory η b hb n).bind (fun ξ => step ξ b hb)

@[simp] lemma trajectory_zero {m : ℕ} {ι : Type*} (η : Window (m + 1) ι) (b : NNReal)
    (hb : ((m + 1 : ℕ) : NNReal) * b ≤ 1) : trajectory η b hb 0 = PMF.pure η := rfl

@[simp] lemma trajectory_succ {m : ℕ} {ι : Type*} (η : Window (m + 1) ι) (b : NNReal)
    (hb : ((m + 1 : ℕ) : NNReal) * b ≤ 1) (n : ℕ) :
    trajectory η b hb (n + 1) = (trajectory η b hb n).bind (fun ξ => step ξ b hb) := rfl

end Berw

namespace Berw

/-- Whether the update appends a one, before accounting for deletion. -/
def copiedOne {m : ℕ} {ι : Type*} (η : Window m ι) (c : Option (Fin m)) : ℕ :=
  if (copiedLabel η c).isSome then 1 else 0

/-- Selection happens before removal: the new population plus the deleted
occupancy bit equals the old population plus the copied bit. -/
lemma occupancy_advance_balance {m : ℕ} {ι : Type*} (η : Window (m + 1) ι)
    (c : Option (Fin (m + 1))) :
    occupancy (advance η c) + (if (η 0).isSome then 1 else 0) =
      occupancy η + copiedOne η c := by
  have hnew := Fin.sum_univ_castSucc
    (fun k => if ((advance η c) k).isSome then (1 : ℕ) else 0)
  have hold := Fin.sum_univ_succ (fun k => if (η k).isSome then (1 : ℕ) else 0)
  unfold occupancy
  rw [hnew, hold]
  simp only [advance, Fin.lastCases_castSucc, Fin.lastCases_last]
  unfold copiedOne
  omega

/-- The finite parent-choice space carries the discrete measurable structure. -/
local instance optionFinMeasurableSpace (m : ℕ) : MeasurableSpace (Option (Fin m)) := ⊤

/-- The total copying probability is exactly `b` times the current number of
ones.  In particular, selection is uniform over physical occupied slots, not
over distinct labels. -/
lemma integral_copiedOne {m : ℕ} {ι : Type*} (η : Window m ι) (b : NNReal)
    (hb : (m : NNReal) * b ≤ 1) :
    ∫ c, (copiedOne η c : ℝ) ∂(choice η b hb).toMeasure =
      (occupancy η : ℝ) * (b : ℝ) := by
  classical
  rw [PMF.integral_eq_sum]
  simp only [copiedOne, copiedLabel, choice_apply_some, choice_apply_none,
    Option.isSome_none, Bool.false_eq_true, ↓reduceIte, Nat.cast_zero, smul_zero,
    Fintype.sum_option, zero_add]
  have hocc : (occupancy η : ℝ) * (b : ℝ) =
      ∑ j : Fin m, if (η j).isSome then (b : ℝ) else 0 := by
    simp only [occupancy, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero,
      Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _hj
    by_cases hj : (η j).isSome <;> simp [hj]
  rw [hocc]
  apply Finset.sum_congr rfl
  intro j _hj
  by_cases hj : (η j).isSome <;> simp [hj]

end Berw

namespace Berw

open MeasureTheory

local instance optionFinMeasurableSpace' (m : ℕ) : MeasurableSpace (Option (Fin m)) := ⊤

/-- All entries of a new state come from entries of the old state; the copy is
looked up before the oldest entry is removed. -/
lemma exists_source_of_advance {m : ℕ} {ι : Type*} (η : Window (m + 1) ι)
    (c : Option (Fin (m + 1))) (k : Fin (m + 1)) {i : ι}
    (hk : advance η c k = some i) : ∃ j, η j = some i := by
  refine Fin.lastCases (motive := fun k => advance η c k = some i → ∃ j, η j = some i)
    ?_ ?_ k hk
  · intro hk
    cases c with
    | none => simp [advance, copiedLabel] at hk
    | some j => exact ⟨j, by simpa [advance, copiedLabel] using hk⟩
  · intro j hk
    exact ⟨j.succ, by simpa [advance] using hk⟩

/-- A label absent at time `n` cannot reappear at time `n + 1`. -/
lemma not_mem_advance {m : ℕ} {ι : Type*} (η : Window (m + 1) ι)
    (c : Option (Fin (m + 1))) {i : ι} (hi : ∀ j, η j ≠ some i) :
    ∀ k, advance η c k ≠ some i := by
  intro k hk
  obtain ⟨j, hj⟩ := exists_source_of_advance η c k hk
  exact hi j hj

/-- Number of entries carrying a specified family label (`A_{i,n}`). -/
def familyCount {m : ℕ} {ι : Type*} [DecidableEq ι] (η : Window m ι) (i : ι) : ℕ :=
  ∑ j, if η j = some i then 1 else 0

/-- Whether the update copies a member of family `i`. -/
def copiedFamily {m : ℕ} {ι : Type*} [DecidableEq ι] (η : Window m ι) (i : ι)
    (c : Option (Fin m)) : ℕ :=
  if copiedLabel η c = some i then 1 else 0

/-- Familywise selection-before-removal balance. -/
lemma familyCount_advance_balance {m : ℕ} {ι : Type*} [DecidableEq ι]
    (η : Window (m + 1) ι) (c : Option (Fin (m + 1))) (i : ι) :
    familyCount (advance η c) i + (if η 0 = some i then 1 else 0) =
      familyCount η i + copiedFamily η i c := by
  have hnew := Fin.sum_univ_castSucc
    (fun k => if (advance η c) k = some i then (1 : ℕ) else 0)
  have hold := Fin.sum_univ_succ (fun k => if η k = some i then (1 : ℕ) else 0)
  unfold familyCount
  rw [hnew, hold]
  simp only [advance, Fin.lastCases_castSucc, Fin.lastCases_last]
  unfold copiedFamily
  omega

/-- The expected number of copies of family `i` is `b A_i`; families with many
physical entries therefore have proportionally many chances to reproduce. -/
lemma integral_copiedFamily {m : ℕ} {ι : Type*} [DecidableEq ι]
    (η : Window m ι) (i : ι) (b : NNReal) (hb : (m : NNReal) * b ≤ 1) :
    ∫ c, (copiedFamily η i c : ℝ) ∂(choice η b hb).toMeasure =
      (familyCount η i : ℝ) * (b : ℝ) := by
  classical
  rw [PMF.integral_eq_sum]
  simp only [copiedFamily, copiedLabel, choice_apply_some, choice_apply_none,
    reduceCtorEq, ↓reduceIte, Nat.cast_zero, smul_zero, zero_add,
    Fintype.sum_option]
  have hcount : (familyCount η i : ℝ) * (b : ℝ) =
      ∑ j : Fin m, if η j = some i then (b : ℝ) else 0 := by
    simp only [familyCount, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero,
      Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _hj
    by_cases hj : η j = some i <;> simp [hj]
  rw [hcount]
  apply Finset.sum_congr rfl
  intro j _hj
  by_cases hj : η j = some i <;> simp [hj]

/-- Exact one-step conditional-mean recursion for each labelled family.  The
subtracted term is the oldest entry, which is removed after selection. -/
lemma integral_familyCount_advance {m : ℕ} {ι : Type*} [DecidableEq ι]
    (η : Window (m + 1) ι) (i : ι) (b : NNReal)
    (hb : ((m + 1 : ℕ) : NNReal) * b ≤ 1) :
    ∫ c, (familyCount (advance η c) i : ℝ) ∂(choice η b hb).toMeasure =
      (familyCount η i : ℝ) + (familyCount η i : ℝ) * (b : ℝ) -
        ((if η 0 = some i then 1 else 0 : ℕ) : ℝ) := by
  classical
  have hpoint (c : Option (Fin (m + 1))) :
      (familyCount (advance η c) i : ℝ) =
        (familyCount η i : ℝ) + (copiedFamily η i c : ℝ) -
          ((if η 0 = some i then 1 else 0 : ℕ) : ℝ) := by
    have h := congrArg (fun x : ℕ => (x : ℝ)) (familyCount_advance_balance η c i)
    simp only [Nat.cast_add] at h
    linarith
  have hcopy : Integrable (fun c => (copiedFamily η i c : ℝ))
      (choice η b hb).toMeasure := .of_finite
  have hconst : Integrable (fun _c : Option (Fin (m + 1)) => (familyCount η i : ℝ))
      (choice η b hb).toMeasure := .of_finite
  have hold : Integrable
      (fun _c : Option (Fin (m + 1)) => ((if η 0 = some i then 1 else 0 : ℕ) : ℝ))
      (choice η b hb).toMeasure := .of_finite
  calc
    (∫ c, (familyCount (advance η c) i : ℝ) ∂(choice η b hb).toMeasure) =
        ∫ c, ((familyCount η i : ℝ) + (copiedFamily η i c : ℝ) -
          ((if η 0 = some i then 1 else 0 : ℕ) : ℝ)) ∂(choice η b hb).toMeasure := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall hpoint
    _ = (∫ c, ((familyCount η i : ℝ) + (copiedFamily η i c : ℝ))
          ∂(choice η b hb).toMeasure) -
        ∫ _c, (((if η 0 = some i then 1 else 0 : ℕ) : ℝ))
          ∂(choice η b hb).toMeasure := by
      exact integral_sub (hconst.add hcopy) hold
    _ = (familyCount η i : ℝ) + (familyCount η i : ℝ) * (b : ℝ) -
          ((if η 0 = some i then 1 else 0 : ℕ) : ℝ) := by
      rw [integral_add hconst hcopy, integral_copiedFamily]
      simp

end Berw

namespace Berw

/-- Summing all family counts gives the total active population (`A_n`). -/
lemma sum_familyCount {m : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (η : Window m ι) : (∑ i, familyCount η i) = occupancy η := by
  classical
  unfold familyCount occupancy
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _hj
  cases h : η j with
  | none => simp
  | some a => simp

/-- The deterministic binary window receives its position as its initial
family label, exactly as in Section 2 of the manuscript. -/
def initialWindow {m : ℕ} (η : Fin m → Bool) : Window m (Fin m) :=
  fun j => if η j then some j else none

/-- At time zero, each initial position has either one family member (a one)
or none (a zero). -/
lemma familyCount_initialWindow {m : ℕ} (η : Fin m → Bool) (i : Fin m) :
    familyCount (initialWindow η) i = if η i then 1 else 0 := by
  classical
  unfold familyCount
  rw [Finset.sum_eq_single i]
  · by_cases hi : η i = true <;> simp [initialWindow, hi]
  · intro j _hj hji
    by_cases hj : η j = true <;> simp [initialWindow, hj, hji]
  · simp

/-- With `m + 1` positions and `p ≤ 1`, the manuscript's birth probability
`p / (m + 1)` satisfies the total-mass bound without any extra hypothesis. -/
lemma birthParam_mul_le {m : ℕ} (p : NNReal) (hp : p ≤ 1) :
    (((m + 1 : ℕ) : NNReal) * (p / ((m + 1 : ℕ) : NNReal))) ≤ 1 := by
  have hm : ((m + 1 : ℕ) : NNReal) ≠ 0 := by
    exact_mod_cast Nat.succ_ne_zero m
  calc
    ((m + 1 : ℕ) : NNReal) * (p / ((m + 1 : ℕ) : NNReal)) = p := by
      field_simp
    _ ≤ 1 := hp

/-- The labelled BERW kernel with the original real parameter `p` (represented
in `NNReal`) and copying probability `p / (m + 1)`. -/
noncomputable def bernoulliStep {m : ℕ} {ι : Type*} (η : Window (m + 1) ι)
    (p : NNReal) (hp : p ≤ 1) : PMF (Window (m + 1) ι) :=
  step η (p / ((m + 1 : ℕ) : NNReal)) (birthParam_mul_le p hp)

end Berw
