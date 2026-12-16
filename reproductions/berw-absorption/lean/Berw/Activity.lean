import Mathlib

set_option autoImplicit false

namespace Berw

open scoped BigOperators

open Finset

/-- A nonempty binary window, ordered from oldest to newest. -/
abbrev BinaryWindow (m : ℕ) := Fin (m + 1) → Bool

/-- One update: selection/birth precedes removal of the oldest entry. -/
def shiftWindow {m : ℕ} (eta : BinaryWindow m) (birth : Bool) : BinaryWindow m :=
  Fin.snoc (Fin.tail eta) birth

/-- Number of ones currently in the window. -/
noncomputable def countOnes {m : ℕ} (eta : BinaryWindow m) : ℕ :=
  ∑ i, (eta i).toNat

/-- Sum of the remaining copying opportunities of all current ones. -/
noncomputable def remainingWeight {m : ℕ} (eta : BinaryWindow m) : ℕ :=
  ∑ i, (i.1 + 1) * (eta i).toNat

/-- Number of births in the first `n` updates. -/
def births (birth : ℕ → Bool) (n : ℕ) : ℕ :=
  ∑ s ∈ Finset.range n, (birth s).toNat

/-- Updating changes the population by deleting the oldest bit and appending the birth.
This form avoids natural-number truncated subtraction. -/
lemma count_step_add_oldest {m : ℕ} (eta : BinaryWindow m) (birth : Bool) :
    countOnes (shiftWindow eta birth) + (eta 0).toNat = countOnes eta + birth.toNat := by
  unfold countOnes shiftWindow
  rw [Fin.sum_univ_castSucc]
  rw [Fin.sum_univ_succ (fun i : Fin (m + 1) ↦ (eta i).toNat)]
  simp [Fin.tail_def, add_comm, add_left_comm]

/-- The exact one-shiftWindow remaining-lifetime identity behind R17. Each surviving
old entry loses one opportunity, the oldest entry is removed, and a newborn
receives `m + 1` opportunities. -/
lemma remainingWeight_step_add_count {m : ℕ} (eta : BinaryWindow m) (birth : Bool) :
    remainingWeight (shiftWindow eta birth) + countOnes eta =
      remainingWeight eta + (m + 1) * birth.toNat := by
  have hsum :
      (∑ i : Fin m, (i.1 + 2) * (eta i.succ).toNat) =
        (∑ i : Fin m, (i.1 + 1) * (eta i.succ).toNat) +
          ∑ i : Fin m, (eta i.succ).toNat := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    ring
  unfold remainingWeight countOnes shiftWindow
  rw [Fin.sum_univ_castSucc]
  rw [Fin.sum_univ_succ (fun i : Fin (m + 1) ↦ (i.1 + 1) * (eta i).toNat)]
  rw [Fin.sum_univ_succ (fun i : Fin (m + 1) ↦ (eta i).toNat)]
  simp only [Fin.snoc_castSucc, Fin.snoc_last, Fin.tail_def, Fin.val_castSucc,
    Fin.val_succ, Fin.val_zero, Fin.val_last, zero_add, one_mul]
  rw [hsum]
  omega

/-- R17's path identity at a finite horizon, before taking the absorption
limit. Here the actual window length is `m + 1`. -/
lemma activity_eq_initialWeight_sub_final {m : ℕ}
    (eta : ℕ → BinaryWindow m) (birth : ℕ → Bool)
    (hstep : ∀ s, eta (s + 1) = shiftWindow (eta s) (birth s)) (n : ℕ) :
    (∑ s ∈ Finset.range n, countOnes (eta s)) + remainingWeight (eta n) =
      remainingWeight (eta 0) + (m + 1) * births birth n := by
  induction n with
  | zero => simp [births]
  | succ n ih =>
      have hbirths : births birth (n + 1) = births birth n + (birth n).toNat := by
        simp [births, Finset.sum_range_succ]
      rw [Finset.sum_range_succ, hbirths, Nat.mul_add, hstep n]
      have h := remainingWeight_step_add_count (eta n) (birth n)
      omega

/-- At an absorbed window no remaining copying opportunities are left. -/
lemma remainingWeight_eq_zero {m : ℕ} {eta : BinaryWindow m}
    (heta : ∀ i, eta i = false) : remainingWeight eta = 0 := by
  unfold remainingWeight
  apply Finset.sum_eq_zero
  intro i hi
  simp [heta i]

/-- R17's path identity through an absorption time. -/
lemma activity_through_absorption {m : ℕ}
    (eta : ℕ → BinaryWindow m) (birth : ℕ → Bool)
    (hstep : ∀ s, eta (s + 1) = shiftWindow (eta s) (birth s)) {n : ℕ}
    (habsorbed : ∀ i, eta n i = false) :
    ∑ s ∈ Finset.range n, countOnes (eta s) =
      remainingWeight (eta 0) + (m + 1) * births birth n := by
  have h := activity_eq_initialWeight_sub_final eta birth hstep n
  rw [remainingWeight_eq_zero habsorbed, add_zero] at h
  exact h

/-- The real-valued telescoping form of the activity identity. -/
lemma activity_eq_initialWeight_sub_final_real {m : ℕ}
    (eta : ℕ → BinaryWindow m) (birth : ℕ → Bool)
    (hstep : ∀ s, eta (s + 1) = shiftWindow (eta s) (birth s)) (n : ℕ) :
    (∑ s ∈ Finset.range n, (countOnes (eta s) : ℝ)) + remainingWeight (eta n) =
      remainingWeight (eta 0) + (m + 1) * births birth n := by
  exact_mod_cast activity_eq_initialWeight_sub_final eta birth hstep n

/-- The sum of centered births in R17. No independence or probability-space
hypothesis is needed: this is the exact pre-expectation algebraic identity. -/
lemma centered_births_sum {m : ℕ}
    (eta : ℕ → BinaryWindow m) (birth : ℕ → Bool)
    (hstep : ∀ s, eta (s + 1) = shiftWindow (eta s) (birth s)) (n : ℕ)
    (b p : ℝ) (hb : (m + 1 : ℝ) * b = p) :
    (∑ s ∈ Finset.range n, (((birth s).toNat : ℝ) - b * (countOnes (eta s) : ℝ))) =
      (1 - p) * (births birth n : ℝ) -
        b * ((remainingWeight (eta 0) : ℝ) - remainingWeight (eta n)) := by
  have hact := activity_eq_initialWeight_sub_final_real eta birth hstep n
  have hB : (∑ s ∈ Finset.range n, ((birth s).toNat : ℝ)) = (births birth n : ℝ) := by
    simp [births]
  rw [Finset.sum_sub_distrib (fun s ↦ ((birth s).toNat : ℝ))
    (fun s ↦ b * (countOnes (eta s) : ℝ)), ← Finset.mul_sum, hB]
  linear_combination -b * hact - (births birth n : ℝ) * hb

/-- With `b = p / (m + 1)`, the centered-birth identity takes the exact form
used in Proposition 5.2. -/
lemma centered_births_sum_div {m : ℕ}
    (eta : ℕ → BinaryWindow m) (birth : ℕ → Bool)
    (hstep : ∀ s, eta (s + 1) = shiftWindow (eta s) (birth s)) (n : ℕ) (p : ℝ) :
    (∑ s ∈ Finset.range n,
        (((birth s).toNat : ℝ) - p / (m + 1) * (countOnes (eta s) : ℝ))) =
      (1 - p) * (births birth n : ℝ) -
        p / (m + 1) * ((remainingWeight (eta 0) : ℝ) - remainingWeight (eta n)) := by
  apply centered_births_sum eta birth hstep n
  have hm : (m + 1 : ℝ) ≠ 0 := by positivity
  field_simp

/-- At absorption, the centered-birth sum is exactly the term whose
expectation is bounded by orthogonality in R17. -/
lemma centered_births_sum_through_absorption {m : ℕ}
    (eta : ℕ → BinaryWindow m) (birth : ℕ → Bool)
    (hstep : ∀ s, eta (s + 1) = shiftWindow (eta s) (birth s)) {n : ℕ}
    (habsorbed : ∀ i, eta n i = false) (b p : ℝ)
    (hb : (m + 1 : ℝ) * b = p) :
    (∑ s ∈ Finset.range n, (((birth s).toNat : ℝ) - b * (countOnes (eta s) : ℝ))) =
      (1 - p) * (births birth n : ℝ) - b * (remainingWeight (eta 0) : ℝ) := by
  rw [centered_births_sum eta birth hstep n b p hb,
    remainingWeight_eq_zero habsorbed]
  simp

/-- R17's normalization `(1-p)(N-E N)` at absorption, written using the
exact initial-window mean rather than postulating an expectation operator. -/
lemma centered_births_sum_through_absorption_div {m : ℕ}
    (eta : ℕ → BinaryWindow m) (birth : ℕ → Bool)
    (hstep : ∀ s, eta (s + 1) = shiftWindow (eta s) (birth s)) {n : ℕ}
    (habsorbed : ∀ i, eta n i = false) {p : ℝ} (hp : p ≠ 1) :
    (∑ s ∈ Finset.range n,
        (((birth s).toNat : ℝ) - p / (m + 1) * (countOnes (eta s) : ℝ))) =
      (1 - p) * ((births birth n : ℝ) -
        p * (remainingWeight (eta 0) : ℝ) / ((m + 1) * (1 - p))) := by
  have hm : (m + 1 : ℝ) ≠ 0 := by positivity
  have hb : (m + 1 : ℝ) * (p / (m + 1)) = p := by field_simp
  rw [centered_births_sum_through_absorption eta birth hstep habsorbed
    (p / (m + 1)) p hb]
  have hp₁ : 1 - p ≠ 0 := sub_ne_zero.mpr (Ne.symm hp)
  field_simp

end Berw
