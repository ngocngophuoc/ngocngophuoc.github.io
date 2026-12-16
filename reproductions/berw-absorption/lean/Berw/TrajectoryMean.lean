import Berw.PGFMoments

/-! Exact mean of the actual BERW trajectory, by remaining lifetime. -/

namespace Berw

open MeasureTheory
open scoped BigOperators

local instance optionFinMeasurableSpaceMean (m : ℕ) :
    MeasurableSpace (Option (Fin m)) := ⊤

local instance windowMeasurableSpaceMean (m : ℕ) (ι : Type*) :
    MeasurableSpace (Window m ι) := ⊤

/-- Independent-family mean attached to all current physical entries. -/
noncomputable def remainingMean {m : ℕ} {ι : Type*} (b : ℝ) (n : ℕ)
    (η : Window (m + 1) ι) : ℝ :=
  ∑ j, if (η j).isSome then D b (m + 1) n (j.val + 1) else 0

/-- Mean after reducing every parent lifetime by one, before deletion and
copying. -/
noncomputable def reducedMean {m : ℕ} {ι : Type*} (b : ℝ) (n : ℕ)
    (η : Window (m + 1) ι) : ℝ :=
  ∑ j, if (η j).isSome then D b (m + 1) n j.val else 0

lemma D_succ_succ (b : ℝ) (m n j : ℕ) :
    D b m (n + 1) (j + 1) = D b m n j + b * D b m n m := by
  have hs := B_step b m n
  have hidx : ((n : ℤ) + 1 - (j + 1 : ℕ)) = (n : ℤ) - j := by omega
  unfold D at hs ⊢
  rw [hidx]
  norm_num only [Nat.cast_add, Nat.cast_one] at hs ⊢
  linarith

lemma remainingMean_advance {m : ℕ} {ι : Type*} (b : ℝ) (n : ℕ)
    (η : Window (m + 1) ι) (c : Option (Fin (m + 1))) :
    remainingMean b n (advance η c) = reducedMean b n η +
      (if (copiedLabel η c).isSome then D b (m + 1) n (m + 1) else 0) := by
  classical
  unfold remainingMean reducedMean
  conv_lhs => rw [Fin.sum_univ_castSucc]
  conv_rhs => rw [Fin.sum_univ_succ]
  simp only [advance, Fin.lastCases_castSucc, Fin.lastCases_last,
    Fin.val_castSucc, Fin.val_zero, Fin.val_succ, Fin.val_last]
  simp [D]

lemma remainingMean_succ {m : ℕ} {ι : Type*} (b : ℝ) (n : ℕ)
    (η : Window (m + 1) ι) :
    remainingMean b (n + 1) η = reducedMean b n η +
      (occupancy η : ℝ) * b * D b (m + 1) n (m + 1) := by
  classical
  have hsum :
      (∑ j, if (η j).isSome then b * D b (m + 1) n (m + 1) else 0) =
        (occupancy η : ℝ) * b * D b (m + 1) n (m + 1) := by
    unfold occupancy
    simp only [Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
    rw [Finset.sum_mul, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _hj
    by_cases h : (η j).isSome <;> simp [h]
  unfold remainingMean reducedMean
  rw [← hsum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _hj
  by_cases h : (η j).isSome
  · simp only [h, ↓reduceIte]
    exact D_succ_succ b (m + 1) n j.val
  · simp [h]

lemma integral_remainingMean_step {m : ℕ} {ι : Type*} [Fintype ι]
    [DecidableEq ι] (η : Window (m + 1) ι) (b : NNReal)
    (hb : ((m + 1 : ℕ) : NNReal) * b ≤ 1) (n : ℕ) :
    (∫ ξ, remainingMean (b : ℝ) n ξ ∂(step η b hb).toMeasure) =
      remainingMean (b : ℝ) (n + 1) η := by
  classical
  rw [integral_step]
  simp_rw [remainingMean_advance]
  have hpoint (c : Option (Fin (m + 1))) :
      reducedMean (b : ℝ) n η +
        (if (copiedLabel η c).isSome then D (b : ℝ) (m + 1) n (m + 1) else 0) =
      reducedMean (b : ℝ) n η + D (b : ℝ) (m + 1) n (m + 1) * (copiedOne η c : ℝ) := by
    by_cases h : (copiedLabel η c).isSome <;> simp [copiedOne, h]
  have heq : (∫ c, (reducedMean (b : ℝ) n η +
        (if (copiedLabel η c).isSome then D (b : ℝ) (m + 1) n (m + 1) else 0))
        ∂(choice η b hb).toMeasure) =
      reducedMean (b : ℝ) n η + D (b : ℝ) (m + 1) n (m + 1) *
        ((occupancy η : ℝ) * (b : ℝ)) := by
    rw [integral_congr_ae (Filter.Eventually.of_forall hpoint)]
    rw [integral_add (integrable_const _) .of_finite, integral_const_mul]
    simp only [integral_const, Measure.real,
      measure_univ, ENNReal.toReal_one, smul_eq_mul, one_mul, mul_one]
    rw [integral_copiedOne]
  rw [heq, remainingMean_succ]
  ring

lemma trajectoryMean_step {m : ℕ} {ι : Type*} [Fintype ι]
    [DecidableEq ι] (η : Window (m + 1) ι) (b : NNReal)
    (hb : ((m + 1 : ℕ) : NNReal) * b ≤ 1) (s k : ℕ) :
    (∫ ξ, remainingMean (b : ℝ) (k + 1) ξ ∂(trajectory η b hb s).toMeasure) =
      ∫ ξ, remainingMean (b : ℝ) k ξ ∂(trajectory η b hb (s + 1)).toMeasure := by
  classical
  rw [trajectory_succ, PMF.integral_bind_fintype]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall (fun ξ => (integral_remainingMean_step ξ b hb k).symm)

lemma remainingMean_time_zero {m : ℕ} {ι : Type*} (b : ℝ)
    (η : Window (m + 1) ι) : remainingMean b 0 η = occupancy η := by
  classical
  unfold remainingMean occupancy
  simp only [Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  apply Finset.sum_congr rfl
  intro j _hj
  have hneg : (0 : ℤ) - (j.val + 1 : ℕ) < 0 := by omega
  by_cases h : (η j).isSome
  · simp only [h, ↓reduceIte]
    unfold D
    rw [B_zero, B_neg b (m + 1) hneg]
    simp
  · simp [h]

/-- Exact source mean `f_N = Σ_i D_N(i)` for every initial labelled window. -/
lemma trajectory_mean {m : ℕ} {ι : Type*} [Fintype ι]
    [DecidableEq ι] (η : Window (m + 1) ι) (b : NNReal)
    (hb : ((m + 1 : ℕ) : NNReal) * b ≤ 1) (N : ℕ) :
    (∫ ξ, (occupancy ξ : ℝ) ∂(trajectory η b hb N).toMeasure) =
      remainingMean (b : ℝ) N η := by
  classical
  let F : ℕ → ℝ := fun s => ∫ ξ, remainingMean (b : ℝ) (N - s) ξ
    ∂(trajectory η b hb s).toMeasure
  have hstep : ∀ s < N, 0 ≤ F s - F (s + 1) ∧ F s - F (s + 1) ≤ 0 := by
    intro s hs
    have h := trajectoryMean_step η b hb s (N - s - 1)
    have hcur : N - s = (N - s - 1) + 1 := by omega
    have hnext : N - (s + 1) = N - s - 1 := by omega
    dsimp only [F]
    rw [hcur, hnext]
    constructor <;> linarith
  have h := telescoping_step_bounds F (fun _ => 0) N hstep
  have hzero : F 0 = remainingMean (b : ℝ) N η := by
    simp only [F, Nat.sub_zero, trajectory_zero, PMF.toMeasure_pure, integral_dirac]
  have hN : F N = ∫ ξ, (occupancy ξ : ℝ) ∂(trajectory η b hb N).toMeasure := by
    simp only [F, Nat.sub_self]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall (fun ξ => remainingMean_time_zero (b : ℝ) ξ)
  simp only [Finset.sum_const_zero] at h
  rw [← hzero, ← hN]
  linarith

end Berw
