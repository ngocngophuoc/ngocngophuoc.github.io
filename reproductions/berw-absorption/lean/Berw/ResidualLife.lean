import Berw.RenewalMass

/-!
# Residual-life chain (Lemma 4.1, Step 2)

For an interarrival law `π` on `1, …, m`, put
`T j = ∑_{k=j+1}^m π k` and `M = ∑_{k=1}^m k*π k`.
The chain decreases `i>0` to `i-1` and moves from zero to `J-1`.
This file verifies the stationary balance equation for `T j / M`.
-/

namespace Berw

open scoped BigOperators

/-- Tail mass `P(J>j)` for a law on `1, …, m`. -/
noncomputable def residualTail (π : ℕ → ℝ) (m j : ℕ) : ℝ :=
  ∑ k ∈ Finset.Icc (j + 1) m, π k

/-- The denominator `m*μ = ∑ k*π(k)` in the stationary law. -/
noncomputable def residualMean (π : ℕ → ℝ) (m : ℕ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 m, (k : ℝ) * π k

/-- The manuscript's `μ_m = ∑ (k/m)π_m(k)`. -/
noncomputable def residualMu (π : ℕ → ℝ) (m : ℕ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 m, ((k : ℝ) / m) * π k

lemma residualMean_eq_m_mul_mu {π : ℕ → ℝ} {m : ℕ} (hm : m ≠ 0) :
    residualMean π m = (m : ℝ) * residualMu π m := by
  have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast hm
  unfold residualMean residualMu
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  field_simp [hm0]

/-- The candidate stationary probability at residual lifetime `j`. -/
noncomputable def residualStationary (π : ℕ → ℝ) (m j : ℕ) : ℝ :=
  residualTail π m j / residualMean π m

/-- `residualStationary` is literally `P(J>j)/(m*μ_m)`. -/
lemma residualStationary_eq_tail_div_m_mu {π : ℕ → ℝ} {m : ℕ} (hm : m ≠ 0) (j : ℕ) :
    residualStationary π m j = residualTail π m j / ((m : ℝ) * residualMu π m) := by
  rw [← residualMean_eq_m_mul_mu hm]
  rfl

/-- Transition law: at zero choose a fresh `J`, otherwise decrease by one. -/
noncomputable def residualTransition (π : ℕ → ℝ) (i j : ℕ) : ℝ :=
  if i = 0 then π (j + 1) else if i = j + 1 then 1 else 0

lemma residualTail_zero {π : ℕ → ℝ} {m : ℕ}
    (htotal : (∑ k ∈ Finset.Icc 1 m, π k) = 1) : residualTail π m 0 = 1 := by
  simpa [residualTail] using htotal

lemma residualTail_last (π : ℕ → ℝ) {m j : ℕ} (hjm : j + 1 = m) :
    residualTail π m j = π m := by
  unfold residualTail
  rw [hjm]
  simp

/-- Peeling the first point from the tail interval. -/
lemma residualTail_succ {π : ℕ → ℝ} {m j : ℕ} (hjm : j + 1 ≤ m) :
    residualTail π m j = residualTail π m (j + 1) + π (j + 1) := by
  have hset : insert (j + 1) (Finset.Icc (j + 2) m) = Finset.Icc (j + 1) m := by
    have hs : j + 1 + 1 = j + 2 := by omega
    simpa only [Order.succ_eq_add_one, hs] using
      (Finset.insert_Icc_succ_left_eq_Icc (a := j + 1) (b := m) hjm)
  unfold residualTail
  rw [← hset, Finset.sum_insert (by simp)]
  ring

/-- Exact stationary balance for the residual-life transition matrix. -/
lemma residualStationary_balance {π : ℕ → ℝ} {m j : ℕ} (hj : j < m)
    (htotal : (∑ k ∈ Finset.Icc 1 m, π k) = 1)
    (hM : residualMean π m ≠ 0) :
    (∑ i ∈ Finset.range m, residualStationary π m i * residualTransition π i j) =
      residualStationary π m j := by
  classical
  have hdecomp :
      (∑ i ∈ Finset.range m, residualStationary π m i * residualTransition π i j) =
        residualStationary π m 0 * π (j + 1) +
          ∑ k ∈ Finset.range (m - 1), residualStationary π m (k + 1) *
            (if k = j then 1 else 0) := by
    calc
      (∑ i ∈ Finset.range m, residualStationary π m i * residualTransition π i j) =
          (∑ k ∈ Finset.range (m - 1), residualStationary π m (k + 1) *
            residualTransition π (k + 1) j) + residualStationary π m 0 *
              residualTransition π 0 j := by
        rw [show Finset.range m = Finset.range ((m - 1) + 1) by congr 1; omega,
          Finset.sum_range_succ']
      _ = residualStationary π m 0 * π (j + 1) +
          ∑ k ∈ Finset.range (m - 1), residualStationary π m (k + 1) *
            (if k = j then 1 else 0) := by
        simp [residualTransition, add_comm]
  rw [hdecomp]
  by_cases hlast : j + 1 = m
  · have hzero : (∑ k ∈ Finset.range (m - 1), residualStationary π m (k + 1) *
          (if k = j then 1 else 0)) = 0 := by
      apply Finset.sum_eq_zero
      intro k hk
      have hkm : k < m - 1 := Finset.mem_range.mp hk
      rw [if_neg (by omega), mul_zero]
    rw [hzero, add_zero]
    have ht0 := residualTail_zero (π := π) htotal
    have htail := residualTail_last π hlast
    unfold residualStationary
    rw [ht0, htail, hlast]
    field_simp [hM]
  · have hjmem : j ∈ Finset.range (m - 1) := Finset.mem_range.mpr (by omega)
    have hsum : (∑ k ∈ Finset.range (m - 1), residualStationary π m (k + 1) *
          (if k = j then 1 else 0)) = residualStationary π m (j + 1) := by
      calc
        (∑ k ∈ Finset.range (m - 1), residualStationary π m (k + 1) *
            (if k = j then 1 else 0)) = residualStationary π m (j + 1) *
              (if j = j then 1 else 0) := by
          apply Finset.sum_eq_single j
          · intro k hk hkj
            rw [if_neg hkj, mul_zero]
          · intro hcontra
            exact (hcontra hjmem).elim
        _ = residualStationary π m (j + 1) := by simp
    rw [hsum]
    have ht0 := residualTail_zero (π := π) htotal
    have htail := residualTail_succ (π := π) (m := m) (j := j) (by omega)
    unfold residualStationary
    rw [ht0, htail]
    field_simp [hM]
    ring

/-- The tail-sum formula `∑_j P(J>j) = E J`. -/
lemma residualTail_sum (π : ℕ → ℝ) (m : ℕ) :
    (∑ j ∈ Finset.range m, residualTail π m j) = residualMean π m := by
  induction m with
  | zero => simp [residualTail, residualMean]
  | succ m ih =>
      rw [Finset.sum_range_succ]
      have htails : (∑ j ∈ Finset.range m, residualTail π (m + 1) j) =
          ∑ j ∈ Finset.range m, (residualTail π m j + π (m + 1)) := by
        apply Finset.sum_congr rfl
        intro j hj
        have hjm : j < m := Finset.mem_range.mp hj
        unfold residualTail
        rw [Finset.sum_Icc_succ_top (by omega : j + 1 ≤ m + 1)]
      rw [htails]
      have hlast : residualTail π (m + 1) m = π (m + 1) := by
        simp [residualTail]
      rw [hlast, Finset.sum_add_distrib, ih]
      unfold residualMean
      rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 1)]
      simp [nsmul_eq_mul]
      ring

/-- The candidate stationary weights sum to one. -/
lemma residualStationary_sum (π : ℕ → ℝ) (m : ℕ)
    (hM : residualMean π m ≠ 0) :
    (∑ j ∈ Finset.range m, residualStationary π m j) = 1 := by
  unfold residualStationary
  rw [← Finset.sum_div, residualTail_sum, div_self hM]

lemma sum_range_shift_one_eq_Icc (π : ℕ → ℝ) (m : ℕ) :
    (∑ j ∈ Finset.range m, π (j + 1)) = ∑ k ∈ Finset.Icc 1 m, π k := by
  induction m with
  | zero => simp
  | succ m ih =>
      rw [Finset.sum_range_succ, ih,
        Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 1)]

/-- Every row of the residual-life transition matrix on `0, …, m-1` has mass one. -/
lemma residualTransition_row_sum {π : ℕ → ℝ} {m i : ℕ} (hi : i < m)
    (htotal : (∑ k ∈ Finset.Icc 1 m, π k) = 1) :
    (∑ j ∈ Finset.range m, residualTransition π i j) = 1 := by
  classical
  by_cases hi0 : i = 0
  · subst i
    simp only [residualTransition, ite_true]
    rw [sum_range_shift_one_eq_Icc, htotal]
  · have hi1 : 1 ≤ i := by omega
    have himem : i - 1 ∈ Finset.range m := Finset.mem_range.mpr (by omega)
    calc
      (∑ j ∈ Finset.range m, residualTransition π i j) = residualTransition π i (i - 1) := by
        apply Finset.sum_eq_single (i - 1)
        · intro j hj hji
          have hne : i ≠ j + 1 := by omega
          unfold residualTransition
          rw [if_neg hi0, if_neg hne]
        · intro hcontra
          exact (hcontra himem).elim
      _ = 1 := by
        have hii : i = (i - 1) + 1 := by omega
        unfold residualTransition
        rw [if_neg hi0, if_pos hii]

end Berw
