import Mathlib

/-!
Definitions from Section 3.1 of `BERW_absorption.tex`.
Integer indices are used for `B`, so negative arguments really are zero rather
than natural-number truncated subtraction.
-/

namespace Berw

open scoped BigOperators

/-- The finite-history recurrence, before extending it to negative indices. -/
noncomputable def natB (b : ℝ) (m n : ℕ) : ℝ :=
  Nat.strongRecOn n (motive := fun _ ↦ ℝ) fun n ih ↦
    1 + b * ∑ k ∈ Finset.range m,
      if h : k < n then ih (n - 1 - k) (by omega) else 0

/-- `B_n = 0` for `n < 0`, with the recurrence from equation (3.2) at `n ≥ 0`. -/
noncomputable def B (b : ℝ) (m : ℕ) (n : ℤ) : ℝ :=
  if _hn : 0 ≤ n then natB b m n.toNat else 0

lemma B_of_nonneg (b : ℝ) (m : ℕ) {n : ℤ} (hn : 0 ≤ n) :
    B b m n = natB b m n.toNat := by
  simp [B, hn]

lemma B_neg (b : ℝ) (m : ℕ) {n : ℤ} (hn : n < 0) : B b m n = 0 := by
  simp [B, not_le.mpr hn]

@[simp] lemma B_zero (b : ℝ) (m : ℕ) : B b m 0 = 1 := by
  rw [B_of_nonneg b m (by positivity)]
  rw [natB, Nat.strongRecOn_eq]
  simp

lemma B_rec (b : ℝ) (m n : ℕ) :
    B b m n = 1 + b * ∑ k ∈ Finset.range m, B b m ((n : ℤ) - k - 1) := by
  rw [B_of_nonneg b m (by positivity)]
  rw [natB, Nat.strongRecOn_eq]
  simp only [Int.toNat_natCast]
  congr 1
  congr 1
  apply Finset.sum_congr rfl
  intro k hk
  by_cases hkn : k < n
  · rw [dif_pos hkn]
    rw [B_of_nonneg b m (by omega)]
    congr 1
    omega
  · rw [dif_neg hkn]
    rw [B_neg b m (by omega)]

/-- The remaining-lifetime difference `D_n(j) = B_n - B_(n-j)`. -/
noncomputable def D (b : ℝ) (m : ℕ) (n : ℤ) (j : ℕ) : ℝ :=
  B b m n - B b m (n - j)

/-- The normalising function `H_n(z) = z + (1-z)B_n`. -/
noncomputable def H (b : ℝ) (m : ℕ) (n : ℤ) (z : ℝ) : ℝ :=
  z + (1 - z) * B b m n

/-- Equation (3.3), the explicit family generating function. -/
noncomputable def Phi (b : ℝ) (m : ℕ) (n : ℤ) (j : ℕ) (z : ℝ) : ℝ :=
  1 - (1 - z) * D b m n j / (1 + (1 - z) * (B b m n - 1))

end Berw
