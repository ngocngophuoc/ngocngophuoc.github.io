import Berw.Defs

namespace Berw

open scoped BigOperators

/-- The one-line first-difference identity stated just after equation (3.2). -/
lemma B_step (b : ℝ) (m n : ℕ) :
    B b m (((n + 1 : ℕ) : ℤ)) - B b m n = b * D b m n m := by
  rw [B_rec b m (n + 1), B_rec b m n]
  have hsum :
      (∑ k ∈ Finset.range m, B b m (((n + 1 : ℕ) : ℤ) - k - 1)) -
          ∑ k ∈ Finset.range m, B b m ((n : ℤ) - k - 1) =
        B b m n - B b m ((n : ℤ) - m) := by
    rw [← Finset.sum_sub_distrib]
    calc
      (∑ k ∈ Finset.range m,
          (B b m (((n + 1 : ℕ) : ℤ) - k - 1) - B b m ((n : ℤ) - k - 1))) =
          ∑ k ∈ Finset.range m,
            (B b m ((n : ℤ) - k) - B b m ((n : ℤ) - (k + 1 : ℕ))) := by
              apply Finset.sum_congr rfl
              intro k hk
              have h₁ : (((n + 1 : ℕ) : ℤ) - k - 1) = (n : ℤ) - k := by
                push_cast
                ring
              have h₂ : ((n : ℤ) - k - 1) = (n : ℤ) - (k + 1 : ℕ) := by
                push_cast
                ring
              rw [h₁, h₂]
      _ = B b m n - B b m ((n : ℤ) - m) := by
            simpa using Finset.sum_range_sub' (fun k : ℕ ↦ B b m ((n : ℤ) - k)) m
  unfold D
  calc
    1 + b * (∑ k ∈ Finset.range m, B b m (((n + 1 : ℕ) : ℤ) - k - 1)) -
        (1 + b * ∑ k ∈ Finset.range m, B b m ((n : ℤ) - k - 1)) =
        b * ((∑ k ∈ Finset.range m, B b m (((n + 1 : ℕ) : ℤ) - k - 1)) -
          ∑ k ∈ Finset.range m, B b m ((n : ℤ) - k - 1)) := by ring
    _ = b * (B b m n - B b m ((n : ℤ) - m)) := by rw [hsum]

/-- Nonnegativity of the birth parameter gives `1 ≤ B_n` for every `n : ℕ`. -/
lemma one_le_B (hb : 0 ≤ b) (m n : ℕ) : 1 ≤ B b m n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
      rw [B_rec]
      have hsum : 0 ≤ ∑ k ∈ Finset.range m, B b m ((n : ℤ) - k - 1) := by
        apply Finset.sum_nonneg
        intro k hk
        by_cases hkn : k < n
        · have hidx : (n : ℤ) - k - 1 = ((n - 1 - k : ℕ) : ℤ) := by omega
          rw [hidx]
          exact le_trans zero_le_one (ih (n - 1 - k) (by omega))
        · rw [B_neg b m (by omega)]
      nlinarith [mul_nonneg hb hsum]

/-- In the probability range `0 ≤ z ≤ 1`, every finite-time normaliser is at least one. -/
lemma one_le_H (hb : 0 ≤ b) (m n : ℕ) {z : ℝ} (_hz₀ : 0 ≤ z) (hz₁ : z ≤ 1) :
    1 ≤ H b m n z := by
  have hB := one_le_B hb m n
  have hprod : 0 ≤ (1 - z) * (B b m n - 1) :=
    mul_nonneg (sub_nonneg.mpr hz₁) (sub_nonneg.mpr hB)
  unfold H
  nlinarith

lemma H_ne_zero (hb : 0 ≤ b) (m n : ℕ) {z : ℝ} (hz₀ : 0 ≤ z) (hz₁ : z ≤ 1) :
    H b m n z ≠ 0 := by
  have h := one_le_H hb m n hz₀ hz₁
  linarith

/-- The tilted form of `B_step`, used in the substitution in Lemma 3.1. -/
lemma H_step (b : ℝ) (m n : ℕ) (z : ℝ) :
    H b m (((n + 1 : ℕ) : ℤ)) z - H b m n z = b * (1 - z) * D b m n m := by
  have hs := B_step b m n
  unfold H D at *
  linear_combination (1 - z) * hs

/-- Equation (3.3) rewritten as `H_(n-j)/H_n`, with its nonzero denominator. -/
lemma Phi_eq_H_div (hb : 0 ≤ b) (m n : ℕ) (j : ℕ) {z : ℝ}
    (hz₀ : 0 ≤ z) (hz₁ : z ≤ 1) :
    Phi b m n j z = H b m ((n : ℤ) - j) z / H b m n z := by
  have hH : H b m (n : ℤ) z ≠ 0 := H_ne_zero hb m n hz₀ hz₁
  unfold Phi
  rw [show 1 + (1 - z) * (B b m n - 1) = H b m n z by
    unfold H
    ring]
  unfold D H at *
  field_simp [hH]
  ring

@[simp] lemma Phi_empty (b : ℝ) (m : ℕ) (n : ℤ) (z : ℝ) :
    Phi b m n 0 z = 1 := by
  simp [Phi, D]

@[simp] lemma Phi_at_one (b : ℝ) (m : ℕ) (n : ℤ) (j : ℕ) :
    Phi b m n j 1 = 1 := by
  simp [Phi]

/-- Initial condition: a positive remaining lifetime contributes one individual. -/
lemma Phi_time_zero (b : ℝ) (m : ℕ) (j : ℕ) (z : ℝ) :
    Phi b m 0 j z = if j = 0 then 1 else z := by
  by_cases hj : j = 0
  · simp [hj]
  · have hneg : B b m (-(j : ℤ)) = 0 := B_neg b m (by omega)
    simp [Phi, D, hj, hneg]

end Berw
