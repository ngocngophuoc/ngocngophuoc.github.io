import Berw.Recurrence

namespace Berw

open scoped BigOperators

/-- R4 (Lemma 3.1, equation (3.4)): the displayed formula satisfies the
first-update recursion. -/
lemma Phi_recursion (hb : 0 ≤ b) (m n j : ℕ) (hj : 1 ≤ j) {z : ℝ}
    (hz₀ : 0 ≤ z) (hz₁ : z ≤ 1) :
    Phi b m (((n + 1 : ℕ) : ℤ)) j z =
      Phi b m n (j - 1) z / (1 + b * (1 - Phi b m n m z)) := by
  rw [Phi_eq_H_div hb m (n + 1) j hz₀ hz₁,
    Phi_eq_H_div hb m n (j - 1) hz₀ hz₁,
    Phi_eq_H_div hb m n m hz₀ hz₁]
  have hidx : (n : ℤ) - (j - 1 : ℕ) = ((n + 1 : ℕ) : ℤ) - j := by omega
  rw [hidx]
  have hstep : H b m (((n + 1 : ℕ) : ℤ)) z =
      H b m n z + b * (H b m n z - H b m ((n : ℤ) - m) z) := by
    have hs := H_step b m n z
    unfold H at hs ⊢
    unfold D at hs
    linear_combination hs
  have hden : 1 + b * (1 - H b m ((n : ℤ) - m) z / H b m n z) =
      H b m (((n + 1 : ℕ) : ℤ)) z / H b m n z := by
    rw [hstep]
    field_simp [H_ne_zero hb m n hz₀ hz₁]
  rw [hden]
  have hn : H b m (n : ℤ) z ≠ 0 := H_ne_zero hb m n hz₀ hz₁
  have hn₁ : H b m (((n + 1 : ℕ) : ℤ)) z ≠ 0 := H_ne_zero hb m (n + 1) hz₀ hz₁
  field_simp [hn, hn₁]

/-- R4 (Lemma 3.1): among functions with the model's initial condition, empty
family rule and first-update recursion, the generating function is unique and
is exactly the closed formula (3.3). -/
lemma generatingFunction_eq_Phi (hb : 0 ≤ b) (m : ℕ)
    (F : ℕ → ℕ → ℝ → ℝ)
    (h_empty : ∀ n z, F n 0 z = 1)
    (h_zero : ∀ j z, F 0 j z = if j = 0 then 1 else z)
    (h_step : ∀ n j z, 1 ≤ j →
      F (n + 1) j z = F n (j - 1) z / (1 + b * (1 - F n m z))) :
    ∀ n j z, 0 ≤ z → z ≤ 1 → F n j z = Phi b m n j z := by
  intro n
  induction n with
  | zero =>
      intro j z hz₀ hz₁
      rw [h_zero]
      simpa using (Phi_time_zero b m j z).symm
  | succ n ih =>
      intro j z hz₀ hz₁
      by_cases hj : j = 0
      · subst j
        rw [h_empty, Phi_empty]
      · have hj1 : 1 ≤ j := by omega
        rw [h_step n j z hj1, ih (j - 1) z hz₀ hz₁, ih m z hz₀ hz₁]
        simpa only [Nat.cast_add, Nat.cast_one] using
          (Phi_recursion hb m n j hj1 hz₀ hz₁).symm

/-- R4 (Lemma 3.1): mixture form of equation (3.3). The factor `D/B` is the
probability of a nonempty family; the second factor is the geometric law on
the positive integers. -/
lemma Phi_geometric_decomposition (hb : 0 ≤ b) (m n j : ℕ) {z : ℝ}
    (hz₀ : 0 ≤ z) (hz₁ : z ≤ 1) :
    Phi b m n j z =
      1 - D b m n j / B b m n +
        (D b m n j / B b m n) * (z / (B b m n - (B b m n - 1) * z)) := by
  have hB : B b m (n : ℤ) ≠ 0 := by
    have h := one_le_B hb m n
    linarith
  have hH : H b m (n : ℤ) z ≠ 0 := H_ne_zero hb m n hz₀ hz₁
  have hden : B b m n - (B b m n - 1) * z = H b m n z := by
    unfold H
    ring
  unfold Phi
  rw [show 1 + (1 - z) * (B b m n - 1) = H b m n z by
    unfold H
    ring]
  rw [hden]
  unfold H at hH ⊢
  field_simp [hB, hH]
  ring

/-- At `z = 0`, equation (3.3) gives the empty-family probability `1-D/B`. -/
lemma Phi_at_zero (hb : 0 ≤ b) (m n j : ℕ) :
    Phi b m n j 0 = 1 - D b m n j / B b m n := by
  simpa using Phi_geometric_decomposition hb m n j (z := 0) (by norm_num) (by norm_num)

/-- The denominator of the conditional positive geometric law is exactly `H`. -/
lemma geometric_denominator (b : ℝ) (m n : ℕ) (z : ℝ) :
    B b m n - (B b m n - 1) * z = H b m n z := by
  unfold H
  ring

end Berw
