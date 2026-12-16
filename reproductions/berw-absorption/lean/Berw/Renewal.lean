import Berw.Bounded

/-!
# The bounded renewal recurrence

This file proves the monotonicity, uniform bound, and limit asserted between
`eq:B` and Lemma 3.1 in `BERW_absorption.tex` (inventory item R22).  The
parameter `p` of the manuscript is `m * b`; no probability model is needed for
these deterministic statements.
-/

namespace Berw

open scoped BigOperators Topology
open Filter Set

/-- R22: the natural-indexed renewal sequence is nondecreasing. -/
lemma B_monotone (hb : 0 ≤ b) (m : ℕ) :
    Monotone (fun n : ℕ ↦ B b m n) := by
  intro n k hnk
  cases m with
  | zero =>
      have hn : B b 0 n = 1 := by simpa using B_rec b 0 n
      have hk : B b 0 k = 1 := by simpa using B_rec b 0 k
      simp only [hn, hk]
      exact le_rfl
  | succ m =>
      exact B_nat_mono hb (Nat.succ_pos m) hnk

/-- The monotonicity statement in successor form. -/
lemma B_le_succ_of_nonneg (hb : 0 ≤ b) (m n : ℕ) :
    B b m n ≤ B b m (n + 1) :=
  B_monotone hb m (Nat.le_succ n)

/-- Every difference defining a family mean is nonnegative. -/
lemma D_nonneg (hb : 0 ≤ b) (m n j : ℕ) : 0 ≤ D b m n j := by
  unfold D
  by_cases hjn : j ≤ n
  · have hidx : (n : ℤ) - j = ((n - j : ℕ) : ℤ) := by omega
    rw [hidx]
    exact sub_nonneg.mpr (B_monotone hb m (Nat.sub_le n j))
  · rw [B_neg b m (n := (n : ℤ) - j) (by omega)]
    have hB := one_le_B hb m n
    linarith

/-- The lower bound on every finite-time family mean. -/
lemma zero_le_B_sub_B (hb : 0 ≤ b) (m n j : ℕ) :
    B b m (n - j) ≤ B b m n := by
  simpa [D] using D_nonneg hb m n j

/-- The bounded monotone sequence has a finite real limit. -/
lemma B_has_limit (hb : 0 ≤ b) {m : ℕ} (hp : (m : ℝ) * b < 1) :
    ∃ L : ℝ, Tendsto (fun n : ℕ ↦ B b m n) atTop (𝓝 L) := by
  refine ⟨⨆ n : ℕ, B b m n, tendsto_atTop_ciSup (B_monotone hb m) ?_⟩
  refine ⟨(1 - (m : ℝ) * b)⁻¹, ?_⟩
  rintro _ ⟨n, rfl⟩
  exact B_le_inv_one_sub hb m hp n

/-- R22: the limit of `B n` is exactly `(1-p)⁻¹`, with `p = m*b`.
The generic bound and positive-window limit come from `Bounded`. -/
lemma tendsto_B (hb : 0 ≤ b) {m : ℕ} (hp : (m : ℝ) * b < 1) :
    Tendsto (fun n : ℕ ↦ B b m n) atTop (𝓝 (1 - (m : ℝ) * b)⁻¹) := by
  cases m with
  | zero =>
      have heq : (fun n : ℕ ↦ B b 0 n) = (fun _ : ℕ ↦ (1 : ℝ)) := by
        funext n
        simpa using B_rec b 0 n
      rw [heq]
      simpa using (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ (1 : ℝ)) atTop (𝓝 1))
  | succ m =>
      simpa only [Nat.cast_succ] using
        (tendsto_B_inv_one_sub hb (Nat.succ_pos m) hp)

/-- R22 in sequence-limit notation, using `p = m*b`. -/
lemma B_limit_eq (hb : 0 ≤ b) {m : ℕ} (hp : (m : ℝ) * b < 1) :
    Filter.limUnder (atTop : Filter ℕ) (fun n : ℕ ↦ B b m n) =
      (1 - (m : ℝ) * b)⁻¹ := by
  exact (tendsto_B hb hp).limUnder_eq

end Berw
