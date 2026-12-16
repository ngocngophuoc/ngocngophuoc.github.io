import Berw.Recurrence

/-!
# Monotonicity, boundedness and the limit of `B`

This file proves the unnumbered assertion in Section 3.1 of
`BERW_absorption.tex` immediately before Lemma 3.1 (R22 in `claims.md`).
The general results use the subcriticality condition `m * b < 1`.
For `b = p / m` and `m > 0`, this is precisely `p < 1`.
-/

namespace Berw

open Filter Set
open scoped BigOperators Topology

/-- Strong induction on the recurrence bounds every finite-time normaliser by
`(1 - m*b)⁻¹`.  Negative arguments cause no difficulty because there `B = 0`. -/
lemma B_le_inv_one_sub {b : ℝ} (hb : 0 ≤ b) (m : ℕ)
    (hsub : (m : ℝ) * b < 1) (n : ℕ) :
    B b m n ≤ (1 - (m : ℝ) * b)⁻¹ := by
  have hden : 0 < 1 - (m : ℝ) * b := sub_pos.mpr hsub
  have hC : 0 ≤ (1 - (m : ℝ) * b)⁻¹ := (inv_pos.mpr hden).le
  induction n using Nat.strong_induction_on with
  | h n ih =>
      rw [B_rec]
      have hterm : ∀ k ∈ Finset.range m,
          B b m ((n : ℤ) - k - 1) ≤ (1 - (m : ℝ) * b)⁻¹ := by
        intro k hk
        by_cases hkn : k < n
        · have hidx : (n : ℤ) - k - 1 = ((n - 1 - k : ℕ) : ℤ) := by omega
          rw [hidx]
          exact ih (n - 1 - k) (by omega)
        · rw [B_neg b m (by omega)]
          exact hC
      have hsum := Finset.sum_le_sum hterm
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
      calc
        1 + b * ∑ k ∈ Finset.range m, B b m ((n : ℤ) - k - 1)
            ≤ 1 + b * ((m : ℝ) * (1 - (m : ℝ) * b)⁻¹) :=
          add_le_add (le_refl 1) (mul_le_mul_of_nonneg_left hsum hb)
        _ = (1 - (m : ℝ) * b)⁻¹ := by
          have hden' : 1 - b * (m : ℝ) ≠ 0 := by
            simpa only [mul_comm] using ne_of_gt hden
          field_simp [ne_of_gt hden, hden']
          ring

/-- Each successor value is at least its predecessor.  The proof uses the
first-difference identity and monotonicity on the already constructed prefix. -/
lemma B_le_succ {b : ℝ} (hb : 0 ≤ b) {m : ℕ} (hm : 0 < m) (n : ℕ) :
    B b m n ≤ B b m (n + 1) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
      have hprefix : ∀ {j k : ℕ}, j ≤ k → k ≤ n →
          B b m j ≤ B b m k := by
        intro j k hjk hkn
        induction k, hjk using Nat.le_induction with
        | base => exact le_rfl
        | succ k hjk hk =>
            exact (hk (by omega)).trans (by
              have hstep := ih k (by omega)
              simpa only [Nat.cast_add, Nat.cast_one] using hstep)
      have hD : 0 ≤ D b m n m := by
        unfold D
        by_cases hnm : n < m
        · have hneg : (n : ℤ) - (m : ℕ) < 0 := by omega
          rw [B_neg b m hneg]
          have hB := one_le_B hb m n
          linarith
        · have hidx : (n : ℤ) - (m : ℕ) = ((n - m : ℕ) : ℤ) := by omega
          rw [hidx]
          exact sub_nonneg.mpr (hprefix (j := n - m) (k := n) (by omega) le_rfl)
      have hstep := B_step b m n
      have hnonneg : 0 ≤ b * D b m n m := mul_nonneg hb hD
      norm_num only [Nat.cast_add, Nat.cast_one] at hstep ⊢
      linarith

/-- The finite-time normalisers form a monotone sequence. -/
lemma B_nat_mono {b : ℝ} (hb : 0 ≤ b) {m : ℕ} (hm : 0 < m) :
    Monotone (fun n : ℕ ↦ B b m n) := by
  apply monotone_nat_of_le_succ
  intro n
  simpa only [Nat.cast_add, Nat.cast_one] using B_le_succ hb hm n

/-- Monotonicity also holds on the integer-indexed extension, whose negative
values are zero. -/
lemma B_int_mono {b : ℝ} (hb : 0 ≤ b) {m : ℕ} (hm : 0 < m) :
    Monotone (B b m) := by
  intro r s hrs
  by_cases hr : 0 ≤ r
  · have hs : 0 ≤ s := hr.trans hrs
    have hmono := B_nat_mono hb hm (show r.toNat ≤ s.toNat by omega)
    simpa only [Int.toNat_of_nonneg hr, Int.toNat_of_nonneg hs] using hmono
  · rw [B_neg b m (by omega)]
    by_cases hs : 0 ≤ s
    · have hB := one_le_B hb m s.toNat
      have hB' : 1 ≤ B b m s := by
        simpa only [Int.toNat_of_nonneg hs] using hB
      linarith
    · rw [B_neg b m (by omega)]

/-- The uniform upper bound is valid for the whole integer-indexed sequence. -/
lemma B_le_inv_one_sub_int {b : ℝ} (hb : 0 ≤ b) (m : ℕ)
    (hsub : (m : ℝ) * b < 1) (n : ℤ) :
    B b m n ≤ (1 - (m : ℝ) * b)⁻¹ := by
  by_cases hn : 0 ≤ n
  · have hbound := B_le_inv_one_sub hb m hsub n.toNat
    simpa only [Int.toNat_of_nonneg hn] using hbound
  · rw [B_neg b m (by omega)]
    exact (inv_pos.mpr (sub_pos.mpr hsub)).le

/-- Passing to the limit in the defining recurrence identifies the limit of
`B_n` as `(1 - m*b)⁻¹`. -/
lemma tendsto_B_inv_one_sub {b : ℝ} (hb : 0 ≤ b) {m : ℕ} (hm : 0 < m)
    (hsub : (m : ℝ) * b < 1) :
    Tendsto (fun n : ℕ ↦ B b m n) atTop (𝓝 ((1 - (m : ℝ) * b)⁻¹)) := by
  let L : ℝ := ⨆ n : ℤ, B b m n
  have hbdd : BddAbove (range (B b m)) := by
    refine ⟨(1 - (m : ℝ) * b)⁻¹, ?_⟩
    rintro x ⟨n, rfl⟩
    exact B_le_inv_one_sub_int hb m hsub n
  have hlimZ : Tendsto (B b m) atTop (𝓝 L) :=
    tendsto_atTop_ciSup (B_int_mono hb hm) hbdd
  have hlimN : Tendsto (fun n : ℕ ↦ B b m n) atTop (𝓝 L) := by
    have h := hlimZ.comp (tendsto_natCast_atTop_atTop (R := ℤ))
    simpa only [Function.comp_def] using h
  have hshift (k : ℕ) :
      Tendsto (fun n : ℕ ↦ B b m ((n : ℤ) - k - 1)) atTop (𝓝 L) := by
    have hadd : Tendsto (fun n : ℕ ↦ (n : ℤ) + (-(k : ℤ) - 1)) atTop atTop :=
      tendsto_atTop_add_const_right atTop (-(k : ℤ) - 1)
        (tendsto_natCast_atTop_atTop (R := ℤ))
    have h := hlimZ.comp hadd
    simpa only [Function.comp_def, sub_eq_add_neg, add_assoc] using h
  have hsum : Tendsto
      (fun n : ℕ ↦ ∑ k ∈ Finset.range m, B b m ((n : ℤ) - k - 1)) atTop
      (𝓝 ((m : ℝ) * L)) := by
    have h := tendsto_finsetSum (Finset.range m) (fun k _ ↦ hshift k)
    simpa only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] using h
  have hfun : (fun n : ℕ ↦ B b m n) =
      (fun n : ℕ ↦ 1 + b * ∑ k ∈ Finset.range m, B b m ((n : ℤ) - k - 1)) := by
    funext n
    exact B_rec b m n
  have hlimRec : Tendsto (fun n : ℕ ↦ B b m n) atTop
      (𝓝 (1 + b * ((m : ℝ) * L))) := by
    rw [hfun]
    exact tendsto_const_nhds.add (tendsto_const_nhds.mul hsum)
  have hfix : L = 1 + b * ((m : ℝ) * L) := tendsto_nhds_unique hlimN hlimRec
  have hden : 1 - (m : ℝ) * b ≠ 0 := ne_of_gt (sub_pos.mpr hsub)
  have hL : L = (1 - (m : ℝ) * b)⁻¹ := by
    have hLdiv : L = 1 / (1 - (m : ℝ) * b) := by
      apply (eq_div_iff hden).2
      linear_combination hfix
    simpa only [one_div] using hLdiv
  simpa only [hL] using hlimN

/-- R22, monotonicity for the actual parameter `b = p / m`. -/
lemma B_prob_mono {p : ℝ} (hp : 0 ≤ p) {m : ℕ} (hm : 0 < m) :
    Monotone (fun n : ℕ ↦ B (p / (m : ℝ)) m n) :=
  B_nat_mono (div_nonneg hp (Nat.cast_nonneg m)) hm

/-- R22, the exact uniform bound `(1 - p)⁻¹` stated in the manuscript. -/
lemma B_prob_le_inv_one_sub {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p < 1)
    {m : ℕ} (hm : 0 < m) (n : ℕ) :
    B (p / (m : ℝ)) m n ≤ (1 - p)⁻¹ := by
  have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hm)
  have hmb : (m : ℝ) * (p / (m : ℝ)) = p := by field_simp
  have hsub : (m : ℝ) * (p / (m : ℝ)) < 1 := by rw [hmb]; exact hp₁
  simpa only [hmb] using
    B_le_inv_one_sub (div_nonneg hp₀ (Nat.cast_nonneg m)) m hsub n

/-- R22, `B_∞ = (1 - p)⁻¹` for the manuscript's birth parameter. -/
lemma tendsto_B_prob_inv_one_sub {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p < 1)
    {m : ℕ} (hm : 0 < m) :
    Tendsto (fun n : ℕ ↦ B (p / (m : ℝ)) m n) atTop (𝓝 ((1 - p)⁻¹)) := by
  have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hm)
  have hmb : (m : ℝ) * (p / (m : ℝ)) = p := by field_simp
  have hsub : (m : ℝ) * (p / (m : ℝ)) < 1 := by rw [hmb]; exact hp₁
  simpa only [hmb] using
    tendsto_B_inv_one_sub (div_nonneg hp₀ (Nat.cast_nonneg m)) hm hsub

end Berw
