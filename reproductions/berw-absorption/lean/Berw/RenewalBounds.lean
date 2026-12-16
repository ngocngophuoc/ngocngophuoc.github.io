import Berw.RenewalMass

/-!
# Quantitative bounds for the renewal masses

The constants are explicit.  Here `C` is an upper bound for every tilted mass,
and the induction hypothesis is the exact unit-sum identity.  In the
manuscript one takes `C = C₀/m` and `b = p/m`.
-/

namespace Berw

open scoped BigOperators Topology
open Filter Set

lemma tiltedMass_nonneg (hb : 0 ≤ b) {r : ℝ} (hr : 0 < r) (k : ℤ) :
    0 ≤ tiltedMass b r k :=
  mul_nonneg hb (inv_nonneg.mpr (zpow_nonneg hr.le _))

/-- R7, Step 1 lower bound, with `b = p/m`. -/
lemma tiltedRenewal_lower_bound {b r : ℝ} (hb : 0 ≤ b) (hr : 0 < r)
    {m : ℕ}
    (hnorm : (∑ k ∈ Finset.range m, tiltedMass b r (k + 1)) = 1)
    (hpi : ∀ k : ℕ, 1 ≤ k → k ≤ m → b ≤ tiltedMass b r k)
    (n : ℕ) (hn : 1 ≤ n) : b ≤ tiltedRenewal b m r n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
      rw [tiltedRenewal_rec_min (ne_of_gt hr) m n hn]
      by_cases hnm : n ≤ m
      · rw [min_eq_left hnm]
        have hmem : n - 1 ∈ Finset.range n := Finset.mem_range.mpr (by omega)
        have hsingle := Finset.single_le_sum
          (s := Finset.range n)
          (f := fun k : ℕ ↦ tiltedMass b r (k + 1) *
            tiltedRenewal b m r ((n : ℤ) - k - 1))
          (fun k hk ↦ mul_nonneg (tiltedMass_nonneg hb hr _)
            (by
              have hidx : (n : ℤ) - k - 1 = ((n - 1 - k : ℕ) : ℤ) := by
                have hkn : k < n := Finset.mem_range.mp hk
                omega
              rw [hidx]
              exact tiltedRenewal_nonneg hb hr _ _)) hmem
        have hcoeff : (((n - 1 : ℕ) : ℤ) + 1) = (n : ℤ) := by omega
        have hidx : (n : ℤ) - (n - 1 : ℕ) - 1 = 0 := by omega
        rw [hcoeff, hidx, tiltedRenewal_zero, mul_one] at hsingle
        exact (hpi n hn hnm).trans hsingle
      · have hmn : m ≤ n := by omega
        rw [min_eq_right hmn]
        calc
          b = b * (∑ k ∈ Finset.range m, tiltedMass b r (k + 1)) := by rw [hnorm, mul_one]
          _ = ∑ k ∈ Finset.range m, b * tiltedMass b r (k + 1) := by rw [Finset.mul_sum]
          _ ≤ ∑ k ∈ Finset.range m, tiltedMass b r (k + 1) *
              tiltedRenewal b m r ((n : ℤ) - k - 1) := by
            apply Finset.sum_le_sum
            intro k hk
            have hkm : k < m := Finset.mem_range.mp hk
            have hidx : (n : ℤ) - k - 1 = ((n - 1 - k : ℕ) : ℤ) := by omega
            calc
              b * tiltedMass b r (k + 1) = tiltedMass b r (k + 1) * b := mul_comm _ _
              _ ≤ tiltedMass b r (k + 1) * tiltedRenewal b m r ((n - 1 - k : ℕ) : ℤ) :=
                mul_le_mul_of_nonneg_left (ih (n - 1 - k) (by omega) (by omega))
                  (tiltedMass_nonneg hb hr _)
              _ = tiltedMass b r (k + 1) * tiltedRenewal b m r ((n : ℤ) - k - 1) := by rw [hidx]

/-- The exact induction estimate in the initial window `1 ≤ n ≤ m`. -/
lemma tiltedRenewal_initial_upper_bound {b r C : ℝ} (hb : 0 ≤ b) (hr : 0 < r)
    (hC : 0 ≤ C) {m : ℕ}
    (hpi : ∀ k : ℕ, 1 ≤ k → k ≤ m → tiltedMass b r k ≤ C)
    (n : ℕ) (hn : 1 ≤ n) (hnm : n ≤ m) :
    tiltedRenewal b m r n ≤ C * (1 + C) ^ (n - 1) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
      have hrec := tiltedRenewal_rec_min (b := b) (ne_of_gt hr) m n hn
      rw [min_eq_left hnm] at hrec
      have hconv : (∑ k ∈ Finset.range n, tiltedMass b r (k + 1) *
            tiltedRenewal b m r ((n : ℤ) - k - 1)) ≤
          C * ∑ l ∈ Finset.range n, tiltedRenewal b m r l := by
        calc
          (∑ k ∈ Finset.range n, tiltedMass b r (k + 1) *
              tiltedRenewal b m r ((n : ℤ) - k - 1)) ≤
              ∑ k ∈ Finset.range n, C * tiltedRenewal b m r ((n : ℤ) - k - 1) := by
            apply Finset.sum_le_sum
            intro k hk
            have hkn : k < n := Finset.mem_range.mp hk
            have hidx : (n : ℤ) - k - 1 = ((n - 1 - k : ℕ) : ℤ) := by omega
            rw [hidx]
            exact mul_le_mul_of_nonneg_right (hpi (k + 1) (by omega) (by omega))
              (tiltedRenewal_nonneg hb hr _ _)
          _ = C * ∑ k ∈ Finset.range n, tiltedRenewal b m r ((n : ℤ) - k - 1) := by
            rw [Finset.mul_sum]
          _ = C * ∑ k ∈ Finset.range n, tiltedRenewal b m r (((n - 1 - k : ℕ) : ℤ)) := by
            apply congrArg (fun x : ℝ ↦ C * x)
            apply Finset.sum_congr rfl
            intro k hk
            have hkn : k < n := Finset.mem_range.mp hk
            exact congrArg (fun z : ℤ ↦ tiltedRenewal b m r z) (by omega)
          _ = C * ∑ l ∈ Finset.range n, tiltedRenewal b m r l := by
            rw [Finset.sum_range_reflect (fun l : ℕ ↦ tiltedRenewal b m r (l : ℤ)) n]
      have hsum : (∑ l ∈ Finset.range n, tiltedRenewal b m r l) ≤ (1 + C) ^ (n - 1) := by
        have hdecomp : (∑ l ∈ Finset.range n, tiltedRenewal b m r l) =
            (∑ k ∈ Finset.range (n - 1), tiltedRenewal b m r (k + 1)) + 1 := by
          conv_lhs => rw [show n = (n - 1) + 1 by omega, Finset.sum_range_succ']
          simp
        rw [hdecomp]
        have hpos : (∑ k ∈ Finset.range (n - 1), tiltedRenewal b m r (k + 1)) ≤
            ∑ k ∈ Finset.range (n - 1), C * (1 + C) ^ k := by
          apply Finset.sum_le_sum
          intro k hk
          have hkn : k < n - 1 := Finset.mem_range.mp hk
          simpa using ih (k + 1) (by omega) (by omega) (by omega)
        have hmul : C * (∑ k ∈ Finset.range (n - 1), (1 + C) ^ k) =
            ∑ k ∈ Finset.range (n - 1), C * (1 + C) ^ k := by rw [Finset.mul_sum]
        have hgeom : 1 + C * (∑ k ∈ Finset.range (n - 1), (1 + C) ^ k) =
            (1 + C) ^ (n - 1) := by
          have hg := geom_sum_mul_add C (n - 1)
          rw [add_comm C 1] at hg
          linear_combination hg
        calc
          (∑ k ∈ Finset.range (n - 1), tiltedRenewal b m r (k + 1)) + 1 ≤
              (∑ k ∈ Finset.range (n - 1), C * (1 + C) ^ k) + 1 := by linarith
          _ = C * (∑ k ∈ Finset.range (n - 1), (1 + C) ^ k) + 1 := by rw [hmul]
          _ = (1 + C) ^ (n - 1) := by rw [← hgeom]; ring
      rw [hrec]
      exact hconv.trans (mul_le_mul_of_nonneg_left hsum hC)

/-- R7, Step 1 upper bound.  The explicit factor `(1+C)^(m-1)` is
bounded by a constant independent of `m` when `C = C₀/m`. -/
lemma tiltedRenewal_upper_bound {b r C : ℝ} (hb : 0 ≤ b) (hr : 0 < r)
    (hC : 0 ≤ C) {m : ℕ}
    (hnorm : (∑ k ∈ Finset.range m, tiltedMass b r (k + 1)) = 1)
    (hpi : ∀ k : ℕ, 1 ≤ k → k ≤ m → tiltedMass b r k ≤ C)
    (n : ℕ) (hn : 1 ≤ n) :
    tiltedRenewal b m r n ≤ C * (1 + C) ^ (m - 1) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
      by_cases hnm : n ≤ m
      · exact (tiltedRenewal_initial_upper_bound hb hr hC hpi n hn hnm).trans
          (mul_le_mul_of_nonneg_left
            (pow_le_pow_right₀ (by linarith : 1 ≤ 1 + C) (by omega)) hC)
      · have hmn : m ≤ n := by omega
        have hrec := tiltedRenewal_rec_min (b := b) (ne_of_gt hr) m n hn
        rw [min_eq_right hmn] at hrec
        rw [hrec]
        calc
          (∑ k ∈ Finset.range m, tiltedMass b r (k + 1) *
              tiltedRenewal b m r ((n : ℤ) - k - 1)) ≤
              ∑ k ∈ Finset.range m, tiltedMass b r (k + 1) *
                (C * (1 + C) ^ (m - 1)) := by
            apply Finset.sum_le_sum
            intro k hk
            have hkm : k < m := Finset.mem_range.mp hk
            have hidx : (n : ℤ) - k - 1 = ((n - 1 - k : ℕ) : ℤ) := by omega
            rw [hidx]
            exact mul_le_mul_of_nonneg_left (ih (n - 1 - k) (by omega) (by omega))
              (tiltedMass_nonneg hb hr _)
          _ = (∑ k ∈ Finset.range m, tiltedMass b r (k + 1)) *
              (C * (1 + C) ^ (m - 1)) := by rw [Finset.sum_mul]
          _ = C * (1 + C) ^ (m - 1) := by rw [hnorm, one_mul]

/-- Weakening the previous display to an exponential uniform bound. -/
lemma tiltedRenewal_exp_upper_bound {b r C : ℝ} (hb : 0 ≤ b) (hr : 0 < r)
    (hC : 0 ≤ C) {m : ℕ}
    (hnorm : (∑ k ∈ Finset.range m, tiltedMass b r (k + 1)) = 1)
    (hpi : ∀ k : ℕ, 1 ≤ k → k ≤ m → tiltedMass b r k ≤ C)
    (n : ℕ) (hn : 1 ≤ n) :
    tiltedRenewal b m r n ≤ C * Real.exp (C * m) := by
  calc
    tiltedRenewal b m r n ≤ C * (1 + C) ^ (m - 1) :=
      tiltedRenewal_upper_bound hb hr hC hnorm hpi n hn
    _ ≤ C * Real.exp (C * (m - 1 : ℕ)) := by
      apply mul_le_mul_of_nonneg_left _ hC
      calc
        (1 + C) ^ (m - 1) ≤ (Real.exp C) ^ (m - 1) := by
          exact pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp C]) _
        _ = Real.exp (C * (m - 1 : ℕ)) := by
          rw [← Real.exp_nat_mul]
          congr 1
          ring
    _ ≤ C * Real.exp (C * m) := by
      apply mul_le_mul_of_nonneg_left _ hC
      apply Real.exp_monotone
      have hmn : ((m - 1 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.sub_le m 1
      nlinarith

/-- For `0 < r ≤ 1`, every tilted mass is at least `b`. -/
lemma b_le_tiltedMass (hb : 0 ≤ b) {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) (k : ℕ) :
    b ≤ tiltedMass b r k := by
  have hpow : r ^ (k : ℤ) ≤ 1 := zpow_le_one₀ hr hr1 (by positivity)
  have hinv : 1 ≤ (r ^ (k : ℤ))⁻¹ := (one_le_inv₀ (zpow_pos hr _)).2 hpow
  unfold tiltedMass
  simpa using mul_le_mul_of_nonneg_left hinv hb

/-- On `1 ≤ k ≤ m`, the largest tilted mass is the one at `m`. -/
lemma tiltedMass_le_last (hb : 0 ≤ b) {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1)
    {m k : ℕ} (hkm : k ≤ m) : tiltedMass b r k ≤ tiltedMass b r m := by
  have hpow : r ^ (m : ℤ) ≤ r ^ (k : ℤ) := by
    apply zpow_le_zpow_right_of_le_one₀ hr hr1
    exact_mod_cast hkm
  have hinv : (r ^ (k : ℤ))⁻¹ ≤ (r ^ (m : ℤ))⁻¹ :=
    (inv_le_inv₀ (zpow_pos hr _) (zpow_pos hr _)).2 hpow
  exact mul_le_mul_of_nonneg_left hinv hb

/-- Step 1 in the exact constants supplied by the tilt itself. -/
lemma tiltedRenewal_bounds_of_tilt {b r : ℝ} (hb : 0 ≤ b) (hr : 0 < r)
    (hr1 : r ≤ 1) {m : ℕ}
    (hnorm : (∑ k ∈ Finset.range m, tiltedMass b r (k + 1)) = 1)
    (n : ℕ) (hn : 1 ≤ n) :
    b ≤ tiltedRenewal b m r n ∧
      tiltedRenewal b m r n ≤ tiltedMass b r m *
        (1 + tiltedMass b r m) ^ (m - 1) := by
  have hC : 0 ≤ tiltedMass b r m := tiltedMass_nonneg hb hr _
  exact ⟨tiltedRenewal_lower_bound hb hr hnorm
      (fun k hk _hkm ↦ b_le_tiltedMass hb hr hr1 k) n hn,
    tiltedRenewal_upper_bound hb hr hC hnorm
      (fun k _hk hkm ↦ tiltedMass_le_last hb hr hr1 hkm) n hn⟩

end Berw
