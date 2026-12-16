import Berw.RenewalBounds

/-!
# Returning from renewal masses to family means

This is Step 3 of Lemma 4.1: `D_n(j)` is exactly the sum of the last `j`
increments.  Identities in this file do not assert the later renewal mixing
estimates from Step 2.
-/

namespace Berw

open scoped BigOperators Topology
open Filter Set

/-- Exact telescoping behind `D_n(j)`, including the zero terms before time zero. -/
lemma D_eq_sum_renewalIncrement (b : ℝ) (m n j : ℕ) :
    D b m n j = ∑ l ∈ Finset.range j, renewalIncrement b m ((n : ℤ) - l) := by
  unfold D renewalIncrement
  simpa only [Nat.cast_zero, sub_zero, Nat.cast_add, Nat.cast_one, sub_sub] using
    (Finset.sum_range_sub' (fun l : ℕ ↦ B b m ((n : ℤ) - l)) j).symm

/-- R7, Step 3: the exact tilted sum of the last `j` renewal increments. -/
lemma D_eq_tilted_sum {b r : ℝ} (hr : r ≠ 0) (m n j : ℕ) :
    D b m n j = r ^ (n : ℤ) *
      ∑ l ∈ Finset.range j, (r ^ (l : ℤ))⁻¹ * tiltedRenewal b m r ((n : ℤ) - l) := by
  rw [D_eq_sum_renewalIncrement, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro l hl
  have hz : ((l : ℤ) + ((n : ℤ) - l)) = (n : ℤ) := by ring
  have hpow : r ^ (n : ℤ) = r ^ (l : ℤ) * r ^ ((n : ℤ) - l) := by
    calc
      r ^ (n : ℤ) = r ^ ((l : ℤ) + ((n : ℤ) - l)) := congrArg (r ^ ·) hz.symm
      _ = r ^ (l : ℤ) * r ^ ((n : ℤ) - l) := zpow_add₀ hr _ _
  unfold tiltedRenewal
  rw [hpow]
  have hrl : r ^ (l : ℤ) ≠ 0 := zpow_ne_zero _ hr
  have hrnl : r ^ ((n : ℤ) - l) ≠ 0 := zpow_ne_zero _ hr
  field_simp [hrl, hrnl]

/-- The exponential form used in the manuscript, with `r^n` as a natural power. -/
lemma D_eq_nat_tilted_sum {b r : ℝ} (hr : r ≠ 0) (m n j : ℕ) :
    D b m n j = r ^ n *
      ∑ l ∈ Finset.range j, (r ^ l)⁻¹ * tiltedRenewal b m r ((n : ℤ) - l) := by
  simpa only [zpow_natCast] using D_eq_tilted_sum hr m n j

/-- The second displayed algebraic identity in Step 3, with `p = m*b`.
Positive `m` and nonzero `b` rule out the degenerate false case `b=p=0`. -/
lemma cumulative_tiltedMass {b r p : ℝ} (hr : r ≠ 0) (hb : b ≠ 0)
    {m : ℕ} (hm : m ≠ 0) (hp : p = (m : ℝ) * b) (j : ℕ) :
    (m : ℝ)⁻¹ * (∑ l ∈ Finset.range j, (r ^ (l : ℤ))⁻¹) =
      (r / p) * ∑ k ∈ Finset.range j, tiltedMass b r (k + 1) := by
  have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast hm
  rw [hp, Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro l hl
  have hpow : r ^ ((l : ℤ) + 1) = r ^ (l : ℤ) * r := by
    calc
      r ^ ((l : ℤ) + 1) = r ^ (l : ℤ) * r ^ (1 : ℤ) := zpow_add₀ hr _ _
      _ = r ^ (l : ℤ) * r := by rw [zpow_one]
  unfold tiltedMass
  rw [hpow]
  have hrl : r ^ (l : ℤ) ≠ 0 := zpow_ne_zero _ hr
  field_simp [hm0, hb, hr, hrl]

/-- Termwise lower bounds for tilted masses give a scaled lower bound for `D`. -/
lemma D_lower_of_tilted_lower {b r q : ℝ} (hr : 0 < r) (m n j : ℕ)
    (hlow : ∀ l ∈ Finset.range j, q ≤ tiltedRenewal b m r ((n : ℤ) - l)) :
    r ^ (n : ℤ) * (q * ∑ l ∈ Finset.range j, (r ^ (l : ℤ))⁻¹) ≤ D b m n j := by
  rw [D_eq_tilted_sum (ne_of_gt hr) m n j]
  apply mul_le_mul_of_nonneg_left _ (zpow_nonneg hr.le _)
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro l hl
  calc
    q * (r ^ (l : ℤ))⁻¹ = (r ^ (l : ℤ))⁻¹ * q := mul_comm _ _
    _ ≤ (r ^ (l : ℤ))⁻¹ * tiltedRenewal b m r ((n : ℤ) - l) :=
      mul_le_mul_of_nonneg_left (hlow l hl)
        (inv_nonneg.mpr (zpow_nonneg hr.le _))

/-- Termwise upper bounds for tilted masses give a scaled upper bound for `D`. -/
lemma D_upper_of_tilted_upper {b r q : ℝ} (hr : 0 < r) (m n j : ℕ)
    (hhigh : ∀ l ∈ Finset.range j, tiltedRenewal b m r ((n : ℤ) - l) ≤ q) :
    D b m n j ≤ r ^ (n : ℤ) * (q * ∑ l ∈ Finset.range j, (r ^ (l : ℤ))⁻¹) := by
  rw [D_eq_tilted_sum (ne_of_gt hr) m n j]
  apply mul_le_mul_of_nonneg_left _ (zpow_nonneg hr.le _)
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro l hl
  calc
    (r ^ (l : ℤ))⁻¹ * tiltedRenewal b m r ((n : ℤ) - l) ≤ (r ^ (l : ℤ))⁻¹ * q :=
      mul_le_mul_of_nonneg_left (hhigh l hl)
        (inv_nonneg.mpr (zpow_nonneg hr.le _))
    _ = q * (r ^ (l : ℤ))⁻¹ := mul_comm _ _

/-- Explicit two-sided family-mean bounds obtained from Step 1, before inserting
any approximation of the cumulative tilted mass by the positional weight. -/
lemma D_bounds_of_tilt {b r C : ℝ} (hb : 0 ≤ b) (hr : 0 < r) (hr1 : r ≤ 1)
    (hC : 0 ≤ C) {m : ℕ}
    (hnorm : (∑ k ∈ Finset.range m, tiltedMass b r (k + 1)) = 1)
    (hpi : ∀ k : ℕ, 1 ≤ k → k ≤ m → tiltedMass b r k ≤ C)
    {n j : ℕ} (hjn : j ≤ m) (hmn : m ≤ n) :
    r ^ (n : ℤ) * (b * ∑ l ∈ Finset.range j, (r ^ (l : ℤ))⁻¹) ≤ D b m n j ∧
      D b m n j ≤ r ^ (n : ℤ) *
        ((C * (1 + C) ^ (m - 1)) * ∑ l ∈ Finset.range j, (r ^ (l : ℤ))⁻¹) := by
  have hidx (l : ℕ) (hl : l ∈ Finset.range j) :
      (n : ℤ) - l = ((n - l : ℕ) : ℤ) := by
    have hnl : l < n := by
      have hlj : l < j := Finset.mem_range.mp hl
      omega
    omega
  constructor
  · apply D_lower_of_tilted_lower hr
    intro l hl
    rw [hidx l hl]
    have hnl : l < n := by
      have : l < j := Finset.mem_range.mp hl
      omega
    exact tiltedRenewal_lower_bound hb hr hnorm
      (fun k hk _hkm ↦ b_le_tiltedMass hb hr hr1 k) (n - l) (by omega)
  · apply D_upper_of_tilted_upper hr
    intro l hl
    rw [hidx l hl]
    exact tiltedRenewal_upper_bound hb hr hC hnorm hpi (n - l) (by
      have : l < j := Finset.mem_range.mp hl
      omega)

end Berw
