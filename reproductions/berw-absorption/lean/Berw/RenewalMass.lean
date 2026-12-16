import Berw.Renewal

/-!
# Tilted renewal masses (Lemma 4.1, Step 1)

For `r ≠ 0`, the increments of `B`, tilted by `r⁻ⁿ`, satisfy the renewal
recursion in the manuscript.  Integer indices make the terms before time zero
vanish, so the full `m`-term sum needs no hidden truncated subtraction.
-/

namespace Berw

open scoped BigOperators Topology
open Filter Set

/-- The increment `B_n-B_(n-1)`, extended by zero before time zero. -/
noncomputable def renewalIncrement (b : ℝ) (m : ℕ) (n : ℤ) : ℝ :=
  B b m n - B b m (n - 1)

/-- The tilted increment `r⁻ⁿ (B_n-B_(n-1))`. -/
noncomputable def tiltedRenewal (b : ℝ) (m : ℕ) (r : ℝ) (n : ℤ) : ℝ :=
  (r ^ n)⁻¹ * renewalIncrement b m n

/-- The coefficient `b*r⁻ᵏ`; at a positive integer `k` this is `π_m(k)`. -/
noncomputable def tiltedMass (b r : ℝ) (k : ℤ) : ℝ := b * (r ^ k)⁻¹

@[simp] lemma renewalIncrement_zero (b : ℝ) (m : ℕ) :
    renewalIncrement b m 0 = 1 := by
  unfold renewalIncrement
  rw [B_zero, show (0 : ℤ) - 1 = -1 by norm_num,
    B_neg b m (by norm_num : (-1 : ℤ) < 0)]
  ring

lemma renewalIncrement_eq_zero_of_neg {b : ℝ} {m : ℕ} {n : ℤ} (hn : n < 0) :
    renewalIncrement b m n = 0 := by
  unfold renewalIncrement
  rw [B_neg b m hn, B_neg b m (by omega : n - 1 < 0)]
  ring

@[simp] lemma tiltedRenewal_zero (b : ℝ) (m : ℕ) (r : ℝ) :
    tiltedRenewal b m r 0 = 1 := by
  simp [tiltedRenewal]

lemma tiltedRenewal_eq_zero_of_neg {b : ℝ} {m : ℕ} {r : ℝ} {n : ℤ}
    (hn : n < 0) : tiltedRenewal b m r n = 0 := by
  simp [tiltedRenewal, renewalIncrement_eq_zero_of_neg hn]

/-- First-difference form of `B_rec`, valid after the initial increment. -/
lemma renewalIncrement_rec (b : ℝ) (m n : ℕ) (hn : 1 ≤ n) :
    renewalIncrement b m n =
      b * ∑ k ∈ Finset.range m, renewalIncrement b m ((n : ℤ) - k - 1) := by
  have hncast : (((n - 1 : ℕ) : ℤ)) = (n : ℤ) - 1 := by omega
  have hprev := B_rec b m (n - 1)
  rw [hncast] at hprev
  have hprev' : B b m ((n : ℤ) - 1) =
      1 + b * ∑ k ∈ Finset.range m, B b m ((n : ℤ) - k - 1 - 1) := by
    convert hprev using 1 <;> congr 2 <;>
      apply Finset.sum_congr rfl <;> intro k hk <;> congr 1 <;> omega
  unfold renewalIncrement
  rw [B_rec b m n, hprev']
  calc
    1 + b * (∑ k ∈ Finset.range m, B b m ((n : ℤ) - k - 1)) -
        (1 + b * ∑ k ∈ Finset.range m, B b m ((n : ℤ) - k - 1 - 1)) =
        b * ((∑ k ∈ Finset.range m, B b m ((n : ℤ) - k - 1)) -
          ∑ k ∈ Finset.range m, B b m ((n : ℤ) - k - 1 - 1)) := by ring
    _ = b * ∑ k ∈ Finset.range m,
        (B b m ((n : ℤ) - k - 1) - B b m ((n : ℤ) - k - 1 - 1)) := by
      rw [Finset.sum_sub_distrib]

/-- R7, Step 1: the tilted renewal recursion.  With `k_source = k+1`, this is
`u_n = Σ_{1≤k_source≤min(n,m)} π_m(k_source) u_(n-k_source)`: terms with
`k_source>n` vanish by `tiltedRenewal_eq_zero_of_neg`. -/
lemma tiltedRenewal_rec {b r : ℝ} (hr : r ≠ 0) (m n : ℕ) (hn : 1 ≤ n) :
    tiltedRenewal b m r n =
      ∑ k ∈ Finset.range m,
        tiltedMass b r (k + 1) * tiltedRenewal b m r ((n : ℤ) - k - 1) := by
  unfold tiltedRenewal
  rw [renewalIncrement_rec b m n hn]
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  have hz : ((k : ℤ) + 1) + ((n : ℤ) - k - 1) = (n : ℤ) := by ring
  have hpow : r ^ (n : ℤ) = r ^ ((k : ℤ) + 1) * r ^ ((n : ℤ) - k - 1) := by
    calc
      r ^ (n : ℤ) = r ^ (((k : ℤ) + 1) + ((n : ℤ) - k - 1)) := congrArg (r ^ ·) hz.symm
      _ = r ^ ((k : ℤ) + 1) * r ^ ((n : ℤ) - k - 1) := zpow_add₀ hr _ _
  rw [hpow, mul_inv_rev]
  unfold tiltedMass
  ring

/-- The same recursion with the zero tail of the sum removed exactly. -/
lemma tiltedRenewal_rec_min {b r : ℝ} (hr : r ≠ 0) (m n : ℕ) (hn : 1 ≤ n) :
    tiltedRenewal b m r n =
      ∑ k ∈ Finset.range (min n m),
        tiltedMass b r (k + 1) * tiltedRenewal b m r ((n : ℤ) - k - 1) := by
  rw [tiltedRenewal_rec hr m n hn]
  symm
  apply Finset.sum_subset (Finset.range_subset_range.mpr (min_le_right n m))
  intro k hkm hkmin
  have hkm' : k < m := Finset.mem_range.mp hkm
  have hnk : n ≤ k := by
    by_contra h
    have hkn : k < n := by omega
    exact hkmin (Finset.mem_range.mpr (lt_min hkn hkm'))
  rw [tiltedRenewal_eq_zero_of_neg (by omega : (n : ℤ) - k - 1 < 0), mul_zero]

lemma renewalIncrement_nonneg (hb : 0 ≤ b) (m n : ℕ) :
    0 ≤ renewalIncrement b m n := by
  cases n with
  | zero => simp
  | succ n =>
      have hmono := B_le_succ_of_nonneg hb m n
      unfold renewalIncrement
      norm_num only [Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
      exact sub_nonneg.mpr hmono

lemma tiltedRenewal_nonneg (hb : 0 ≤ b) {r : ℝ} (hr : 0 < r) (m n : ℕ) :
    0 ≤ tiltedRenewal b m r n := by
  exact mul_nonneg (inv_nonneg.mpr (zpow_nonneg hr.le _)) (renewalIncrement_nonneg hb m n)

end Berw
