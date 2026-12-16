import Berw.ResidualTilt
import Berw.TiltRoot

-- BEGIN ResidualMixing --

/-!
# R7, Step 2: residual-kernel powers and uniform minorization

This file works with the actual residual-life kernel on `0, …, m-1`.
Matrix powers are written as finite row-kernel powers, so no functional or
measure-theoretic compactness argument is hidden in the definition.
-/

namespace Berw

open scoped BigOperators

/-- Row-kernel powers of the residual-life transition matrix. -/
noncomputable def residualPow (π : ℕ → ℝ) (m : ℕ) :
    ℕ → ℕ → ℕ → ℝ
  | 0, i, j => if i = j then 1 else 0
  | n + 1, i, j => ∑ k ∈ Finset.range m,
      residualPow π m n i k * residualTransition π k j

@[simp] lemma residualPow_zero (π : ℕ → ℝ) (m i j : ℕ) :
    residualPow π m 0 i j = if i = j then 1 else 0 := rfl

@[simp] lemma residualPow_succ (π : ℕ → ℝ) (m n i j : ℕ) :
    residualPow π m (n + 1) i j = ∑ k ∈ Finset.range m,
      residualPow π m n i k * residualTransition π k j := rfl

lemma residualTransition_nonneg {π : ℕ → ℝ} (hπ : ∀ k, 0 ≤ π k) (i j : ℕ) :
    0 ≤ residualTransition π i j := by
  unfold residualTransition
  split_ifs <;> simp [hπ]

lemma residualPow_nonneg {π : ℕ → ℝ} (hπ : ∀ k, 0 ≤ π k)
    (m n i j : ℕ) : 0 ≤ residualPow π m n i j := by
  induction n generalizing i j with
  | zero => simp only [residualPow_zero]; split_ifs <;> norm_num
  | succ n ih =>
      rw [residualPow_succ]
      exact Finset.sum_nonneg fun k _hk ↦
        mul_nonneg (ih i k) (residualTransition_nonneg hπ k j)

lemma residualPow_row_sum {π : ℕ → ℝ} {m : ℕ}
    (htotal : (∑ k ∈ Finset.Icc 1 m, π k) = 1)
    (n i : ℕ) (hi : i < m) :
    (∑ j ∈ Finset.range m, residualPow π m n i j) = 1 := by
  induction n generalizing i with
  | zero =>
      classical
      simp only [residualPow_zero]
      rw [Finset.sum_eq_single i]
      · simp
      · intro j hj hji
        exact if_neg (Ne.symm hji)
      · intro h
        exact (h (Finset.mem_range.mpr hi)).elim
  | succ n ih =>
      simp only [residualPow_succ]
      calc
        (∑ j ∈ Finset.range m, ∑ k ∈ Finset.range m,
            residualPow π m n i k * residualTransition π k j) =
            ∑ k ∈ Finset.range m, ∑ j ∈ Finset.range m,
              residualPow π m n i k * residualTransition π k j :=
          Finset.sum_comm
        _ = ∑ k ∈ Finset.range m, residualPow π m n i k *
            (∑ j ∈ Finset.range m, residualTransition π k j) := by
          apply Finset.sum_congr rfl
          intro k hk
          rw [Finset.mul_sum]
        _ = ∑ k ∈ Finset.range m, residualPow π m n i k := by
          apply Finset.sum_congr rfl
          intro k hk
          rw [residualTransition_row_sum (Finset.mem_range.mp hk) htotal, mul_one]
        _ = 1 := ih i hi

lemma residualPow_stationary {π : ℕ → ℝ} {m : ℕ}
    (hbalance : ∀ j < m, (∑ i ∈ Finset.range m,
      residualStationary π m i * residualTransition π i j) =
        residualStationary π m j)
    (n j : ℕ) (hj : j < m) :
    (∑ i ∈ Finset.range m, residualStationary π m i * residualPow π m n i j) =
      residualStationary π m j := by
  classical
  induction n generalizing j with
  | zero =>
      simp only [residualPow_zero, mul_ite, mul_one, mul_zero]
      rw [Finset.sum_eq_single j]
      · simp
      · intro i hi hij
        simp [hij]
      · intro h
        exact (h (Finset.mem_range.mpr hj)).elim
  | succ n ih =>
      simp only [residualPow_succ, Finset.mul_sum]
      calc
        (∑ i ∈ Finset.range m, ∑ k ∈ Finset.range m,
            residualStationary π m i *
              (residualPow π m n i k * residualTransition π k j)) =
            ∑ k ∈ Finset.range m, ∑ i ∈ Finset.range m,
              residualStationary π m i *
                (residualPow π m n i k * residualTransition π k j) :=
          Finset.sum_comm
        _ = ∑ k ∈ Finset.range m,
            (∑ i ∈ Finset.range m, residualStationary π m i *
              residualPow π m n i k) * residualTransition π k j := by
          apply Finset.sum_congr rfl
          intro k hk
          rw [Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro i hi
          ring
        _ = ∑ k ∈ Finset.range m,
            residualStationary π m k * residualTransition π k j := by
          apply Finset.sum_congr rfl
          intro k hk
          rw [ih k (Finset.mem_range.mp hk)]
        _ = residualStationary π m j := hbalance j hj

/-- Finite `ℓ¹` seminorm on a signed vector supported in `range m`. -/
noncomputable def residualL1 (m : ℕ) (ξ : ℕ → ℝ) : ℝ :=
  ∑ i ∈ Finset.range m, |ξ i|

/-- Action of a finite row kernel on a signed vector. -/
noncomputable def residualPush (P : ℕ → ℕ → ℝ) (m : ℕ) (ξ : ℕ → ℝ) (j : ℕ) : ℝ :=
  ∑ i ∈ Finset.range m, ξ i * P i j

lemma sum_range_indicator_le {m d : ℕ} (hd : d < m) :
    (∑ j ∈ Finset.range m, if j ≤ d then (1 : ℝ) else 0) = d + 1 := by
  rw [show m = (d + 1) + (m - (d + 1)) by omega, Finset.sum_range_add]
  have hleft : (∑ j ∈ Finset.range (d + 1), if j ≤ d then (1 : ℝ) else 0) = d + 1 := by
    calc
      (∑ j ∈ Finset.range (d + 1), if j ≤ d then (1 : ℝ) else 0) =
          ∑ _j ∈ Finset.range (d + 1), (1 : ℝ) := by
        apply Finset.sum_congr rfl
        intro j hj
        rw [if_pos (by have := Finset.mem_range.mp hj; omega)]
      _ = d + 1 := by simp
  have hright : (∑ j ∈ Finset.range (m - (d + 1)),
      if (d + 1) + j ≤ d then (1 : ℝ) else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro j hj
    rw [if_neg (by omega)]
  rw [hleft, hright]
  norm_num

/-- Doeblin minorization in finite `ℓ¹`: subtracting a common mass `c` on
`0, …, d` gives the exact contraction factor `1 - (d+1)c`.
The signed vector is only required to have total mass zero. -/
lemma residualPush_l1_le_of_minorization {P : ℕ → ℕ → ℝ} {m d : ℕ} {c : ℝ}
    (hd : d < m) (hc : 0 ≤ c)
    (hP : ∀ i < m, ∀ j < m, 0 ≤ P i j)
    (hrow : ∀ i < m, (∑ j ∈ Finset.range m, P i j) = 1)
    (hmin : ∀ i < m, ∀ j ≤ d, c ≤ P i j)
    (ξ : ℕ → ℝ) (hξ : (∑ i ∈ Finset.range m, ξ i) = 0) :
    residualL1 m (residualPush P m ξ) ≤
      (1 - (d + 1 : ℕ) * c) * residualL1 m ξ := by
  classical
  let Q : ℕ → ℕ → ℝ := fun i j ↦ P i j - if j ≤ d then c else 0
  have hQ (i : ℕ) (hi : i < m) (j : ℕ) (hj : j < m) : 0 ≤ Q i j := by
    dsimp [Q]
    by_cases hjd : j ≤ d
    · rw [if_pos hjd]
      exact sub_nonneg.mpr (hmin i hi j hjd)
    · rw [if_neg hjd, sub_zero]
      exact hP i hi j hj
  have hQrow (i : ℕ) (hi : i < m) :
      (∑ j ∈ Finset.range m, Q i j) = 1 - (d + 1 : ℕ) * c := by
    calc
      (∑ j ∈ Finset.range m, Q i j) =
          (∑ j ∈ Finset.range m, P i j) -
            ∑ j ∈ Finset.range m, (if j ≤ d then c else 0) := by
        simp only [Q, Finset.sum_sub_distrib]
      _ = 1 - (d + 1 : ℕ) * c := by
        rw [hrow i hi]
        congr 1
        calc
          (∑ j ∈ Finset.range m, if j ≤ d then c else 0) =
              c * ∑ j ∈ Finset.range m, if j ≤ d then (1 : ℝ) else 0 := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro j hj
            split_ifs <;> ring
          _ = (d + 1 : ℕ) * c := by
            rw [sum_range_indicator_le hd]
            push_cast
            ring
  have hpush (j : ℕ) : residualPush P m ξ j = residualPush Q m ξ j := by
    unfold residualPush
    calc
      (∑ i ∈ Finset.range m, ξ i * P i j) =
          (∑ i ∈ Finset.range m, ξ i * Q i j) +
            ∑ i ∈ Finset.range m, ξ i * (if j ≤ d then c else 0) := by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro i hi
        dsimp [Q]
        ring
      _ = ∑ i ∈ Finset.range m, ξ i * Q i j := by
        suffices (∑ i ∈ Finset.range m, ξ i * (if j ≤ d then c else 0)) = 0 by
          rw [this, add_zero]
        calc
          (∑ i ∈ Finset.range m, ξ i * (if j ≤ d then c else 0)) =
              (∑ i ∈ Finset.range m, ξ i) * (if j ≤ d then c else 0) := by
            rw [Finset.sum_mul]
          _ = 0 := by rw [hξ, zero_mul]
  unfold residualL1
  simp_rw [hpush]
  calc
    (∑ j ∈ Finset.range m, |residualPush Q m ξ j|) ≤
        ∑ j ∈ Finset.range m, ∑ i ∈ Finset.range m, |ξ i| * Q i j := by
      apply Finset.sum_le_sum
      intro j hj
      calc
        |residualPush Q m ξ j| ≤ ∑ i ∈ Finset.range m, |ξ i * Q i j| := by
          exact Finset.abs_sum_le_sum_abs _ _
        _ = ∑ i ∈ Finset.range m, |ξ i| * Q i j := by
          apply Finset.sum_congr rfl
          intro i hi
          rw [abs_mul, abs_of_nonneg (hQ i (Finset.mem_range.mp hi) j (Finset.mem_range.mp hj))]
    _ = ∑ i ∈ Finset.range m, ∑ j ∈ Finset.range m, |ξ i| * Q i j := Finset.sum_comm
    _ = ∑ i ∈ Finset.range m, |ξ i| * (∑ j ∈ Finset.range m, Q i j) := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [Finset.mul_sum]
    _ = ∑ i ∈ Finset.range m, |ξ i| * (1 - (d + 1 : ℕ) * c) := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [hQrow i (Finset.mem_range.mp hi)]
    _ = (1 - (d + 1 : ℕ) * c) * ∑ i ∈ Finset.range m, |ξ i| := by
      rw [← Finset.sum_mul]
      ring

end Berw
-- END ResidualMixing --

-- BEGIN ResidualRenewal --

/-!
# Last-renewal identification of residual-kernel powers

The formula is first proved for an arbitrary sequence satisfying the finite
renewal recursion.  It is then specialized to `tiltedRenewal`.
-/

namespace Berw

open scoped BigOperators

/-- One step from zero is either a fresh jump or, when possible, a deterministic
entry into state `j+1`. -/
lemma residualPow_succ_from_zero (π : ℕ → ℝ) {m n j : ℕ} (hj : j < m) :
    residualPow π m (n + 1) 0 j = residualPow π m n 0 0 * π (j + 1) +
      (if j + 1 < m then residualPow π m n 0 (j + 1) else 0) := by
  classical
  rw [residualPow_succ]
  have h0 : 0 ∈ Finset.range m := Finset.mem_range.mpr (by omega)
  rw [← Finset.sum_erase_add _ _ h0]
  simp only [residualTransition, if_pos rfl, Nat.zero_add]
  by_cases hnext : j + 1 < m
  · have hjnext : j + 1 ∈ (Finset.range m).erase 0 := by
      apply Finset.mem_erase.mpr
      exact ⟨by omega, Finset.mem_range.mpr hnext⟩
    rw [← Finset.sum_erase_add _ _ hjnext]
    have hzero : (∑ k ∈ ((Finset.range m).erase 0).erase (j + 1),
        residualPow π m n 0 k *
          (if k = 0 then π (j + 1) else if k = j + 1 then 1 else 0)) = 0 := by
      apply Finset.sum_eq_zero
      intro k hk
      have hk' := Finset.mem_erase.mp hk
      have hk0 := Finset.mem_erase.mp (Finset.mem_of_mem_erase hk)
      rw [if_neg hk0.1, if_neg hk'.1, mul_zero]
    rw [hzero, if_pos hnext]
    simp_all
    ring
  · have hzero : (∑ k ∈ (Finset.range m).erase 0,
        residualPow π m n 0 k *
          (if k = 0 then π (j + 1) else if k = j + 1 then 1 else 0)) = 0 := by
      apply Finset.sum_eq_zero
      intro k hk
      have hk0 := Finset.mem_erase.mp hk
      have hkm := Finset.mem_range.mp (Finset.mem_of_mem_erase hk)
      rw [if_neg hk0.1, if_neg (by omega), mul_zero]
    rw [hzero, if_neg hnext]
    simp

/-- Generic last-renewal formula from initial state zero. -/
lemma residualPow_from_zero_of_renewal {π : ℕ → ℝ} {u : ℕ → ℝ} {m : ℕ}
    (hu0 : u 0 = 1)
    (hurec : ∀ n : ℕ, 1 ≤ n → u n = ∑ k ∈ Finset.range (min n m),
      π (k + 1) * u (n - k - 1))
    (n j : ℕ) (hn : 1 ≤ n) (hj : j < m) :
    residualPow π m n 0 j = ∑ k ∈ Finset.range (min n (m - j)),
      u (n - k - 1) * π (k + j + 1) := by
  induction n generalizing j with
  | zero => omega
  | succ n ih =>
      by_cases hn0 : n = 0
      · subst n
        rw [residualPow_succ_from_zero π hj]
        have hmin : min 1 (m - j) = 1 := by omega
        rw [hmin]
        simp [residualPow_zero, hu0, show 0 ≠ j + 1 by omega]
      · have hnpos : 1 ≤ n := by omega
        have hm : 0 < m := by omega
        have h00 : residualPow π m n 0 0 = u n := by
          calc
            residualPow π m n 0 0 = ∑ k ∈ Finset.range (min n m),
                u (n - k - 1) * π (k + 0 + 1) := ih 0 hnpos hm
            _ = ∑ k ∈ Finset.range (min n m), π (k + 1) * u (n - k - 1) := by
              apply Finset.sum_congr rfl
              intro k hk
              simp only [Nat.add_zero]
              ring
            _ = u n := (hurec n hnpos).symm
        rw [residualPow_succ_from_zero π hj, h00]
        by_cases hnext : j + 1 < m
        · rw [if_pos hnext, ih (j + 1) hnpos hnext]
          have hmin : min (n + 1) (m - j) = min n (m - (j + 1)) + 1 := by omega
          rw [hmin, Finset.sum_range_succ']
          symm
          calc
            (∑ k ∈ Finset.range (min n (m - (j + 1))),
                u (n + 1 - (k + 1) - 1) * π (k + 1 + j + 1)) +
                u (n + 1 - 0 - 1) * π (0 + j + 1) =
                (∑ k ∈ Finset.range (min n (m - (j + 1))),
                  u (n - k - 1) * π (k + (j + 1) + 1)) +
                    u n * π (j + 1) := by
              congr 1
              · apply Finset.sum_congr rfl
                intro k hk
                have hkn : k < n := by
                  have := Finset.mem_range.mp hk
                  omega
                congr 2 <;> congr 1 <;> omega
              · congr 2 <;> congr 1 <;> omega
            _ = u n * π (j + 1) + ∑ k ∈ Finset.range (min n (m - (j + 1))),
                u (n - k - 1) * π (k + (j + 1) + 1) := by ring
        · rw [if_neg hnext, add_zero]
          have hmin : min (n + 1) (m - j) = 1 := by omega
          rw [hmin]
          simp only [Finset.sum_range_one, Nat.zero_add, Nat.sub_zero]
          congr 2 <;> congr 1 <;> omega

/-- The BERW tilted renewal sequence satisfies the generic natural-indexed
recursion used above. -/
lemma tiltedRenewal_nat_rec {b r : ℝ} (hr : r ≠ 0) (m n : ℕ) (hn : 1 ≤ n) :
    tiltedRenewal b m r n = ∑ k ∈ Finset.range (min n m),
      tiltedInterarrival b r m (k + 1) *
        tiltedRenewal b m r (n - k - 1 : ℕ) := by
  rw [tiltedRenewal_rec_min hr m n hn]
  apply Finset.sum_congr rfl
  intro k hk
  have hkm := Finset.mem_range.mp hk
  have hkmin : k < min n m := hkm
  have hkn : k < n := lt_of_lt_of_le hkmin (min_le_left n m)
  have hkm' : k < m := lt_of_lt_of_le hkmin (min_le_right n m)
  have hidx : (n : ℤ) - k - 1 = ((n - k - 1 : ℕ) : ℤ) := by omega
  rw [hidx]
  congr 1
  simp [tiltedInterarrival, show 1 ≤ k + 1 by omega, show k + 1 ≤ m by omega]

/-- Exact identification of every from-zero residual-kernel power with the
last-renewal sum for the actual BERW tilted law. -/
lemma tiltedResidualPow_from_zero {b r : ℝ} (hr : r ≠ 0) {m n j : ℕ}
    (hn : 1 ≤ n) (hj : j < m) :
    residualPow (tiltedInterarrival b r m) m n 0 j =
      ∑ k ∈ Finset.range (min n (m - j)),
        tiltedRenewal b m r (n - k - 1 : ℕ) *
          tiltedInterarrival b r m (k + j + 1) := by
  exact residualPow_from_zero_of_renewal
    (u := fun n : ℕ ↦ tiltedRenewal b m r n)
    (by simp) (fun n hn ↦ tiltedRenewal_nat_rec hr m n hn) n j hn hj

/-- In particular, return probabilities at zero are exactly the renewal masses. -/
lemma tiltedResidualPow_return_zero {b r : ℝ} (hr : r ≠ 0) {m n : ℕ}
    (hn : 1 ≤ n) (hm : 1 ≤ m) :
    residualPow (tiltedInterarrival b r m) m n 0 0 = tiltedRenewal b m r n := by
  rw [tiltedResidualPow_from_zero hr hn (by omega : 0 < m)]
  have hrec := tiltedRenewal_nat_rec (b := b) hr m n hn
  rw [hrec]
  apply Finset.sum_congr rfl
  intro k hk
  simp only [Nat.sub_zero, Nat.add_zero]
  ring

end Berw
-- END ResidualRenewal --

-- BEGIN ResidualBlock --

/-!
# The `m`-step residual kernel and its explicit minorant

This file derives the last-renewal formula from every initial state, then
proves the two-case minorization used in Step 2 of Lemma 4.1.
-/

namespace Berw

open scoped BigOperators

/-- Matrix powers can equally be extended on the left. -/
lemma residualPow_succ_prepend (π : ℕ → ℝ) {m i j : ℕ}
    (hi : i < m) (hj : j < m) (n : ℕ) :
    residualPow π m (n + 1) i j = ∑ k ∈ Finset.range m,
      residualTransition π i k * residualPow π m n k j := by
  classical
  induction n generalizing i j with
  | zero =>
      simp only [residualPow_zero, residualPow_succ]
      calc
        (∑ k ∈ Finset.range m, (if i = k then (1 : ℝ) else 0) *
            residualTransition π k j) = residualTransition π i j := by
          rw [Finset.sum_eq_single i]
          · simp
          · intro k hk hki
            simp [Ne.symm hki]
          · intro h
            exact (h (Finset.mem_range.mpr hi)).elim
        _ = ∑ k ∈ Finset.range m, residualTransition π i k *
            (if k = j then (1 : ℝ) else 0) := by
          symm
          rw [Finset.sum_eq_single j]
          · simp
          · intro k hk hkj
            simp [hkj]
          · intro h
            exact (h (Finset.mem_range.mpr hj)).elim
  | succ n ih =>
      calc
        residualPow π m (n + 1 + 1) i j =
            ∑ l ∈ Finset.range m, (∑ k ∈ Finset.range m,
              residualTransition π i k * residualPow π m n k l) *
                residualTransition π l j := by
          rw [residualPow_succ]
          apply Finset.sum_congr rfl
          intro l hl
          rw [ih hi (Finset.mem_range.mp hl)]
        _ = ∑ l ∈ Finset.range m, ∑ k ∈ Finset.range m,
            (residualTransition π i k * residualPow π m n k l) *
              residualTransition π l j := by
          apply Finset.sum_congr rfl
          intro l hl
          rw [Finset.sum_mul]
        _ = ∑ k ∈ Finset.range m, ∑ l ∈ Finset.range m,
            (residualTransition π i k * residualPow π m n k l) *
              residualTransition π l j := Finset.sum_comm
        _ = ∑ k ∈ Finset.range m, residualTransition π i k *
            (∑ l ∈ Finset.range m, residualPow π m n k l *
              residualTransition π l j) := by
          apply Finset.sum_congr rfl
          intro k hk
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro l hl
          ring
        _ = ∑ k ∈ Finset.range m, residualTransition π i k *
            residualPow π m (n + 1) k j := by
          apply Finset.sum_congr rfl
          intro k hk
          rw [← residualPow_succ]

/-- The first `i` steps from state `i` deterministically reach zero. -/
lemma residualPow_deterministic_prefix (π : ℕ → ℝ) {m : ℕ}
    (i n j : ℕ) (hi : i < m) (hj : j < m) :
    residualPow π m (i + n) i j = residualPow π m n 0 j := by
  induction i generalizing n with
  | zero => simp
  | succ i ih =>
      have him : i < m := by omega
      rw [show i + 1 + n = (i + n) + 1 by omega,
        residualPow_succ_prepend π (by omega) hj]
      calc
        (∑ k ∈ Finset.range m, residualTransition π (i + 1) k *
            residualPow π m (i + n) k j) = residualPow π m (i + n) i j := by
          rw [Finset.sum_eq_single i]
          · simp [residualTransition]
          · intro k hk hki
            have hne : i + 1 ≠ k + 1 := by omega
            unfold residualTransition
            rw [if_neg (by omega), if_neg hne, zero_mul]
          · intro h
            exact (h (Finset.mem_range.mpr him)).elim
        _ = residualPow π m n 0 j := ih n him

/-- Reduction of a later power to the from-zero formula after the initial
residual lifetime has elapsed. -/
lemma residualPow_of_initial_le (π : ℕ → ℝ) {m i j n : ℕ}
    (hi : i < m) (hj : j < m) (hin : i ≤ n) :
    residualPow π m n i j = residualPow π m (n - i) 0 j := by
  calc
    residualPow π m n i j = residualPow π m (i + (n - i)) i j := by congr 2 <;> omega
    _ = residualPow π m (n - i) 0 j :=
      residualPow_deterministic_prefix π i (n - i) j hi hj

/-- Exact `m`-step kernel from an arbitrary initial residual state. -/
lemma residualPow_m_of_renewal {π : ℕ → ℝ} {u : ℕ → ℝ} {m i j : ℕ}
    (hu0 : u 0 = 1)
    (hurec : ∀ n : ℕ, 1 ≤ n → u n = ∑ k ∈ Finset.range (min n m),
      π (k + 1) * u (n - k - 1))
    (hi : i < m) (hj : j < m) :
    residualPow π m m i j = ∑ k ∈ Finset.range (min (m - i) (m - j)),
      u (m - i - k - 1) * π (k + j + 1) := by
  rw [residualPow_of_initial_le π hi hj (Nat.le_of_lt hi)]
  exact residualPow_from_zero_of_renewal hu0 hurec (m - i) j (by omega) hj

/-- BERW's exact `m`-step residual kernel. -/
lemma tiltedResidualPow_m {b r : ℝ} (hr : r ≠ 0) {m i j : ℕ}
    (hi : i < m) (hj : j < m) :
    residualPow (tiltedInterarrival b r m) m m i j =
      ∑ k ∈ Finset.range (min (m - i) (m - j)),
        tiltedRenewal b m r (m - i - k - 1 : ℕ) *
          tiltedInterarrival b r m (k + j + 1) := by
  rw [residualPow_of_initial_le _ hi hj (Nat.le_of_lt hi)]
  exact tiltedResidualPow_from_zero hr (by omega) hj

end Berw
-- END ResidualBlock --

-- BEGIN ResidualMinorization --

/-!
# Explicit `m`-step Doeblin minorization

The two cases below are precisely the two cases in the manuscript's Step 2.
-/

namespace Berw

open scoped BigOperators

/-- If the initial residual state is at least `m/2`, the fresh-jump term alone
is bounded below by the interarrival lower bound `q`. -/
lemma residualPow_m_lower_of_large_initial {π : ℕ → ℝ} {u : ℕ → ℝ}
    {q : ℝ} {m i j : ℕ}
    (hu0 : u 0 = 1)
    (hurec : ∀ n : ℕ, 1 ≤ n → u n = ∑ k ∈ Finset.range (min n m),
      π (k + 1) * u (n - k - 1))
    (hq : 0 ≤ q) (hu_nonneg : ∀ n, 0 ≤ u n) (hπ_nonneg : ∀ k, 0 ≤ π k)
    (hπ_lower : ∀ k, 1 ≤ k → k ≤ m → q ≤ π k)
    (hi : i < m) (hj : j < m) (hdi : m / 2 ≤ i) (hjd : j ≤ m / 2) :
    q ≤ residualPow π m m i j := by
  rw [residualPow_m_of_renewal hu0 hurec hi hj]
  let k₀ := m - i - 1
  have hji : j ≤ i := hjd.trans (hdi.trans (Nat.le_refl i))
  have hk₀ : k₀ ∈ Finset.range (min (m - i) (m - j)) := by
    apply Finset.mem_range.mpr
    dsimp [k₀]
    omega
  have hindex : m - i - k₀ - 1 = 0 := by dsimp [k₀]; omega
  calc
    q = u 0 * q := by rw [hu0, one_mul]
    _ = u (m - i - k₀ - 1) * q := by rw [hindex]
    _ = u (m - i - k₀ - 1) * q := rfl
    _ ≤ u (m - i - k₀ - 1) * π (k₀ + j + 1) := by
      apply mul_le_mul_of_nonneg_left _ (hu_nonneg _)
      apply hπ_lower
      · dsimp [k₀]
        omega
      · dsimp [k₀]
        omega
    _ ≤ ∑ k ∈ Finset.range (min (m - i) (m - j)),
        u (m - i - k - 1) * π (k + j + 1) := by
      exact Finset.single_le_sum
        (f := fun k : ℕ ↦ u (m - i - k - 1) * π (k + j + 1))
        (fun k _hk ↦ mul_nonneg (hu_nonneg _) (hπ_nonneg _)) hk₀

/-- If `i < m/2`, all indices below `m-m/2` contribute, each at least `q²`. -/
lemma residualPow_m_lower_of_small_initial {π : ℕ → ℝ} {u : ℕ → ℝ}
    {q : ℝ} {m i j : ℕ}
    (hu0 : u 0 = 1)
    (hurec : ∀ n : ℕ, 1 ≤ n → u n = ∑ k ∈ Finset.range (min n m),
      π (k + 1) * u (n - k - 1))
    (hq : 0 ≤ q) (hu_nonneg : ∀ n, 0 ≤ u n) (hπ_nonneg : ∀ k, 0 ≤ π k)
    (hu_lower : ∀ n, 1 ≤ n → q ≤ u n)
    (hπ_lower : ∀ k, 1 ≤ k → k ≤ m → q ≤ π k)
    (hi : i < m) (hj : j < m) (hid : i < m / 2) (hjd : j ≤ m / 2) :
    ((m - m / 2 : ℕ) : ℝ) * q ^ 2 ≤ residualPow π m m i j := by
  rw [residualPow_m_of_renewal hu0 hurec hi hj]
  let d := m / 2
  have hsubset : Finset.range (m - d) ⊆ Finset.range (min (m - i) (m - j)) := by
    intro k hk
    have hkd : k < m - d := Finset.mem_range.mp hk
    apply Finset.mem_range.mpr
    dsimp [d] at hkd ⊢
    omega
  calc
    ((m - m / 2 : ℕ) : ℝ) * q ^ 2 = ((m - d : ℕ) : ℝ) * q ^ 2 := rfl
    _ = ∑ _k ∈ Finset.range (m - d), q * q := by
      simp [pow_two]
    _ ≤ ∑ k ∈ Finset.range (m - d), u (m - i - k - 1) * π (k + j + 1) := by
      apply Finset.sum_le_sum
      intro k hk
      have hkd : k < m - d := Finset.mem_range.mp hk
      have hdu : 1 ≤ m - i - k - 1 := by dsimp [d] at hkd; omega
      have hsource1 : 1 ≤ k + j + 1 := by omega
      have hsourcem : k + j + 1 ≤ m := by
        have hjd' : j ≤ d := hjd
        dsimp [d] at hkd hjd'
        omega
      exact mul_le_mul (hu_lower _ hdu) (hπ_lower _ hsource1 hsourcem) hq (hu_nonneg _)
    _ ≤ ∑ k ∈ Finset.range (min (m - i) (m - j)),
        u (m - i - k - 1) * π (k + j + 1) := by
      exact Finset.sum_le_sum_of_subset_of_nonneg hsubset
        (fun k _hk _hnot ↦ mul_nonneg (hu_nonneg _) (hπ_nonneg _))

/-- The uniform lower bound on the block kernel, with the explicit minorant
`min q ((m-m/2)q²)` on every state `j≤m/2`. -/
lemma residualPow_m_minorization {π : ℕ → ℝ} {u : ℕ → ℝ}
    {q : ℝ} {m i j : ℕ}
    (hu0 : u 0 = 1)
    (hurec : ∀ n : ℕ, 1 ≤ n → u n = ∑ k ∈ Finset.range (min n m),
      π (k + 1) * u (n - k - 1))
    (hq : 0 ≤ q) (hu_nonneg : ∀ n, 0 ≤ u n) (hπ_nonneg : ∀ k, 0 ≤ π k)
    (hu_lower : ∀ n, 1 ≤ n → q ≤ u n)
    (hπ_lower : ∀ k, 1 ≤ k → k ≤ m → q ≤ π k)
    (hi : i < m) (hj : j < m) (hjd : j ≤ m / 2) :
    min q (((m - m / 2 : ℕ) : ℝ) * q ^ 2) ≤ residualPow π m m i j := by
  by_cases hdi : m / 2 ≤ i
  · exact (min_le_left _ _).trans
      (residualPow_m_lower_of_large_initial hu0 hurec hq hu_nonneg hπ_nonneg
        hπ_lower hi hj hdi hjd)
  · have hid : i < m / 2 := by omega
    exact (min_le_right _ _).trans
      (residualPow_m_lower_of_small_initial hu0 hurec hq hu_nonneg hπ_nonneg
        hu_lower hπ_lower hi hj hid hjd)

end Berw
-- END ResidualMinorization --

-- BEGIN ResidualContraction --

/-!
# Geometric contraction of the actual BERW residual block kernel
-/

namespace Berw

open scoped BigOperators

/-- The explicit pointwise minorant on `j≤m/2`. -/
noncomputable def residualMinorant (b : ℝ) (m : ℕ) : ℝ :=
  min b (((m - m / 2 : ℕ) : ℝ) * b ^ 2)

/-- Total common mass on the minorized initial segment. -/
noncomputable def residualBlockEpsilon (b : ℝ) (m : ℕ) : ℝ :=
  ((m / 2 + 1 : ℕ) : ℝ) * residualMinorant b m

lemma residualMinorant_pos {b : ℝ} (hb : 0 < b) {m : ℕ} (hm : 2 ≤ m) :
    0 < residualMinorant b m := by
  unfold residualMinorant
  apply lt_min hb
  have hcount : (0 : ℝ) < (m - m / 2 : ℕ) := by
    have : 1 ≤ m - m / 2 := by omega
    exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one this)
  exact mul_pos hcount (sq_pos_of_pos hb)

lemma residualBlockEpsilon_pos {b : ℝ} (hb : 0 < b) {m : ℕ} (hm : 2 ≤ m) :
    0 < residualBlockEpsilon b m := by
  unfold residualBlockEpsilon
  exact mul_pos (by positivity) (residualMinorant_pos hb hm)

/-- The actual tilted `m`-step kernel has the explicit minorant. -/
lemma tiltedResidualPow_m_minorization {b r : ℝ}
    (hb : 0 < b) (hr : 0 < r) (hr1 : r ≤ 1) {m : ℕ}
    (hnorm : (∑ k ∈ Finset.range m, tiltedMass b r (k + 1)) = 1)
    {i j : ℕ} (hi : i < m) (hj : j < m) (hjd : j ≤ m / 2) :
    residualMinorant b m ≤
      residualPow (tiltedInterarrival b r m) m m i j := by
  apply residualPow_m_minorization
    (u := fun n : ℕ ↦ tiltedRenewal b m r n) (q := b)
    (by simp) (fun n hn ↦ tiltedRenewal_nat_rec (ne_of_gt hr) m n hn)
    hb.le (fun n ↦ tiltedRenewal_nonneg hb.le hr m n)
    (fun k ↦ tiltedInterarrival_nonneg hb.le hr m k)
  · intro n hn
    exact tiltedRenewal_lower_bound hb.le hr hnorm
      (fun k _hk _hkm ↦ b_le_tiltedMass hb.le hr hr1 k) n hn
  · intro k hk hkm
    simpa [tiltedInterarrival, hk, hkm] using b_le_tiltedMass hb.le hr hr1 k
  · exact hi
  · exact hj
  · exact hjd

lemma residualBlockEpsilon_le_one {b r : ℝ}
    (hb : 0 < b) (hr : 0 < r) (hr1 : r ≤ 1) {m : ℕ} (hm : 2 ≤ m)
    (hnorm : (∑ k ∈ Finset.range m, tiltedMass b r (k + 1)) = 1) :
    residualBlockEpsilon b m ≤ 1 := by
  let π := tiltedInterarrival b r m
  let P := residualPow π m m
  let d := m / 2
  let c := residualMinorant b m
  have htotal : (∑ k ∈ Finset.Icc 1 m, π k) = 1 := tiltedInterarrival_total hnorm
  have hπ : ∀ k, 0 ≤ π k := fun k ↦ tiltedInterarrival_nonneg hb.le hr m k
  have hdm : d < m := by dsimp [d]; omega
  have hbound (i : ℕ) (hi : i < m) :
      ((d + 1 : ℕ) : ℝ) * c ≤ ∑ j ∈ Finset.range (d + 1), P i j := by
    calc
      ((d + 1 : ℕ) : ℝ) * c = ∑ _j ∈ Finset.range (d + 1), c := by simp
      _ ≤ ∑ j ∈ Finset.range (d + 1), P i j := by
        apply Finset.sum_le_sum
        intro j hj
        have hjd : j ≤ m / 2 := by
          have := Finset.mem_range.mp hj
          dsimp [d] at this ⊢
          omega
        exact tiltedResidualPow_m_minorization hb hr hr1 hnorm hi (by omega) hjd
  calc
    residualBlockEpsilon b m = ((d + 1 : ℕ) : ℝ) * c := rfl
    _ ≤ ∑ j ∈ Finset.range (d + 1), P 0 j := hbound 0 (by omega)
    _ ≤ ∑ j ∈ Finset.range m, P 0 j := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · exact Finset.range_subset_range.mpr (by omega)
      · intro j hj hnot
        exact residualPow_nonneg hπ m m 0 j
    _ = 1 := residualPow_row_sum htotal m 0 (by omega)

/-- Exact geometric factor for the finite residual kernel, before any
choice of the more convenient but less explicit constants in the paper. -/
lemma tiltedResidual_block_l1 {b r : ℝ}
    (hb : 0 < b) (hr : 0 < r) (hr1 : r ≤ 1) {m : ℕ} (hm : 2 ≤ m)
    (hnorm : (∑ k ∈ Finset.range m, tiltedMass b r (k + 1)) = 1)
    (ξ : ℕ → ℝ) (hξ : (∑ i ∈ Finset.range m, ξ i) = 0) :
    residualL1 m (residualPush (residualPow (tiltedInterarrival b r m) m m) m ξ) ≤
      (1 - residualBlockEpsilon b m) * residualL1 m ξ := by
  let π := tiltedInterarrival b r m
  have htotal : (∑ k ∈ Finset.Icc 1 m, π k) = 1 := tiltedInterarrival_total hnorm
  have hπ : ∀ k, 0 ≤ π k := fun k ↦ tiltedInterarrival_nonneg hb.le hr m k
  have hc : 0 ≤ residualMinorant b m := (residualMinorant_pos hb hm).le
  apply residualPush_l1_le_of_minorization
    (P := residualPow π m m) (d := m / 2) (c := residualMinorant b m)
    (by omega) hc
  · intro i hi j hj
    exact residualPow_nonneg hπ m m i j
  · intro i hi
    exact residualPow_row_sum htotal m i hi
  · intro i hi j hjd
    exact tiltedResidualPow_m_minorization hb hr hr1 hnorm hi (by omega) hjd
  · exact hξ

lemma one_sub_residualBlockEpsilon_nonneg {b r : ℝ}
    (hb : 0 < b) (hr : 0 < r) (hr1 : r ≤ 1) {m : ℕ} (hm : 2 ≤ m)
    (hnorm : (∑ k ∈ Finset.range m, tiltedMass b r (k + 1)) = 1) :
    0 ≤ 1 - residualBlockEpsilon b m :=
  sub_nonneg.mpr (residualBlockEpsilon_le_one hb hr hr1 hm hnorm)

end Berw
-- END ResidualContraction --

-- BEGIN ResidualGeometric --

/-!
# Geometric convergence along residual-chain blocks
-/

namespace Berw

open scoped BigOperators

/-- Chapman–Kolmogorov for the finite residual powers. -/
lemma residualPow_add (π : ℕ → ℝ) (m a b i j : ℕ) (hj : j < m) :
    residualPow π m (a + b) i j = ∑ k ∈ Finset.range m,
      residualPow π m a i k * residualPow π m b k j := by
  classical
  induction b generalizing i j with
  | zero =>
      simp only [Nat.add_zero, residualPow_zero]
      symm
      rw [Finset.sum_eq_single j]
      · simp
      · intro k hk hkj
        simp [hkj]
      · intro h
        exact (h (Finset.mem_range.mpr hj)).elim
  | succ b ih =>
      rw [show a + (b + 1) = (a + b) + 1 by omega, residualPow_succ]
      calc
        (∑ k ∈ Finset.range m, residualPow π m (a + b) i k *
            residualTransition π k j) =
            ∑ k ∈ Finset.range m, (∑ l ∈ Finset.range m,
              residualPow π m a i l * residualPow π m b l k) *
                residualTransition π k j := by
          apply Finset.sum_congr rfl
          intro k hk
          rw [ih i k (Finset.mem_range.mp hk)]
        _ = ∑ k ∈ Finset.range m, ∑ l ∈ Finset.range m,
            (residualPow π m a i l * residualPow π m b l k) *
              residualTransition π k j := by
          apply Finset.sum_congr rfl
          intro k hk
          rw [Finset.sum_mul]
        _ = ∑ l ∈ Finset.range m, ∑ k ∈ Finset.range m,
            (residualPow π m a i l * residualPow π m b l k) *
              residualTransition π k j := Finset.sum_comm
        _ = ∑ l ∈ Finset.range m, residualPow π m a i l *
            (∑ k ∈ Finset.range m, residualPow π m b l k *
              residualTransition π k j) := by
          apply Finset.sum_congr rfl
          intro l hl
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro k hk
          ring
        _ = ∑ l ∈ Finset.range m, residualPow π m a i l *
            residualPow π m (b + 1) l j := by
          apply Finset.sum_congr rfl
          intro l hl
          congr 1

/-- Difference between the law started at zero and the stationary law. -/
noncomputable def residualError (π : ℕ → ℝ) (m n i : ℕ) : ℝ :=
  residualPow π m n 0 i - residualStationary π m i

lemma residualError_sum {π : ℕ → ℝ} {m : ℕ}
    (htotal : (∑ k ∈ Finset.Icc 1 m, π k) = 1)
    (hM : residualMean π m ≠ 0) (hm : 0 < m) (n : ℕ) :
    (∑ i ∈ Finset.range m, residualError π m n i) = 0 := by
  unfold residualError
  rw [Finset.sum_sub_distrib, residualPow_row_sum htotal n 0 hm,
    residualStationary_sum π m hM, sub_self]

lemma residualError_block {π : ℕ → ℝ} {m : ℕ}
    (hbalance : ∀ j < m, (∑ i ∈ Finset.range m,
      residualStationary π m i * residualTransition π i j) =
        residualStationary π m j)
    (q j : ℕ) (hj : j < m) :
    residualPush (residualPow π m m) m (residualError π m (q * m)) j =
      residualError π m ((q + 1) * m) j := by
  unfold residualPush residualError
  simp_rw [sub_mul]
  rw [Finset.sum_sub_distrib]
  calc
    (∑ i ∈ Finset.range m, residualPow π m (q * m) 0 i * residualPow π m m i j) -
        ∑ i ∈ Finset.range m, residualStationary π m i * residualPow π m m i j =
        residualPow π m (q * m + m) 0 j - residualStationary π m j := by
      rw [← residualPow_add π m (q * m) m 0 j hj, residualPow_stationary hbalance m j hj]
    _ = residualPow π m ((q + 1) * m) 0 j - residualStationary π m j := by
      congr 2
      ring

lemma residualError_l1_zero_le_two {π : ℕ → ℝ} {m : ℕ}
    (htotal : (∑ k ∈ Finset.Icc 1 m, π k) = 1)
    (hM : residualMean π m ≠ 0) (hm : 0 < m)
    (hπ : ∀ k, 0 ≤ π k)
    (hρ : ∀ j, 0 ≤ residualStationary π m j) :
    residualL1 m (residualError π m 0) ≤ 2 := by
  unfold residualL1 residualError
  calc
    (∑ i ∈ Finset.range m, |residualPow π m 0 0 i - residualStationary π m i|) ≤
        ∑ i ∈ Finset.range m,
          (|residualPow π m 0 0 i| + |residualStationary π m i|) := by
      apply Finset.sum_le_sum
      intro i hi
      exact abs_sub _ _
    _ = (∑ i ∈ Finset.range m, residualPow π m 0 0 i) +
        ∑ i ∈ Finset.range m, residualStationary π m i := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i hi
      rw [abs_of_nonneg (residualPow_nonneg hπ m 0 0 i), abs_of_nonneg (hρ i)]
    _ = 2 := by
      rw [residualPow_row_sum htotal 0 0 hm, residualStationary_sum π m hM]
      norm_num

/-- Uniform-in-`m` geometric contraction of the stationary error at every
whole block time `q*m`.  All constants and the factor are explicit. -/
lemma tiltedResidual_error_geometric {b r : ℝ}
    (hb : 0 < b) (hr : 0 < r) (hr1 : r ≤ 1) {m : ℕ} (hm : 2 ≤ m)
    (hnorm : (∑ k ∈ Finset.range m, tiltedMass b r (k + 1)) = 1)
    (q : ℕ) :
    residualL1 m (residualError (tiltedInterarrival b r m) m (q * m)) ≤
      2 * (1 - residualBlockEpsilon b m) ^ q := by
  let π := tiltedInterarrival b r m
  let a := 1 - residualBlockEpsilon b m
  have htotal : (∑ k ∈ Finset.Icc 1 m, π k) = 1 := tiltedInterarrival_total hnorm
  have hMpos : 0 < residualMean π m := tiltedResidualMean_pos hb hr (by omega)
  have hM : residualMean π m ≠ 0 := ne_of_gt hMpos
  have hbalance : ∀ j < m, (∑ i ∈ Finset.range m,
      residualStationary π m i * residualTransition π i j) =
        residualStationary π m j :=
    fun j hj ↦ residualStationary_balance hj htotal hM
  have hπ : ∀ k, 0 ≤ π k := fun k ↦ tiltedInterarrival_nonneg hb.le hr m k
  have hρ : ∀ j, 0 ≤ residualStationary π m j :=
    fun j ↦ tiltedResidualStationary_nonneg hb hr hm j
  have ha : 0 ≤ a := one_sub_residualBlockEpsilon_nonneg hb hr hr1 hm hnorm
  induction q with
  | zero =>
      simpa using residualError_l1_zero_le_two htotal hM (by omega) hπ hρ
  | succ q ih =>
      have hpush : residualL1 m (residualError π m ((q + 1) * m)) =
          residualL1 m (residualPush (residualPow π m m) m (residualError π m (q * m))) := by
        unfold residualL1
        apply Finset.sum_congr rfl
        intro j hj
        rw [residualError_block hbalance q j (Finset.mem_range.mp hj)]
      calc
        residualL1 m (residualError π m ((q + 1) * m)) =
            residualL1 m (residualPush (residualPow π m m) m (residualError π m (q * m))) := hpush
        _ ≤ a * residualL1 m (residualError π m (q * m)) :=
          tiltedResidual_block_l1 hb hr hr1 hm hnorm _ (residualError_sum htotal hM (by omega) (q * m))
        _ ≤ a * (2 * a ^ q) := mul_le_mul_of_nonneg_left ih ha
        _ = 2 * a ^ (q + 1) := by ring

lemma residualStationary_zero {π : ℕ → ℝ} {m : ℕ}
    (htotal : (∑ k ∈ Finset.Icc 1 m, π k) = 1) :
    residualStationary π m 0 = (residualMean π m)⁻¹ := by
  unfold residualStationary
  rw [residualTail_zero htotal]
  simp

/-- In particular, the return law at zero converges geometrically to
`1/(m*μ_m)` along whole blocks. -/
lemma tiltedResidual_return_geometric {b r : ℝ}
    (hb : 0 < b) (hr : 0 < r) (hr1 : r ≤ 1) {m : ℕ} (hm : 2 ≤ m)
    (hnorm : (∑ k ∈ Finset.range m, tiltedMass b r (k + 1)) = 1)
    (q : ℕ) :
    |residualPow (tiltedInterarrival b r m) m (q * m) 0 0 -
        (residualMean (tiltedInterarrival b r m) m)⁻¹| ≤
      2 * (1 - residualBlockEpsilon b m) ^ q := by
  let π := tiltedInterarrival b r m
  have htotal : (∑ k ∈ Finset.Icc 1 m, π k) = 1 := tiltedInterarrival_total hnorm
  have hsingle : |residualError π m (q * m) 0| ≤ residualL1 m (residualError π m (q * m)) := by
    unfold residualL1
    exact Finset.single_le_sum
      (f := fun i : ℕ ↦ |residualError π m (q * m) i|)
      (fun i _hi ↦ abs_nonneg _) (Finset.mem_range.mpr (by omega))
  have hbound := (hsingle.trans (tiltedResidual_error_geometric hb hr hr1 hm hnorm q))
  simpa [residualError, residualStationary_zero htotal] using hbound

end Berw
-- END ResidualGeometric --

-- BEGIN ResidualUniform --

/-!
# A window-uniform geometric factor

For the manuscript scaling `b=p/m`, the exact minorant simplifies and gives
`ε_m ≥ p²/4`.  Thus the rate is independent of `m`.
-/

namespace Berw

open scoped BigOperators

lemma residualMinorant_div_eq {p : ℝ} (hp : 0 < p) (hp1 : p ≤ 1)
    {m : ℕ} (hm : 2 ≤ m) :
    residualMinorant (p / m) m = ((m - m / 2 : ℕ) : ℝ) * (p / m) ^ 2 := by
  have hmpos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hN : ((m - m / 2 : ℕ) : ℝ) ≤ (m : ℝ) := by
    exact_mod_cast Nat.sub_le m (m / 2)
  have hN0 : (0 : ℝ) ≤ (m - m / 2 : ℕ) := by positivity
  have hdiv0 : 0 ≤ p / (m : ℝ) := (div_pos hp hmpos).le
  have hshift : ((m - m / 2 : ℕ) : ℝ) * (p / m) ≤ 1 := by
    calc
      ((m - m / 2 : ℕ) : ℝ) * (p / m) ≤ (m : ℝ) * (p / m) :=
        mul_le_mul_of_nonneg_right hN hdiv0
      _ = p := by field_simp
      _ ≤ 1 := hp1
  unfold residualMinorant
  apply min_eq_right
  calc
    ((m - m / 2 : ℕ) : ℝ) * (p / m) ^ 2 =
        (p / m) * (((m - m / 2 : ℕ) : ℝ) * (p / m)) := by ring
    _ ≤ (p / m) * 1 := mul_le_mul_of_nonneg_left hshift hdiv0
    _ = p / m := mul_one _

lemma div_two_sq_le_residualBlockEpsilon {p : ℝ}
    (hp : 0 < p) (hp1 : p ≤ 1) {m : ℕ} (hm : 2 ≤ m) :
    p ^ 2 / 4 ≤ residualBlockEpsilon (p / m) m := by
  have hmpos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  let A : ℝ := (m / 2 + 1 : ℕ)
  let N : ℝ := (m - m / 2 : ℕ)
  have hA : (m : ℝ) ≤ 2 * A := by
    have h : m ≤ 2 * (m / 2 + 1) := by omega
    dsimp [A]
    exact_mod_cast h
  have hN : (m : ℝ) ≤ 2 * N := by
    have h : m ≤ 2 * (m - m / 2) := by omega
    dsimp [N]
    exact_mod_cast h
  have hA0 : (0 : ℝ) ≤ 2 * A := by positivity
  have hmul : (m : ℝ) * m ≤ (2 * A) * (2 * N) :=
    mul_le_mul hA hN hmpos.le hA0
  have hprod : (m : ℝ) ^ 2 / 4 ≤ A * N := by nlinarith
  calc
    p ^ 2 / 4 = ((m : ℝ) ^ 2 / 4) * (p / m) ^ 2 := by
      field_simp
    _ ≤ (A * N) * (p / m) ^ 2 :=
      mul_le_mul_of_nonneg_right hprod (sq_nonneg _)
    _ = residualBlockEpsilon (p / m) m := by
      unfold residualBlockEpsilon
      rw [residualMinorant_div_eq hp hp1 hm]
      dsimp [A, N]
      ring

lemma one_sub_residualBlockEpsilon_le {p r : ℝ}
    (hp : 0 < p) (hp1 : p ≤ 1) (hr : 0 < r) (hr1 : r ≤ 1)
    {m : ℕ} (hm : 2 ≤ m)
    (hnorm : (∑ k ∈ Finset.range m, tiltedMass (p / m) r (k + 1)) = 1) :
    1 - residualBlockEpsilon (p / m) m ≤ 1 - p ^ 2 / 4 := by
  have he := div_two_sq_le_residualBlockEpsilon hp hp1 hm
  linarith

/-- Fully explicit geometric stationary-error estimate, uniform in the window
length.  Here `b=p/m`, exactly the scaling in R7. -/
lemma tiltedResidual_error_uniform_geometric {p r : ℝ}
    (hp : 0 < p) (hp1 : p ≤ 1) (hr : 0 < r) (hr1 : r ≤ 1)
    {m : ℕ} (hm : 2 ≤ m)
    (hnorm : (∑ k ∈ Finset.range m, tiltedMass (p / m) r (k + 1)) = 1)
    (q : ℕ) :
    residualL1 m (residualError (tiltedInterarrival (p / m) r m) m (q * m)) ≤
      2 * (1 - p ^ 2 / 4) ^ q := by
  have hb : 0 < p / (m : ℝ) := div_pos hp (by exact_mod_cast (by omega : 0 < m))
  have hbase := tiltedResidual_error_geometric hb hr hr1 hm hnorm q
  have ha : 0 ≤ 1 - residualBlockEpsilon (p / m) m :=
    one_sub_residualBlockEpsilon_nonneg hb hr hr1 hm hnorm
  have hale : 1 - residualBlockEpsilon (p / m) m ≤ 1 - p ^ 2 / 4 :=
    one_sub_residualBlockEpsilon_le hp hp1 hr hr1 hm hnorm
  calc
    residualL1 m (residualError (tiltedInterarrival (p / m) r m) m (q * m)) ≤
        2 * (1 - residualBlockEpsilon (p / m) m) ^ q := hbase
    _ ≤ 2 * (1 - p ^ 2 / 4) ^ q := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num : (0 : ℝ) ≤ 2)
      exact pow_le_pow_left₀ ha hale q

/-- Return probabilities at whole block times, with the stationary value
written exactly as `1/(m*μ_m)` and a rate depending only on `p`. -/
lemma tiltedRenewal_uniform_geometric {p r : ℝ}
    (hp : 0 < p) (hp1 : p ≤ 1) (hr : 0 < r) (hr1 : r ≤ 1)
    {m : ℕ} (hm : 2 ≤ m)
    (hnorm : (∑ k ∈ Finset.range m, tiltedMass (p / m) r (k + 1)) = 1)
    {q : ℕ} (hq : 1 ≤ q) :
    |tiltedRenewal (p / m) m r (q * m : ℕ) -
        (((m : ℝ) * residualMu (tiltedInterarrival (p / m) r m) m)⁻¹)| ≤
      2 * (1 - p ^ 2 / 4) ^ q := by
  have hb : 0 < p / (m : ℝ) := div_pos hp (by exact_mod_cast (by omega : 0 < m))
  have hret := tiltedResidual_return_geometric hb hr hr1 hm hnorm q
  have htime : 1 ≤ q * m := by exact Nat.mul_pos (by omega) (by omega)
  rw [← tiltedResidualPow_return_zero (b := p / m) (r := r) (ne_of_gt hr)
    htime (by omega)]
  have hmean : residualMean (tiltedInterarrival (p / m) r m) m =
      (m : ℝ) * residualMu (tiltedInterarrival (p / m) r m) m :=
    residualMean_eq_m_mul_mu (by omega)
  rw [← hmean]
  apply hret.trans
  apply mul_le_mul_of_nonneg_left _ (by norm_num : (0 : ℝ) ≤ 2)
  have ha : 0 ≤ 1 - residualBlockEpsilon (p / m) m :=
    one_sub_residualBlockEpsilon_nonneg hb hr hr1 hm hnorm
  exact pow_le_pow_left₀ ha
    (one_sub_residualBlockEpsilon_le hp hp1 hr hr1 hm hnorm) q

end Berw
-- END ResidualUniform --

-- BEGIN ResidualAllTimes --

/-!
# All-times geometric mixing for the residual chain
-/

namespace Berw

open scoped BigOperators

/-- Evolution of the stationary error by any residual-kernel power. -/
lemma residualError_compose {π : ℕ → ℝ} {m : ℕ}
    (hbalance : ∀ j < m, (∑ i ∈ Finset.range m,
      residualStationary π m i * residualTransition π i j) =
        residualStationary π m j)
    (n s j : ℕ) (hj : j < m) :
    residualPush (residualPow π m s) m (residualError π m n) j =
      residualError π m (n + s) j := by
  unfold residualPush residualError
  simp_rw [sub_mul]
  rw [Finset.sum_sub_distrib]
  calc
    (∑ i ∈ Finset.range m, residualPow π m n 0 i * residualPow π m s i j) -
        ∑ i ∈ Finset.range m, residualStationary π m i * residualPow π m s i j =
        residualPow π m (n + s) 0 j - residualStationary π m j := by
      rw [← residualPow_add π m n s 0 j hj, residualPow_stationary hbalance s j hj]

lemma residualPush_l1_le {π : ℕ → ℝ} {m : ℕ} {s : ℕ}
    (hπ : ∀ k, 0 ≤ π k)
    (htotal : (∑ k ∈ Finset.Icc 1 m, π k) = 1)
    (ξ : ℕ → ℝ) :
    residualL1 m (residualPush (residualPow π m s) m ξ) ≤ residualL1 m ξ := by
  unfold residualL1
  calc
    (∑ j ∈ Finset.range m, |residualPush (residualPow π m s) m ξ j|) ≤
        ∑ j ∈ Finset.range m, ∑ i ∈ Finset.range m,
          |ξ i| * residualPow π m s i j := by
      apply Finset.sum_le_sum
      intro j hj
      calc
        |residualPush (residualPow π m s) m ξ j| ≤
            ∑ i ∈ Finset.range m, |ξ i * residualPow π m s i j| :=
          Finset.abs_sum_le_sum_abs _ _
        _ = ∑ i ∈ Finset.range m, |ξ i| * residualPow π m s i j := by
          apply Finset.sum_congr rfl
          intro i hi
          rw [abs_mul, abs_of_nonneg (residualPow_nonneg hπ m s i j)]
    _ = ∑ i ∈ Finset.range m, ∑ j ∈ Finset.range m,
        |ξ i| * residualPow π m s i j := Finset.sum_comm
    _ = ∑ i ∈ Finset.range m, |ξ i| *
        (∑ j ∈ Finset.range m, residualPow π m s i j) := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [Finset.mul_sum]
    _ = ∑ i ∈ Finset.range m, |ξ i| := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [residualPow_row_sum htotal s i (Finset.mem_range.mp hi), mul_one]

/-- The geometric stationary-error estimate holds at every time, not just at
whole block times. -/
lemma tiltedResidual_error_all_times {p r : ℝ}
    (hp : 0 < p) (hp1 : p ≤ 1) (hr : 0 < r) (hr1 : r ≤ 1)
    {m : ℕ} (hm : 2 ≤ m)
    (hnorm : (∑ k ∈ Finset.range m, tiltedMass (p / m) r (k + 1)) = 1)
    (n : ℕ) :
    residualL1 m (residualError (tiltedInterarrival (p / m) r m) m n) ≤
      2 * (1 - p ^ 2 / 4) ^ (n / m) := by
  let π := tiltedInterarrival (p / m) r m
  have htotal : (∑ k ∈ Finset.Icc 1 m, π k) = 1 := tiltedInterarrival_total hnorm
  have hM : residualMean π m ≠ 0 := ne_of_gt (tiltedResidualMean_pos
    (div_pos hp (by exact_mod_cast (by omega : 0 < m))) hr (by omega))
  have hbalance : ∀ j < m, (∑ i ∈ Finset.range m,
      residualStationary π m i * residualTransition π i j) =
        residualStationary π m j :=
    fun j hj ↦ residualStationary_balance hj htotal hM
  have hπ : ∀ k, 0 ≤ π k := fun k ↦ tiltedInterarrival_nonneg
    (div_pos hp (by exact_mod_cast (by omega : 0 < m))).le hr m k
  have hdecomp : (n / m) * m + n % m = n := by
    rw [Nat.mul_comm (n / m) m]
    exact Nat.div_add_mod n m
  have hpush : residualL1 m (residualError π m n) =
      residualL1 m (residualPush (residualPow π m (n % m)) m
        (residualError π m ((n / m) * m))) := by
    unfold residualL1
    apply Finset.sum_congr rfl
    intro j hj
    rw [residualError_compose hbalance ((n / m) * m) (n % m) j
      (Finset.mem_range.mp hj), hdecomp]
  calc
    residualL1 m (residualError π m n) =
        residualL1 m (residualPush (residualPow π m (n % m)) m
          (residualError π m ((n / m) * m))) := hpush
    _ ≤ residualL1 m (residualError π m ((n / m) * m)) :=
      residualPush_l1_le hπ htotal _
    _ ≤ 2 * (1 - p ^ 2 / 4) ^ (n / m) :=
      tiltedResidual_error_uniform_geometric hp hp1 hr hr1 hm hnorm (n / m)

/-- Exact all-times renewal mixing with rate depending only on `p`. -/
lemma tiltedRenewal_mixing_all_times {p r : ℝ}
    (hp : 0 < p) (hp1 : p ≤ 1) (hr : 0 < r) (hr1 : r ≤ 1)
    {m : ℕ} (hm : 2 ≤ m)
    (hnorm : (∑ k ∈ Finset.range m, tiltedMass (p / m) r (k + 1)) = 1)
    {n : ℕ} (hn : 1 ≤ n) :
    |tiltedRenewal (p / m) m r n -
        (((m : ℝ) * residualMu (tiltedInterarrival (p / m) r m) m)⁻¹)| ≤
      2 * (1 - p ^ 2 / 4) ^ (n / m) := by
  let π := tiltedInterarrival (p / m) r m
  have htotal : (∑ k ∈ Finset.Icc 1 m, π k) = 1 := tiltedInterarrival_total hnorm
  have hsingle : |residualError π m n 0| ≤ residualL1 m (residualError π m n) := by
    unfold residualL1
    exact Finset.single_le_sum
      (f := fun i : ℕ ↦ |residualError π m n i|)
      (fun i _hi ↦ abs_nonneg _) (Finset.mem_range.mpr (by omega))
  have hbound := hsingle.trans (tiltedResidual_error_all_times hp hp1 hr hr1 hm hnorm n)
  have hmean : residualMean π m = (m : ℝ) * residualMu π m :=
    residualMean_eq_m_mul_mu (by omega)
  rw [← hmean]
  rw [← tiltedResidualPow_return_zero (b := p / m) (r := r) (ne_of_gt hr) hn (by omega)]
  simpa [residualError, residualStationary_zero htotal] using hbound

end Berw
-- END ResidualAllTimes --

-- BEGIN ResidualOneMoreBlock --

/-!
# The extra block in equation `eq:mix`

The Step 1 upper bound supplies an explicit small amplitude for the last
`m`-step block, while the preceding blocks supply geometric mixing.
-/

namespace Berw

open scoped BigOperators

/-- Explicit amplitude from the integrated Step 1 exponential upper bound. -/
noncomputable def residualRenewalAmplitude (b r : ℝ) (m : ℕ) : ℝ :=
  tiltedMass b r m * Real.exp (tiltedMass b r m * m)

lemma tiltedResidualPow_m_apply_zero {b r : ℝ} (hr : r ≠ 0)
    {m i : ℕ} (hm : 1 ≤ m) (hi : i < m) :
    residualPow (tiltedInterarrival b r m) m m i 0 =
      tiltedRenewal b m r (m - i : ℕ) := by
  rw [residualPow_of_initial_le _ hi (by omega) (Nat.le_of_lt hi)]
  exact tiltedResidualPow_return_zero hr (by omega) hm

lemma tiltedResidualPow_m_apply_zero_le {b r : ℝ}
    (hb : 0 < b) (hr : 0 < r) (hr1 : r ≤ 1) {m : ℕ} (hm : 2 ≤ m)
    (hnorm : (∑ k ∈ Finset.range m, tiltedMass b r (k + 1)) = 1)
    {i : ℕ} (hi : i < m) :
    residualPow (tiltedInterarrival b r m) m m i 0 ≤ residualRenewalAmplitude b r m := by
  rw [tiltedResidualPow_m_apply_zero (ne_of_gt hr) (by omega) hi]
  unfold residualRenewalAmplitude
  exact tiltedRenewal_exp_upper_bound hb.le hr (tiltedMass_nonneg hb.le hr _) hnorm
    (fun k _hk hkm ↦ tiltedMass_le_last hb.le hr hr1 hkm) (m - i) (by omega)

lemma abs_tiltedResidualPush_m_zero_le {b r : ℝ}
    (hb : 0 < b) (hr : 0 < r) (hr1 : r ≤ 1) {m : ℕ} (hm : 2 ≤ m)
    (hnorm : (∑ k ∈ Finset.range m, tiltedMass b r (k + 1)) = 1)
    (ξ : ℕ → ℝ) :
    |residualPush (residualPow (tiltedInterarrival b r m) m m) m ξ 0| ≤
      residualRenewalAmplitude b r m * residualL1 m ξ := by
  let π := tiltedInterarrival b r m
  have hπ : ∀ k, 0 ≤ π k := fun k ↦ tiltedInterarrival_nonneg hb.le hr m k
  calc
    |residualPush (residualPow π m m) m ξ 0| ≤
        ∑ i ∈ Finset.range m, |ξ i * residualPow π m m i 0| :=
      Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i ∈ Finset.range m, |ξ i| * residualPow π m m i 0 := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [abs_mul, abs_of_nonneg (residualPow_nonneg hπ m m i 0)]
    _ ≤ ∑ i ∈ Finset.range m, |ξ i| * residualRenewalAmplitude b r m := by
      apply Finset.sum_le_sum
      intro i hi
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      exact tiltedResidualPow_m_apply_zero_le hb hr hr1 hm hnorm (Finset.mem_range.mp hi)
    _ = residualRenewalAmplitude b r m * residualL1 m ξ := by
      unfold residualL1
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      ring

/-- Full one-more-block renewal mixing, with no unproved approximation or
contraction hypothesis.  The geometric exponent is `(n-m)/m` for `n≥m`. -/
lemma tiltedRenewal_mixing_one_more_block {p r : ℝ}
    (hp : 0 < p) (hp1 : p ≤ 1) (hr : 0 < r) (hr1 : r ≤ 1)
    {m : ℕ} (hm : 2 ≤ m)
    (hnorm : (∑ k ∈ Finset.range m, tiltedMass (p / m) r (k + 1)) = 1)
    {n : ℕ} (hnm : m ≤ n) :
    |tiltedRenewal (p / m) m r n -
        (((m : ℝ) * residualMu (tiltedInterarrival (p / m) r m) m)⁻¹)| ≤
      2 * residualRenewalAmplitude (p / m) r m *
        (1 - p ^ 2 / 4) ^ ((n - m) / m) := by
  let π := tiltedInterarrival (p / m) r m
  have hb : 0 < p / (m : ℝ) := div_pos hp (by exact_mod_cast (by omega : 0 < m))
  have htotal : (∑ k ∈ Finset.Icc 1 m, π k) = 1 := tiltedInterarrival_total hnorm
  have hM : residualMean π m ≠ 0 := ne_of_gt (tiltedResidualMean_pos hb hr (by omega))
  have hbalance : ∀ j < m, (∑ i ∈ Finset.range m,
      residualStationary π m i * residualTransition π i j) =
        residualStationary π m j :=
    fun j hj ↦ residualStationary_balance hj htotal hM
  have hdecomp : n - m + m = n := Nat.sub_add_cancel hnm
  have herr : residualError π m n 0 =
      residualPush (residualPow π m m) m (residualError π m (n - m)) 0 := by
    calc
      residualError π m n 0 = residualError π m (n - m + m) 0 := by rw [hdecomp]
      _ = residualPush (residualPow π m m) m (residualError π m (n - m)) 0 :=
        (residualError_compose hbalance (n - m) m 0 (by omega)).symm
  have hmean : residualMean π m = (m : ℝ) * residualMu π m :=
    residualMean_eq_m_mul_mu (by omega)
  have hu : tiltedRenewal (p / m) m r n -
      (((m : ℝ) * residualMu (tiltedInterarrival (p / m) r m) m)⁻¹) =
        residualError π m n 0 := by
    rw [← tiltedResidualPow_return_zero (b := p / m) (r := r) (ne_of_gt hr)
      (by omega : 1 ≤ n) (by omega)]
    unfold residualError
    rw [residualStationary_zero htotal, ← hmean]
  have hl1 := tiltedResidual_error_all_times hp hp1 hr hr1 hm hnorm (n - m)
  have hK : 0 ≤ residualRenewalAmplitude (p / m) r m := by
    unfold residualRenewalAmplitude
    exact mul_nonneg (tiltedMass_nonneg hb.le hr _) (Real.exp_pos _).le
  rw [hu, herr]
  calc
    |residualPush (residualPow π m m) m (residualError π m (n - m)) 0| ≤
        residualRenewalAmplitude (p / m) r m * residualL1 m (residualError π m (n - m)) :=
      abs_tiltedResidualPush_m_zero_le hb hr hr1 hm hnorm _
    _ ≤ residualRenewalAmplitude (p / m) r m *
        (2 * (1 - p ^ 2 / 4) ^ ((n - m) / m)) :=
      mul_le_mul_of_nonneg_left hl1 hK
    _ = 2 * residualRenewalAmplitude (p / m) r m *
        (1 - p ^ 2 / 4) ^ ((n - m) / m) := by ring

end Berw
-- END ResidualOneMoreBlock --

-- BEGIN ResidualAmplitude --

/-!
# Uniform amplitude from the tilt-root equation alone

The second half of the defining exponential sum bounds `exp (lambda/2)`.
This replaces the abstract Step 1 amplitude by an explicit `C/(p*m)` bound.
-/

namespace Berw

open scoped BigOperators

lemma exp_half_le_of_tilt_root {p lam : ℝ} (hp : 0 < p)
    {m : ℕ} (hm : 2 ≤ m) (hlam : 0 < lam)
    (hroot : tiltSum (p / m) m lam = 1) :
    Real.exp (lam / 2) ≤ 2 / p := by
  have hmpos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hb : 0 < p / (m : ℝ) := div_pos hp hmpos
  let s := Finset.Icc (m / 2 + 1) m
  have hs : s ⊆ Finset.Icc 1 m := by
    intro k hk
    have hk' := Finset.mem_Icc.mp hk
    exact Finset.mem_Icc.mpr ⟨by omega, hk'.2⟩
  have hcard : s.card = m - m / 2 := by
    change (Finset.Icc (m / 2 + 1) m).card = m - m / 2
    rw [Nat.card_Icc]
    omega
  have hsum : ((m - m / 2 : ℕ) : ℝ) * Real.exp (lam / 2) ≤
      ∑ k ∈ Finset.Icc 1 m, Real.exp (lam * ((k : ℝ) / m)) := by
    calc
      ((m - m / 2 : ℕ) : ℝ) * Real.exp (lam / 2) =
          ∑ _k ∈ s, Real.exp (lam / 2) := by
        rw [Finset.sum_const, hcard, nsmul_eq_mul]
      _ ≤ ∑ k ∈ s, Real.exp (lam * ((k : ℝ) / m)) := by
        apply Finset.sum_le_sum
        intro k hk
        apply Real.exp_le_exp.mpr
        have hk' := Finset.mem_Icc.mp hk
        have hnat : m ≤ 2 * k := by omega
        have hnatR : (m : ℝ) ≤ 2 * k := by exact_mod_cast hnat
        have hkr : (1 : ℝ) / 2 ≤ (k : ℝ) / m := by
          apply (le_div_iff₀ hmpos).mpr
          nlinarith
        calc
          lam / 2 = lam * ((1 : ℝ) / 2) := by ring
          _ ≤ lam * ((k : ℝ) / m) := mul_le_mul_of_nonneg_left hkr hlam.le
      _ ≤ ∑ k ∈ Finset.Icc 1 m, Real.exp (lam * ((k : ℝ) / m)) := by
        exact Finset.sum_le_sum_of_subset_of_nonneg hs
          (fun k _hk _hnot ↦ (Real.exp_pos _).le)
  have hN : (m : ℝ) / 2 ≤ ((m - m / 2 : ℕ) : ℝ) := by
    have hnat : m ≤ 2 * (m - m / 2) := by omega
    have hnatR : (m : ℝ) ≤ 2 * (m - m / 2 : ℕ) := by exact_mod_cast hnat
    linarith
  have hbN : p / 2 ≤ (p / m) * ((m - m / 2 : ℕ) : ℝ) := by
    calc
      p / 2 = (p / m) * ((m : ℝ) / 2) := by field_simp
      _ ≤ (p / m) * ((m - m / 2 : ℕ) : ℝ) :=
        mul_le_mul_of_nonneg_left hN hb.le
  have hcoef : (p / 2) * Real.exp (lam / 2) ≤ 1 := by
    calc
      (p / 2) * Real.exp (lam / 2) ≤
          ((p / m) * ((m - m / 2 : ℕ) : ℝ)) * Real.exp (lam / 2) :=
        mul_le_mul_of_nonneg_right hbN (Real.exp_pos _).le
      _ = (p / m) * (((m - m / 2 : ℕ) : ℝ) * Real.exp (lam / 2)) := by ring
      _ ≤ (p / m) * ∑ k ∈ Finset.Icc 1 m, Real.exp (lam * ((k : ℝ) / m)) :=
        mul_le_mul_of_nonneg_left hsum hb.le
      _ = 1 := hroot
  apply (le_div_iff₀ hp).mpr
  nlinarith

lemma tiltedMass_last_le_of_tilt_root {p lam : ℝ} (hp : 0 < p)
    {m : ℕ} (hm : 2 ≤ m) (hlam : 0 < lam)
    (hroot : tiltSum (p / m) m lam = 1) :
    tiltedMass (p / m) (Real.exp (-lam / m)) m ≤ 4 / (p * m) := by
  have hmpos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hb : 0 < p / (m : ℝ) := div_pos hp hmpos
  have hexp_half := exp_half_le_of_tilt_root hp hm hlam hroot
  have hexp : Real.exp lam ≤ (2 / p) ^ 2 := by
    calc
      Real.exp lam = Real.exp (lam / 2 + lam / 2) := by congr 1; ring
      _ = Real.exp (lam / 2) ^ 2 := by rw [Real.exp_add]; ring
      _ ≤ (2 / p) ^ 2 := pow_le_pow_left₀ (Real.exp_pos _).le hexp_half 2
  rw [tiltedMass_exp_neg]
  have harg : lam * (m : ℝ) / m = lam := by field_simp
  rw [harg]
  calc
    (p / m) * Real.exp lam ≤ (p / m) * (2 / p) ^ 2 :=
      mul_le_mul_of_nonneg_left hexp hb.le
    _ = 4 / (p * m) := by field_simp; ring

/-- The amplitude in `eq:mix` is at most an explicit constant over `m`. -/
lemma residualRenewalAmplitude_le_of_tilt_root {p lam : ℝ} (hp : 0 < p)
    {m : ℕ} (hm : 2 ≤ m) (hlam : 0 < lam)
    (hroot : tiltSum (p / m) m lam = 1) :
    residualRenewalAmplitude (p / m) (Real.exp (-lam / m)) m ≤
      (4 / (p * m)) * Real.exp (4 / p) := by
  have hmpos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hb : 0 < p / (m : ℝ) := div_pos hp hmpos
  let r := Real.exp (-lam / m)
  let C := tiltedMass (p / m) r m
  have hC : 0 ≤ C := tiltedMass_nonneg hb.le (Real.exp_pos _) _
  have hCle : C ≤ 4 / (p * m) := tiltedMass_last_le_of_tilt_root hp hm hlam hroot
  have hCm : C * m ≤ 4 / p := by
    have hmR : (0 : ℝ) ≤ m := hmpos.le
    calc
      C * m ≤ (4 / (p * m)) * m := mul_le_mul_of_nonneg_right hCle hmR
      _ = 4 / p := by field_simp
  unfold residualRenewalAmplitude
  change C * Real.exp (C * m) ≤ _
  calc
    C * Real.exp (C * m) ≤ (4 / (p * m)) * Real.exp (C * m) := by
      apply mul_le_mul_of_nonneg_right hCle (Real.exp_pos _).le
    _ ≤ (4 / (p * m)) * Real.exp (4 / p) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact Real.exp_monotone hCm

end Berw
-- END ResidualAmplitude --

-- BEGIN ResidualStep2 --

/-!
# R7 Step 2, complete explicit mixing estimate

No approximation of `lambda_m`, renewal-mixing assumption, or external
stationarity assertion is used.  The tilt root supplies both normalization and
the uniform amplitude.
-/

namespace Berw

open scoped BigOperators

lemma geometric_pow_le_exp {p : ℝ} (hp : 0 < p) (hp1 : p ≤ 1) (q : ℕ) :
    (1 - p ^ 2 / 4) ^ q ≤ Real.exp (-(p ^ 2 / 4) * (q : ℝ)) := by
  have hs : p ^ 2 ≤ 1 := by
    have h := mul_le_mul hp1 hp1 hp.le (by norm_num : (0 : ℝ) ≤ 1)
    nlinarith
  have ha : 0 ≤ 1 - p ^ 2 / 4 := by nlinarith
  have hbase : 1 - p ^ 2 / 4 ≤ Real.exp (-(p ^ 2 / 4)) := by
    have h := Real.add_one_le_exp (-(p ^ 2 / 4))
    nlinarith
  calc
    (1 - p ^ 2 / 4) ^ q ≤ (Real.exp (-(p ^ 2 / 4))) ^ q :=
      pow_le_pow_left₀ ha hbase q
    _ = Real.exp (-(p ^ 2 / 4) * (q : ℝ)) := by
      rw [← Real.exp_nat_mul]
      congr 1
      ring

/-- Explicit `C/m` amplitude and exponential geometric rate in `eq:mix`.
The integer quotient in the exponent is exactly `(n-m)/m`. -/
lemma tiltedRenewal_mixing_of_tilt_root {p lam : ℝ}
    (hp : 0 < p) (hp1 : p ≤ 1) (hlam : 0 < lam) {m : ℕ} (hm : 2 ≤ m)
    (hroot : tiltSum (p / m) m lam = 1) {n : ℕ} (hnm : m ≤ n) :
    |tiltedRenewal (p / m) m (Real.exp (-lam / m)) n -
        (((m : ℝ) * residualMu
          (tiltedInterarrival (p / m) (Real.exp (-lam / m)) m) m)⁻¹)| ≤
      2 * ((4 / (p * m)) * Real.exp (4 / p)) *
        Real.exp (-(p ^ 2 / 4) * (((n - m) / m : ℕ) : ℝ)) := by
  let r := Real.exp (-lam / m)
  have hr : 0 < r := Real.exp_pos _
  have hr1 : r ≤ 1 :=
    (tiltedRenewal_norm_of_root (b := p / m) hlam (by omega) hroot).2.1
  have hnorm : (∑ k ∈ Finset.range m, tiltedMass (p / m) r (k + 1)) = 1 :=
    (tiltedRenewal_norm_of_root (b := p / m) hlam (by omega) hroot).2.2
  have hmix := tiltedRenewal_mixing_one_more_block hp hp1 hr hr1 hm hnorm hnm
  have hK := residualRenewalAmplitude_le_of_tilt_root hp hm hlam hroot
  have hb : 0 < p / (m : ℝ) := div_pos hp (by exact_mod_cast (by omega : 0 < m))
  have hK0 : 0 ≤ residualRenewalAmplitude (p / m) r m := by
    unfold residualRenewalAmplitude
    exact mul_nonneg (tiltedMass_nonneg hb.le hr _) (Real.exp_pos _).le
  have hpow := geometric_pow_le_exp hp hp1 ((n - m) / m)
  have hA0 : (0 : ℝ) ≤ 4 / (p * m) := by positivity
  calc
    |tiltedRenewal (p / m) m r n -
        (((m : ℝ) * residualMu (tiltedInterarrival (p / m) r m) m)⁻¹)| ≤
        2 * residualRenewalAmplitude (p / m) r m *
          (1 - p ^ 2 / 4) ^ ((n - m) / m) := hmix
    _ ≤ 2 * residualRenewalAmplitude (p / m) r m *
        Real.exp (-(p ^ 2 / 4) * (((n - m) / m : ℕ) : ℝ)) := by
      exact mul_le_mul_of_nonneg_left hpow (mul_nonneg (by norm_num) hK0)
    _ ≤ 2 * ((4 / (p * m)) * Real.exp (4 / p)) *
        Real.exp (-(p ^ 2 / 4) * (((n - m) / m : ℕ) : ℝ)) := by
      apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
      exact mul_le_mul_of_nonneg_left hK (by norm_num : (0 : ℝ) ≤ 2)

/-- Unconditional Step 2 in the manuscript parameter range `0<p<1`, `m≥2`:
`TiltRoot` constructs the law and the proved mixing estimate applies to it. -/
lemma exists_tiltedRenewal_step2 {p : ℝ} (hp : 0 < p) (hp1 : p < 1)
    {m : ℕ} (hm : 2 ≤ m) :
    ∃ lam r : ℝ, 0 < lam ∧ 0 < r ∧ r ≤ 1 ∧
      ∀ n : ℕ, m ≤ n →
        |tiltedRenewal (p / m) m r n -
          (((m : ℝ) * residualMu (tiltedInterarrival (p / m) r m) m)⁻¹)| ≤
        2 * ((4 / (p * m)) * Real.exp (4 / p)) *
          Real.exp (-(p ^ 2 / 4) * (((n - m) / m : ℕ) : ℝ)) := by
  have hmpos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hb : 0 < p / (m : ℝ) := div_pos hp hmpos
  have hmb : (m : ℝ) * (p / m) < 1 := by
    calc
      (m : ℝ) * (p / m) = p := by field_simp
      _ < 1 := hp1
  obtain ⟨lam, ⟨hlam, hroot⟩, _hunique⟩ :=
    exists_unique_tiltSum_eq_one hb (by omega) hmb
  let r := Real.exp (-lam / m)
  have hr : 0 < r := Real.exp_pos _
  have hr1 : r ≤ 1 :=
    (tiltedRenewal_norm_of_root (b := p / m) hlam (by omega) hroot).2.1
  refine ⟨lam, r, hlam, hr, hr1, ?_⟩
  intro n hnm
  exact tiltedRenewal_mixing_of_tilt_root hp hp1.le hlam hm hroot hnm

end Berw
-- END ResidualStep2 --

-- BEGIN ResidualStep2BigO --

/-!
# Manuscript `C/m * exp (-c*n/m)` form of Step 2
-/

namespace Berw

open scoped BigOperators

lemma real_div_sub_one_le_nat_div {a m : ℕ} (hm : 0 < m) :
    (a : ℝ) / m - 1 ≤ ((a / m : ℕ) : ℝ) := by
  have hmpos : (0 : ℝ) < m := by exact_mod_cast hm
  have hdiv := Nat.div_add_mod a m
  have hmod := Nat.mod_lt a hm
  have hdivR : (m : ℝ) * (a / m : ℕ) + ((a % m : ℕ) : ℝ) = (a : ℝ) := by
    exact_mod_cast hdiv
  have hmodR : ((a % m : ℕ) : ℝ) < (m : ℝ) := by exact_mod_cast hmod
  apply (sub_le_iff_le_add).mpr
  apply (div_le_iff₀ hmpos).mpr
  nlinarith

lemma real_div_sub_two_le_sub_div {n m : ℕ} (hm : 0 < m) (hnm : m ≤ n) :
    (n : ℝ) / m - 2 ≤ (((n - m) / m : ℕ) : ℝ) := by
  have h := real_div_sub_one_le_nat_div (a := n - m) hm
  have hsub : ((n - m : ℕ) : ℝ) = (n : ℝ) - m := Nat.cast_sub hnm
  rw [hsub] at h
  have hmpos : (0 : ℝ) < m := by exact_mod_cast hm
  calc
    (n : ℝ) / m - 2 = ((n : ℝ) - m) / m - 1 := by field_simp; ring
    _ ≤ (((n - m) / m : ℕ) : ℝ) := h

/-- Step 2 with exactly the functional shape `C/m * exp (-c*n/m)` from
`eq:mix`; here `C` and `c` are explicit and depend only on `p`. -/
lemma tiltedRenewal_mixing_source_form_of_tilt_root {p lam : ℝ}
    (hp : 0 < p) (hp1 : p ≤ 1) (hlam : 0 < lam) {m : ℕ} (hm : 2 ≤ m)
    (hroot : tiltSum (p / m) m lam = 1) {n : ℕ} (hnm : m ≤ n) :
    |tiltedRenewal (p / m) m (Real.exp (-lam / m)) n -
        (((m : ℝ) * residualMu
          (tiltedInterarrival (p / m) (Real.exp (-lam / m)) m) m)⁻¹)| ≤
      (2 * ((4 / (p * m)) * Real.exp (4 / p)) * Real.exp (p ^ 2 / 2)) *
        Real.exp (-(p ^ 2 / 4) * ((n : ℝ) / m)) := by
  have hbase := tiltedRenewal_mixing_of_tilt_root hp hp1 hlam hm hroot hnm
  have htime := real_div_sub_two_le_sub_div (n := n) (m := m) (by omega) hnm
  have harg : -(p ^ 2 / 4) * (((n - m) / m : ℕ) : ℝ) ≤
      -(p ^ 2 / 4) * ((n : ℝ) / m - 2) := by
    exact mul_le_mul_of_nonpos_left htime
      (neg_nonpos.mpr (by positivity : (0 : ℝ) ≤ p ^ 2 / 4))
  have hexp : Real.exp (-(p ^ 2 / 4) * (((n - m) / m : ℕ) : ℝ)) ≤
      Real.exp (-(p ^ 2 / 4) * ((n : ℝ) / m - 2)) := Real.exp_monotone harg
  have hC0 : (0 : ℝ) ≤ 2 * ((4 / (p * m)) * Real.exp (4 / p)) := by positivity
  calc
    |tiltedRenewal (p / m) m (Real.exp (-lam / m)) n -
        (((m : ℝ) * residualMu
          (tiltedInterarrival (p / m) (Real.exp (-lam / m)) m) m)⁻¹)| ≤
        2 * ((4 / (p * m)) * Real.exp (4 / p)) *
          Real.exp (-(p ^ 2 / 4) * (((n - m) / m : ℕ) : ℝ)) := hbase
    _ ≤ 2 * ((4 / (p * m)) * Real.exp (4 / p)) *
        Real.exp (-(p ^ 2 / 4) * ((n : ℝ) / m - 2)) :=
      mul_le_mul_of_nonneg_left hexp hC0
    _ = (2 * ((4 / (p * m)) * Real.exp (4 / p)) * Real.exp (p ^ 2 / 2)) *
        Real.exp (-(p ^ 2 / 4) * ((n : ℝ) / m)) := by
      rw [show -(p ^ 2 / 4) * ((n : ℝ) / m - 2) =
        p ^ 2 / 2 + (-(p ^ 2 / 4) * ((n : ℝ) / m)) by ring, Real.exp_add]
      ring

/-- Unconditional manuscript-form Step 2 for `0<p<1`. -/
lemma exists_tiltedRenewal_step2_source_form {p : ℝ}
    (hp : 0 < p) (hp1 : p < 1) {m : ℕ} (hm : 2 ≤ m) :
    ∃ lam r : ℝ, 0 < lam ∧ 0 < r ∧ r ≤ 1 ∧
      ∀ n : ℕ, m ≤ n →
        |tiltedRenewal (p / m) m r n -
          (((m : ℝ) * residualMu (tiltedInterarrival (p / m) r m) m)⁻¹)| ≤
        (2 * ((4 / (p * m)) * Real.exp (4 / p)) * Real.exp (p ^ 2 / 2)) *
          Real.exp (-(p ^ 2 / 4) * ((n : ℝ) / m)) := by
  have hmpos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hb : 0 < p / (m : ℝ) := div_pos hp hmpos
  have hmb : (m : ℝ) * (p / m) < 1 := by
    calc
      (m : ℝ) * (p / m) = p := by field_simp
      _ < 1 := hp1
  obtain ⟨lam, ⟨hlam, hroot⟩, _hunique⟩ :=
    exists_unique_tiltSum_eq_one hb (by omega) hmb
  let r := Real.exp (-lam / m)
  have hr : 0 < r := Real.exp_pos _
  have hr1 : r ≤ 1 :=
    (tiltedRenewal_norm_of_root (b := p / m) hlam (by omega) hroot).2.1
  refine ⟨lam, r, hlam, hr, hr1, ?_⟩
  intro n hnm
  exact tiltedRenewal_mixing_source_form_of_tilt_root hp hp1.le hlam hm hroot hnm

end Berw
-- END ResidualStep2BigO --
