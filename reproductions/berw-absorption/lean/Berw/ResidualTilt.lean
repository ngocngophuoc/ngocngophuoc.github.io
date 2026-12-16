import Berw.ResidualLife
import Berw.RenewalBounds

/-! The residual-life chain with the actual tilted interarrival law. -/

namespace Berw

open scoped BigOperators

/-- `π_m` as a probability mass function on all natural numbers. -/
noncomputable def tiltedInterarrival (b r : ℝ) (m k : ℕ) : ℝ :=
  if 1 ≤ k ∧ k ≤ m then tiltedMass b r k else 0

lemma tiltedInterarrival_nonneg (hb : 0 ≤ b) {r : ℝ} (hr : 0 < r) (m k : ℕ) :
    0 ≤ tiltedInterarrival b r m k := by
  unfold tiltedInterarrival
  split_ifs
  · exact tiltedMass_nonneg hb hr _
  · exact le_rfl

lemma tiltedInterarrival_total {b r : ℝ} {m : ℕ}
    (hnorm : (∑ k ∈ Finset.range m, tiltedMass b r (k + 1)) = 1) :
    (∑ k ∈ Finset.Icc 1 m, tiltedInterarrival b r m k) = 1 := by
  calc
    (∑ k ∈ Finset.Icc 1 m, tiltedInterarrival b r m k) =
        ∑ k ∈ Finset.Icc 1 m, tiltedMass b r k := by
      apply Finset.sum_congr rfl
      intro k hk
      have hkmem := Finset.mem_Icc.mp hk
      simp [tiltedInterarrival, hkmem.1, hkmem.2]
    _ = ∑ k ∈ Finset.range m, tiltedMass b r (k + 1) :=
      (sum_range_shift_one_eq_Icc (fun k ↦ tiltedMass b r k) m).symm
    _ = 1 := hnorm

lemma tiltedResidualMean_pos {b r : ℝ} (hb : 0 < b) (hr : 0 < r)
    {m : ℕ} (hm : 1 ≤ m) : 0 < residualMean (tiltedInterarrival b r m) m := by
  have hmpos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hmass : 0 < tiltedMass b r m := by
    exact mul_pos hb (inv_pos.mpr (zpow_pos hr _))
  have hterm : 0 < (m : ℝ) * tiltedInterarrival b r m m := by
    have hmval : tiltedInterarrival b r m m = tiltedMass b r m := by
      simp [tiltedInterarrival, hm]
    rw [hmval]
    exact mul_pos hmpos hmass
  have hmem : m ∈ Finset.Icc 1 m := Finset.mem_Icc.mpr ⟨hm, le_rfl⟩
  have hle : (m : ℝ) * tiltedInterarrival b r m m ≤
      residualMean (tiltedInterarrival b r m) m := by
    unfold residualMean
    exact Finset.single_le_sum
      (f := fun k : ℕ ↦ (k : ℝ) * tiltedInterarrival b r m k)
      (fun k _hk ↦ mul_nonneg (Nat.cast_nonneg _)
        (tiltedInterarrival_nonneg hb.le hr _ _)) hmem
  exact hterm.trans_le hle

/-- For `m≥2`, the tilted interarrival law gives a genuine stochastic matrix
and a normalized stationary vector satisfying the balance equations. -/
lemma tiltedResidual_chain {b r : ℝ} (hb : 0 < b) (hr : 0 < r)
    {m : ℕ} (hm : 2 ≤ m)
    (hnorm : (∑ k ∈ Finset.range m, tiltedMass b r (k + 1)) = 1) :
    (∑ j ∈ Finset.range m, residualStationary (tiltedInterarrival b r m) m j) = 1 ∧
      (∀ i < m, (∑ j ∈ Finset.range m, residualTransition (tiltedInterarrival b r m) i j) = 1) ∧
      (∀ j < m, (∑ i ∈ Finset.range m,
        residualStationary (tiltedInterarrival b r m) m i *
          residualTransition (tiltedInterarrival b r m) i j) =
        residualStationary (tiltedInterarrival b r m) m j) := by
  have htotal := tiltedInterarrival_total (b := b) (r := r) hnorm
  have hMpos := tiltedResidualMean_pos hb hr (by omega : 1 ≤ m)
  have hM : residualMean (tiltedInterarrival b r m) m ≠ 0 := ne_of_gt hMpos
  exact ⟨residualStationary_sum _ _ hM,
    fun i hi ↦ residualTransition_row_sum hi htotal,
    fun j hj ↦ residualStationary_balance hj htotal hM⟩

lemma tiltedResidualStationary_nonneg {b r : ℝ} (hb : 0 < b) (hr : 0 < r)
    {m : ℕ} (hm : 2 ≤ m) (j : ℕ) :
    0 ≤ residualStationary (tiltedInterarrival b r m) m j := by
  unfold residualStationary residualTail
  apply div_nonneg (Finset.sum_nonneg ?_) (tiltedResidualMean_pos hb hr (by omega : 1 ≤ m)).le
  intro k hk
  exact tiltedInterarrival_nonneg hb.le hr _ _

end Berw
