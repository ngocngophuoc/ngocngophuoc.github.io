import Berw.ResidualLife

/-!
# Existence and uniqueness of the renewal tilt

For `m≥1`, `b>0` and `m*b<1`, there is a unique positive `λ` solving
`b ∑_{k=1}^m exp(λ*k/m)=1`.  The proof uses only the intermediate value
theorem and the explicit upper endpoint `log b⁻¹`.
-/

namespace Berw

open scoped BigOperators

/-- The finite exponential sum defining `λ_m` in Lemma 4.1. -/
noncomputable def tiltSum (b : ℝ) (m : ℕ) (t : ℝ) : ℝ :=
  b * ∑ k ∈ Finset.Icc 1 m, Real.exp (t * ((k : ℝ) / m))

lemma continuous_tiltSum (b : ℝ) (m : ℕ) : Continuous (tiltSum b m) := by
  unfold tiltSum
  fun_prop

lemma tiltSum_zero (b : ℝ) (m : ℕ) : tiltSum b m 0 = (m : ℝ) * b := by
  simp [tiltSum, nsmul_eq_mul, mul_comm]

lemma tiltSum_strictMono {b : ℝ} (hb : 0 < b) {m : ℕ} (hm : 1 ≤ m) :
    StrictMono (tiltSum b m) := by
  intro s t hst
  unfold tiltSum
  apply mul_lt_mul_of_pos_left _ hb
  apply Finset.sum_lt_sum
  · intro k hk
    apply Real.exp_le_exp.mpr
    apply mul_le_mul_of_nonneg_right hst.le
    positivity
  · refine ⟨m, Finset.mem_Icc.mpr ⟨hm, le_rfl⟩, ?_⟩
    apply Real.exp_lt_exp.mpr
    apply mul_lt_mul_of_pos_right hst
    have hmreal : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
    exact div_pos hmreal hmreal

lemma one_le_tiltSum_log_inv {b : ℝ} (hb : 0 < b) {m : ℕ} (hm : 1 ≤ m) :
    1 ≤ tiltSum b m (Real.log b⁻¹) := by
  have hmreal : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hsum : Real.exp (Real.log b⁻¹) ≤
      ∑ k ∈ Finset.Icc 1 m, Real.exp (Real.log b⁻¹ * ((k : ℝ) / m)) := by
    have hs := Finset.single_le_sum
      (f := fun k : ℕ ↦ Real.exp (Real.log b⁻¹ * ((k : ℝ) / m)))
      (s := Finset.Icc 1 m)
      (fun k _hk ↦ (Real.exp_pos _).le)
      (Finset.mem_Icc.mpr ⟨hm, le_rfl⟩ : m ∈ Finset.Icc 1 m)
    simpa [div_self (ne_of_gt hmreal)] using hs
  calc
    1 = b * b⁻¹ := (mul_inv_cancel₀ (ne_of_gt hb)).symm
    _ = b * Real.exp (Real.log b⁻¹) := by rw [Real.exp_log (inv_pos.mpr hb)]
    _ ≤ b * ∑ k ∈ Finset.Icc 1 m,
        Real.exp (Real.log b⁻¹ * ((k : ℝ) / m)) :=
      mul_le_mul_of_nonneg_left hsum hb.le
    _ = tiltSum b m (Real.log b⁻¹) := rfl

/-- Existence and uniqueness of the positive `λ_m` in the manuscript. -/
lemma exists_unique_tiltSum_eq_one {b : ℝ} (hb : 0 < b) {m : ℕ}
    (hm : 1 ≤ m) (hp : (m : ℝ) * b < 1) :
    ∃! t : ℝ, 0 < t ∧ tiltSum b m t = 1 := by
  have hstrict := tiltSum_strictMono hb hm
  have hzero : tiltSum b m 0 < 1 := by rw [tiltSum_zero b m]; exact hp
  obtain ⟨t, ht⟩ := mem_range_of_exists_le_of_exists_ge (continuous_tiltSum b m)
    ⟨0, hzero.le⟩ ⟨Real.log b⁻¹, one_le_tiltSum_log_inv hb hm⟩
  have htpos : 0 < t := by
    by_contra hnot
    have ht0 : t ≤ 0 := le_of_not_gt hnot
    have hle := hstrict.monotone ht0
    rw [ht] at hle
    exact (not_le_of_gt hzero) hle
  refine ⟨t, ⟨htpos, ht⟩, ?_⟩
  intro y hy
  exact hstrict.injective (hy.2.trans ht.symm)

lemma tiltedMass_exp_neg (b lam : ℝ) {m : ℕ} (k : ℕ) :
    tiltedMass b (Real.exp (-lam / m)) k = b * Real.exp (lam * (k : ℝ) / m) := by
  unfold tiltedMass
  rw [zpow_natCast, ← Real.exp_nat_mul, ← Real.exp_neg]
  congr 2
  ring

/-- A positive root gives the exact `r = exp(-λ/m)` normalization used in all
 renewal-mass bounds, together with `0<r≤1`. -/
lemma tiltedRenewal_norm_of_root {b lam : ℝ} (hlam : 0 < lam)
    {m : ℕ} (hm : 1 ≤ m) (hroot : tiltSum b m lam = 1) :
    0 < Real.exp (-lam / m) ∧ Real.exp (-lam / m) ≤ 1 ∧
      (∑ k ∈ Finset.range m,
        tiltedMass b (Real.exp (-lam / m)) (k + 1)) = 1 := by
  have hm0 : m ≠ 0 := by omega
  have hmreal : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  refine ⟨Real.exp_pos _, Real.exp_le_one_iff.mpr ?_, ?_⟩
  · exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hlam.le) hmreal.le
  · have hcast (k : ℕ) : ((k : ℤ) + 1) = (((k + 1 : ℕ) : ℤ)) := by push_cast; ring
    simp_rw [hcast, tiltedMass_exp_neg b lam]
    calc
      (∑ k ∈ Finset.range m, b * Real.exp (lam * ((k + 1 : ℕ) : ℝ) / m)) =
          b * ∑ k ∈ Finset.range m, Real.exp (lam * ((k + 1 : ℕ) : ℝ) / m) := by
        rw [Finset.mul_sum]
      _ = b * ∑ k ∈ Finset.Icc 1 m, Real.exp (lam * (k : ℝ) / m) := by
        rw [sum_range_shift_one_eq_Icc
          (fun k : ℕ ↦ Real.exp (lam * (k : ℝ) / m)) m]
      _ = tiltSum b m lam := by
        unfold tiltSum
        congr 1
        apply Finset.sum_congr rfl
        intro k hk
        congr 1
        ring
      _ = 1 := hroot

/-- Unconditional existence of the positive decay factor and its normalized
masses, under exactly the parameter range used in the manuscript. -/
lemma exists_tiltedRenewal_r {b : ℝ} (hb : 0 < b) {m : ℕ}
    (hm : 1 ≤ m) (hp : (m : ℝ) * b < 1) :
    ∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧
      (∑ k ∈ Finset.range m, tiltedMass b r (k + 1)) = 1 := by
  obtain ⟨lam, ⟨hlam, hroot⟩, _hunique⟩ := exists_unique_tiltSum_eq_one hb hm hp
  exact ⟨Real.exp (-lam / m), tiltedRenewal_norm_of_root (b := b) (m := m) hlam hm hroot⟩

end Berw
