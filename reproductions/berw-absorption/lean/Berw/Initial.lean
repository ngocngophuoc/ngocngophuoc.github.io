import Mathlib

namespace Berw

/-- The ratio `h_t(k) = Gamma(k+t)/Gamma(k)` used in Lemma 5.1. -/
noncomputable def initialH (t : ℝ) (k : ℕ) : ℝ :=
  Real.Gamma ((k : ℝ) + t) / Real.Gamma k

/-- R13 (proof of Lemma 5.1): exact Gamma recurrence behind the conditional
moment identity. The hypotheses ensure both Gamma arguments are positive. -/
lemma initialH_succ {t : ℝ} (ht : -1 < t) {k : ℕ} (hk : 1 ≤ k) :
    initialH t (k + 1) = (1 + t / k) * initialH t k := by
  have hkpos : (0 : ℝ) < k := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hk)
  have hkone : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hktpos : (0 : ℝ) < k + t := by linarith
  have hGk : Real.Gamma (k : ℝ) ≠ 0 := ne_of_gt (Real.Gamma_pos_of_pos hkpos)
  have hGkt : Real.Gamma ((k : ℝ) + t) ≠ 0 := ne_of_gt (Real.Gamma_pos_of_pos hktpos)
  unfold initialH
  rw [show (((k + 1 : ℕ) : ℝ) + t) = ((k : ℝ) + t) + 1 by push_cast; ring]
  rw [show (((k + 1 : ℕ) : ℝ)) = (k : ℝ) + 1 by push_cast; ring]
  rw [Real.Gamma_add_one (ne_of_gt hktpos), Real.Gamma_add_one (ne_of_gt hkpos)]
  field_simp [hGk, hGkt, ne_of_gt hkpos]

/-- At order zero, every `h_t` ratio is one. -/
lemma initialH_zero_order {k : ℕ} (hk : 1 ≤ k) : initialH 0 k = 1 := by
  have hkpos : (0 : ℝ) < k := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hk)
  have hGk : Real.Gamma (k : ℝ) ≠ 0 := ne_of_gt (Real.Gamma_pos_of_pos hkpos)
  simp [initialH, hGk]

/-- At order one, `h₁(k) = k`, which gives the martingale scaling in the paper. -/
lemma initialH_one_order {k : ℕ} (hk : 1 ≤ k) : initialH 1 k = k := by
  have hkpos : (0 : ℝ) < k := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hk)
  have hGk : Real.Gamma (k : ℝ) ≠ 0 := ne_of_gt (Real.Gamma_pos_of_pos hkpos)
  unfold initialH
  rw [Real.Gamma_add_one (ne_of_gt hkpos)]
  field_simp [hGk]

end Berw
