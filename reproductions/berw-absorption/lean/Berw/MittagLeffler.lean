import Berw.Initial

namespace Berw

/--
The closed form on the right-hand side of equation (5.2) in Lemma 5.1.
The argument order is the copying probability, the real moment order, and time.
-/
noncomputable def initialMean (p t : ℝ) (n : ℕ) : ℝ :=
  Real.Gamma (1 + t) * Real.Gamma ((n : ℝ) + p * t) /
    (Real.Gamma (1 + p * t) * Real.Gamma n)

lemma initialH_at_one (t : ℝ) : initialH t 1 = Real.Gamma (1 + t) := by
  simp [initialH]

lemma one_add_copy_mul_pos {p t : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1)
    (ht : -1 < t) : 0 < 1 + p * t := by
  by_cases h : 0 ≤ t
  · nlinarith
  · nlinarith

lemma initialMean_one {p t : ℝ} (hpt : 0 < 1 + p * t) :
    initialMean p t 1 = initialH t 1 := by
  have hG : Real.Gamma (1 + p * t) ≠ 0 :=
    ne_of_gt (Real.Gamma_pos_of_pos hpt)
  simp [initialMean, initialH_at_one, hG]

/-- The exact one-step recurrence satisfied by the closed form in (5.2).
The conditions `0 < p < 1` and `t > -1` place every Gamma argument in its
positive domain, including when the real moment order is negative. -/
lemma initialMean_succ {p t : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) (ht : -1 < t)
    {n : ℕ} (hn : 1 ≤ n) :
    initialMean p t (n + 1) = (1 + p * t / n) * initialMean p t n := by
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hn)
  have hnone : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h₁pt : (0 : ℝ) < 1 + p * t := one_add_copy_mul_pos hp₀ hp₁ ht
  have hpt : -1 < p * t := by linarith
  have hnpt : (0 : ℝ) < (n : ℝ) + p * t := by linarith
  have hGn : Real.Gamma (n : ℝ) ≠ 0 := ne_of_gt (Real.Gamma_pos_of_pos hnpos)
  have hG₁pt : Real.Gamma (1 + p * t) ≠ 0 :=
    ne_of_gt (Real.Gamma_pos_of_pos h₁pt)
  have hGnpt : Real.Gamma ((n : ℝ) + p * t) ≠ 0 :=
    ne_of_gt (Real.Gamma_pos_of_pos hnpt)
  unfold initialMean
  rw [show (((n + 1 : ℕ) : ℝ) + p * t) = ((n : ℝ) + p * t) + 1 by push_cast; ring]
  rw [show (((n + 1 : ℕ) : ℝ)) = (n : ℝ) + 1 by push_cast; ring]
  rw [Real.Gamma_add_one (ne_of_gt hnpt), Real.Gamma_add_one (ne_of_gt hnpos)]
  field_simp [hGn, hG₁pt, hGnpt, ne_of_gt hnpos]

/-- Telescoping the one-step Gamma recurrence gives the exact product formula
behind equation (5.2). -/
lemma initialH_eq_prod {q : ℝ} (hq : -1 < q) {n : ℕ} (hn : 1 ≤ n) :
    initialH q n = initialH q 1 * ∏ k ∈ Finset.Ico 1 n, (1 + q / (k : ℝ)) := by
  induction n, hn using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
      rw [initialH_succ hq hn, ih, Finset.prod_Ico_succ_top hn]
      ring

/-- A closed-product form of (5.2), before any limit or probabilistic
integration is taken. -/
lemma initialMean_eq_prod {p t : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) (ht : -1 < t)
    {n : ℕ} (hn : 1 ≤ n) :
    initialMean p t n =
      initialH t 1 * ∏ k ∈ Finset.Ico 1 n, (1 + p * t / (k : ℝ)) := by
  induction n, hn using Nat.le_induction with
  | base => simp [initialMean_one (one_add_copy_mul_pos hp₀ hp₁ ht)]
  | succ n hn ih =>
      rw [initialMean_succ hp₀ hp₁ ht hn, ih, Finset.prod_Ico_succ_top hn]
      ring

/--
The iteration step in the proof of Lemma 5.1, isolated from measure theory:
any sequence starting at `h_t(1)` and satisfying the displayed one-step
recurrence is exactly the Gamma expression in (5.2).  In the application the
sequence is `n ↦ E[h_t(S_n)]`.
-/
lemma eq_initialMean_of_recurrence {p t : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1)
    (ht : -1 < t) (a : ℕ → ℝ) (ha₁ : a 1 = initialH t 1)
    (ha : ∀ {n : ℕ}, 1 ≤ n → a (n + 1) = (1 + p * t / n) * a n)
    {n : ℕ} (hn : 1 ≤ n) : a n = initialMean p t n := by
  induction n, hn using Nat.le_induction with
  | base => rw [ha₁, initialMean_one (one_add_copy_mul_pos hp₀ hp₁ ht)]
  | succ n hn ih =>
      rw [ha hn, ih, initialMean_succ hp₀ hp₁ ht hn]

end Berw
