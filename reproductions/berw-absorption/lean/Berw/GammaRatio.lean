import Berw.MittagLeffler

open Filter
open scoped Topology

namespace Berw

/-- The product in Euler's Gamma sequence, written as a Gamma quotient. -/
lemma prod_add_range_eq_gamma_div {t : ℝ} (ht : 0 < t) (n : ℕ) :
    (∏ j ∈ Finset.range (n + 1), (t + (j : ℝ))) =
      Real.Gamma ((n : ℝ) + 1 + t) / Real.Gamma t := by
  induction n with
  | zero =>
      simp only [Nat.cast_zero, zero_add, Finset.range_one, Finset.prod_singleton, add_zero]
      rw [add_comm (1 : ℝ) t, Real.Gamma_add_one (ne_of_gt ht)]
      field_simp [ne_of_gt (Real.Gamma_pos_of_pos ht)]
  | succ n ih =>
      rw [Finset.prod_range_succ, ih]
      have hpos : (0 : ℝ) < (n : ℝ) + 1 + t := by positivity
      rw [show (((n + 1 : ℕ) : ℝ) + 1 + t) = ((n : ℝ) + 1 + t) + 1 by push_cast; ring]
      rw [Real.Gamma_add_one (ne_of_gt hpos)]
      push_cast
      field_simp [ne_of_gt (Real.Gamma_pos_of_pos ht)]
      ring

/-- Euler's sequence is exactly the inverse normalized `initialH` ratio.
This replaces the appeal to Stirling's formula in the proof of Lemma 5.1. -/
lemma gammaSeq_eq_rpow_gamma_div_initialH {t : ℝ} (ht : 0 < t) (n : ℕ) :
    Real.GammaSeq t n = (n : ℝ) ^ t * Real.Gamma t / initialH t (n + 1) := by
  rw [Real.GammaSeq, prod_add_range_eq_gamma_div ht]
  unfold initialH
  rw [show (((n + 1 : ℕ) : ℝ)) = (n : ℝ) + 1 by push_cast; ring]
  rw [Real.Gamma_nat_eq_factorial]
  have hΓt : Real.Gamma t ≠ 0 := ne_of_gt (Real.Gamma_pos_of_pos ht)
  have hpos : (0 : ℝ) < (n : ℝ) + 1 + t := by positivity
  have hΓnt : Real.Gamma ((n : ℝ) + 1 + t) ≠ 0 :=
    ne_of_gt (Real.Gamma_pos_of_pos hpos)
  have hfact : (Nat.factorial n : ℝ) ≠ 0 := by positivity
  field_simp [hΓt, hΓnt, hfact]

/-- A limit form of Euler's product formula, with the index shift needed by
Euler's `GammaSeq`. -/
lemma tendsto_initialH_div_rpow_succ {t : ℝ} (ht : 0 < t) :
    Tendsto (fun n : ℕ => initialH t (n + 1) / (n : ℝ) ^ t) atTop (𝓝 1) := by
  have hΓt : Real.Gamma t ≠ 0 := ne_of_gt (Real.Gamma_pos_of_pos ht)
  have hlim : Tendsto (fun n : ℕ => Real.Gamma t / Real.GammaSeq t n) atTop
      (𝓝 (Real.Gamma t / Real.Gamma t)) :=
    tendsto_const_nhds.div (Real.GammaSeq_tendsto_Gamma t) hΓt
  rw [div_self hΓt] at hlim
  apply hlim.congr'
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [gammaSeq_eq_rpow_gamma_div_initialH ht]
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (Nat.zero_lt_one.trans_le hn)
  have hnpow : (n : ℝ) ^ t ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hnpos t)
  have harg₁ : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) + t := by push_cast; positivity
  have harg₂ : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  have hH : initialH t (n + 1) ≠ 0 := by
    exact div_ne_zero (ne_of_gt (Real.Gamma_pos_of_pos harg₁))
      (ne_of_gt (Real.Gamma_pos_of_pos harg₂))
  field_simp [hΓt, hnpow, hH]

/-- The Ratio `h_t(k) / k^t` tends to one for positive real orders. -/
lemma tendsto_initialH_div_rpow_of_pos {t : ℝ} (ht : 0 < t) :
    Tendsto (fun k : ℕ => initialH t k / (k : ℝ) ^ t) atTop (𝓝 1) := by
  rw [← tendsto_add_atTop_iff_nat 1]
  have hbase : Tendsto (fun n : ℕ => (n : ℝ) / (n + 1)) atTop (𝓝 1) := by
    simpa using tendsto_natCast_div_add_atTop (1 : ℝ)
  have hpow : Tendsto (fun n : ℕ => ((n : ℝ) / (n + 1)) ^ t) atTop (𝓝 1) := by
    simpa using hbase.rpow_const (p := t) (Or.inl one_ne_zero)
  have hlim : Tendsto (fun n : ℕ =>
      (initialH t (n + 1) / (n : ℝ) ^ t) * ((n : ℝ) / (n + 1)) ^ t)
      atTop (𝓝 1) := by
    simpa using (tendsto_initialH_div_rpow_succ ht).mul hpow
  apply hlim.congr'
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (Nat.zero_lt_one.trans_le hn)
  have hnpow : (n : ℝ) ^ t ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hnpos t)
  rw [Real.div_rpow (Nat.cast_nonneg n) (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1) t]
  push_cast
  field_simp [hnpow]

/-- Shifting the real moment order by one has an exact algebraic form. -/
lemma initialH_order_add_one {t : ℝ} (ht : -1 < t) {k : ℕ} (hk : 1 ≤ k) :
    initialH (t + 1) k = ((k : ℝ) + t) * initialH t k := by
  have hkpos : (0 : ℝ) < k := by exact_mod_cast (Nat.zero_lt_one.trans_le hk)
  have hkone : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hkt : (0 : ℝ) < (k : ℝ) + t := by linarith
  unfold initialH
  rw [show ((k : ℝ) + (t + 1)) = ((k : ℝ) + t) + 1 by ring]
  rw [Real.Gamma_add_one (ne_of_gt hkt), mul_div_assoc]

/-- R23's Stirling step, proved for the full real range in the manuscript:
`h_t(k) / k^t → 1` for every `t > -1`. -/
lemma tendsto_initialH_div_rpow {t : ℝ} (ht : -1 < t) :
    Tendsto (fun k : ℕ => initialH t k / (k : ℝ) ^ t) atTop (𝓝 1) := by
  by_cases hp : 0 < t
  · exact tendsto_initialH_div_rpow_of_pos hp
  by_cases hz : t = 0
  · subst t
    have hconst : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
    apply hconst.congr'
    filter_upwards [eventually_ge_atTop 1] with k hk
    simp [initialH_zero_order hk]
  have hq : 0 < t + 1 := by linarith
  have hbase : Tendsto (fun k : ℕ => (k : ℝ) / (k + t)) atTop (𝓝 1) :=
    tendsto_natCast_div_add_atTop t
  have hlim : Tendsto (fun k : ℕ =>
      (initialH (t + 1) k / (k : ℝ) ^ (t + 1)) * ((k : ℝ) / (k + t)))
      atTop (𝓝 1) := by
    simpa using (tendsto_initialH_div_rpow_of_pos hq).mul hbase
  apply hlim.congr'
  filter_upwards [eventually_ge_atTop 1] with k hk
  have hkpos : (0 : ℝ) < k := by exact_mod_cast (Nat.zero_lt_one.trans_le hk)
  have hkt : (0 : ℝ) < (k : ℝ) + t := by
    have hkone : (1 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  have hkpow : (k : ℝ) ^ t ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hkpos t)
  rw [initialH_order_add_one ht hk, Real.rpow_add_one (ne_of_gt hkpos) t]
  field_simp [ne_of_gt hkpos, ne_of_gt hkt, hkpow]

/-- A positive sequence tending to one has global positive lower and upper
bounds.  The compact range argument includes the finitely many initial terms. -/
lemma exists_pos_bounds_of_tendsto_one {u : ℕ → ℝ} (hu : ∀ n, 0 < u n)
    (hlim : Tendsto u atTop (𝓝 1)) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ n, c ≤ u n ∧ u n ≤ C := by
  let s : Set ℝ := insert 1 (Set.range u)
  have hs : IsCompact s := hlim.isCompact_insert_range
  have hspos : ∀ b ∈ s, 0 < b := by
    intro b hb
    simp only [s, Set.mem_insert_iff, Set.mem_range] at hb
    rcases hb with rfl | ⟨n, rfl⟩
    · norm_num
    · exact hu n
  obtain ⟨c, hc, hcb⟩ := hs.exists_forall_le' (f := id) continuousOn_id hspos
  obtain ⟨x, hxs, hx⟩ := hs.exists_isMaxOn (f := id)
    (Set.insert_nonempty 1 (Set.range u)) continuousOn_id
  have hxpos : 0 < x := hspos x hxs
  refine ⟨c, x, hc, hxpos, fun n => ⟨?_, ?_⟩⟩
  · exact hcb (u n) (by simp [s])
  · exact hx (by simp [s])

lemma initialH_div_rpow_pos {t : ℝ} (ht : -1 < t) {k : ℕ} (hk : 1 ≤ k) :
    0 < initialH t k / (k : ℝ) ^ t := by
  have hkpos : (0 : ℝ) < k := by exact_mod_cast (Nat.zero_lt_one.trans_le hk)
  have hkone : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hkt : (0 : ℝ) < (k : ℝ) + t := by linarith
  exact div_pos
    (div_pos (Real.Gamma_pos_of_pos hkt) (Real.Gamma_pos_of_pos hkpos))
    (Real.rpow_pos_of_pos hkpos t)

/-- The positive two-sided comparison used in R23 to interchange the Gamma
moment estimates with ordinary real moments. -/
lemma exists_initialH_div_rpow_bounds {t : ℝ} (ht : -1 < t) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ {k : ℕ}, 1 ≤ k →
      c ≤ initialH t k / (k : ℝ) ^ t ∧ initialH t k / (k : ℝ) ^ t ≤ C := by
  have hlim : Tendsto (fun n : ℕ => initialH t (n + 1) / ((n + 1 : ℕ) : ℝ) ^ t)
      atTop (𝓝 1) := (tendsto_add_atTop_iff_nat 1).2 (tendsto_initialH_div_rpow ht)
  obtain ⟨c, C, hc, hC, hbound⟩ := exists_pos_bounds_of_tendsto_one
    (fun n => initialH_div_rpow_pos ht (Nat.succ_le_succ (Nat.zero_le n))) hlim
  refine ⟨c, C, hc, hC, fun {k} hk => ?_⟩
  have hkb := hbound (k - 1)
  have hk' : k - 1 + 1 = k := Nat.sub_add_cancel hk
  simpa only [Nat.succ_eq_add_one, hk'] using hkb

/-- Equation (5.2) is a constant multiple of the same Gamma ratio whose
asymptotic was just proved. -/
lemma initialMean_eq_gamma_mul_initialH {p t : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1)
    (ht : -1 < t) {n : ℕ} (hn : 1 ≤ n) :
    initialMean p t n =
      (Real.Gamma (1 + t) / Real.Gamma (1 + p * t)) * initialH (p * t) n := by
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (Nat.zero_lt_one.trans_le hn)
  have h₁pt : (0 : ℝ) < 1 + p * t := one_add_copy_mul_pos hp₀ hp₁ ht
  have hG₁pt : Real.Gamma (1 + p * t) ≠ 0 :=
    ne_of_gt (Real.Gamma_pos_of_pos h₁pt)
  have hGn : Real.Gamma (n : ℝ) ≠ 0 := ne_of_gt (Real.Gamma_pos_of_pos hnpos)
  unfold initialMean initialH
  field_simp [hG₁pt, hGn]

/-- The exact normalized asymptotic of the right-hand side of (5.2). -/
lemma tendsto_initialMean_div_rpow {p t : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1)
    (ht : -1 < t) :
    Tendsto (fun n : ℕ => initialMean p t n / (n : ℝ) ^ (p * t)) atTop
      (𝓝 (Real.Gamma (1 + t) / Real.Gamma (1 + p * t))) := by
  have h₁pt : (0 : ℝ) < 1 + p * t := one_add_copy_mul_pos hp₀ hp₁ ht
  have hpt : -1 < p * t := by linarith
  have hconst : Tendsto (fun _ : ℕ => Real.Gamma (1 + t) / Real.Gamma (1 + p * t))
      atTop (𝓝 (Real.Gamma (1 + t) / Real.Gamma (1 + p * t))) := tendsto_const_nhds
  have hlim : Tendsto (fun n : ℕ =>
      (Real.Gamma (1 + t) / Real.Gamma (1 + p * t)) *
        (initialH (p * t) n / (n : ℝ) ^ (p * t)))
      atTop (𝓝 (Real.Gamma (1 + t) / Real.Gamma (1 + p * t))) := by
    simpa using hconst.mul (tendsto_initialH_div_rpow hpt)
  apply hlim.congr'
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [initialMean_eq_gamma_mul_initialH hp₀ hp₁ ht hn]
  ring

/-- Uniform positive bounds for the exact normalized mean sequence, including
negative real moment orders. -/
lemma exists_initialMean_div_rpow_bounds {p t : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1)
    (ht : -1 < t) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ {n : ℕ}, 1 ≤ n →
      c ≤ initialMean p t n / (n : ℝ) ^ (p * t) ∧
        initialMean p t n / (n : ℝ) ^ (p * t) ≤ C := by
  have h₁pt : (0 : ℝ) < 1 + p * t := one_add_copy_mul_pos hp₀ hp₁ ht
  have hpt : -1 < p * t := by linarith
  obtain ⟨c, C, hc, hC, hbound⟩ := exists_initialH_div_rpow_bounds hpt
  let A : ℝ := Real.Gamma (1 + t) / Real.Gamma (1 + p * t)
  have ht₁ : (0 : ℝ) < 1 + t := by linarith
  have hA : 0 < A := div_pos (Real.Gamma_pos_of_pos ht₁) (Real.Gamma_pos_of_pos h₁pt)
  refine ⟨A * c, A * C, mul_pos hA hc, mul_pos hA hC, fun {n} hn => ?_⟩
  rw [initialMean_eq_gamma_mul_initialH hp₀ hp₁ ht hn]
  have heq : A * initialH (p * t) n / (n : ℝ) ^ (p * t) =
      A * (initialH (p * t) n / (n : ℝ) ^ (p * t)) := by ring
  rw [heq]
  exact ⟨mul_le_mul_of_nonneg_left (hbound hn).1 hA.le,
    mul_le_mul_of_nonneg_left (hbound hn).2 hA.le⟩

/-- The deterministic part of R23's moment argument, from the one-step
conditional-expectation recurrence through the normalized asymptotic. -/
lemma tendsto_div_rpow_of_recurrence {p t : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1)
    (ht : -1 < t) (a : ℕ → ℝ) (ha₁ : a 1 = initialH t 1)
    (ha : ∀ {n : ℕ}, 1 ≤ n → a (n + 1) = (1 + p * t / n) * a n) :
    Tendsto (fun n : ℕ => a n / (n : ℝ) ^ (p * t)) atTop
      (𝓝 (Real.Gamma (1 + t) / Real.Gamma (1 + p * t))) := by
  apply (tendsto_initialMean_div_rpow hp₀ hp₁ ht).congr'
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [← eq_initialMean_of_recurrence hp₀ hp₁ ht a ha₁ ha hn]

/-- The same recurrence gives globally bounded normalized moments. -/
lemma exists_div_rpow_bounds_of_recurrence {p t : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1)
    (ht : -1 < t) (a : ℕ → ℝ) (ha₁ : a 1 = initialH t 1)
    (ha : ∀ {n : ℕ}, 1 ≤ n → a (n + 1) = (1 + p * t / n) * a n) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ {n : ℕ}, 1 ≤ n →
      c ≤ a n / (n : ℝ) ^ (p * t) ∧ a n / (n : ℝ) ^ (p * t) ≤ C := by
  obtain ⟨c, C, hc, hC, hbound⟩ := exists_initialMean_div_rpow_bounds hp₀ hp₁ ht
  refine ⟨c, C, hc, hC, fun {n} hn => ?_⟩
  have ha_eq := eq_initialMean_of_recurrence hp₀ hp₁ ht a ha₁ ha hn
  rw [ha_eq]
  exact hbound hn

end Berw
