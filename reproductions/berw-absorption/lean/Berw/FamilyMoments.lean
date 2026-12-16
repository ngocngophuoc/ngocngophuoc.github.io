import Berw.Bounded

namespace Berw

open Filter
open scoped BigOperators Topology

/-- The expected-family-size recursion in Section 3.2 has the unique solution
`D_n(j)`. This isolates the population-independent part of equation (3.6). -/
lemma mean_eq_D_of_recursion (b : ℝ) (m : ℕ)
    (e : ℕ → ℕ → ℝ)
    (h_empty : ∀ n, e n 0 = 0)
    (h_zero : ∀ j, e 0 j = if j = 0 then 0 else 1)
    (h_step : ∀ n j, 1 ≤ j → e (n + 1) j = e n (j - 1) + b * e n m) :
    ∀ n j, e n j = D b m n j := by
  have hD_zero (j : ℕ) : D b m 0 j = if j = 0 then 0 else 1 := by
    unfold D
    by_cases hj : j = 0
    · simp [hj]
    · rw [B_zero, B_neg b m (n := (0 : ℤ) - j) (by omega)]
      simp [hj]
  have hD_empty (n : ℕ) : D b m n 0 = 0 := by
    simp [D]
  have hD_step (n j : ℕ) (hj : 1 ≤ j) :
      D b m (n + 1) j = D b m n (j - 1) + b * D b m n m := by
    have hs := B_step b m n
    unfold D at *
    simp only [Nat.cast_add, Nat.cast_one] at hs ⊢
    have hidx : ((n : ℤ) + 1 - j) = (n : ℤ) - (j - 1 : ℕ) := by
      omega
    rw [hidx]
    linear_combination hs
  intro n
  induction n with
  | zero =>
      intro j
      rw [h_zero]
      symm
      simpa using hD_zero j
  | succ n ih =>
      intro j
      by_cases hj : j = 0
      · subst j
        rw [h_empty, hD_empty]
      · have hj1 : 1 ≤ j := by omega
        rw [h_step n j hj1, ih, ih]
        symm
        simpa only [Nat.cast_add, Nat.cast_one] using hD_step n j hj1

/-- Equation (3.6), first identity: the mean total population is the sum of
the remaining-lifetime family means. -/
lemma total_mean_eq_sum_D (b : ℝ) (m n : ℕ) {ι : Type*}
    (initial : Finset ι) (lifetime : ι → ℕ) :
    ∑ i ∈ initial, D b m n (lifetime i) =
      ∑ i ∈ initial, (B b m n - B b m ((n : ℤ) - lifetime i)) := by
  apply Finset.sum_congr rfl
  intro i hi
  rfl

/-- For nonnegative birth weight, `B_n` is increasing on natural indices,
including the degenerate case `m = 0`. -/
lemma B_monotone_nat (hb : 0 ≤ b) (m : ℕ) :
    Monotone (fun n : ℕ => B b m n) := by
  intro n k hnk
  cases m with
  | zero =>
      have hn : B b 0 n = 1 := by simpa using B_rec b 0 n
      have hk : B b 0 k = 1 := by simpa using B_rec b 0 k
      simp only [hn, hk]
      exact le_rfl
  | succ m =>
      exact B_nat_mono hb (Nat.succ_pos m) hnk

/-- The uniform upper bound for the subcritical normalization `b = p/m`. -/
lemma B_le_inv_one_sub_prob {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (m : ℕ) (hm : 0 < m) (n : ℕ) :
    B (p / (m : ℝ)) m n ≤ (1 - p)⁻¹ :=
  B_prob_le_inv_one_sub hp0.le hp1 hm n

/-- Exact finite telescoping for the total mean contributed by one initial
lifetime. The negative-index values of `B` cancel the early terms. -/
lemma sum_D_range_add (b : ℝ) (m N i : ℕ) :
    (∑ s ∈ Finset.range (N + i), D b m s i) =
      ∑ k ∈ Finset.range i, B b m (N + k) := by
  have hshift :
      (∑ s ∈ Finset.range (N + i), B b m ((s : ℤ) - i)) =
        ∑ s ∈ Finset.range N, B b m s := by
    rw [show N + i = i + N by omega, Finset.sum_range_add]
    have hzero : (∑ s ∈ Finset.range i, B b m ((s : ℤ) - i)) = 0 := by
      apply Finset.sum_eq_zero
      intro s hs
      have hsi : s < i := Finset.mem_range.mp hs
      rw [B_neg b m (n := (s : ℤ) - i) (by omega)]
    rw [hzero, zero_add]
    apply Finset.sum_congr rfl
    intro k hk
    apply congr_arg (B b m)
    push_cast
    ring
  unfold D
  rw [Finset.sum_sub_distrib, Finset.sum_range_add, hshift]
  simp only [Nat.cast_add]
  ring

/-- The total-mean series attached to lifetime `i`, as a limit of ordinary
partial sums. In particular, if `B_n` tends to `(1-p)⁻¹`, this limit is
`i * (1-p)⁻¹`, as in equation (3.6). -/
lemma tendsto_sum_D (b : ℝ) (m i : ℕ) (L : ℝ)
    (hB : Tendsto (fun N : ℕ => B b m N) atTop (nhds L)) :
    Tendsto (fun N : ℕ => ∑ s ∈ Finset.range N, D b m s i) atTop
      (nhds ((i : ℝ) * L)) := by
  have hsum : Tendsto (fun N : ℕ => ∑ k ∈ Finset.range i, B b m (N + k))
      atTop (nhds ((i : ℝ) * L)) := by
    have hs := tendsto_finsetSum (Finset.range i)
      (fun k hk => hB.comp (tendsto_add_atTop_nat k))
    simpa using hs
  apply (tendsto_add_atTop_iff_nat i).mp
  simpa only [sum_D_range_add] using hsum

/-- In the subcritical normalization, `B_n` has the asserted limit
`B_infty = (1-p)⁻¹`, using the accepted bounded-limit API. -/
lemma tendsto_B_subcritical {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (m : ℕ) (hm : 0 < m) :
    Tendsto (fun n : ℕ => B (p / (m : ℝ)) m n) atTop (nhds (1 - p)⁻¹) :=
  tendsto_B_prob_inv_one_sub hp0.le hp1 hm

/-- R6's total mean at the exact subcritical limit. -/
lemma tendsto_sum_D_subcritical {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (m : ℕ) (hm : 0 < m) (i : ℕ) :
    Tendsto (fun N : ℕ => ∑ s ∈ Finset.range N, D (p / (m : ℝ)) m s i)
      atTop (nhds ((i : ℝ) * (1 - p)⁻¹)) :=
  tendsto_sum_D (p / (m : ℝ)) m i ((1 - p)⁻¹)
    (tendsto_B_subcritical hp0 hp1 m hm)

/-- The total-mean formula summed over an arbitrary finite initial window. -/
lemma tendsto_window_mean_subcritical {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (m : ℕ) (hm : 0 < m) {ι : Type*} (initial : Finset ι) (lifetime : ι → ℕ) :
    Tendsto (fun N : ℕ => ∑ s ∈ Finset.range N, ∑ i ∈ initial,
      D (p / (m : ℝ)) m s (lifetime i)) atTop
      (nhds ((∑ i ∈ initial, (lifetime i : ℝ)) * (1 - p)⁻¹)) := by
  have hs := tendsto_finsetSum initial
    (fun i hi => tendsto_sum_D_subcritical hp0 hp1 m hm (lifetime i))
  have hfun :
      (fun N : ℕ => ∑ i ∈ initial, ∑ s ∈ Finset.range N,
        D (p / (m : ℝ)) m s (lifetime i)) =
      (fun N : ℕ => ∑ s ∈ Finset.range N, ∑ i ∈ initial,
        D (p / (m : ℝ)) m s (lifetime i)) := by
    funext N
    rw [Finset.sum_comm]
  rw [hfun] at hs
  rw [Finset.sum_mul]
  exact hs

/-- Away from its pole, the family generating function has the displayed
rational derivative. No positivity assumptions on the parameters are used. -/
lemma Phi_hasDerivAt (b : ℝ) (m n j : ℕ) (z : ℝ)
    (hz : 1 + (1 - z) * (B b m n - 1) ≠ 0) :
    HasDerivAt (fun w : ℝ => Phi b m n j w)
      (D b m n j / (1 + (1 - z) * (B b m n - 1)) ^ 2) z := by
  unfold Phi
  have hn : HasDerivAt (fun w : ℝ => (1 - w) * D b m n j)
      (-D b m n j) z := by
    convert! ((hasDerivAt_const z (1 : ℝ)).sub (hasDerivAt_id z)).mul_const
      (D b m n j) using 1
    ring
  have hd : HasDerivAt (fun w : ℝ => 1 + (1 - w) * (B b m n - 1))
      (-(B b m n - 1)) z := by
    convert! (hasDerivAt_const z (1 : ℝ)).add
      (((hasDerivAt_const z (1 : ℝ)).sub (hasDerivAt_id z)).mul_const
        (B b m n - 1)) using 1
    ring
  convert! (hn.div hd hz).const_sub 1 using 1 <;> ring

/-- Lemma 3.1's mean assertion, expressed as the derivative of the family PGF
at one. -/
lemma Phi_hasDerivAt_one (b : ℝ) (m n j : ℕ) :
    HasDerivAt (fun w : ℝ => Phi b m n j w) (D b m n j) 1 := by
  simpa using Phi_hasDerivAt b m n j 1 (by norm_num)

/-- The second factorial moment of the independent family in Lemma 3.1:
`Phi''(1) = 2 (B_n - 1) D_n(j)`. -/
lemma Phi_second_deriv_one (b : ℝ) (m n j : ℕ) :
    deriv (deriv (fun w : ℝ => Phi b m n j w)) 1 =
      2 * (B b m n - 1) * D b m n j := by
  have hq : ∀ᶠ z in nhds (1 : ℝ), 1 + (1 - z) * (B b m n - 1) ≠ 0 := by
    apply ContinuousAt.eventually_ne (by fun_prop)
    norm_num
  have hd : HasDerivAt (fun w : ℝ => 1 + (1 - w) * (B b m n - 1))
      (-(B b m n - 1)) (1 : ℝ) := by
    convert! (hasDerivAt_const (1 : ℝ) (1 : ℝ)).add
      (((hasDerivAt_const (1 : ℝ) (1 : ℝ)).sub (hasDerivAt_id 1)).mul_const
        (B b m n - 1)) using 1
    ring
  have hexplicit : HasDerivAt
      (fun z : ℝ => D b m n j / (1 + (1 - z) * (B b m n - 1)) ^ 2)
      (2 * (B b m n - 1) * D b m n j) 1 := by
    convert! (hasDerivAt_const (1 : ℝ) (D b m n j)).div (hd.pow 2)
      (by norm_num) using 1 <;> norm_num <;> ring
  have hsecond : HasDerivAt (deriv (fun w : ℝ => Phi b m n j w))
      (2 * (B b m n - 1) * D b m n j) 1 := by
    apply hexplicit.congr_of_eventuallyEq
    filter_upwards [hq] with z hz
    exact (Phi_hasDerivAt b m n j z hz).deriv
  exact hsecond.deriv

end Berw
