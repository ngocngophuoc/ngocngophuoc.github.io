import Berw.Dupper

/-!
# Geometric convergence of the normalising sequence

The final input involving `B` in Step 3 of Lemma 4.1 is
`B_infty - B_n ≤ C r^n`.  We prove it by applying `Dupper_explicit` on
consecutive blocks of length `m` and summing a geometric series.  No renewal
mixing estimate is used.
-/

namespace Berw

open scoped BigOperators Topology
open Filter Set

/-- The manuscript's lower endpoint for the discrete tilt root. -/
lemma log_inv_le_tiltRoot_of_prob {p t : ℝ} {m : ℕ}
    (hp : 0 < p) (hp1 : p < 1) (hm : 1 ≤ m)
    (hroot : tiltSum (p / (m : ℝ)) m t = 1) :
    Real.log p⁻¹ ≤ t := by
  have hmreal : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hm0 : (m : ℝ) ≠ 0 := ne_of_gt hmreal
  have hb : 0 < p / (m : ℝ) := div_pos hp hmreal
  have hlog : 0 ≤ Real.log p⁻¹ :=
    Real.log_nonneg ((one_le_inv₀ hp).2 hp1.le)
  have heval : tiltSum (p / (m : ℝ)) m (Real.log p⁻¹) ≤ 1 := by
    unfold tiltSum
    have hsum : (∑ k ∈ Finset.Icc 1 m,
        Real.exp (Real.log p⁻¹ * ((k : ℝ) / m))) ≤ (m : ℝ) * p⁻¹ := by
      calc
        (∑ k ∈ Finset.Icc 1 m,
            Real.exp (Real.log p⁻¹ * ((k : ℝ) / m))) ≤
            ∑ _k ∈ Finset.Icc 1 m, p⁻¹ := by
          apply Finset.sum_le_sum
          intro k hk
          have hkm : k ≤ m := (Finset.mem_Icc.mp hk).2
          have hfrac : (k : ℝ) / m ≤ 1 :=
            (div_le_one hmreal).2 (by exact_mod_cast hkm)
          calc
            Real.exp (Real.log p⁻¹ * ((k : ℝ) / m)) ≤
                Real.exp (Real.log p⁻¹) := by
              apply Real.exp_le_exp.mpr
              calc
                Real.log p⁻¹ * ((k : ℝ) / m) ≤ Real.log p⁻¹ * 1 :=
                  mul_le_mul_of_nonneg_left hfrac hlog
                _ = Real.log p⁻¹ := mul_one _
            _ = p⁻¹ := Real.exp_log (inv_pos.mpr hp)
        _ = (m : ℝ) * p⁻¹ := by
          simp [nsmul_eq_mul]
    calc
      (p / (m : ℝ)) * ∑ k ∈ Finset.Icc 1 m,
          Real.exp (Real.log p⁻¹ * ((k : ℝ) / m)) ≤
          (p / (m : ℝ)) * ((m : ℝ) * p⁻¹) :=
        mul_le_mul_of_nonneg_left hsum hb.le
      _ = 1 := by field_simp [hm0, hp.ne']
  by_contra hnot
  have htlog : t < Real.log p⁻¹ := lt_of_not_ge hnot
  have hlt := tiltSum_strictMono hb hm htlog
  rw [hroot] at hlt
  exact (not_lt_of_ge heval) hlt

/-- Telescoping over consecutive blocks of length `m`. -/
lemma B_block_telescope (b : ℝ) (m n q : ℕ) :
    (∑ a ∈ Finset.range q, D b m (n + (a + 1) * m) m) =
      B b m (n + q * m) - B b m n := by
  induction q with
  | zero => simp
  | succ q ih =>
      rw [Finset.sum_range_succ, ih]
      have hidx :
          (n : ℤ) + ((q : ℤ) + 1) * (m : ℤ) - (m : ℤ) =
            (n : ℤ) + (q : ℤ) * (m : ℤ) := by ring
      unfold D
      rw [hidx]
      push_cast
      ring

/-- Finite shifted geometric sums are bounded by their infinite sum. -/
lemma sum_geom_succ_le {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) (q : ℕ) :
    (∑ a ∈ Finset.range q, x ^ (a + 1)) ≤ x / (1 - x) := by
  have hg : (∑ a ∈ Finset.range q, x ^ a) ≤ (1 - x)⁻¹ := by
    calc
      (∑ a ∈ Finset.range q, x ^ a) = (1 - x ^ q) / (1 - x) := by
        rw [geom_sum_eq hx1.ne]
        have hxne : x - 1 ≠ 0 := sub_ne_zero.mpr hx1.ne
        have h1xne : 1 - x ≠ 0 := sub_ne_zero.mpr (Ne.symm hx1.ne)
        field_simp [hxne, h1xne]
        ring
      _ ≤ 1 / (1 - x) :=
        div_le_div_of_nonneg_right (sub_le_self 1 (pow_nonneg hx0 q))
          (sub_pos.mpr hx1).le
      _ = (1 - x)⁻¹ := one_div _
  calc
    (∑ a ∈ Finset.range q, x ^ (a + 1)) =
        x * ∑ a ∈ Finset.range q, x ^ a := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a ha
      rw [pow_succ]
      ring
    _ ≤ x * (1 - x)⁻¹ := mul_le_mul_of_nonneg_left hg hx0
    _ = x / (1 - x) := by rw [div_eq_mul_inv]

/-- A uniform bound on every finite concatenation of `m`-step increments. -/
lemma B_block_bound {p t lam : ℝ} {m n q : ℕ}
    (hp : 0 < p) (hp1 : p < 1) (hm : 2 ≤ m)
    (ht : 0 < t) (hroot : tiltSum (p / (m : ℝ)) m t = 1)
    (hlam : 0 < lam) (hlamroot : p * (Real.exp lam - 1) = lam) :
    B (p / (m : ℝ)) m (n + q * m) - B (p / (m : ℝ)) m n ≤
      DupperUpperConst p * (p / (1 - p)) *
        (Real.exp (-t / (m : ℝ))) ^ n := by
  have hm1 : 1 ≤ m := by omega
  have hmreal : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hm0 : (m : ℝ) ≠ 0 := ne_of_gt hmreal
  let r : ℝ := Real.exp (-t / (m : ℝ))
  have hr0 : 0 ≤ r := (Real.exp_pos _).le
  have hr1 : r < 1 := by
    apply Real.exp_lt_one_iff.mpr
    exact div_neg_of_neg_of_pos (neg_neg_of_pos ht) hmreal
  have hterm (a : ℕ) : D (p / (m : ℝ)) m (n + (a + 1) * m) m ≤
      DupperUpperConst p * r ^ (n + (a + 1) * m) := by
    have hmul : 1 * m ≤ (a + 1) * m :=
      Nat.mul_le_mul_right m (by omega : 1 ≤ a + 1)
    have hmn : m ≤ n + (a + 1) * m := by
      simp only [one_mul] at hmul
      omega
    have h := (Dupper_explicit hp hp1 hm ht hroot hlam hlamroot
      (j := m) (n := n + (a + 1) * m) (by omega) le_rfl hmn).2
    have hmnorm : (m : ℝ) / m = 1 := div_self hm0
    simpa [r, hmnorm, weight_one hlam.ne' hlamroot] using h
  have hrm : r ^ m = Real.exp (-t) := by
    dsimp [r]
    rw [← Real.exp_nat_mul]
    congr 1
    field_simp [hm0]
  have hxp : r ^ m ≤ p := by
    rw [hrm]
    have htlog := log_inv_le_tiltRoot_of_prob hp hp1 hm1 hroot
    have hneg : -t ≤ -Real.log p⁻¹ := neg_le_neg htlog
    calc
      Real.exp (-t) ≤ Real.exp (-Real.log p⁻¹) := Real.exp_le_exp.mpr hneg
      _ = p := by rw [Real.exp_neg, Real.exp_log (inv_pos.mpr hp), inv_inv]
  have hx1 : r ^ m < 1 := hxp.trans_lt hp1
  have hx0 : 0 < r ^ m := pow_pos (Real.exp_pos _) _
  have hratio : r ^ m / (1 - r ^ m) ≤ p / (1 - p) := by
    apply (div_le_div_iff₀ (sub_pos.mpr hx1) (sub_pos.mpr hp1)).2
    nlinarith
  have hsum := sum_geom_succ_le hx0.le hx1 q
  rw [← B_block_telescope]
  calc
    (∑ a ∈ Finset.range q, D (p / (m : ℝ)) m (n + (a + 1) * m) m) ≤
        ∑ a ∈ Finset.range q, DupperUpperConst p * r ^ (n + (a + 1) * m) :=
      Finset.sum_le_sum (fun a _ha ↦ hterm a)
    _ = DupperUpperConst p * r ^ n *
        ∑ a ∈ Finset.range q, (r ^ m) ^ (a + 1) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a ha
      rw [pow_add, Nat.mul_comm (a + 1) m, pow_mul]
      ring
    _ ≤ DupperUpperConst p * r ^ n * (r ^ m / (1 - r ^ m)) := by
      exact mul_le_mul_of_nonneg_left hsum
        (mul_nonneg (DupperUpperConst_pos p).le (pow_nonneg hr0 n))
    _ ≤ DupperUpperConst p * r ^ n * (p / (1 - p)) := by
      exact mul_le_mul_of_nonneg_left hratio
        (mul_nonneg (DupperUpperConst_pos p).le (pow_nonneg hr0 n))
    _ = DupperUpperConst p * (p / (1 - p)) * r ^ n := by ring

/-- Explicit constant in the geometric tail estimate for `B`. -/
noncomputable def BtailConst (p : ℝ) : ℝ :=
  DupperUpperConst p * (p / (1 - p))

lemma BtailConst_pos {p : ℝ} (hp : 0 < p) (hp1 : p < 1) :
    0 < BtailConst p := by
  unfold BtailConst
  exact mul_pos (DupperUpperConst_pos p) (div_pos hp (sub_pos.mpr hp1))

/-- The remaining `B_\infty-B_n` estimate in R7 Step 3, for every `n`. -/
theorem B_infty_sub_le_explicit {p t lam : ℝ} {m n : ℕ}
    (hp : 0 < p) (hp1 : p < 1) (hm : 2 ≤ m)
    (ht : 0 < t) (hroot : tiltSum (p / (m : ℝ)) m t = 1)
    (hlam : 0 < lam) (hlamroot : p * (Real.exp lam - 1) = lam) :
    (1 - p)⁻¹ - B (p / (m : ℝ)) m n ≤ BtailConst p *
      (Real.exp (-t / (m : ℝ))) ^ n := by
  have hm1 : 1 ≤ m := by omega
  have hindex : Tendsto (fun q : ℕ ↦ n + q * m) atTop atTop := by
    apply tendsto_atTop_mono (fun q : ℕ ↦ show q ≤ n + q * m by
      have hq : q ≤ q * m := by
        calc
          q = q * 1 := (Nat.mul_one q).symm
          _ ≤ q * m := Nat.mul_le_mul_left q hm1
      omega)
    exact tendsto_id
  have hlim : Tendsto (fun q : ℕ ↦
      B (p / (m : ℝ)) m (n + q * m) - B (p / (m : ℝ)) m n) atTop
      (𝓝 ((1 - p)⁻¹ - B (p / (m : ℝ)) m n)) := by
    exact ((tendsto_B_prob_inv_one_sub hp.le hp1 (by omega : 0 < m)).comp
      hindex).sub_const (B (p / (m : ℝ)) m n)
  exact le_of_tendsto hlim (Eventually.of_forall fun q ↦ by
    simpa [BtailConst] using
      (B_block_bound (p := p) (t := t) (lam := lam) (m := m) (n := n) (q := q)
        hp hp1 hm ht hroot hlam hlamroot))

end Berw
