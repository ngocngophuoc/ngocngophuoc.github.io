import Berw.RenewalTail

/-!
# Replacing the finite-time PGF denominator by its limit

This is the denominator error in the proof of `eq:Dsharp`.  The sharp renewal
approximation of `D_n(j)` is deliberately not an assumption here.
-/

namespace Berw

open scoped BigOperators Topology
open Filter Set

/-- Exact difference between the finite-time and limit PGF factors. -/
lemma one_sub_Phi_factor_error_identity (b Binf z : ℝ) (m n j : ℕ)
    (hn : 1 + (1 - z) * (B b m n - 1) ≠ 0)
    (hi : 1 + (1 - z) * (Binf - 1) ≠ 0) :
    (1 - Phi b m n j z) -
        D b m n j * ((1 - z) / (1 + (1 - z) * (Binf - 1))) =
      D b m n j * (1 - z) ^ 2 * (Binf - B b m n) /
        ((1 + (1 - z) * (B b m n - 1)) *
          (1 + (1 - z) * (Binf - 1))) := by
  unfold Phi
  field_simp [hn, hi]
  ring

/-- The denominator-substitution error in `eq:Dsharp`, in the exact positional
weight form and with an explicit `r^(2n)` upper bound. -/
theorem one_sub_Phi_limit_factor_error {p t lam z : ℝ} {m n j : ℕ}
    (hp : 0 < p) (hp1 : p < 1) (hm : 2 ≤ m)
    (ht : 0 < t) (hroot : tiltSum (p / (m : ℝ)) m t = 1)
    (hlam : 0 < lam) (hlamroot : p * (Real.exp lam - 1) = lam)
    (hj : 1 ≤ j) (hjm : j ≤ m) (hmn : m ≤ n)
    (hz0 : 0 ≤ z) (hz1 : z ≤ 1) :
    0 ≤ (1 - Phi (p / (m : ℝ)) m n j z) -
        D (p / (m : ℝ)) m n j * ((1 - p) * (1 - geometricPGF p z)) ∧
      (1 - Phi (p / (m : ℝ)) m n j z) -
        D (p / (m : ℝ)) m n j * ((1 - p) * (1 - geometricPGF p z)) ≤
      DupperUpperConst p * BtailConst p * weight p lam ((j : ℝ) / m) *
        ((Real.exp (-t / (m : ℝ))) ^ n) ^ 2 := by
  have hm1 : 1 ≤ m := by omega
  have hb : 0 ≤ p / (m : ℝ) := div_nonneg hp.le (Nat.cast_nonneg m)
  have hr0 : 0 ≤ Real.exp (-t / (m : ℝ)) := (Real.exp_pos _).le
  let Binf : ℝ := (1 - p)⁻¹
  let dn : ℝ := 1 + (1 - z) * (B (p / (m : ℝ)) m n - 1)
  let di : ℝ := 1 + (1 - z) * (Binf - 1)
  have hF0 : 0 ≤ 1 - z := sub_nonneg.mpr hz1
  have hF1 : 1 - z ≤ 1 := by linarith
  have hBinf1 : 1 ≤ Binf := by
    dsimp [Binf]
    exact (one_le_inv₀ (sub_pos.mpr hp1)).2 (by linarith : 1 - p ≤ 1)
  have hBninf : B (p / (m : ℝ)) m n ≤ Binf := by
    exact B_prob_le_inv_one_sub hp.le hp1 (by omega : 0 < m) n
  have hq0 : 0 ≤ Binf - B (p / (m : ℝ)) m n := sub_nonneg.mpr hBninf
  have hdn1 : 1 ≤ dn := by
    have heq : dn = H (p / (m : ℝ)) m n z := by
      dsimp [dn]
      unfold H
      ring
    rw [heq]
    exact one_le_H hb m n hz0 hz1
  have hdi1 : 1 ≤ di := by
    dsimp [di]
    have hprod : 0 ≤ (1 - z) * (Binf - 1) :=
      mul_nonneg hF0 (sub_nonneg.mpr hBinf1)
    linarith
  have hdn0 : dn ≠ 0 := by linarith
  have hdi0 : di ≠ 0 := by linarith
  have hpz : 1 - p * z ≠ 0 := by
    have hpzlt : p * z < 1 := by
      calc
        p * z ≤ p * 1 := mul_le_mul_of_nonneg_left hz1 hp.le
        _ = p := mul_one p
        _ < 1 := hp1
    linarith
  have hlimfactor : (1 - z) /
      (1 + (1 - z) * (Binf - 1)) = (1 - p) * (1 - geometricPGF p z) := by
    exact B_infty_geometric_identity hp1.ne hpz
  have herror := one_sub_Phi_factor_error_identity
    (p / (m : ℝ)) Binf z m n j hdn0 hdi0
  rw [hlimfactor] at herror
  change (1 - Phi (p / (m : ℝ)) m n j z) -
      D (p / (m : ℝ)) m n j * ((1 - p) * (1 - geometricPGF p z)) =
    D (p / (m : ℝ)) m n j * (1 - z) ^ 2 *
      (Binf - B (p / (m : ℝ)) m n) / (dn * di) at herror
  have hD0 : 0 ≤ D (p / (m : ℝ)) m n j := D_nonneg hb m n j
  have hnum0 : 0 ≤ D (p / (m : ℝ)) m n j * (1 - z) ^ 2 *
      (Binf - B (p / (m : ℝ)) m n) := by positivity
  have hden1 : 1 ≤ dn * di := by nlinarith
  have hdenpos : 0 < dn * di := by positivity
  have hratio0 : 0 ≤ D (p / (m : ℝ)) m n j * (1 - z) ^ 2 *
      (Binf - B (p / (m : ℝ)) m n) / (dn * di) := div_nonneg hnum0 hdenpos.le
  have hratio : D (p / (m : ℝ)) m n j * (1 - z) ^ 2 *
      (Binf - B (p / (m : ℝ)) m n) / (dn * di) ≤
    D (p / (m : ℝ)) m n j * (1 - z) ^ 2 *
      (Binf - B (p / (m : ℝ)) m n) := by
    apply (div_le_iff₀ hdenpos).2
    have hprod : 0 ≤ (D (p / (m : ℝ)) m n j * (1 - z) ^ 2 *
        (Binf - B (p / (m : ℝ)) m n)) * (dn * di - 1) :=
      mul_nonneg hnum0 (sub_nonneg.mpr hden1)
    nlinarith
  have hFsq : (1 - z) ^ 2 ≤ 1 := by
    nlinarith [mul_nonneg hF0 (sub_nonneg.mpr hF1)]
  have hDq0 : 0 ≤ D (p / (m : ℝ)) m n j *
      (Binf - B (p / (m : ℝ)) m n) := mul_nonneg hD0 hq0
  have hdropF : D (p / (m : ℝ)) m n j * (1 - z) ^ 2 *
      (Binf - B (p / (m : ℝ)) m n) ≤
    D (p / (m : ℝ)) m n j * (Binf - B (p / (m : ℝ)) m n) := by
    calc
      D (p / (m : ℝ)) m n j * (1 - z) ^ 2 *
          (Binf - B (p / (m : ℝ)) m n) =
          (D (p / (m : ℝ)) m n j * (Binf - B (p / (m : ℝ)) m n)) *
            (1 - z) ^ 2 := by ring
      _ ≤ (D (p / (m : ℝ)) m n j * (Binf - B (p / (m : ℝ)) m n)) * 1 :=
        mul_le_mul_of_nonneg_left hFsq hDq0
      _ = D (p / (m : ℝ)) m n j * (Binf - B (p / (m : ℝ)) m n) := mul_one _
  have htail := B_infty_sub_le_explicit (p := p) (t := t) (lam := lam)
    (m := m) (n := n) hp hp1 hm ht hroot hlam hlamroot
  change Binf - B (p / (m : ℝ)) m n ≤ BtailConst p *
    (Real.exp (-t / (m : ℝ))) ^ n at htail
  have hDupper := (Dupper_explicit (p := p) (t := t) (lam := lam)
    (m := m) (n := n) (j := j) hp hp1 hm ht hroot hlam hlamroot hj hjm hmn).2
  constructor
  · rw [herror]
    exact hratio0
  · rw [herror]
    calc
      D (p / (m : ℝ)) m n j * (1 - z) ^ 2 *
          (Binf - B (p / (m : ℝ)) m n) / (dn * di) ≤
        D (p / (m : ℝ)) m n j * (1 - z) ^ 2 *
          (Binf - B (p / (m : ℝ)) m n) := hratio
      _ ≤ D (p / (m : ℝ)) m n j * (Binf - B (p / (m : ℝ)) m n) := hdropF
      _ ≤ D (p / (m : ℝ)) m n j *
          (BtailConst p * (Real.exp (-t / (m : ℝ))) ^ n) :=
        mul_le_mul_of_nonneg_left htail hD0
      _ ≤ (DupperUpperConst p * weight p lam ((j : ℝ) / m) *
          (Real.exp (-t / (m : ℝ))) ^ n) *
          (BtailConst p * (Real.exp (-t / (m : ℝ))) ^ n) :=
        mul_le_mul_of_nonneg_right hDupper
          (mul_nonneg (BtailConst_pos hp hp1).le (pow_nonneg hr0 n))
      _ = DupperUpperConst p * BtailConst p * weight p lam ((j : ℝ) / m) *
          ((Real.exp (-t / (m : ℝ))) ^ n) ^ 2 := by ring

end Berw
