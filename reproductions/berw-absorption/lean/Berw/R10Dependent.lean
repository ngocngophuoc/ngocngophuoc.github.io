import Berw.R10Submission
import Berw.R8Complete

/-!
# R10: the actual dependent observation product

This file closes the gap between the independent-family product and the
canonical BERW trajectory.  The cutoff and both roots are constructed, rather
than supplied as hypotheses.  Memory lengths are written `m + 1`, matching the
zero-based `Window` convention and the source's `m ≥ 2`.
-/

namespace Berw.R10

open Berw Filter MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal Topology

set_option autoImplicit false
set_option maxHeartbeats 800000

lemma observationTime_mono {lam a x y : ℝ} {m : ℕ}
    (hlam : 0 < lam) (hm : 0 < m) (hxy : x ≤ y) :
    observationTime lam m a x ≤ observationTime lam m a y := by
  apply Nat.floor_mono
  unfold observationTimeReal
  have hxy' : Real.log a + x ≤ Real.log a + y := by linarith
  have hmreal : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  exact mul_le_mul_of_nonneg_left hxy' (div_nonneg hmreal hlam.le)

lemma observationTime_cast_le_two_log {lam a R : ℝ} {m : ℕ}
    (hlam : 0 < lam) (hm : 0 < m) (hR : 0 ≤ R)
    (hRa : R ≤ Real.log a) :
    (observationTime lam m a R : ℝ) ≤
      2 * (m : ℝ) / lam * Real.log a := by
  have hmreal : (0 : ℝ) < m := by exact_mod_cast hm
  have hlog : 0 ≤ Real.log a := hR.trans hRa
  have hL : 0 ≤ Real.log a + R := add_nonneg hlog hR
  have hn := observationTime_cast_le (lam := lam) (m := m) (a := a) (x := R)
    hlam hL
  have hmul : (m : ℝ) / lam * (Real.log a + R) ≤
      (m : ℝ) / lam * (2 * Real.log a) := by
    apply mul_le_mul_of_nonneg_left _ (div_nonneg hmreal.le hlam.le)
    linarith
  calc
    (observationTime lam m a R : ℝ) ≤
        (m : ℝ) / lam * (Real.log a + R) := hn
    _ ≤ (m : ℝ) / lam * (2 * Real.log a) := hmul
    _ = 2 * (m : ℝ) / lam * Real.log a := by ring

lemma observationTime_pow_main_le {p t lam a x : ℝ} {m : ℕ}
    (hp : 0 < p) (hp1 : p < 1) (hm : 2 ≤ m)
    (ht : 0 < t) (hroot : tiltSum (p / (m : ℝ)) m t = 1)
    (hlam : 0 < lam) (hlamroot : p * (Real.exp lam - 1) = lam)
    (ha : 0 < a) (hL : 0 ≤ Real.log a + x) :
    a⁻¹ * Real.exp (-x) ≤
      (Real.exp (-t / (m : ℝ))) ^ (observationTime lam m a x) := by
  obtain ⟨e, heq, he0, _he⟩ := exists_observationTime_relative_error
    hp hp1 hm ht hroot hlam hlamroot ha hL
  rw [heq]
  have hbase : 0 ≤ a⁻¹ * Real.exp (-x) := by positivity
  exact le_mul_of_one_le_right hbase (by linarith)

lemma observationTime_pow_le_uniform {p t lam a x R : ℝ} {m : ℕ}
    (hp : 0 < p) (hp1 : p < 1) (hm : 2 ≤ m)
    (ht : 0 < t) (hroot : tiltSum (p / (m : ℝ)) m t = 1)
    (hlam : 0 < lam) (hlamroot : p * (Real.exp lam - 1) = lam)
    (ha : 0 < a) (hL : 0 ≤ Real.log a + x)
    (hR : 0 ≤ R) (hx : |x| ≤ R) (hRa : R ≤ Real.log a)
    (hlamlog : lam ≤ rtimeSlope p lam * Real.log a)
    (hsmall : 3 * rtimeSlope p lam * Real.log a / m ≤ 1) :
    (Real.exp (-t / (m : ℝ))) ^ (observationTime lam m a x) ≤
      a⁻¹ * Real.exp R * (1 + Real.exp 1) := by
  obtain ⟨e, heq, he0, he⟩ := exists_observationTime_relative_error
    hp hp1 hm ht hroot hlam hlamroot ha hL
  have hlog : 0 ≤ Real.log a := hR.trans hRa
  have hS : 0 ≤ rtimeSlope p lam := (rtimeSlope_pos hp hlam).le
  have hnum : 0 ≤ (rtimeSlope p lam * (Real.log a + x) + lam) / m := by
    have hmreal : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    positivity
  have hbound : (rtimeSlope p lam * (Real.log a + x) + lam) / m ≤ 1 :=
    (rtime_bound_le_log (m := m) (x := x) hp hlam hR hx hRa hlamlog).trans hsmall
  have he1 : e ≤ Real.exp 1 := by
    calc
      e ≤ Real.exp ((rtimeSlope p lam * (Real.log a + x) + lam) / m) *
          ((rtimeSlope p lam * (Real.log a + x) + lam) / m) := he
      _ ≤ Real.exp 1 * 1 :=
        mul_le_mul (Real.exp_le_exp.mpr hbound) hbound hnum (Real.exp_pos 1).le
      _ = Real.exp 1 := mul_one _
  rw [heq]
  have hexp : Real.exp (-x) ≤ Real.exp R := by
    apply Real.exp_le_exp.mpr
    have := (abs_le.mp hx).1
    linarith
  have hainv : 0 ≤ a⁻¹ := inv_nonneg.mpr ha.le
  calc
    a⁻¹ * Real.exp (-x) * (1 + e) ≤
        a⁻¹ * Real.exp R * (1 + Real.exp 1) := by gcongr
    _ = a⁻¹ * Real.exp R * (1 + Real.exp 1) := rfl

lemma R8EarlyConst_nonneg {p : ℝ} (hp : 0 < p) (hp1 : p < 1) :
    0 ≤ R8EarlyConst p := by
  unfold R8EarlyConst
  positivity

lemma R8LateFirstConst_nonneg (p : ℝ) :
    0 ≤ R8LateFirstConst p := by
  unfold R8LateFirstConst
  positivity

lemma R8LateSecondConst_nonneg {p : ℝ} (hp : 0 < p) (hp1 : p < 1) :
    0 ≤ R8LateSecondConst p := by
  have hp0 : 0 < 1 - p := sub_pos.mpr hp1
  have hinv : 1 < (1 - p)⁻¹ := (one_lt_inv₀ hp0).2 (by linarith)
  have hlog : 0 < -Real.log p := neg_pos.mpr (Real.log_neg hp hp1)
  have hfactor : 0 ≤ 2 * (1 - p)⁻¹ - 1 := by linarith
  have hD : 0 ≤ DupperUpperConst p := (DupperUpperConst_pos p).le
  unfold R8LateSecondConst
  exact div_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) hfactor) hD) hlog.le

/-- Coefficient of `a⁻¹` in the dependent-product estimate. -/
noncomputable def dependenceDecayCoeff (p lam R M : ℝ) : ℝ :=
  R8EarlyConst p * M * (Real.exp R * (1 + Real.exp 1)) ^ 2

/-- Coefficient of `log a / m` in the dependent-product estimate. -/
noncomputable def dependenceLogCoeff (p lam R M : ℝ) : ℝ :=
  2 * R8LateFirstConst p * M ^ 2 * (Real.exp R * (1 + Real.exp 1)) ^ 2 / lam +
    R8LateSecondConst p * M * (Real.exp R * (1 + Real.exp 1)) ^ 2 * Real.exp R

lemma dependenceDecayCoeff_nonneg {p lam R M : ℝ}
    (hp : 0 < p) (hp1 : p < 1) (hM : 0 < M) :
    0 ≤ dependenceDecayCoeff p lam R M := by
  unfold dependenceDecayCoeff
  positivity [R8EarlyConst_nonneg hp hp1]

lemma dependenceLogCoeff_nonneg {p lam R M : ℝ}
    (hp : 0 < p) (hp1 : p < 1) (hlam : 0 < lam) (hM : 0 < M) :
    0 ≤ dependenceLogCoeff p lam R M := by
  have h1 := R8LateFirstConst_nonneg p
  have h2 := R8LateSecondConst_nonneg hp hp1
  unfold dependenceLogCoeff
  positivity

/-- Arithmetic for all three terms in the complete R8 estimate.  Here `q` is
`r^h` and `Q` is `r^H`; their observation-time bounds are explicit inputs to
this purely numerical lemma. -/
lemma R8_rhs_le_dependence_errors {p lam a R M V q Q H N : ℝ}
    (hp : 0 < p) (hp1 : p < 1) (hlam : 0 < lam) (hM : 0 < M)
    (ha : 0 < a) (hN : 0 < N) (hV : 0 ≤ V) (hVa : V ≤ M * a)
    (hH : 0 ≤ H) (hHlog : H ≤ 2 * N / lam * Real.log a)
    (hlog1 : 1 ≤ Real.log a) (hq : 0 ≤ q)
    (hqU : q ≤ a⁻¹ * Real.exp R * (1 + Real.exp 1))
    (hQL : a⁻¹ * Real.exp (-R) ≤ Q) :
    R8EarlyConst p * V * q ^ 2 +
          R8LateFirstConst p * V ^ 2 / N ^ 2 * H * q ^ 2 +
        R8LateSecondConst p * V / N * q ^ 2 * Q⁻¹ ≤
      dependenceDecayCoeff p lam R M * a⁻¹ +
        dependenceLogCoeff p lam R M * (Real.log a / N) := by
  let C : ℝ := Real.exp R * (1 + Real.exp 1)
  let E : ℝ := R8EarlyConst p
  let L : ℝ := R8LateFirstConst p
  let S : ℝ := R8LateSecondConst p
  have hC : 0 < C := by dsimp [C]; positivity
  have hE : 0 ≤ E := R8EarlyConst_nonneg hp hp1
  have hL : 0 ≤ L := R8LateFirstConst_nonneg p
  have hS : 0 ≤ S := R8LateSecondConst_nonneg hp hp1
  have ha0 : 0 ≤ a⁻¹ := inv_nonneg.mpr ha.le
  have hlog : 0 ≤ Real.log a := by linarith
  have hlogN : 0 ≤ Real.log a / N := div_nonneg hlog hN.le
  have hqU' : q ≤ a⁻¹ * C := by simpa only [C, mul_assoc] using hqU
  have hU : 0 ≤ a⁻¹ * C := hq.trans hqU'
  have hq2 : q ^ 2 ≤ (a⁻¹ * C) ^ 2 := pow_le_pow_left₀ hq hqU' 2
  have hV2 : V ^ 2 ≤ (M * a) ^ 2 :=
    pow_le_pow_left₀ hV hVa 2
  have hQpos : 0 < Q := by
    have hd : 0 < a⁻¹ * Real.exp (-R) := by positivity
    exact hd.trans_le hQL
  have hd : 0 < a⁻¹ * Real.exp (-R) := by positivity
  have hQinv : Q⁻¹ ≤ (a⁻¹ * Real.exp (-R))⁻¹ :=
    (inv_le_inv₀ hQpos hd).2 hQL
  have heARLY : E * V * q ^ 2 ≤ E * M * C ^ 2 * a⁻¹ := by
    calc
      E * V * q ^ 2 ≤ E * (M * a) * (a⁻¹ * C) ^ 2 := by gcongr
      _ = E * M * C ^ 2 * a⁻¹ := by field_simp [ha.ne']
  have hLATE1 : L * V ^ 2 / N ^ 2 * H * q ^ 2 ≤
      (2 * L * M ^ 2 * C ^ 2 / lam) * (Real.log a / N) := by
    calc
      L * V ^ 2 / N ^ 2 * H * q ^ 2 ≤
          L * (M * a) ^ 2 / N ^ 2 * (2 * N / lam * Real.log a) *
            (a⁻¹ * C) ^ 2 := by gcongr
      _ = (2 * L * M ^ 2 * C ^ 2 / lam) * (Real.log a / N) := by
        field_simp [ha.ne', hN.ne', hlam.ne']
  have hLATE2 : S * V / N * q ^ 2 * Q⁻¹ ≤
      (S * M * C ^ 2 * Real.exp R) * (Real.log a / N) := by
    have hmain : S * V / N * q ^ 2 * Q⁻¹ ≤
        S * M * C ^ 2 * Real.exp R / N := by
      calc
        S * V / N * q ^ 2 * Q⁻¹ ≤
            S * (M * a) / N * (a⁻¹ * C) ^ 2 *
              (a⁻¹ * Real.exp (-R))⁻¹ := by gcongr
        _ = S * M * C ^ 2 * Real.exp R / N := by
          rw [Real.exp_neg]
          field_simp [ha.ne', hN.ne', (Real.exp_pos R).ne']
    calc
      S * V / N * q ^ 2 * Q⁻¹ ≤ S * M * C ^ 2 * Real.exp R / N := hmain
      _ ≤ S * M * C ^ 2 * Real.exp R * (Real.log a / N) := by
        have hcoef : 0 ≤ S * M * C ^ 2 * Real.exp R := by positivity
        have hdiv : (1 : ℝ) / N ≤ Real.log a / N :=
          div_le_div_of_nonneg_right hlog1 hN.le
        calc
          S * M * C ^ 2 * Real.exp R / N =
              (S * M * C ^ 2 * Real.exp R) * (1 / N) := by ring
          _ ≤ (S * M * C ^ 2 * Real.exp R) * (Real.log a / N) :=
            mul_le_mul_of_nonneg_left hdiv hcoef
  change E * V * q ^ 2 + L * V ^ 2 / N ^ 2 * H * q ^ 2 +
      S * V / N * q ^ 2 * Q⁻¹ ≤ _
  calc
    E * V * q ^ 2 + L * V ^ 2 / N ^ 2 * H * q ^ 2 +
          S * V / N * q ^ 2 * Q⁻¹ ≤
        E * M * C ^ 2 * a⁻¹ +
          (2 * L * M ^ 2 * C ^ 2 / lam) * (Real.log a / N) +
          (S * M * C ^ 2 * Real.exp R) * (Real.log a / N) := by
      exact add_le_add (add_le_add heARLY hLATE1) hLATE2
    _ = dependenceDecayCoeff p lam R M * a⁻¹ +
          dependenceLogCoeff p lam R M * (Real.log a / N) := by
      dsimp [dependenceDecayCoeff, dependenceLogCoeff, E, L, S, C]
      ring

/-- Reindex a natural-position product as a filtered product over `Fin m`.
The selected natural positions are exactly the source's `1,...,m`. -/
lemma prod_fin_positions {m : ℕ} (s : Finset ℕ)
    (hs : ∀ j ∈ s, 1 ≤ j ∧ j ≤ m) (F : ℕ → ℝ) :
    (∏ i : Fin m, if i.val + 1 ∈ s then F (i.val + 1) else 1) =
      ∏ j ∈ s, F j := by
  classical
  let g : Fin m → ℕ := fun i => i.val + 1
  let t : Finset (Fin m) := Finset.univ.filter (fun i => g i ∈ s)
  have hg : Function.Injective g := by
    intro i j hij
    apply Fin.ext
    dsimp [g] at hij
    omega
  have himage : t.image g = s := by
    ext k
    constructor
    · intro hk
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hk
      exact (Finset.mem_filter.mp hi).2
    · intro hk
      obtain ⟨hk1, hkm⟩ := hs k hk
      let i : Fin m := ⟨k - 1, by omega⟩
      have hgi : g i = k := by dsimp [g, i]; omega
      apply Finset.mem_image.mpr
      refine ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hgi⟩
      rwa [hgi]
  calc
    (∏ i : Fin m, if i.val + 1 ∈ s then F (i.val + 1) else 1) =
        ∏ i ∈ t, F (g i) := by
      exact (Finset.prod_filter (s := Finset.univ) (fun i => g i ∈ s)
        (fun i => F (g i))).symm
    _ = ∏ j ∈ s, F j := by
      rw [← himage]
      exact (Finset.prod_image (fun i _hi j _hj hij => hg hij)).symm

lemma sum_fin_positions {m : ℕ} (s : Finset ℕ)
    (hs : ∀ j ∈ s, 1 ≤ j ∧ j ≤ m) (F : ℕ → ℝ) :
    (∑ i : Fin m, if i.val + 1 ∈ s then F (i.val + 1) else 0) =
      ∑ j ∈ s, F j := by
  classical
  let g : Fin m → ℕ := fun i => i.val + 1
  let t : Finset (Fin m) := Finset.univ.filter (fun i => g i ∈ s)
  have hg : Function.Injective g := by
    intro i j hij
    apply Fin.ext
    dsimp [g] at hij
    omega
  have himage : t.image g = s := by
    ext k
    constructor
    · intro hk
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hk
      exact (Finset.mem_filter.mp hi).2
    · intro hk
      obtain ⟨hk1, hkm⟩ := hs k hk
      let i : Fin m := ⟨k - 1, by omega⟩
      have hgi : g i = k := by dsimp [g, i]; omega
      apply Finset.mem_image.mpr
      refine ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hgi⟩
      rwa [hgi]
  calc
    (∑ i : Fin m, if i.val + 1 ∈ s then F (i.val + 1) else 0) =
        ∑ i ∈ t, F (g i) := by
      exact (Finset.sum_filter (s := Finset.univ) (fun i => g i ∈ s)
        (fun i => F (g i))).symm
    _ = ∑ j ∈ s, F j := by
      rw [← himage]
      exact (Finset.sum_image (fun i _hi j _hj hij => hg hij)).symm

/-- The canonical initial window for a subset `J` of the source positions. -/
def selectedInitialWindow {m : ℕ} (s : Finset ℕ) : Window m (Fin m) :=
  initialWindow (fun i => decide (i.val + 1 ∈ s))

/-- Heights on all initial labels; inactive labels have the harmless value 0. -/
def selectedHeight {m : ℕ} (s : Finset ℕ) (x : ℕ → ℝ) : Fin m → ℝ :=
  fun i => if i.val + 1 ∈ s then x (i.val + 1) else 0

/-- PGF arguments on all initial labels; inactive labels have argument 1. -/
def selectedArgument {m : ℕ} (s : Finset ℕ) (z : ℕ → ℝ) : Fin m → ℝ :=
  fun i => if i.val + 1 ∈ s then z (i.val + 1) else 1

lemma independentRemaining_selectedInitialWindow {m : ℕ} (s : Finset ℕ)
    (b : ℝ) (n : Fin (m + 1) → ℕ) (z : Fin (m + 1) → ℝ) :
    independentRemaining b n z 0 (selectedInitialWindow s) =
      ∏ i : Fin (m + 1), if i.val + 1 ∈ s then
        Phi b (m + 1) (n i) (i.val + 1) (z i) else 1 := by
  classical
  unfold independentRemaining selectedInitialWindow initialWindow
  rw [Finset.prod_comm]
  apply Finset.prod_congr rfl
  intro j _hj
  by_cases hj : j.val + 1 ∈ s <;> simp [hj]

/-- R8 at the actual observation times.  Unlike the raw activity estimate,
this conclusion already has the source error shape `a^(-c) + log a / m`.
The fixed-root statement is used below to build the root-free uniform theorem. -/
theorem actual_R8_observationTime_cost {p : NNReal} {t lam a R M : ℝ}
    {m : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hp₀ : 0 < p) (hp₁ : p < 1) (hm : 1 ≤ m)
    (ht : 0 < t)
    (hroot : tiltSum ((p : ℝ) / ((m + 1 : ℕ) : ℝ)) (m + 1) t = 1)
    (hlam : 0 < lam) (hlamroot : (p : ℝ) * (Real.exp lam - 1) = lam)
    (η : Window (m + 1) ι) (n : ι → ℕ) (x z : ι → ℝ)
    (hn : ∀ i, n i = observationTime lam (m + 1) a (x i))
    (hz₀ : ∀ i, 0 ≤ z i) (hz₁ : ∀ i, z i ≤ 1)
    (hM : 0 < M) (ha : 0 < a) (ha1 : 1 ≤ a) (hR : 0 ≤ R)
    (hx : ∀ i, |x i| ≤ R)
    (hV : windowWeight (p : ℝ) lam η ≤ M * a)
    (hLtime : ∀ y : ℝ, |y| ≤ R → 3 * lam ≤ Real.log a + y)
    (hRa : R ≤ Real.log a)
    (hlamlog : lam ≤ rtimeSlope (p : ℝ) lam * Real.log a)
    (hsmall : 3 * rtimeSlope (p : ℝ) lam * Real.log a /
      ((m + 1 : ℕ) : ℝ) ≤ 1)
    (hlog1 : 1 ≤ Real.log a) :
    let b : NNReal := p / ((m + 1 : ℕ) : NNReal)
    let hb : ((m + 1 : ℕ) : NNReal) * b ≤ 1 := birthParam_mul_le p hp₁.le
    0 ≤ independentRemaining (b : ℝ) n z 0 η -
        (∫ ξ, ∏ i, z i ^ familyCount (ξ (n i)) i ∂berwPathMeasure η b hb) ∧
      independentRemaining (b : ℝ) n z 0 η -
        (∫ ξ, ∏ i, z i ^ familyCount (ξ (n i)) i ∂berwPathMeasure η b hb) ≤
      dependenceDecayCoeff (p : ℝ) lam R M *
          a ^ (-observationDecayRate (p : ℝ) lam) +
        dependenceLogCoeff (p : ℝ) lam R M *
          (Real.log a / ((m + 1 : ℕ) : ℝ)) := by
  let b : NNReal := p / ((m + 1 : ℕ) : NNReal)
  let hb : ((m + 1 : ℕ) : NNReal) * b ≤ 1 := birthParam_mul_le p hp₁.le
  let h : ℕ := observationTime lam (m + 1) a (-R)
  let H : ℕ := observationTime lam (m + 1) a R
  let r : ℝ := Real.exp (-t / ((m + 1 : ℕ) : ℝ))
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp₀
  have hp1R : (p : ℝ) < 1 := by exact_mod_cast hp₁
  have hN : (0 : ℝ) < (m + 1 : ℕ) := by positivity
  have hmm : 2 ≤ m + 1 := by omega
  have hNnat : 0 < m + 1 := by omega
  have habsR : |(-R : ℝ)| ≤ R := by simp [abs_of_nonneg hR]
  have hh : 2 * (m + 1) ≤ h := by
    dsimp [h]
    exact two_mul_le_observationTime hNnat hlam (hLtime (-R) habsR)
  have hnh : ∀ i, h ≤ n i := by
    intro i
    rw [hn i]
    dsimp [h]
    apply observationTime_mono hlam hNnat
    have := (abs_le.mp (hx i)).1
    linarith
  have hnH : ∀ i, n i ≤ H := by
    intro i
    rw [hn i]
    dsimp [H]
    apply observationTime_mono hlam hNnat
    exact (abs_le.mp (hx i)).2
  have hmH : m + 1 ≤ H := by
    have hbase := two_mul_le_observationTime
      (lam := lam) (a := a) (x := R) (m := m + 1) hNnat hlam
      (hLtime R (by simp [abs_of_nonneg hR]))
    dsimp [H]
    omega
  have hR8 := actual_R8_dependence_cost hp₀ hp₁ hm ht hroot hlam hlamroot
    η n z hz₀ hz₁ hh hnh hmH hnH
  have hq : 0 ≤ r ^ h := by dsimp [r]; positivity
  have hqU : r ^ h ≤ a⁻¹ * Real.exp R * (1 + Real.exp 1) := by
    dsimp [r, h]
    exact observationTime_pow_le_uniform hpR hp1R hmm ht hroot hlam hlamroot
      ha (by
        have hL : 0 ≤ Real.log a := hR.trans hRa
        linarith) hR habsR hRa hlamlog hsmall
  have hQL : a⁻¹ * Real.exp (-R) ≤ r ^ H := by
    dsimp [r, H]
    exact observationTime_pow_main_le hpR hp1R hmm ht hroot hlam hlamroot
      ha (by have hL : 0 ≤ Real.log a := hR.trans hRa; linarith)
  have hHlog : (H : ℝ) ≤
      2 * ((m + 1 : ℕ) : ℝ) / lam * Real.log a := by
    dsimp [H]
    exact observationTime_cast_le_two_log hlam hNnat hR hRa
  have hnum := R8_rhs_le_dependence_errors
    (p := (p : ℝ)) (lam := lam) (a := a) (R := R) (M := M)
    (V := windowWeight (p : ℝ) lam η) (q := r ^ h) (Q := r ^ H)
    (H := (H : ℝ)) (N := ((m + 1 : ℕ) : ℝ)) hpR hp1R hlam hM ha hN
    (by
      unfold windowWeight
      apply Finset.sum_nonneg
      intro j _hj
      by_cases hj : (η j).isSome
      · simp only [hj, ↓reduceIte]
        have hw : 0 ≤ (p : ℝ) * (((j.val + 1 : ℕ) : ℝ) / (m + 1)) :=
          mul_nonneg hpR.le (by positivity)
        exact hw.trans (mul_pos_le_weight hpR.le hlam.le (by positivity))
      · simp [hj])
    hV (Nat.cast_nonneg H) hHlog hlog1 hq hqU hQL
  have hright : R8EarlyConst (p : ℝ) * windowWeight (p : ℝ) lam η * r ^ (2 * h) +
          R8LateFirstConst (p : ℝ) * windowWeight (p : ℝ) lam η ^ 2 /
            (((m + 1 : ℕ) : ℝ) ^ 2) * (H : ℝ) * r ^ (2 * h) +
        R8LateSecondConst (p : ℝ) * windowWeight (p : ℝ) lam η /
            ((m + 1 : ℕ) : ℝ) * r ^ (2 * h) * (r⁻¹) ^ H ≤
      dependenceDecayCoeff (p : ℝ) lam R M * a⁻¹ +
        dependenceLogCoeff (p : ℝ) lam R M *
          (Real.log a / ((m + 1 : ℕ) : ℝ)) := by
    simpa only [pow_mul', inv_pow] using hnum
  have hinv : a⁻¹ ≤ a ^ (-observationDecayRate (p : ℝ) lam) :=
    inv_le_observationDecayPower hpR hp1R hlam ha ha1
  have hD : 0 ≤ dependenceDecayCoeff (p : ℝ) lam R M :=
    dependenceDecayCoeff_nonneg hpR hp1R hM
  refine ⟨hR8.1, hR8.2.trans (hright.trans ?_)⟩
  exact add_le_add (mul_le_mul_of_nonneg_left hinv hD) le_rfl

lemma windowWeight_selectedInitialWindow {p lam : ℝ} {m : ℕ}
    (s : Finset ℕ) (hs : ∀ j ∈ s, 1 ≤ j ∧ j ≤ m + 1) :
    windowWeight p lam (selectedInitialWindow s : Window (m + 1) (Fin (m + 1))) =
      ∑ j ∈ s, weight p lam ((j : ℝ) / ((m + 1 : ℕ) : ℝ)) := by
  classical
  calc
    windowWeight p lam (selectedInitialWindow s : Window (m + 1) (Fin (m + 1))) =
        ∑ i : Fin (m + 1), if i.val + 1 ∈ s then
          weight p lam (((i.val + 1 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ)) else 0 := by
      unfold windowWeight
      apply Finset.sum_congr rfl
      intro i _hi
      by_cases hi : i.val + 1 ∈ s <;>
        simp [selectedInitialWindow, initialWindow, hi]
    _ = ∑ j ∈ s, weight p lam ((j : ℝ) / ((m + 1 : ℕ) : ℝ)) :=
      sum_fin_positions s hs (fun j => weight p lam ((j : ℝ) / ((m + 1 : ℕ) : ℝ)))

lemma independentRemaining_selected_observationTime {p lam a : ℝ} {m : ℕ}
    (s : Finset ℕ) (x z : ℕ → ℝ)
    (hs : ∀ j ∈ s, 1 ≤ j ∧ j ≤ m + 1) :
    independentRemaining (m := m) (ι := Fin (m + 1)) (p / ((m + 1 : ℕ) : ℝ))
        (fun i : Fin (m + 1) =>
          observationTime lam (m + 1) a (selectedHeight (m := m + 1) s x i))
        (selectedArgument (m := m + 1) s z) 0
        (selectedInitialWindow (m := m + 1) s : Window (m + 1) (Fin (m + 1))) =
      ∏ j ∈ s, Phi (p / ((m + 1 : ℕ) : ℝ)) (m + 1)
        (observationTime lam (m + 1) a (x j)) j (z j) := by
  classical
  rw [independentRemaining_selectedInitialWindow]
  calc
    (∏ i : Fin (m + 1), if i.val + 1 ∈ s then
        Phi (p / ((m + 1 : ℕ) : ℝ)) (m + 1)
          (observationTime lam (m + 1) a (selectedHeight s x i))
          (i.val + 1) (selectedArgument s z i) else 1) =
      ∏ i : Fin (m + 1), if i.val + 1 ∈ s then
        Phi (p / ((m + 1 : ℕ) : ℝ)) (m + 1)
          (observationTime lam (m + 1) a (x (i.val + 1)))
          (i.val + 1) (z (i.val + 1)) else 1 := by
        apply Finset.prod_congr rfl
        intro i _hi
        by_cases hi : i.val + 1 ∈ s <;>
          simp [selectedHeight, selectedArgument, hi]
    _ = _ := prod_fin_positions s hs (fun j =>
      Phi (p / ((m + 1 : ℕ) : ℝ)) (m + 1)
        (observationTime lam (m + 1) a (x j)) j (z j))

/-- Two-set form: `I` determines the occupied initial window, while `J ⊆ I`
alone determines the observation heights and arguments.  Initially occupied
labels outside `J` remain present but have independent factor `Phi ... 1 = 1`. -/
lemma independentRemaining_selected_observationTime_two_sets {p lam a : ℝ} {m : ℕ}
    (I J : Finset ℕ) (x z : ℕ → ℝ) (hJI : J ⊆ I)
    (hJ : ∀ j ∈ J, 1 ≤ j ∧ j ≤ m + 1) :
    independentRemaining (m := m) (ι := Fin (m + 1)) (p / ((m + 1 : ℕ) : ℝ))
        (fun i : Fin (m + 1) =>
          observationTime lam (m + 1) a (selectedHeight (m := m + 1) J x i))
        (selectedArgument (m := m + 1) J z) 0
        (selectedInitialWindow (m := m + 1) I : Window (m + 1) (Fin (m + 1))) =
      ∏ j ∈ J, Phi (p / ((m + 1 : ℕ) : ℝ)) (m + 1)
        (observationTime lam (m + 1) a (x j)) j (z j) := by
  classical
  rw [independentRemaining_selectedInitialWindow]
  calc
    (∏ i : Fin (m + 1), if i.val + 1 ∈ I then
        Phi (p / ((m + 1 : ℕ) : ℝ)) (m + 1)
          (observationTime lam (m + 1) a (selectedHeight J x i))
          (i.val + 1) (selectedArgument J z i) else 1) =
      ∏ i : Fin (m + 1), if i.val + 1 ∈ J then
        Phi (p / ((m + 1 : ℕ) : ℝ)) (m + 1)
          (observationTime lam (m + 1) a (x (i.val + 1)))
          (i.val + 1) (z (i.val + 1)) else 1 := by
        apply Finset.prod_congr rfl
        intro i _hi
        by_cases hiJ : i.val + 1 ∈ J
        · have hiI : i.val + 1 ∈ I := hJI hiJ
          simp [selectedHeight, selectedArgument, hiI, hiJ]
        · by_cases hiI : i.val + 1 ∈ I <;>
            simp [selectedHeight, selectedArgument, hiI, hiJ]
    _ = _ := prod_fin_positions J hJ (fun j =>
      Phi (p / ((m + 1 : ℕ) : ℝ)) (m + 1)
        (observationTime lam (m + 1) a (x j)) j (z j))

/-- Total coefficients after adding the independent-product and dependence
errors.  Both depend only on `p,R,M` once `lam` is constructed from `p`. -/
noncomputable def jointProductDecayCoeff (p lam R M : ℝ) : ℝ :=
  observationProductDecayCoeff p lam R M + dependenceDecayCoeff p lam R M

noncomputable def jointProductLogCoeff (p lam R M : ℝ) : ℝ :=
  observationProductLogCoeff p lam R M + dependenceLogCoeff p lam R M

/-- The equal-sets special case of the actual dependent R10 product.  The
universal `J ⊆ I` theorem below is the source Proposition 4.3. -/
theorem exists_uniform_actual_prod_observationTime_error_equal_sets {p R M : ℝ}
    (hp : 0 < p) (hp1 : p < 1) (hR : 0 < R) (hM : 0 < M) :
    ∃ lam a0 : ℝ, 0 < lam ∧ p * (Real.exp lam - 1) = lam ∧ 1 < a0 ∧
      0 < observationDecayRate p lam ∧ observationDecayRate p lam ≤ 1 ∧
      ∀ (m : ℕ) (a : ℝ), 1 ≤ m → a0 ≤ a → a ≤ ((m + 1 : ℕ) : ℝ) →
        ∀ (s : Finset ℕ) (x z : ℕ → ℝ),
          (∀ j ∈ s, 1 ≤ j ∧ j ≤ m + 1) →
          (∀ j ∈ s, |x j| ≤ R) →
          (∀ j ∈ s, 0 ≤ z j) → (∀ j ∈ s, z j ≤ 1) →
          (∑ j ∈ s, weight p lam ((j : ℝ) / ((m + 1 : ℕ) : ℝ))) ≤ M * a →
          let pn : NNReal := ⟨p, hp.le⟩
          let b : NNReal := pn / ((m + 1 : ℕ) : NNReal)
          let hb : ((m + 1 : ℕ) : NNReal) * b ≤ 1 := birthParam_mul_le pn hp1.le
          |(∫ ξ, ∏ i, selectedArgument s z i ^
                familyCount (ξ (observationTime lam (m + 1) a
                  (selectedHeight s x i))) i
              ∂berwPathMeasure (selectedInitialWindow s :
                Window (m + 1) (Fin (m + 1))) b hb) -
            Real.exp (-(kappa p lam / a) * ∑ j ∈ s,
              (weight p lam ((j : ℝ) / ((m + 1 : ℕ) : ℝ)) * Real.exp (-x j) *
                (1 - geometricPGF p (z j))))| ≤
          jointProductDecayCoeff p lam R M *
              a ^ (-observationDecayRate p lam) +
            jointProductLogCoeff p lam R M *
              (Real.log a / ((m + 1 : ℕ) : ℝ)) := by
  obtain ⟨lam, a0, hlam, hlamroot, ha0, hc, hc1, hind⟩ :=
    exists_uniform_prod_Phi_observationTime_error hp hp1 hR hM
  obtain ⟨ac, hac, hcut⟩ := exists_uniform_observation_cutoffs
    hp hp1 hlam hR.le
  refine ⟨lam, max a0 ac, hlam, hlamroot, ha0.trans_le (le_max_left _ _),
    hc, hc1, ?_⟩
  intro m a hmm ha0a ham s x z hs hx hz0 hz1 hV
  let pn : NNReal := ⟨p, hp.le⟩
  let b : NNReal := pn / ((m + 1 : ℕ) : NNReal)
  let hb : ((m + 1 : ℕ) : NNReal) * b ≤ 1 := birthParam_mul_le pn hp1.le
  let n : Fin (m + 1) → ℕ := fun i =>
    observationTime lam (m + 1) a (selectedHeight s x i)
  let X : Fin (m + 1) → ℝ := selectedHeight s x
  let Z : Fin (m + 1) → ℝ := selectedArgument s z
  let P : ℝ := independentRemaining (b : ℝ) n Z 0 (selectedInitialWindow s)
  let E : ℝ := ∫ ξ, ∏ i, Z i ^ familyCount (ξ (n i)) i
    ∂berwPathMeasure (selectedInitialWindow s : Window (m + 1) (Fin (m + 1))) b hb
  have hmmN : 2 ≤ m + 1 := by omega
  have ha0ind : a0 ≤ a := (le_max_left _ _).trans ha0a
  have hacuta : ac ≤ a := (le_max_right _ _).trans ha0a
  have ha : 0 < a := by linarith [ha0.trans_le ha0ind]
  have ha1 : 1 ≤ a := by linarith [ha0.trans_le ha0ind]
  have hindP := hind (m + 1) a hmmN ha0ind ham s x z hs hx hz0 hz1 hV
  obtain ⟨hsmall, heps, hmain, hLtime, hRa, hlamlog, hlog1⟩ :=
    hcut a (m + 1) hacuta ham hmmN
  have hbR : 0 < p / ((m + 1 : ℕ) : ℝ) := div_pos hp (by positivity)
  have hmb : ((m + 1 : ℕ) : ℝ) * (p / ((m + 1 : ℕ) : ℝ)) < 1 := by
    calc
      ((m + 1 : ℕ) : ℝ) * (p / ((m + 1 : ℕ) : ℝ)) = p := by field_simp
      _ < 1 := hp1
  obtain ⟨t, ⟨ht, hroot⟩, _htunique⟩ :=
    exists_unique_tiltSum_eq_one hbR (by omega : 1 ≤ m + 1) hmb
  have hX : ∀ i, |X i| ≤ R := by
    intro i
    by_cases hi : i.val + 1 ∈ s
    · simpa only [X, selectedHeight, hi, ↓reduceIte] using hx (i.val + 1) hi
    · simp [X, selectedHeight, hi, hR.le]
  have hZ0 : ∀ i, 0 ≤ Z i := by
    intro i
    by_cases hi : i.val + 1 ∈ s
    · simpa only [Z, selectedArgument, hi, ↓reduceIte] using hz0 (i.val + 1) hi
    · simp [Z, selectedArgument, hi]
  have hZ1 : ∀ i, Z i ≤ 1 := by
    intro i
    by_cases hi : i.val + 1 ∈ s
    · simpa only [Z, selectedArgument, hi, ↓reduceIte] using hz1 (i.val + 1) hi
    · simp [Z, selectedArgument, hi]
  have hV' : windowWeight p lam (selectedInitialWindow s :
      Window (m + 1) (Fin (m + 1))) ≤ M * a := by
    rw [windowWeight_selectedInitialWindow s hs]
    exact hV
  have hR8 := actual_R8_observationTime_cost
    (p := pn) (t := t) (lam := lam) (a := a) (R := R) (M := M) (m := m)
    (by exact hp) (by exact hp1) hmm ht hroot hlam hlamroot
    (selectedInitialWindow s : Window (m + 1) (Fin (m + 1))) n X Z
    (fun _ => rfl) hZ0 hZ1 hM ha ha1 hR.le hX hV' hLtime hRa hlamlog hsmall hlog1
  have hprod : P = ∏ j ∈ s, Phi (p / ((m + 1 : ℕ) : ℝ)) (m + 1)
      (observationTime lam (m + 1) a (x j)) j (z j) := by
    dsimp [P, n, Z, b, pn]
    exact independentRemaining_selected_observationTime s x z hs
  have hindP' : |P - Real.exp (-(kappa p lam / a) * ∑ j ∈ s,
      (weight p lam ((j : ℝ) / ((m + 1 : ℕ) : ℝ)) * Real.exp (-x j) *
        (1 - geometricPGF p (z j))))| ≤
      observationProductDecayCoeff p lam R M * a ^ (-observationDecayRate p lam) +
        observationProductLogCoeff p lam R M *
          (Real.log a / ((m + 1 : ℕ) : ℝ)) := by
    rw [hprod]
    exact hindP
  change |E - Real.exp (-(kappa p lam / a) * ∑ j ∈ s,
      (weight p lam ((j : ℝ) / ((m + 1 : ℕ) : ℝ)) * Real.exp (-x j) *
        (1 - geometricPGF p (z j))))| ≤ _
  change 0 ≤ P - E ∧ P - E ≤ _ at hR8
  calc
    |E - Real.exp (-(kappa p lam / a) * ∑ j ∈ s,
        (weight p lam ((j : ℝ) / ((m + 1 : ℕ) : ℝ)) * Real.exp (-x j) *
          (1 - geometricPGF p (z j))))| ≤
        |E - P| + |P - Real.exp (-(kappa p lam / a) * ∑ j ∈ s,
          (weight p lam ((j : ℝ) / ((m + 1 : ℕ) : ℝ)) * Real.exp (-x j) *
            (1 - geometricPGF p (z j))))| := abs_sub_le _ _ _
    _ = (P - E) + |P - Real.exp (-(kappa p lam / a) * ∑ j ∈ s,
          (weight p lam ((j : ℝ) / ((m + 1 : ℕ) : ℝ)) * Real.exp (-x j) *
            (1 - geometricPGF p (z j))))| := by
        rw [abs_sub_comm E P, abs_of_nonneg hR8.1]
    _ ≤ (dependenceDecayCoeff p lam R M * a ^ (-observationDecayRate p lam) +
          dependenceLogCoeff p lam R M * (Real.log a / ((m + 1 : ℕ) : ℝ))) +
        (observationProductDecayCoeff p lam R M * a ^ (-observationDecayRate p lam) +
          observationProductLogCoeff p lam R M *
            (Real.log a / ((m + 1 : ℕ) : ℝ))) := add_le_add hR8.2 hindP'
    _ = jointProductDecayCoeff p lam R M * a ^ (-observationDecayRate p lam) +
          jointProductLogCoeff p lam R M * (Real.log a / ((m + 1 : ℕ) : ℝ)) := by
      dsimp [jointProductDecayCoeff, jointProductLogCoeff]
      ring

/-- **R10 / Proposition 4.3 for the actual dependent BERW expectation.**

The initial occupied positions `I` and the observed positions `J` are separate,
with `J ⊆ I`.  Every label of `I`, including an initially occupied label whose
observation argument is one, contributes to the initial window weight. -/
theorem exists_uniform_actual_prod_observationTime_error {p R M : ℝ}
    (hp : 0 < p) (hp1 : p < 1) (hR : 0 < R) (hM : 0 < M) :
    ∃ lam a0 : ℝ, 0 < lam ∧ p * (Real.exp lam - 1) = lam ∧ 1 < a0 ∧
      0 < observationDecayRate p lam ∧ observationDecayRate p lam ≤ 1 ∧
      ∀ (m : ℕ) (a : ℝ), 1 ≤ m → a0 ≤ a → a ≤ ((m + 1 : ℕ) : ℝ) →
        ∀ (I J : Finset ℕ) (x z : ℕ → ℝ), J ⊆ I →
          (∀ j ∈ I, 1 ≤ j ∧ j ≤ m + 1) →
          (∀ j ∈ J, |x j| ≤ R) →
          (∀ j ∈ J, 0 ≤ z j) → (∀ j ∈ J, z j ≤ 1) →
          (∑ j ∈ I, weight p lam ((j : ℝ) / ((m + 1 : ℕ) : ℝ))) ≤ M * a →
          let pn : NNReal := ⟨p, hp.le⟩
          let b : NNReal := pn / ((m + 1 : ℕ) : NNReal)
          let hb : ((m + 1 : ℕ) : NNReal) * b ≤ 1 := birthParam_mul_le pn hp1.le
          |(∫ ξ, ∏ i, selectedArgument J z i ^
                familyCount (ξ (observationTime lam (m + 1) a
                  (selectedHeight J x i))) i
              ∂berwPathMeasure (selectedInitialWindow I :
                Window (m + 1) (Fin (m + 1))) b hb) -
            Real.exp (-(kappa p lam / a) * ∑ j ∈ J,
              (weight p lam ((j : ℝ) / ((m + 1 : ℕ) : ℝ)) * Real.exp (-x j) *
                (1 - geometricPGF p (z j))))| ≤
          jointProductDecayCoeff p lam R M *
              a ^ (-observationDecayRate p lam) +
            jointProductLogCoeff p lam R M *
              (Real.log a / ((m + 1 : ℕ) : ℝ)) := by
  obtain ⟨lam, a0, hlam, hlamroot, ha0, hc, hc1, hind⟩ :=
    exists_uniform_prod_Phi_observationTime_error hp hp1 hR hM
  obtain ⟨ac, hac, hcut⟩ := exists_uniform_observation_cutoffs
    hp hp1 hlam hR.le
  refine ⟨lam, max a0 ac, hlam, hlamroot, ha0.trans_le (le_max_left _ _),
    hc, hc1, ?_⟩
  intro m a hmm ha0a ham I J x z hJI hI hx hz0 hz1 hV
  have hJ : ∀ j ∈ J, 1 ≤ j ∧ j ≤ m + 1 := fun j hj => hI j (hJI hj)
  let pn : NNReal := ⟨p, hp.le⟩
  let b : NNReal := pn / ((m + 1 : ℕ) : NNReal)
  let hb : ((m + 1 : ℕ) : NNReal) * b ≤ 1 := birthParam_mul_le pn hp1.le
  let n : Fin (m + 1) → ℕ := fun i =>
    observationTime lam (m + 1) a (selectedHeight J x i)
  let X : Fin (m + 1) → ℝ := selectedHeight J x
  let Z : Fin (m + 1) → ℝ := selectedArgument J z
  let P : ℝ := independentRemaining (b : ℝ) n Z 0 (selectedInitialWindow I)
  let E : ℝ := ∫ ξ, ∏ i, Z i ^ familyCount (ξ (n i)) i
    ∂berwPathMeasure (selectedInitialWindow I : Window (m + 1) (Fin (m + 1))) b hb
  have hmmN : 2 ≤ m + 1 := by omega
  have ha0ind : a0 ≤ a := (le_max_left _ _).trans ha0a
  have hacuta : ac ≤ a := (le_max_right _ _).trans ha0a
  have ha : 0 < a := by linarith [ha0.trans_le ha0ind]
  have ha1 : 1 ≤ a := by linarith [ha0.trans_le ha0ind]
  have hweight0 (j : ℕ) :
      0 ≤ weight p lam ((j : ℝ) / ((m + 1 : ℕ) : ℝ)) := by
    have hs0 : 0 ≤ (j : ℝ) / ((m + 1 : ℕ) : ℝ) := by positivity
    exact (mul_nonneg hp.le hs0).trans (mul_pos_le_weight hp.le hlam.le hs0)
  have hVJI : (∑ j ∈ J, weight p lam ((j : ℝ) / ((m + 1 : ℕ) : ℝ))) ≤
      ∑ j ∈ I, weight p lam ((j : ℝ) / ((m + 1 : ℕ) : ℝ)) :=
    Finset.sum_le_sum_of_subset_of_nonneg hJI (fun j _hi _hj => hweight0 j)
  have hVJ : (∑ j ∈ J, weight p lam ((j : ℝ) / ((m + 1 : ℕ) : ℝ))) ≤ M * a :=
    hVJI.trans hV
  have hindP := hind (m + 1) a hmmN ha0ind ham J x z hJ hx hz0 hz1 hVJ
  obtain ⟨hsmall, heps, hmain, hLtime, hRa, hlamlog, hlog1⟩ :=
    hcut a (m + 1) hacuta ham hmmN
  have hbR : 0 < p / ((m + 1 : ℕ) : ℝ) := div_pos hp (by positivity)
  have hmb : ((m + 1 : ℕ) : ℝ) * (p / ((m + 1 : ℕ) : ℝ)) < 1 := by
    calc
      ((m + 1 : ℕ) : ℝ) * (p / ((m + 1 : ℕ) : ℝ)) = p := by field_simp
      _ < 1 := hp1
  obtain ⟨t, ⟨ht, hroot⟩, _htunique⟩ :=
    exists_unique_tiltSum_eq_one hbR (by omega : 1 ≤ m + 1) hmb
  have hX : ∀ i, |X i| ≤ R := by
    intro i
    by_cases hi : i.val + 1 ∈ J
    · simpa only [X, selectedHeight, hi, ↓reduceIte] using hx (i.val + 1) hi
    · simp [X, selectedHeight, hi, hR.le]
  have hZ0 : ∀ i, 0 ≤ Z i := by
    intro i
    by_cases hi : i.val + 1 ∈ J
    · simpa only [Z, selectedArgument, hi, ↓reduceIte] using hz0 (i.val + 1) hi
    · simp [Z, selectedArgument, hi]
  have hZ1 : ∀ i, Z i ≤ 1 := by
    intro i
    by_cases hi : i.val + 1 ∈ J
    · simpa only [Z, selectedArgument, hi, ↓reduceIte] using hz1 (i.val + 1) hi
    · simp [Z, selectedArgument, hi]
  have hV' : windowWeight p lam (selectedInitialWindow I :
      Window (m + 1) (Fin (m + 1))) ≤ M * a := by
    rw [windowWeight_selectedInitialWindow I hI]
    exact hV
  have hR8 := actual_R8_observationTime_cost
    (p := pn) (t := t) (lam := lam) (a := a) (R := R) (M := M) (m := m)
    (by exact hp) (by exact hp1) hmm ht hroot hlam hlamroot
    (selectedInitialWindow I : Window (m + 1) (Fin (m + 1))) n X Z
    (fun _ => rfl) hZ0 hZ1 hM ha ha1 hR.le hX hV' hLtime hRa hlamlog hsmall hlog1
  have hprod : P = ∏ j ∈ J, Phi (p / ((m + 1 : ℕ) : ℝ)) (m + 1)
      (observationTime lam (m + 1) a (x j)) j (z j) := by
    dsimp [P, n, Z, b, pn]
    exact independentRemaining_selected_observationTime_two_sets I J x z hJI hJ
  have hindP' : |P - Real.exp (-(kappa p lam / a) * ∑ j ∈ J,
      (weight p lam ((j : ℝ) / ((m + 1 : ℕ) : ℝ)) * Real.exp (-x j) *
        (1 - geometricPGF p (z j))))| ≤
      observationProductDecayCoeff p lam R M * a ^ (-observationDecayRate p lam) +
        observationProductLogCoeff p lam R M *
          (Real.log a / ((m + 1 : ℕ) : ℝ)) := by
    rw [hprod]
    exact hindP
  change |E - Real.exp (-(kappa p lam / a) * ∑ j ∈ J,
      (weight p lam ((j : ℝ) / ((m + 1 : ℕ) : ℝ)) * Real.exp (-x j) *
        (1 - geometricPGF p (z j))))| ≤ _
  change 0 ≤ P - E ∧ P - E ≤ _ at hR8
  calc
    |E - Real.exp (-(kappa p lam / a) * ∑ j ∈ J,
        (weight p lam ((j : ℝ) / ((m + 1 : ℕ) : ℝ)) * Real.exp (-x j) *
          (1 - geometricPGF p (z j))))| ≤
        |E - P| + |P - Real.exp (-(kappa p lam / a) * ∑ j ∈ J,
          (weight p lam ((j : ℝ) / ((m + 1 : ℕ) : ℝ)) * Real.exp (-x j) *
            (1 - geometricPGF p (z j))))| := abs_sub_le _ _ _
    _ = (P - E) + |P - Real.exp (-(kappa p lam / a) * ∑ j ∈ J,
          (weight p lam ((j : ℝ) / ((m + 1 : ℕ) : ℝ)) * Real.exp (-x j) *
            (1 - geometricPGF p (z j))))| := by
        rw [abs_sub_comm E P, abs_of_nonneg hR8.1]
    _ ≤ (dependenceDecayCoeff p lam R M * a ^ (-observationDecayRate p lam) +
          dependenceLogCoeff p lam R M * (Real.log a / ((m + 1 : ℕ) : ℝ))) +
        (observationProductDecayCoeff p lam R M * a ^ (-observationDecayRate p lam) +
          observationProductLogCoeff p lam R M *
            (Real.log a / ((m + 1 : ℕ) : ℝ))) := add_le_add hR8.2 hindP'
    _ = jointProductDecayCoeff p lam R M * a ^ (-observationDecayRate p lam) +
          jointProductLogCoeff p lam R M * (Real.log a / ((m + 1 : ℕ) : ℝ)) := by
      dsimp [jointProductDecayCoeff, jointProductLogCoeff]
      ring

end Berw.R10
