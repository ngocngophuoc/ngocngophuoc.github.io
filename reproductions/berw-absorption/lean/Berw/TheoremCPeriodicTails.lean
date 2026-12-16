import Berw.TheoremCFiniteStaircase

/-!
# Exact separate tail estimates on the actual disappearance configuration

This file keeps every strict tail indicator separate. It evaluates a marked
strict-tail integral as a sum over `marksAbove`, rewrites a finite staircase as
the finite sum of those actual tail sums, and records the nesting of the
periodic `step2Threshold` mesh. No convergence or target law is assumed.
-/

namespace Berw

open scoped BigOperators Topology
open MeasureTheory Set

set_option autoImplicit false

/-- On the nonnegative half-line, `x ↦ exp (-x)` is 1-Lipschitz. -/
lemma abs_exp_neg_sub_exp_neg_le_of_nonneg {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    |Real.exp (-x) - Real.exp (-y)| ≤ |x - y| := by
  have hone : ∀ {a b : ℝ}, 0 ≤ a → a ≤ b →
      Real.exp (-a) - Real.exp (-b) ≤ b - a := by
    intro a b ha hab
    have hb : 0 ≤ b := ha.trans hab
    have hepos : 0 < Real.exp (-a) := Real.exp_pos _
    have heone : Real.exp (-a) ≤ 1 :=
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr ha)
    have hdnonneg : 0 ≤ 1 - Real.exp (-(b - a)) := by
      have : Real.exp (-(b - a)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sub_nonneg.mpr hab))
      linarith
    have hd : 1 - Real.exp (-(b - a)) ≤ b - a := by
      have h := Real.add_one_le_exp (-(b - a))
      linarith
    have hfactor : Real.exp (-a) - Real.exp (-b) =
        Real.exp (-a) * (1 - Real.exp (-(b - a))) := by
      rw [mul_sub, mul_one, ← Real.exp_add]
      congr 2
      ring
    rw [hfactor]
    calc
      Real.exp (-a) * (1 - Real.exp (-(b - a))) ≤ 1 * (b - a) :=
        mul_le_mul heone hd hdnonneg zero_le_one
      _ = b - a := one_mul _
  by_cases hxy : x ≤ y
  · calc
      |Real.exp (-x) - Real.exp (-y)| = Real.exp (-x) - Real.exp (-y) :=
        abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr (neg_le_neg hxy)))
      _ ≤ y - x := hone hx hxy
      _ = |x - y| := by rw [abs_of_nonpos (sub_nonpos.mpr hxy)]; ring
  · have hyx : y ≤ x := le_of_not_ge hxy
    calc
      |Real.exp (-x) - Real.exp (-y)| = |Real.exp (-y) - Real.exp (-x)| :=
        abs_sub_comm _ _
      _ = Real.exp (-y) - Real.exp (-x) :=
        abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr (neg_le_neg hyx)))
      _ ≤ x - y := hone hy hyx
      _ = |x - y| := (abs_of_nonneg (sub_nonneg.mpr hyx)).symm

section ActualSeparateTails

variable {m : ℕ} {ι P : Type*} [DecidableEq ι] [MeasurableSpace P]
  [MeasurableSingletonClass P]

/-- A position-weighted strict-tail integral is exactly the weighted sum over
actual labels above the threshold. The coefficient can be discontinuous and
can take either sign. -/
lemma integral_disappearancePointMeasure_weightedStrictTailIndicator
    (ξ : ℕ → Window (m + 1) ι) (I : Finset ι) (pos : ι → P)
    (lam memory scale τ : ℝ) (v : P → ℝ) :
    (∫ z, v z.1 * strictTailIndicator τ z.2
        ∂disappearancePointMeasure ξ I pos lam memory scale) =
      ∑ i ∈ marksAbove ξ I pos lam memory scale τ, v (pos i) := by
  classical
  rw [integral_disappearancePointMeasure_any]
  simp only [marksAbove, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i hi
  by_cases h : (τ : WithTop ℝ) <
      rescaledDeathTime lam memory scale (familyDeath ξ i)
  · rw [strictTailIndicator_of_lt h, if_pos h, mul_one]
  · rw [strictTailIndicator_of_not_lt h, if_neg h, mul_zero]

/-- In particular, the unweighted strict-tail integral is exactly the actual
integer tail count, cast to `ℝ`. -/
lemma integral_disappearancePointMeasure_strictTailIndicator
    (ξ : ℕ → Window (m + 1) ι) (I : Finset ι) (pos : ι → P)
    (lam memory scale τ : ℝ) :
    (∫ z, strictTailIndicator τ z.2
        ∂disappearancePointMeasure ξ I pos lam memory scale) =
      (marksAbove ξ I pos lam memory scale τ).card := by
  simpa using integral_disappearancePointMeasure_weightedStrictTailIndicator
    ξ I pos lam memory scale τ (fun _ => (1 : ℝ))

/-- The actual integral of a signed finite staircase is the exact sum of its
separate position-weighted tail sums. -/
lemma integral_disappearancePointMeasure_tailStaircase_eq_tailSums
    (ξ : ℕ → Window (m + 1) ι) (I : Finset ι) (pos : ι → P)
    (lam memory scale : ℝ) (N : ℕ) (τ : ℕ → ℝ) (v : ℕ → P → ℝ) :
    (∫ z, tailStaircase N τ v z.1 z.2
        ∂disappearancePointMeasure ξ I pos lam memory scale) =
      ∑ k : Fin (N + 1),
        ∑ i ∈ marksAbove ξ I pos lam memory scale (τ k),
          tailStaircaseCoefficient N v k (pos i) := by
  classical
  rw [integral_disappearancePointMeasure_tailStaircase_eq_sum]
  apply Finset.sum_congr rfl
  intro k hk
  exact integral_disappearancePointMeasure_weightedStrictTailIndicator
    ξ I pos lam memory scale (τ k) (tailStaircaseCoefficient N v k)

omit [MeasurableSingletonClass P] in
/-- Larger thresholds give smaller actual strict-tail label sets. -/
lemma marksAbove_subset_of_threshold_le
    (ξ : ℕ → Window (m + 1) ι) (I : Finset ι) (pos : ι → P)
    (lam memory scale L K : ℝ) (hLK : L ≤ K) :
    marksAbove ξ I pos lam memory scale K ⊆
      marksAbove ξ I pos lam memory scale L := by
  intro i hi
  rw [mem_marksAbove] at hi ⊢
  exact ⟨hi.1, (WithTop.coe_le_coe.mpr hLK).trans_lt hi.2⟩

omit [MeasurableSingletonClass P] in
/-- Cardinality form of strict-tail monotonicity. -/
lemma card_marksAbove_le_of_threshold_le
    (ξ : ℕ → Window (m + 1) ι) (I : Finset ι) (pos : ι → P)
    (lam memory scale L K : ℝ) (hLK : L ≤ K) :
    (marksAbove ξ I pos lam memory scale K).card ≤
      (marksAbove ξ I pos lam memory scale L).card :=
  Finset.card_le_card
    (marksAbove_subset_of_threshold_le ξ I pos lam memory scale L K hLK)

/-- Nonnegative tests have nonnegative actual configuration integrals. -/
lemma integral_disappearancePointMeasure_nonneg_of_nonneg
    (ξ : ℕ → Window (m + 1) ι) (I : Finset ι) (pos : ι → P)
    (lam memory scale : ℝ) (g : P × WithTop ℝ → ℝ)
    (hg : ∀ z, 0 ≤ g z) :
    0 ≤ ∫ z, g z ∂disappearancePointMeasure ξ I pos lam memory scale := by
  rw [integral_disappearancePointMeasure_any]
  exact Finset.sum_nonneg fun i hi => hg _

/-- The Laplace perturbation estimate on an actual disappearance
configuration. Both tests are nonnegative and vanish at and below `L`; above
`L` they differ by at most `ε`. The right side uses the genuine strict-tail
count, including points at `+∞`. -/
lemma abs_exp_neg_integral_sub_exp_neg_integral_le_card
    (ξ : ℕ → Window (m + 1) ι) (I : Finset ι) (pos : ι → P)
    (lam memory scale L ε : ℝ) (hε : 0 ≤ ε)
    (g h : P × WithTop ℝ → ℝ) (hg0 : ∀ z, 0 ≤ g z) (hh0 : ∀ z, 0 ≤ h z)
    (hg : ∀ z, z.2 ≤ (L : WithTop ℝ) → g z = 0)
    (hh : ∀ z, z.2 ≤ (L : WithTop ℝ) → h z = 0)
    (happrox : ∀ z, (L : WithTop ℝ) < z.2 → |g z - h z| ≤ ε) :
    |Real.exp (-(∫ z, g z ∂disappearancePointMeasure ξ I pos lam memory scale)) -
      Real.exp (-(∫ z, h z ∂disappearancePointMeasure ξ I pos lam memory scale))| ≤
        ε * (marksAbove ξ I pos lam memory scale L).card := by
  calc
    |Real.exp (-(∫ z, g z ∂disappearancePointMeasure ξ I pos lam memory scale)) -
        Real.exp (-(∫ z, h z ∂disappearancePointMeasure ξ I pos lam memory scale))| ≤
      |(∫ z, g z ∂disappearancePointMeasure ξ I pos lam memory scale) -
        ∫ z, h z ∂disappearancePointMeasure ξ I pos lam memory scale| :=
      abs_exp_neg_sub_exp_neg_le_of_nonneg
        (integral_disappearancePointMeasure_nonneg_of_nonneg
          ξ I pos lam memory scale g hg0)
        (integral_disappearancePointMeasure_nonneg_of_nonneg
          ξ I pos lam memory scale h hh0)
    _ ≤ ε * (marksAbove ξ I pos lam memory scale L).card :=
      integral_disappearancePointMeasure_approx_le ξ I pos lam memory scale
        L ε hε g h hg hh happrox

end ActualSeparateTails

section PeriodicMesh

/-- The finite periodic mesh thresholds are increasing. -/
lemma step2Threshold_mono {L : ℝ} {N k l : ℕ} (hkl : k ≤ l) (hl : l ≤ N) :
    step2Threshold L N k ≤ step2Threshold L N l := by
  apply WithTop.coe_le_coe.mp
  rw [← step2Height_eq_coe_threshold (hkl.trans hl),
    ← step2Height_eq_coe_threshold hl]
  exact step2Height_mono hkl hl

/-- Along the periodic Step-2 mesh, every later actual tail label set is
contained in the earlier one. -/
lemma marksAbove_step2Threshold_subset
    {m : ℕ} {ι P : Type*} [DecidableEq ι] [MeasurableSpace P]
    [MeasurableSingletonClass P]
    (ξ : ℕ → Window (m + 1) ι) (I : Finset ι) (pos : ι → P)
    (lam memory scale L : ℝ) {N k l : ℕ} (hkl : k ≤ l) (hl : l ≤ N) :
    marksAbove ξ I pos lam memory scale (step2Threshold L N l) ⊆
      marksAbove ξ I pos lam memory scale (step2Threshold L N k) :=
  marksAbove_subset_of_threshold_le ξ I pos lam memory scale _ _
    (step2Threshold_mono hkl hl)

/-- All periodic mesh tail counts through `N` are bounded by the single
lowest-threshold count. -/
lemma card_marksAbove_step2Threshold_le_zero
    {m : ℕ} {ι P : Type*} [DecidableEq ι] [MeasurableSpace P]
    [MeasurableSingletonClass P]
    (ξ : ℕ → Window (m + 1) ι) (I : Finset ι) (pos : ι → P)
    (lam memory scale L : ℝ) {N k : ℕ} (hk : k ≤ N) :
    (marksAbove ξ I pos lam memory scale (step2Threshold L N k)).card ≤
      (marksAbove ξ I pos lam memory scale (step2Threshold L N 0)).card :=
  Finset.card_le_card (marksAbove_step2Threshold_subset ξ I pos
    lam memory scale L (Nat.zero_le k) hk)

end PeriodicMesh

end Berw

#print axioms Berw.abs_exp_neg_sub_exp_neg_le_of_nonneg
#print axioms Berw.integral_disappearancePointMeasure_weightedStrictTailIndicator
#print axioms Berw.integral_disappearancePointMeasure_strictTailIndicator
#print axioms Berw.integral_disappearancePointMeasure_tailStaircase_eq_tailSums
#print axioms Berw.step2Threshold_mono
#print axioms Berw.marksAbove_step2Threshold_subset
#print axioms Berw.card_marksAbove_step2Threshold_le_zero
#print axioms Berw.integral_disappearancePointMeasure_nonneg_of_nonneg
#print axioms Berw.abs_exp_neg_integral_sub_exp_neg_integral_le_card
