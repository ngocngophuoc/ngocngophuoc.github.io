import Berw.Thresholds
import Berw.RenewalPhi
import Berw.Window

/-!
# Independent label thinning and random-window mixing

This file formalizes the label-randomization step in the proof of Theorem B of
`BERW_absorption.tex`. A selected label is assigned argument `z`; an
unselected label is assigned argument zero. The choices are independent
Bernoulli(`y`) variables. No product approximation (R10) is assumed here.
-/

namespace Berw

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators unitInterval Topology

variable {ι : Type*}

/-- Independent Bernoulli(`y`) selections of the initial family labels. -/
noncomputable def labelThinningMeasure [Fintype ι] (y : I) : Measure (ι → Bool) :=
  Measure.pi fun _i : ι => Ber(true, false, y)

instance [Fintype ι] (y : I) :
    IsProbabilityMeasure (labelThinningMeasure (ι := ι) y) := by
  unfold labelThinningMeasure
  infer_instance

/-- Labels whose current family is nonempty (`K_n` is their cardinality). -/
def nonemptyLabels [Fintype ι] [DecidableEq ι] (A : ι → ℕ) : Finset ι :=
  Finset.univ.filter fun i => A i ≠ 0

/-- Total current population over all labelled families. -/
def totalFamilyCount [Fintype ι] (A : ι → ℕ) : ℕ := ∑ i, A i

/-- The random weighted sum obtained by retaining each weight independently
with probability `y`. -/
def thinnedWeight [Fintype ι] (c : ι → ℝ) (b : ι → Bool) : ℝ :=
  ∑ i, if b i then c i else 0

private lemma integral_bool_selected (y : I) (f : Bool → ℝ) :
    (∫ b, f b ∂Ber(true, false, y)) =
      (y : ℝ) * f true + (1 - (y : ℝ)) * f false := by
  simpa [smul_eq_mul] using
    (integral_bernoulliMeasure true false y f)

/-- Exact expectation of a product under independent label selection. -/
lemma integral_labelThinning_prod [Fintype ι] (y : I) (f : ι → Bool → ℝ) :
    (∫ b, ∏ i, f i (b i) ∂labelThinningMeasure y) =
      ∏ i, ∫ u, f i u ∂Ber(true, false, y) := by
  exact integral_fintype_prod_eq_prod f

/-- **Theorem B thinning identity.** Conditional on all current family counts,
independently assigning `z` with probability `y` and zero otherwise gives
exactly `y^(K) z^(A)`. Lean's `0^0 = 1` is the manuscript's convention. -/
lemma integral_labelThinning_pgf [Fintype ι] [DecidableEq ι]
    (y : I) (z : ℝ) (A : ι → ℕ) :
    (∫ b, ∏ i, (if b i then z else 0) ^ (A i) ∂labelThinningMeasure y) =
      (y : ℝ) ^ (nonemptyLabels A).card * z ^ (totalFamilyCount A) := by
  classical
  rw [integral_labelThinning_prod y (fun i u => (if u then z else 0) ^ (A i))]
  have hfactor (i : ι) :
      (∫ u, (if u then z else 0) ^ (A i) ∂Ber(true, false, y)) =
        if A i = 0 then 1 else (y : ℝ) * z ^ (A i) := by
    rw [integral_bool_selected]
    by_cases hi : A i = 0
    · simp [hi]
    · simp [hi]
  simp_rw [hfactor]
  rw [show (∏ i, if A i = 0 then 1 else (y : ℝ) * z ^ (A i)) =
      ∏ i ∈ nonemptyLabels A, (y : ℝ) * z ^ (A i) by
    unfold nonemptyLabels
    rw [Finset.prod_filter]
    apply Finset.prod_congr rfl
    intro i _hi
    by_cases hi : A i = 0 <;> simp [hi]]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_pow_eq_pow_sum]
  congr 2
  simp only [nonemptyLabels, totalFamilyCount, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i _hi
  by_cases hi : A i = 0 <;> simp [hi]

/-- The exact Laplace transform of the independent weighted sum. -/
lemma integral_exp_neg_thinnedWeight [Fintype ι] (y : I) (c : ι → ℝ) :
    (∫ b, Real.exp (-thinnedWeight c b) ∂labelThinningMeasure y) =
      ∏ i, ((1 - (y : ℝ)) + (y : ℝ) * Real.exp (-c i)) := by
  classical
  have hfun (b : ι → Bool) :
      Real.exp (-thinnedWeight c b) =
        ∏ i, Real.exp (-(if b i then c i else 0)) := by
    rw [← Real.exp_sum]
    congr 1
    simp only [thinnedWeight, Finset.sum_neg_distrib]
  simp_rw [hfun]
  rw [integral_labelThinning_prod y (fun i u => Real.exp (-(if u then c i else 0)))]
  apply Finset.prod_congr rfl
  intro i _hi
  rw [integral_bool_selected]
  simp
  ring

private lemma integral_thinned_coordinate [Fintype ι] (y : I) (c : ι → ℝ) (i : ι) :
    (∫ b, (if b i then c i else 0) ∂labelThinningMeasure y) = (y : ℝ) * c i := by
  unfold labelThinningMeasure
  exact (integral_comp_eval (X := fun _ : ι => Bool)
    (μ := fun _ : ι => Ber(true, false, y)) (i := i)
    (f := fun u : Bool => if u then c i else 0)
    (measurable_of_finite _).aestronglyMeasurable).trans (by
      rw [integral_bool_selected]
      simp)

/-- Exact mean of the random weighted sum. -/
lemma integral_thinnedWeight [Fintype ι] (y : I) (c : ι → ℝ) :
    (∫ b, thinnedWeight c b ∂labelThinningMeasure y) =
      (y : ℝ) * ∑ i, c i := by
  classical
  simp only [thinnedWeight]
  rw [integral_finsetSum]
  · simp_rw [integral_thinned_coordinate]
    rw [← Finset.mul_sum]
  · intro i _hi
    unfold labelThinningMeasure
    exact integrable_comp_eval (X := fun _ : ι => Bool)
      (μ := fun _ : ι => Ber(true, false, y)) (i := i)
      (f := fun u : Bool => if u then c i else 0) .of_finite

private lemma variance_selected_coordinate (y : I) (c : ℝ) :
    variance (fun b : Bool => if b then c else 0) Ber(true, false, y) =
      (y : ℝ) * (1 - (y : ℝ)) * c ^ 2 := by
  rw [variance_eq_integral (measurable_of_finite _).aemeasurable]
  simp only [integral_bool_selected]
  simp
  ring

/-- Exact variance of the random weighted sum, using independence of the
label coordinates. -/
lemma variance_thinnedWeight [Fintype ι] (y : I) (c : ι → ℝ) :
    variance (thinnedWeight c) (labelThinningMeasure y) =
      (y : ℝ) * (1 - (y : ℝ)) * ∑ i, c i ^ 2 := by
  classical
  have hmem (i : ι) : MemLp (fun u : Bool => if u then c i else 0) 2
      Ber(true, false, y) := by
    exact memLp_of_bounded (a := -|c i|) (b := |c i|)
      (Filter.Eventually.of_forall fun u => by
        cases u <;> simp [neg_abs_le, le_abs_self])
      (measurable_of_finite _).aestronglyMeasurable 2
  have hfun : thinnedWeight c = ∑ i, fun b : ι → Bool => if b i then c i else 0 := by
    ext b
    simp [thinnedWeight]
  rw [hfun]
  rw [show variance (∑ i, fun b : ι → Bool => if b i then c i else 0)
      (labelThinningMeasure y) =
      ∑ i, variance (fun u : Bool => if u then c i else 0) Ber(true, false, y) by
    unfold labelThinningMeasure
    exact variance_sum_pi (ι := ι) (μ := fun _ : ι => Ber(true, false, y))
      (X := fun i u => if u then c i else 0) hmem]
  simp_rw [variance_selected_coordinate]
  rw [← Finset.mul_sum]

/-- The same thinning identity for the actual finite BERW window.  The total
exponent is exactly `occupancy`, by `sum_familyCount`. -/
lemma integral_labelThinning_window_pgf {m : ℕ} [Fintype ι] [DecidableEq ι]
    (y : I) (z : ℝ) (η : Window m ι) :
    (∫ b, ∏ i, (if b i then z else 0) ^ (familyCount η i)
      ∂labelThinningMeasure y) =
      (y : ℝ) ^ (nonemptyLabels (familyCount η)).card * z ^ occupancy η := by
  rw [integral_labelThinning_pgf y z (familyCount η)]
  rw [show totalFamilyCount (familyCount η) = occupancy η by
    simpa [totalFamilyCount] using sum_familyCount η]

/-- A weight taking value `c i` on a selected label and `d i` otherwise. -/
def twoChoiceWeight [Fintype ι] (c d : ι → ℝ) (b : ι → Bool) : ℝ :=
  ∑ i, if b i then c i else d i

private lemma integral_twoChoice_coordinate [Fintype ι] (y : I)
    (c d : ι → ℝ) (i : ι) :
    (∫ b, (if b i then c i else d i) ∂labelThinningMeasure y) =
      (y : ℝ) * c i + (1 - (y : ℝ)) * d i := by
  unfold labelThinningMeasure
  exact (integral_comp_eval (X := fun _ : ι => Bool)
    (μ := fun _ : ι => Ber(true, false, y)) (i := i)
    (f := fun u : Bool => if u then c i else d i)
    (measurable_of_finite _).aestronglyMeasurable).trans (by
      rw [integral_bool_selected]
      simp)

/-- Exact expectation of a two-valued independent weighted sum. -/
lemma integral_twoChoiceWeight [Fintype ι] (y : I) (c d : ι → ℝ) :
    (∫ b, twoChoiceWeight c d b ∂labelThinningMeasure y) =
      (y : ℝ) * ∑ i, c i + (1 - (y : ℝ)) * ∑ i, d i := by
  classical
  simp only [twoChoiceWeight]
  rw [integral_finsetSum]
  · simp_rw [integral_twoChoice_coordinate]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  · intro i _hi
    unfold labelThinningMeasure
    exact integrable_comp_eval (X := fun _ : ι => Bool)
      (μ := fun _ : ι => Ber(true, false, y)) (i := i)
      (f := fun u : Bool => if u then c i else d i) .of_finite

private lemma variance_twoChoice_coordinate (y : I) (c d : ℝ) :
    variance (fun b : Bool => if b then c else d) Ber(true, false, y) =
      (y : ℝ) * (1 - (y : ℝ)) * (c - d) ^ 2 := by
  rw [variance_eq_integral (measurable_of_finite _).aemeasurable]
  simp only [integral_bool_selected]
  simp
  ring

/-- Exact variance of a two-valued independent weighted sum. -/
lemma variance_twoChoiceWeight [Fintype ι] (y : I) (c d : ι → ℝ) :
    variance (twoChoiceWeight c d) (labelThinningMeasure y) =
      (y : ℝ) * (1 - (y : ℝ)) * ∑ i, (c i - d i) ^ 2 := by
  classical
  have hmem (i : ι) : MemLp (fun u : Bool => if u then c i else d i) 2
      Ber(true, false, y) := by
    exact memLp_of_bounded (a := min (c i) (d i)) (b := max (c i) (d i))
      (Filter.Eventually.of_forall fun u => by
        cases u
        · exact ⟨min_le_right _ _, le_max_right _ _⟩
        · exact ⟨min_le_left _ _, le_max_left _ _⟩)
      (measurable_of_finite _).aestronglyMeasurable 2
  have hfun : twoChoiceWeight c d =
      ∑ i, fun b : ι → Bool => if b i then c i else d i := by
    ext b
    simp [twoChoiceWeight]
  rw [hfun]
  rw [show variance (∑ i, fun b : ι → Bool => if b i then c i else d i)
      (labelThinningMeasure y) =
      ∑ i, variance (fun u : Bool => if u then c i else d i) Ber(true, false, y) by
    unfold labelThinningMeasure
    exact variance_sum_pi (ι := ι) (μ := fun _ : ι => Ber(true, false, y))
      (X := fun i u => if u then c i else d i) hmem]
  simp_rw [variance_twoChoice_coordinate]
  rw [← Finset.mul_sum]

/-- Exact Laplace transform of a two-valued independent weighted sum. -/
lemma integral_exp_neg_twoChoiceWeight [Fintype ι] (y : I) (c d : ι → ℝ) :
    (∫ b, Real.exp (-twoChoiceWeight c d b) ∂labelThinningMeasure y) =
      ∏ i, ((y : ℝ) * Real.exp (-c i) +
        (1 - (y : ℝ)) * Real.exp (-d i)) := by
  classical
  have hfun (b : ι → Bool) :
      Real.exp (-twoChoiceWeight c d b) =
        ∏ i, Real.exp (-(if b i then c i else d i)) := by
    rw [← Real.exp_sum]
    congr 1
    simp only [twoChoiceWeight, Finset.sum_neg_distrib]
  simp_rw [hfun]
  rw [integral_labelThinning_prod y
    (fun i u => Real.exp (-(if u then c i else d i)))]
  apply Finset.prod_congr rfl
  intro i _hi
  rw [integral_bool_selected]
  simp

/-- The random exponent `D` in the proof of Theorem B.  Selection assigns the
geometric argument `z`; otherwise the argument is zero and `g(0) = 0`, so the
unselected weight is one times `1-g(0)`. -/
noncomputable def theoremBExponent [Fintype ι] (p kappa a x z : ℝ)
    (w : ι → ℝ) (b : ι → Bool) : ℝ :=
  twoChoiceWeight
    (fun i => (kappa * Real.exp (-x) / a) * w i * (1 - geometricPGF p z))
    (fun i => (kappa * Real.exp (-x) / a) * w i) b

/-- Exact mean `E D = κ e^(-x) (V/a) (1-y*g(z))`. -/
lemma integral_theoremBExponent [Fintype ι] (p kappa a x z : ℝ)
    (w : ι → ℝ) (y : I) :
    (∫ b, theoremBExponent p kappa a x z w b ∂labelThinningMeasure y) =
      kappa * Real.exp (-x) * ((∑ i, w i) / a) *
        (1 - (y : ℝ) * geometricPGF p z) := by
  simp only [theoremBExponent]
  rw [integral_twoChoiceWeight]
  have hsum (q : ℝ) :
      (∑ i, (kappa * Real.exp (-x) / a) * w i * q) =
        (kappa * Real.exp (-x) / a) * (∑ i, w i) * q := by
    rw [← Finset.sum_mul, ← Finset.mul_sum]
  rw [hsum, ← Finset.mul_sum]
  ring

/-- Exact variance of the manuscript's exponent `D`. -/
lemma variance_theoremBExponent [Fintype ι] (p kappa a x z : ℝ)
    (w : ι → ℝ) (y : I) :
    variance (theoremBExponent p kappa a x z w) (labelThinningMeasure y) =
      (y : ℝ) * (1 - (y : ℝ)) *
        ((kappa * Real.exp (-x) / a) * geometricPGF p z) ^ 2 *
          ∑ i, w i ^ 2 := by
  unfold theoremBExponent
  rw [variance_twoChoiceWeight]
  have hterm (i : ι) :
      ((kappa * Real.exp (-x) / a) * w i * (1 - geometricPGF p z) -
        (kappa * Real.exp (-x) / a) * w i) ^ 2 =
      (((kappa * Real.exp (-x) / a) * geometricPGF p z) ^ 2) * w i ^ 2 := by
    ring
  simp_rw [hterm]
  rw [← Finset.mul_sum]
  ring

/-- The manuscript's variance bound up to the constant multiplying
`a^(-2) * ∑ w_i^2`. -/
lemma variance_theoremBExponent_le_sq_weight_sum [Fintype ι]
    (p kappa a x z : ℝ) (w : ι → ℝ) (y : I) :
    variance (theoremBExponent p kappa a x z w) (labelThinningMeasure y) ≤
      ((kappa * Real.exp (-x) / a) * geometricPGF p z) ^ 2 * ∑ i, w i ^ 2 := by
  rw [variance_theoremBExponent]
  have hy0 : 0 ≤ (y : ℝ) := y.2.1
  have hy1 : (y : ℝ) ≤ 1 := y.2.2
  have hy : (y : ℝ) * (1 - (y : ℝ)) ≤ 1 := by nlinarith
  have hnonneg : 0 ≤ ((kappa * Real.exp (-x) / a) * geometricPGF p z) ^ 2 *
      ∑ i, w i ^ 2 :=
    mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun i _hi => sq_nonneg (w i))
  calc
    (y : ℝ) * (1 - (y : ℝ)) *
        ((kappa * Real.exp (-x) / a) * geometricPGF p z) ^ 2 * ∑ i, w i ^ 2 =
      ((y : ℝ) * (1 - (y : ℝ))) *
        (((kappa * Real.exp (-x) / a) * geometricPGF p z) ^ 2 * ∑ i, w i ^ 2) := by
          ring
    _ ≤ 1 * (((kappa * Real.exp (-x) / a) * geometricPGF p z) ^ 2 *
        ∑ i, w i ^ 2) := mul_le_mul_of_nonneg_right hy hnonneg
    _ = ((kappa * Real.exp (-x) / a) * geometricPGF p z) ^ 2 * ∑ i, w i ^ 2 :=
      one_mul _

/-- Positional weights in `[0,1]` satisfy `∑ w_i^2 ≤ V`, the second
inequality in the manuscript's variance estimate. -/
lemma sum_sq_le_sum_of_weights_mem_Icc [Fintype ι] (w : ι → ℝ)
    (hw : ∀ i, w i ∈ Set.Icc (0 : ℝ) 1) : ∑ i, w i ^ 2 ≤ ∑ i, w i := by
  apply Finset.sum_le_sum
  intro i _hi
  have hi := hw i
  nlinarith [hi.1, hi.2]

/-- Combined `Var(D) = O(V/a^2)` form, with the exact constant displayed. -/
lemma variance_theoremBExponent_le_weight_sum [Fintype ι]
    (p kappa a x z : ℝ) (w : ι → ℝ) (y : I)
    (hw : ∀ i, w i ∈ Set.Icc (0 : ℝ) 1) :
    variance (theoremBExponent p kappa a x z w) (labelThinningMeasure y) ≤
      ((kappa * Real.exp (-x) / a) * geometricPGF p z) ^ 2 * ∑ i, w i := by
  calc
    variance (theoremBExponent p kappa a x z w) (labelThinningMeasure y) ≤
        ((kappa * Real.exp (-x) / a) * geometricPGF p z) ^ 2 * ∑ i, w i ^ 2 :=
      variance_theoremBExponent_le_sq_weight_sum p kappa a x z w y
    _ ≤ ((kappa * Real.exp (-x) / a) * geometricPGF p z) ^ 2 * ∑ i, w i :=
      mul_le_mul_of_nonneg_left (sum_sq_le_sum_of_weights_mem_Icc w hw) (sq_nonneg _)

/-- The exact independent-product Laplace law of `D`, a useful alternative to
leaving any random-exponent assertion as an assumption. -/
lemma integral_exp_neg_theoremBExponent [Fintype ι] (p kappa a x z : ℝ)
    (w : ι → ℝ) (y : I) :
    (∫ b, Real.exp (-theoremBExponent p kappa a x z w b)
      ∂labelThinningMeasure y) =
      ∏ i, ((y : ℝ) *
          Real.exp (-((kappa * Real.exp (-x) / a) * w i *
            (1 - geometricPGF p z))) +
        (1 - (y : ℝ)) * Real.exp (-((kappa * Real.exp (-x) / a) * w i))) := by
  exact integral_exp_neg_twoChoiceWeight (ι := ι) y _ _

end Berw
