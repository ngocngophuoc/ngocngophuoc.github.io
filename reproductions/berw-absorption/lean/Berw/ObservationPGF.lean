import Berw.Window
import Berw.FamilyMoments
import Berw.PolynomialComparison
import Berw.ConditionalComparison

/-!
# Observation-time generating functions for the labelled BERW window

This file instantiates the comparison argument for the actual finite PMF
trajectory from `Berw.Window`.  No independence or comparison inequality is
assumed for the BERW trajectory.
-/

namespace Berw

open MeasureTheory Set
open scoped BigOperators

local instance optionFinMeasurableSpaceObs (m : ℕ) :
    MeasurableSpace (Option (Fin m)) := ⊤

local instance windowMeasurableSpaceObs (m : ℕ) (ι : Type*) :
    MeasurableSpace (Window m ι) := ⊤

/-- The independent-family product attached to all physical entries of a
window.  A zero-based slot `j` has `j + 1` opportunities to be copied. -/
noncomputable def remainingProduct {m : ℕ} {ι : Type*} (b : ℝ) (n : ℕ) (z : ℝ)
    (η : Window (m + 1) ι) : ℝ :=
  ∏ j, if (η j).isSome then Phi b (m + 1) n (j.val + 1) z else 1

/-- The product after the parent lifetimes have been reduced by one, but
before accounting for deletion or for the possible newborn. -/
noncomputable def reducedProduct {m : ℕ} {ι : Type*} (b : ℝ) (n : ℕ) (z : ℝ)
    (η : Window (m + 1) ι) : ℝ :=
  ∏ j, if (η j).isSome then Phi b (m + 1) n j.val z else 1

/-- Total potential-newborn weight per currently active entry. -/
noncomputable def newbornWeight {m : ℕ} (b : ℝ) (n : ℕ) (z : ℝ) : ℝ :=
  b * (1 - Phi b (m + 1) n (m + 1) z)

lemma Phi_mem_Icc {b : ℝ} (hb : 0 ≤ b) {m : ℕ} (hm : 0 < m)
    (n j : ℕ) {z : ℝ} (hz₀ : 0 ≤ z) (hz₁ : z ≤ 1) :
    Phi b m n j z ∈ Icc (0 : ℝ) 1 := by
  rw [Phi_eq_H_div hb m n j hz₀ hz₁]
  have hden_one : 1 ≤ H b m n z := one_le_H hb m n hz₀ hz₁
  have hden : 0 < H b m n z := by linarith
  have hnum_zero : 0 ≤ H b m ((n : ℤ) - j) z := by
    by_cases hn : 0 ≤ (n : ℤ) - j
    · have h := one_le_H hb m ((n : ℤ) - j).toNat hz₀ hz₁
      simpa only [Int.toNat_of_nonneg hn] using (show 0 ≤ H b m (((n : ℤ) - j).toNat : ℤ) z by linarith)
    · have hn' : (n : ℤ) - j < 0 := by omega
      simp only [H, B_neg b m hn']
      nlinarith
  have hnum_le : H b m ((n : ℤ) - j) z ≤ H b m n z := by
    by_cases hn : 0 ≤ (n : ℤ) - j
    · have hB : B b m ((n : ℤ) - j) ≤ B b m n :=
        B_int_mono hb hm (by omega)
      unfold H
      nlinarith [mul_nonneg (sub_nonneg.mpr hz₁) (sub_nonneg.mpr hB)]
    · have hn' : (n : ℤ) - j < 0 := by omega
      simp only [H, B_neg b m hn']
      nlinarith [mul_nonneg (sub_nonneg.mpr hz₁)
        (le_trans zero_le_one (one_le_B hb m n))]
  exact ⟨div_nonneg hnum_zero hden.le, (div_le_one hden).2 hnum_le⟩

lemma newbornWeight_nonneg {m : ℕ} {b : ℝ} (hb : 0 ≤ b) (n : ℕ)
    {z : ℝ} (hz₀ : 0 ≤ z) (hz₁ : z ≤ 1) :
    0 ≤ newbornWeight (m := m) b n z := by
  unfold newbornWeight
  exact mul_nonneg hb (sub_nonneg.mpr (Phi_mem_Icc hb (Nat.succ_pos m) n (m + 1) hz₀ hz₁).2)

lemma reducedProduct_nonneg {m : ℕ} {ι : Type*} {b : ℝ} (hb : 0 ≤ b)
    (n : ℕ) {z : ℝ} (hz₀ : 0 ≤ z) (hz₁ : z ≤ 1) (η : Window (m + 1) ι) :
    0 ≤ reducedProduct b n z η := by
  classical
  unfold reducedProduct
  apply Finset.prod_nonneg
  intro j _hj
  by_cases h : (η j).isSome
  · simp only [h, ↓reduceIte]
    exact (Phi_mem_Icc hb (Nat.succ_pos m) n j.val hz₀ hz₁).1
  · simp [h]

lemma reducedProduct_le_one {m : ℕ} {ι : Type*} {b : ℝ} (hb : 0 ≤ b)
    (n : ℕ) {z : ℝ} (hz₀ : 0 ≤ z) (hz₁ : z ≤ 1) (η : Window (m + 1) ι) :
    reducedProduct b n z η ≤ 1 := by
  classical
  unfold reducedProduct
  apply Finset.prod_le_one
  · intro j _hj
    by_cases h : (η j).isSome
    · simp only [h, ↓reduceIte]
      exact (Phi_mem_Icc hb (Nat.succ_pos m) n j.val hz₀ hz₁).1
    · simp [h]
  · intro j _hj
    by_cases h : (η j).isSome
    · simp only [h, ↓reduceIte]
      exact (Phi_mem_Icc hb (Nat.succ_pos m) n j.val hz₀ hz₁).2
    · simp [h]

/-- Finite expectation commutes with the PMF monad.  This is the exact
law-of-total-expectation step used for `trajectory`. -/
lemma PMF.integral_bind_fintype {α β : Type*} [Fintype α] [Fintype β]
    [MeasurableSpace α] [MeasurableSingletonClass α]
    [MeasurableSpace β] [MeasurableSingletonClass β]
    (p : PMF α) (q : α → PMF β) (f : β → ℝ) :
    (∫ b, f b ∂(p.bind q).toMeasure) =
      ∫ a, (∫ b, f b ∂(q a).toMeasure) ∂p.toMeasure := by
  classical
  simp only [PMF.integral_eq_sum, PMF.bind_apply, tsum_fintype]
  have hne (a : α) (b : β) : p a * q a b ≠ (⊤ : ENNReal) :=
    ENNReal.mul_ne_top (p.apply_ne_top a) ((q a).apply_ne_top b)
  simp only [ENNReal.toReal_sum (fun a _ha => hne a _), ENNReal.toReal_mul,
    smul_eq_mul]
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _ha
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b _hb
  ring

/-- At observation time zero the independent product is exactly the actual
population generating monomial. -/
lemma remainingProduct_time_zero {m : ℕ} {ι : Type*} (b : ℝ) (z : ℝ)
    (η : Window (m + 1) ι) :
    remainingProduct b 0 z η = z ^ occupancy η := by
  classical
  unfold remainingProduct occupancy
  rw [← Finset.prod_pow_eq_pow_sum Finset.univ
    (fun j => if (η j).isSome then 1 else 0) z]
  apply Finset.prod_congr rfl
  intro j _hj
  by_cases h : (η j).isSome <;> simp [h, Phi_time_zero]

/-- The reduced product is preserved by deletion and shifting.  A copy adds
precisely one newborn factor at the newest slot. -/
lemma remainingProduct_advance {m : ℕ} {ι : Type*} (b : ℝ) (n : ℕ) (z : ℝ)
    (η : Window (m + 1) ι) (c : Option (Fin (m + 1))) :
    remainingProduct b n z (advance η c) = reducedProduct b n z η *
      (if (copiedLabel η c).isSome then Phi b (m + 1) n (m + 1) z else 1) := by
  classical
  unfold remainingProduct reducedProduct
  conv_lhs => rw [Fin.prod_univ_castSucc]
  conv_rhs => rw [Fin.prod_univ_succ]
  simp only [advance, Fin.lastCases_castSucc, Fin.lastCases_last,
    Fin.coe_castSucc, Fin.val_zero, Fin.val_succ, Fin.val_last, Phi_empty]
  simp

/-- The exact conditional mean of the newborn factor under the physical-slot
choice law. -/
lemma integral_newbornFactor {m : ℕ} {ι : Type*} (η : Window (m + 1) ι)
    (b : NNReal) (hb : ((m + 1 : ℕ) : NNReal) * b ≤ 1)
    (n : ℕ) (z : ℝ) :
    (∫ c, (if (copiedLabel η c).isSome then Phi (b : ℝ) (m + 1) n (m + 1) z else 1)
        ∂(choice η b hb).toMeasure) =
      1 - (occupancy η : ℝ) * newbornWeight (m := m) (b : ℝ) n z := by
  classical
  have hpoint (c : Option (Fin (m + 1))) :
      (if (copiedLabel η c).isSome then Phi (b : ℝ) (m + 1) n (m + 1) z else 1) =
        1 - (1 - Phi (b : ℝ) (m + 1) n (m + 1) z) * (copiedOne η c : ℝ) := by
    by_cases h : (copiedLabel η c).isSome <;> simp [copiedOne, h]
  have hcop : Integrable (fun c => (copiedOne η c : ℝ))
      (choice η b hb).toMeasure := .of_finite
  have hconst : Integrable
      (fun c : Option (Fin (m + 1)) =>
        (1 - Phi (b : ℝ) (m + 1) n (m + 1) z) * (copiedOne η c : ℝ))
      (choice η b hb).toMeasure := .of_finite
  calc
    (∫ c, (if (copiedLabel η c).isSome then Phi (b : ℝ) (m + 1) n (m + 1) z else 1)
        ∂(choice η b hb).toMeasure) =
        ∫ c, (1 - (1 - Phi (b : ℝ) (m + 1) n (m + 1) z) * (copiedOne η c : ℝ))
          ∂(choice η b hb).toMeasure := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall hpoint
    _ = 1 - (1 - Phi (b : ℝ) (m + 1) n (m + 1) z) *
        ∫ c, (copiedOne η c : ℝ) ∂(choice η b hb).toMeasure := by
      rw [integral_sub (integrable_const _) hconst, integral_const_mul]
      simp
    _ = 1 - (occupancy η : ℝ) * newbornWeight (m := m) (b : ℝ) n z := by
      rw [integral_copiedOne]
      unfold newbornWeight
      ring

/-- The first-update recursion of `Phi`, written as an exact product over the
physical entries of the current BERW window. -/
lemma remainingProduct_succ {m : ℕ} {ι : Type*} {b : ℝ} (hb : 0 ≤ b)
    (n : ℕ) {z : ℝ} (hz₀ : 0 ≤ z) (hz₁ : z ≤ 1) (η : Window (m + 1) ι) :
    remainingProduct b (n + 1) z η = reducedProduct b n z η *
      ∏ j, (if (η j).isSome then
        (1 + newbornWeight (m := m) b n z)⁻¹ else 1) := by
  classical
  unfold remainingProduct reducedProduct
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro j _hj
  by_cases h : (η j).isSome
  · simp only [h, ↓reduceIte]
    rw [Phi_recursion hb (m + 1) n (j.val + 1) (by omega) hz₀ hz₁]
    simp only [Nat.add_sub_cancel]
    unfold newbornWeight
    ring
  · simp [h]

lemma sum_active_newbornWeight {m : ℕ} {ι : Type*} (b : ℝ) (n : ℕ) (z : ℝ)
    (η : Window (m + 1) ι) :
    (∑ j, if (η j).isSome then newbornWeight (m := m) b n z else 0) =
      (occupancy η : ℝ) * newbornWeight (m := m) b n z := by
  classical
  unfold occupancy
  simp only [Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero,
    Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _hj
  by_cases h : (η j).isSome <;> simp [h]

/-- One-step expectation for `step`, reducing the mapped PMF to the parent
choice PMF. -/
lemma integral_step {m : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (η : Window (m + 1) ι) (b : NNReal)
    (hb : ((m + 1 : ℕ) : NNReal) * b ≤ 1) (f : Window (m + 1) ι → ℝ) :
    (∫ ξ, f ξ ∂(step η b hb).toMeasure) =
      ∫ c, f (advance η c) ∂(choice η b hb).toMeasure := by
  classical
  rw [step, ← PMF.toMeasure_map _ _ (measurable_of_finite _)]
  exact integral_map (measurable_of_finite _).aemeasurable
    (measurable_of_finite _).aestronglyMeasurable

/-- Exact conditional product recursion for the actual BERW transition. -/
lemma integral_remainingProduct_step {m : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (η : Window (m + 1) ι) (b : NNReal)
    (hb : ((m + 1 : ℕ) : NNReal) * b ≤ 1) (n : ℕ) (z : ℝ) :
    (∫ ξ, remainingProduct (b : ℝ) n z ξ ∂(step η b hb).toMeasure) =
      reducedProduct (b : ℝ) n z η *
        (1 - (occupancy η : ℝ) * newbornWeight (m := m) (b : ℝ) n z) := by
  classical
  rw [integral_step]
  simp_rw [remainingProduct_advance]
  rw [integral_const_mul, integral_newbornFactor]

/-- The history-wise one-step comparison, instantiated at the actual BERW
kernel.  The upper error is the square of the total newborn weight. -/
lemma remainingProduct_conditional_bounds {m : ℕ} {ι : Type*} [Fintype ι]
    [DecidableEq ι] (η : Window (m + 1) ι) (b : NNReal)
    (hb : ((m + 1 : ℕ) : NNReal) * b ≤ 1) (n : ℕ)
    {z : ℝ} (hz₀ : 0 ≤ z) (hz₁ : z ≤ 1) :
    -(reducedProduct (b : ℝ) n z η *
        ((occupancy η : ℝ) * newbornWeight (m := m) (b : ℝ) n z) ^ 2) ≤
      (∫ ξ, remainingProduct (b : ℝ) n z ξ ∂(step η b hb).toMeasure) -
        remainingProduct (b : ℝ) (n + 1) z η ∧
      (∫ ξ, remainingProduct (b : ℝ) n z ξ ∂(step η b hb).toMeasure) -
        remainingProduct (b : ℝ) (n + 1) z η ≤ 0 := by
  classical
  have hbR : 0 ≤ (b : ℝ) := b.property
  have hQ := reducedProduct_nonneg hbR n hz₀ hz₁ η
  have hu : ∀ j ∈ (Finset.univ : Finset (Fin (m + 1))),
      0 ≤ if (η j).isSome then newbornWeight (m := m) (b : ℝ) n z else 0 := by
    intro j _hj
    by_cases h : (η j).isSome
    · simp [h, newbornWeight_nonneg hbR n hz₀ hz₁]
    · simp [h]
  have hp := comparison_product_bounds Finset.univ
    (fun j => if (η j).isSome then newbornWeight (m := m) (b : ℝ) n z else 0) hu
  rw [sum_active_newbornWeight] at hp
  have hprodEq :
      (∏ j, (1 + if (η j).isSome then newbornWeight (m := m) (b : ℝ) n z else 0)⁻¹) =
        ∏ j, (if (η j).isSome then
          (1 + newbornWeight (m := m) (b : ℝ) n z)⁻¹ else 1) := by
    apply Finset.prod_congr rfl
    intro j _hj
    by_cases h : (η j).isSome <;> simp [h]
  have hlo := mul_le_mul_of_nonneg_left hp.1 hQ
  have hhi := mul_le_mul_of_nonneg_left hp.2 hQ
  rw [hprodEq] at hlo hhi
  rw [integral_remainingProduct_step, remainingProduct_succ hbR n hz₀ hz₁]
  constructor <;> linarith

/-- Exact one-step comparison of expectations along the finite BERW
trajectory, with `k + 1` updates left before observation. -/
lemma trajectoryProduct_step_bounds {m : ℕ} {ι : Type*} [Fintype ι]
    [DecidableEq ι] (η : Window (m + 1) ι) (b : NNReal)
    (hb : ((m + 1 : ℕ) : NNReal) * b ≤ 1) (s k : ℕ)
    {z : ℝ} (hz₀ : 0 ≤ z) (hz₁ : z ≤ 1) :
    0 ≤
      (∫ ξ, remainingProduct (b : ℝ) (k + 1) z ξ
          ∂(trajectory η b hb s).toMeasure) -
        ∫ ξ, remainingProduct (b : ℝ) k z ξ
          ∂(trajectory η b hb (s + 1)).toMeasure ∧
      (∫ ξ, remainingProduct (b : ℝ) (k + 1) z ξ
          ∂(trajectory η b hb s).toMeasure) -
        ∫ ξ, remainingProduct (b : ℝ) k z ξ
          ∂(trajectory η b hb (s + 1)).toMeasure ≤
        ∫ ξ, ((occupancy ξ : ℝ) * newbornWeight (m := m) (b : ℝ) k z) ^ 2
          ∂(trajectory η b hb s).toMeasure := by
  classical
  let μ := (trajectory η b hb s).toMeasure
  let Fcur : Window (m + 1) ι → ℝ := fun ξ => remainingProduct (b : ℝ) (k + 1) z ξ
  let Cnext : Window (m + 1) ι → ℝ := fun ξ =>
    ∫ ξ', remainingProduct (b : ℝ) k z ξ' ∂(step ξ b hb).toMeasure
  let U : Window (m + 1) ι → ℝ := fun ξ =>
    (occupancy ξ : ℝ) * newbornWeight (m := m) (b : ℝ) k z
  have hpoint (ξ : Window (m + 1) ι) :
      -(U ξ ^ 2) ≤ Cnext ξ - Fcur ξ ∧ Cnext ξ - Fcur ξ ≤ 0 := by
    have h := remainingProduct_conditional_bounds ξ b hb k hz₀ hz₁
    have hbR : 0 ≤ (b : ℝ) := b.property
    have hQ0 := reducedProduct_nonneg hbR k hz₀ hz₁ ξ
    have hQ1 := reducedProduct_le_one hbR k hz₀ hz₁ ξ
    have hU0 : 0 ≤ U ξ := by
      exact mul_nonneg (Nat.cast_nonneg _) (newbornWeight_nonneg hbR k hz₀ hz₁)
    have hdrop : -(U ξ ^ 2) ≤
        -(reducedProduct (b : ℝ) k z ξ * U ξ ^ 2) := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hQ1) (sq_nonneg (U ξ))]
    exact ⟨hdrop.trans h.1, h.2⟩
  have hdiff_int : Integrable (fun ξ => Cnext ξ - Fcur ξ) μ := .of_finite
  have hU_int : Integrable (fun ξ => -(U ξ ^ 2)) μ := .of_finite
  have hlo : (∫ ξ, -(U ξ ^ 2) ∂μ) ≤ ∫ ξ, (Cnext ξ - Fcur ξ) ∂μ :=
    integral_mono_ae hU_int hdiff_int (Filter.Eventually.of_forall
      (fun ξ => (hpoint ξ).1))
  have hhi : (∫ ξ, (Cnext ξ - Fcur ξ) ∂μ) ≤ 0 :=
    integral_nonpos_of_ae (Filter.Eventually.of_forall (fun ξ => (hpoint ξ).2))
  rw [integral_sub .of_finite .of_finite, integral_neg] at hlo
  rw [integral_sub .of_finite .of_finite] at hhi
  have hnext :
      (∫ ξ, remainingProduct (b : ℝ) k z ξ
          ∂(trajectory η b hb (s + 1)).toMeasure) = ∫ ξ, Cnext ξ ∂μ := by
    rw [trajectory_succ]
    exact PMF.integral_bind_fintype _ _ _
  change 0 ≤ (∫ ξ, Fcur ξ ∂μ) -
      (∫ ξ, remainingProduct (b : ℝ) k z ξ ∂(trajectory η b hb (s + 1)).toMeasure) ∧
    (∫ ξ, Fcur ξ ∂μ) -
      (∫ ξ, remainingProduct (b : ℝ) k z ξ ∂(trajectory η b hb (s + 1)).toMeasure) ≤
        ∫ ξ, U ξ ^ 2 ∂μ
  rw [hnext]
  constructor <;> linarith

/-- Common-time observation PGF comparison for the actual BERW trajectory.
For `z ∈ [0,1]`, the independent-family product dominates the dependent PGF;
the defect is at most the sum of the exact expected quadratic newborn
weights.  This is the common-time case of manuscript equation (3.5). -/
lemma trajectory_pgf_comparison {m : ℕ} {ι : Type*} [Fintype ι]
    [DecidableEq ι] (η : Window (m + 1) ι) (b : NNReal)
    (hb : ((m + 1 : ℕ) : NNReal) * b ≤ 1) (N : ℕ)
    {z : ℝ} (hz₀ : 0 ≤ z) (hz₁ : z ≤ 1) :
    0 ≤ remainingProduct (b : ℝ) N z η -
      (∫ ξ, z ^ occupancy ξ ∂(trajectory η b hb N).toMeasure) ∧
    remainingProduct (b : ℝ) N z η -
      (∫ ξ, z ^ occupancy ξ ∂(trajectory η b hb N).toMeasure) ≤
      ∑ s ∈ Finset.range N, ∫ ξ,
        ((occupancy ξ : ℝ) * newbornWeight (m := m) (b : ℝ) (N - s - 1) z) ^ 2
          ∂(trajectory η b hb s).toMeasure := by
  classical
  let F : ℕ → ℝ := fun s => ∫ ξ, remainingProduct (b : ℝ) (N - s) z ξ
    ∂(trajectory η b hb s).toMeasure
  let E : ℕ → ℝ := fun s => ∫ ξ,
    ((occupancy ξ : ℝ) * newbornWeight (m := m) (b : ℝ) (N - s - 1) z) ^ 2
      ∂(trajectory η b hb s).toMeasure
  have hstep : ∀ s < N, 0 ≤ F s - F (s + 1) ∧ F s - F (s + 1) ≤ E s := by
    intro s hs
    have h := trajectoryProduct_step_bounds η b hb s (N - s - 1) hz₀ hz₁
    have hcur : N - s = (N - s - 1) + 1 := by omega
    have hnext : N - (s + 1) = N - s - 1 := by omega
    dsimp only [F, E]
    rw [hcur, hnext]
    exact h
  have h := telescoping_step_bounds F E N hstep
  have hzero : F 0 = remainingProduct (b : ℝ) N z η := by
    simp only [F, Nat.sub_zero, trajectory_zero, PMF.toMeasure_pure, integral_dirac]
  have hN : F N = ∫ ξ, z ^ occupancy ξ ∂(trajectory η b hb N).toMeasure := by
    simp only [F, Nat.sub_self]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall (fun ξ => remainingProduct_time_zero (b : ℝ) z ξ)
  rw [← hzero, ← hN]
  exact h

end Berw
