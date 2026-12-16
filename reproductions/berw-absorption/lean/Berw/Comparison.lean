import Berw.Geometric

namespace Berw

open scoped BigOperators

/-- The elementary expansion bound `1 + Σu ≤ Π(1+u)` for nonnegative terms. -/
lemma one_add_sum_le_prod {ι : Type*} (s : Finset ι) (u : ι → ℝ)
    (hu : ∀ i ∈ s, 0 ≤ u i) :
    1 + ∑ i ∈ s, u i ≤ ∏ i ∈ s, (1 + u i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      have hua : 0 ≤ u a := hu a (Finset.mem_insert_self a s)
      have hu' : ∀ i ∈ s, 0 ≤ u i := by
        intro i hi
        exact hu i (Finset.mem_insert_of_mem hi)
      have hs : 0 ≤ ∑ i ∈ s, u i := Finset.sum_nonneg hu'
      have hrec : 1 + ∑ i ∈ s, u i ≤ ∏ i ∈ s, (1 + u i) := by
        exact ih hu'
      have hp : 1 ≤ ∏ i ∈ s, (1 + u i) := by nlinarith
      rw [Finset.sum_insert ha, Finset.prod_insert ha]
      nlinarith [mul_nonneg hua (sub_nonneg.mpr hp)]

/-- R5 (Lemma 3.2): lower estimate for the product of reciprocal birth factors. -/
lemma one_sub_sum_le_prod_inv {ι : Type*} (s : Finset ι) (u : ι → ℝ)
    (hu : ∀ i ∈ s, 0 ≤ u i) :
    1 - ∑ i ∈ s, u i ≤ ∏ i ∈ s, (1 + u i)⁻¹ := by
  calc
    1 - ∑ i ∈ s, u i ≤ Real.exp (-∑ i ∈ s, u i) := by
      have h := Real.add_one_le_exp (-∑ i ∈ s, u i)
      nlinarith
    _ = ∏ i ∈ s, (Real.exp (u i))⁻¹ := by
      rw [Real.exp_neg, Real.exp_sum, Finset.prod_inv_distrib]
    _ ≤ ∏ i ∈ s, (1 + u i)⁻¹ := by
      apply Finset.prod_le_prod
      · intro i hi
        positivity
      · intro i hi
        have hui := hu i hi
        have hexp : 1 + u i ≤ Real.exp (u i) := by
          linarith [Real.add_one_le_exp (u i)]
        simpa only [one_div] using
          (one_div_le_one_div_of_le (by linarith : 0 < 1 + u i) hexp)

/-- R5 (Lemma 3.2): upper estimate, with quadratic error in the total birth weight. -/
lemma prod_inv_le_one_sub_sum_add_sq {ι : Type*} (s : Finset ι) (u : ι → ℝ)
    (hu : ∀ i ∈ s, 0 ≤ u i) :
    ∏ i ∈ s, (1 + u i)⁻¹ ≤
      1 - ∑ i ∈ s, u i + (∑ i ∈ s, u i) ^ 2 := by
  have hsum : 0 ≤ ∑ i ∈ s, u i := Finset.sum_nonneg hu
  have hprod : 1 + ∑ i ∈ s, u i ≤ ∏ i ∈ s, (1 + u i) :=
    one_add_sum_le_prod s u hu
  have hinv : 1 / (∏ i ∈ s, (1 + u i)) ≤ 1 / (1 + ∑ i ∈ s, u i) :=
    one_div_le_one_div_of_le (by linarith) hprod
  calc
    (∏ i ∈ s, (1 + u i)⁻¹) = (∏ i ∈ s, (1 + u i))⁻¹ := Finset.prod_inv_distrib _
    _ = 1 / (∏ i ∈ s, (1 + u i)) := (one_div _).symm
    _ ≤ 1 / (1 + ∑ i ∈ s, u i) := hinv
    _ ≤ 1 - ∑ i ∈ s, u i + (∑ i ∈ s, u i) ^ 2 := by
      apply (div_le_iff₀ (by linarith : 0 < 1 + ∑ i ∈ s, u i)).2
      nlinarith [pow_nonneg hsum 3]

/-- R5 (Lemma 3.2): both sides of the finite-product comparison in one statement. -/
lemma comparison_product_bounds {ι : Type*} (s : Finset ι) (u : ι → ℝ)
    (hu : ∀ i ∈ s, 0 ≤ u i) :
    1 - ∑ i ∈ s, u i ≤ ∏ i ∈ s, (1 + u i)⁻¹ ∧
      ∏ i ∈ s, (1 + u i)⁻¹ ≤
        1 - ∑ i ∈ s, u i + (∑ i ∈ s, u i) ^ 2 :=
  ⟨one_sub_sum_le_prod_inv s u hu, prod_inv_le_one_sub_sum_add_sq s u hu⟩

end Berw
