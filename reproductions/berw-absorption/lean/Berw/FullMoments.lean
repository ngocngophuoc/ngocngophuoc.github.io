import Berw.FullHistory

open scoped BigOperators ENNReal NNReal Topology unitInterval
open Filter MeasureTheory ProbabilityTheory Preorder

namespace Berw

lemma initialH_pos {t : ℝ} (ht : -1 < t) {k : ℕ} (hk : 1 ≤ k) :
    0 < initialH t k := by
  have hkpos : (0 : ℝ) < k := by exact_mod_cast (Nat.zero_lt_one.trans_le hk)
  have hkone : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hkt : (0 : ℝ) < k + t := by linarith
  exact div_pos (Real.Gamma_pos_of_pos hkt) (Real.Gamma_pos_of_pos hkpos)

lemma initialMean_pos {p t : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1)
    (ht : -1 < t) {n : ℕ} (hn : 1 ≤ n) : 0 < initialMean p t n := by
  have h₁t : (0 : ℝ) < 1 + t := by linarith
  have h₁pt : (0 : ℝ) < 1 + p * t := one_add_copy_mul_pos hp₀ hp₁ ht
  have hpt : -1 < p * t := by linarith
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (Nat.zero_lt_one.trans_le hn)
  have hnone : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hnpt : (0 : ℝ) < n + p * t := by linarith
  exact div_pos (mul_pos (Real.Gamma_pos_of_pos h₁t) (Real.Gamma_pos_of_pos hnpt))
    (mul_pos (Real.Gamma_pos_of_pos h₁pt) (Real.Gamma_pos_of_pos hnpos))

lemma integrable_initialH_prefix (p : I) (t : ℝ) (n : ℕ) :
    Integrable (fun ω => initialH t (prefixCount n ω)) (fullMeasure p) := by
  cases n with
  | zero =>
      apply (integrable_const (initialH t 1)).congr
      filter_upwards [initial_step_ae p] with ω hω
      simp [prefixCount_zero, stepBit, hω]
  | succ n =>
      simpa only [initialHAfter_apply_path] using integrable_initialHAfter p t n

lemma integral_initialH_prefix {p : I} (hp₀ : 0 < (p : ℝ)) (hp₁ : (p : ℝ) < 1)
    {t : ℝ} (ht : -1 < t) (n : ℕ) :
    ∫ ω, initialH t (prefixCount n ω) ∂fullMeasure p = initialMean p t (n + 1) := by
  induction n with
  | zero =>
      have heq : (fun ω => initialH t (prefixCount 0 ω)) =ᵐ[fullMeasure p]
          fun _ω => initialH t 1 := by
        filter_upwards [initial_step_ae p] with ω hω
        simp [prefixCount_zero, stepBit, hω]
      rw [integral_congr_ae heq]
      simp [initialMean_one (one_add_copy_mul_pos hp₀ hp₁ ht)]
  | succ n ih =>
      calc
        (∫ ω, initialH t (prefixCount (n + 1) ω) ∂fullMeasure p) =
            ∫ ω, (fullMeasure p)[fun ξ => initialH t (prefixCount (n + 1) ξ) |
              fullFiltration n] ω ∂fullMeasure p := by
          rw [integral_condExp (fullFiltration.le n)]
        _ = ∫ ω, (1 + (p : ℝ) * t / (n + 1 : ℝ)) * initialH t (prefixCount n ω)
            ∂fullMeasure p := integral_congr_ae (condExp_initialH p ht n)
        _ = (1 + (p : ℝ) * t / (n + 1 : ℝ)) *
            ∫ ω, initialH t (prefixCount n ω) ∂fullMeasure p := by
          rw [integral_const_mul]
        _ = (1 + (p : ℝ) * t / (n + 1 : ℝ)) * initialMean p t (n + 1) := by rw [ih]
        _ = initialMean p t (n + 1 + 1) := by
          simpa only [Nat.cast_add, Nat.cast_one, Nat.succ_eq_add_one] using
            (initialMean_succ hp₀ hp₁ ht (n := n + 1) (by omega)).symm

noncomputable def normalizedH (p : I) (t : ℝ) (n : ℕ) (ω : FullPath) : ℝ :=
  initialH t (prefixCount n (extendPast n (frestrictLe n ω))) / initialMean p t (n + 1)

lemma normalizedH_apply (p : I) (t : ℝ) (n : ℕ) (ω : FullPath) :
    normalizedH p t n ω = initialH t (prefixCount n ω) / initialMean p t (n + 1) := by
  simp [normalizedH, prefixCount_extendPast_frestrictLe]

lemma stronglyAdapted_normalizedH (p : I) (t : ℝ) :
    StronglyAdapted fullFiltration (normalizedH p t) := by
  intro n
  rw [fullFiltration_apply]
  let f : (Π i : Finset.Iic n, Bool) → ℝ := fun x =>
    initialH t (prefixCount n (extendPast n x)) / initialMean p t (n + 1)
  have hf : StronglyMeasurable f := (measurable_of_countable f).stronglyMeasurable
  have hg : Measurable[MeasurableSpace.comap (frestrictLe n) MeasurableSpace.pi]
      (frestrictLe n : FullPath → (Π i : Finset.Iic n, Bool)) :=
    Measurable.of_comap_le le_rfl
  exact (hf.measurable.comp hg).stronglyMeasurable

lemma integrable_normalizedH (p : I) (t : ℝ) (n : ℕ) :
    Integrable (normalizedH p t n) (fullMeasure p) := by
  apply ((integrable_initialH_prefix p t n).div_const _).congr
  filter_upwards with ω
  exact (normalizedH_apply p t n ω).symm


lemma martingale_normalizedH {p : I} (hp₀ : 0 < (p : ℝ)) (hp₁ : (p : ℝ) < 1)
    {t : ℝ} (ht : -1 < t) : Martingale (normalizedH p t) fullFiltration (fullMeasure p) := by
  apply martingale_nat (stronglyAdapted_normalizedH p t) (integrable_normalizedH p t)
  intro n
  let c : ℝ := 1 + (p : ℝ) * t / (n + 1 : ℝ)
  have hnext : normalizedH p t (n + 1) =
      (initialMean p t (n + 1 + 1))⁻¹ •
        (fun ω => initialH t (prefixCount (n + 1) ω)) := by
    funext ω
    rw [normalizedH_apply]
    simp [div_eq_inv_mul]
  have hpull := condExp_smul (μ := fullMeasure p) (initialMean p t (n + 1 + 1))⁻¹
    (fun ω => initialH t (prefixCount (n + 1) ω)) (fullFiltration n)
  have hc := condExp_initialH p ht n
  have hCn := initialMean_pos hp₀ hp₁ ht (n := n + 1) (by omega)
  have hCnext := initialMean_pos hp₀ hp₁ ht (n := n + 1 + 1) (by omega)
  have hrec := initialMean_succ hp₀ hp₁ ht (n := n + 1) (by omega)
  simp only [Nat.cast_add, Nat.cast_one] at hrec
  have hrec' : initialMean p t (n + 1 + 1) = c * initialMean p t (n + 1) := hrec
  have hcne : c ≠ 0 := by
    intro hczero
    have hz : initialMean p t (n + 1 + 1) = 0 := by
      rw [hrec', hczero, zero_mul]
    exact (ne_of_gt hCnext) hz
  rw [hnext]
  filter_upwards [hpull, hc] with ω hω hcond
  rw [hω, normalizedH_apply]
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [hcond]
  change initialH t (prefixCount n ω) / initialMean p t (n + 1) =
    (initialMean p t (n + 1 + 1))⁻¹ * (c * initialH t (prefixCount n ω))
  rw [hrec']
  have hn : (n + 1 : ℝ) ≠ 0 := by positivity
  field_simp [ne_of_gt hCn, ne_of_gt hCnext, hcne, hn]


end Berw
