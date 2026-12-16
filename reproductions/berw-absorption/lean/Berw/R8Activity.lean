import Berw.FamilyMoments
import Berw.Window
import Berw.Weights

set_option autoImplicit false

/-!
# Quantitative first- and second-moment estimates used by R8

The first part proves the finite-horizon form of the total expected-activity
budget in equation (3.6), including the positional weight `V`.  The second
part contains the two geometric estimates needed in Proposition 4.2.
No renewal-mixing or PGF-comparison statement is assumed here.
-/

namespace Berw

open Filter MeasureTheory
open scoped BigOperators Topology

/-- The weight in (1.4) is bounded below by its tangent at zero. -/
lemma weight_ge_mul {p lambda : ℝ} (hp : 0 ≤ p) (hlambda : 0 < lambda)
    {s : ℝ} (hs : 0 ≤ s) : p * s ≤ weight p lambda s := by
  have hexp := Real.add_one_le_exp (lambda * s)
  have hdiv : s ≤ (Real.exp (lambda * s) - 1) / lambda := by
    apply (le_div_iff₀ hlambda).2
    nlinarith
  rw [weight_eq_closed_form hlambda.ne']
  calc
    p * s ≤ p * ((Real.exp (lambda * s) - 1) / lambda) :=
      mul_le_mul_of_nonneg_left hdiv hp
    _ = p * (Real.exp (lambda * s) - 1) / lambda := by ring

/-- A remaining lifetime `i ≤ m` is controlled by its positional weight. -/
lemma lifetime_le_mul_weight {p lambda : ℝ} (hp : 0 < p) (hlambda : 0 < lambda)
    {m i : ℕ} (hm : 0 < m) (him : i ≤ m) :
    (i : ℝ) ≤ (m : ℝ) / p * weight p lambda ((i : ℝ) / m) := by
  have hmreal : (0 : ℝ) < m := by exact_mod_cast hm
  have hw := weight_ge_mul hp.le hlambda
    (s := (i : ℝ) / m) (div_nonneg (Nat.cast_nonneg i) hmreal.le)
  have hm := mul_le_mul_of_nonneg_left hw (div_nonneg hmreal.le hp.le)
  calc
    (i : ℝ) = (m : ℝ) / p * (p * ((i : ℝ) / m)) := by
      field_simp [hp.ne', ne_of_gt hmreal]
    _ ≤ (m : ℝ) / p * weight p lambda ((i : ℝ) / m) := hm

/-- Every finite partial sum of one family's expected sizes is bounded by its
remaining lifetime times `B_infty`. -/
lemma sum_D_range_le_lifetime {p : ℝ} (hp : 0 < p) (hp1 : p < 1)
    {m : ℕ} (hm : 0 < m) (N i : ℕ) :
    (∑ s ∈ Finset.range N, D (p / (m : ℝ)) m s i) ≤
      (i : ℝ) * (1 - p)⁻¹ := by
  have hb : 0 ≤ p / (m : ℝ) := div_nonneg hp.le (Nat.cast_nonneg m)
  have hD (s : ℕ) : 0 ≤ D (p / (m : ℝ)) m s i := by
    apply sub_nonneg.mpr
    apply B_int_mono hb hm
    omega
  calc
    (∑ s ∈ Finset.range N, D (p / (m : ℝ)) m s i) ≤
        ∑ s ∈ Finset.range (N + i), D (p / (m : ℝ)) m s i := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.range_mono (Nat.le_add_right N i))
      intro s _hs _hns
      exact hD s
    _ = ∑ k ∈ Finset.range i, B (p / (m : ℝ)) m (N + k) :=
      sum_D_range_add (p / (m : ℝ)) m N i
    _ ≤ ∑ _k ∈ Finset.range i, (1 - p)⁻¹ := by
      apply Finset.sum_le_sum
      intro k _hk
      exact B_prob_le_inv_one_sub hp.le hp1 hm (N + k)
    _ = (i : ℝ) * (1 - p)⁻¹ := by simp [nsmul_eq_mul, mul_comm]

/-- The finite-horizon expected-activity budget, with the manuscript's
`V = sum_i w(i/m)`.  For any actual window whose mean satisfies
`f_s = sum_i D_s(i)`, the left side is exactly `sum_{s<N} f_s`. -/
lemma window_mean_partial_sum_le {p lambda : ℝ} (hp : 0 < p) (hp1 : p < 1)
    (hlambda : 0 < lambda) {m : ℕ} (hm : 0 < m) {ι : Type*}
    (initial : Finset ι) (lifetime : ι → ℕ)
    (hlifetime : ∀ i ∈ initial, lifetime i ≤ m) (N : ℕ) :
    (∑ s ∈ Finset.range N, ∑ i ∈ initial,
        D (p / (m : ℝ)) m s (lifetime i)) ≤
      (m : ℝ) *
        (∑ i ∈ initial, weight p lambda ((lifetime i : ℝ) / m)) /
          (p * (1 - p)) := by
  rw [Finset.sum_comm]
  calc
    (∑ i ∈ initial, ∑ s ∈ Finset.range N,
        D (p / (m : ℝ)) m s (lifetime i)) ≤
        ∑ i ∈ initial, (lifetime i : ℝ) * (1 - p)⁻¹ := by
      apply Finset.sum_le_sum
      intro i hi
      exact sum_D_range_le_lifetime hp hp1 hm N (lifetime i)
    _ ≤ ∑ i ∈ initial,
        ((m : ℝ) / p * weight p lambda ((lifetime i : ℝ) / m)) *
          (1 - p)⁻¹ := by
      apply Finset.sum_le_sum
      intro i hi
      exact mul_le_mul_of_nonneg_right
        (lifetime_le_mul_weight hp hlambda hm (hlifetime i hi))
        (inv_nonneg.mpr (sub_nonneg.mpr hp1.le))
    _ = (m : ℝ) *
        (∑ i ∈ initial, weight p lambda ((lifetime i : ℝ) / m)) /
          (p * (1 - p)) := by
      rw [← Finset.sum_mul, ← Finset.mul_sum]
      have hp1' : 1 - p ≠ 0 := by linarith
      field_simp [hp.ne', hp1']
      <;> ring

/-- A growing geometric sum over `m ≤ s < H` is at most its next term divided
by `q - 1`.  The empty range is included. -/
lemma geom_sum_Ico_le_of_one_lt {q : ℝ} (hq : 1 < q) (m H : ℕ) :
    (∑ s ∈ Finset.Ico m H, q ^ s) ≤ q ^ H / (q - 1) := by
  rcases le_total m H with hmH | hHm
  · rw [geom_sum_Ico hq.ne' hmH]
    apply div_le_div_of_nonneg_right _ (sub_pos.mpr hq).le
    exact sub_le_self _ (pow_nonneg (le_trans (by norm_num) hq.le) m)
  · rw [Finset.Ico_eq_empty (not_lt_of_ge hHm), Finset.sum_empty]
    exact div_nonneg (pow_nonneg (le_trans (by norm_num) hq.le) H)
      (sub_pos.mpr hq).le

/-- The geometric-denominator form used in R8: a lower tilt-gap of `δ/m`
turns the preceding estimate into the factor `m/δ`. -/
lemma geom_sum_Ico_le_mul {q δ : ℝ} (hq : 1 < q) (hδ : 0 < δ)
    {m : ℕ} (hm : 0 < m) (hgap : δ / (m : ℝ) ≤ q - 1) (H : ℕ) :
    (∑ s ∈ Finset.Ico m H, q ^ s) ≤ ((m : ℝ) / δ) * q ^ H := by
  have hmreal : (0 : ℝ) < m := by exact_mod_cast hm
  calc
    (∑ s ∈ Finset.Ico m H, q ^ s) ≤ q ^ H / (q - 1) :=
      geom_sum_Ico_le_of_one_lt hq m H
    _ ≤ q ^ H / (δ / (m : ℝ)) := by
      gcongr
    _ = ((m : ℝ) / δ) * q ^ H := by
      field_simp [hδ.ne', ne_of_gt hmreal]
      <;> ring

/-- One early-time second-moment estimate.  The factor `C` is the uniform
bound on `(r⁻¹)^(2*s)`; in the manuscript it is supplied by the uniform bound
on `m * log(r⁻¹)`. -/
lemma integral_sq_early_of_activity_bound {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {A U : Ω → ℝ} {c r C : ℝ} {m s h : ℕ}
    (hm : 0 < m) (hc : 0 ≤ c) (hr : 0 < r) (hC : 0 ≤ C)
    (hA0 : ∀ ω, 0 ≤ A ω) (hAm : ∀ ω, A ω ≤ (m : ℝ))
    (hU0 : ∀ ω, 0 ≤ U ω)
    (hU : ∀ ω, U ω ≤ c / (m : ℝ) * A ω * r ^ h * (r⁻¹) ^ s)
    (hpow : (r⁻¹) ^ (2 * s) ≤ C)
    (hUi : Integrable (fun ω => U ω ^ 2) μ) (hAi : Integrable A μ) :
    (∫ ω, U ω ^ 2 ∂μ) ≤
      (c ^ 2 * C / (m : ℝ)) * r ^ (2 * h) * ∫ ω, A ω ∂μ := by
  have hmreal : (0 : ℝ) < m := by exact_mod_cast hm
  let K : ℝ := c ^ 2 * C / (m : ℝ) * r ^ (2 * h)
  have hAsq (ω : Ω) : A ω ^ 2 ≤ (m : ℝ) * A ω := by
    nlinarith [hA0 ω, hAm ω]
  have hqs : ((r⁻¹) ^ s) ^ 2 = (r⁻¹) ^ (2 * s) := by
    rw [← pow_mul, Nat.mul_comm s 2]
  have hrs : (r ^ h) ^ 2 = r ^ (2 * h) := by
    rw [← pow_mul, Nat.mul_comm h 2]
  have hpoint (ω : Ω) : U ω ^ 2 ≤ K * A ω := by
    have hA0ω := hA0 ω
    calc
      U ω ^ 2 ≤ (c / (m : ℝ) * A ω * r ^ h * (r⁻¹) ^ s) ^ 2 :=
        pow_le_pow_left₀ (hU0 ω) (hU ω) 2
      _ = (c ^ 2 / (m : ℝ) ^ 2) * A ω ^ 2 * r ^ (2 * h) *
          (r⁻¹) ^ (2 * s) := by
        rw [← hqs, ← hrs]
        ring
      _ ≤ (c ^ 2 / (m : ℝ) ^ 2) * ((m : ℝ) * A ω) * r ^ (2 * h) * C := by
        gcongr
        exact hAsq ω
      _ = K * A ω := by
        dsimp [K]
        field_simp [ne_of_gt hmreal]
        <;> ring
  calc
    (∫ ω, U ω ^ 2 ∂μ) ≤ ∫ ω, K * A ω ∂μ :=
      integral_mono hUi (hAi.const_mul K) hpoint
    _ = K * ∫ ω, A ω ∂μ := by rw [integral_const_mul]
    _ = (c ^ 2 * C / (m : ℝ)) * r ^ (2 * h) * ∫ ω, A ω ∂μ := rfl

/-- The complete early block `s = 0, ..., m-1` in R8.  The uniform factor
`C` controls `(r⁻¹)^(2*m)`, and `K * V` bounds `1/m` times the expected
activity budget. -/
lemma early_sum_integral_sq_le {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {A U : ℕ → Ω → ℝ} {c r C K V : ℝ} {m h : ℕ}
    (hm : 0 < m) (hc : 0 ≤ c) (hr : 0 < r) (hr1 : r ≤ 1) (hC : 0 ≤ C)
    (hCpow : (r⁻¹) ^ (2 * m) ≤ C)
    (hA0 : ∀ s ω, 0 ≤ A s ω) (hAm : ∀ s ω, A s ω ≤ (m : ℝ))
    (hU0 : ∀ s ω, 0 ≤ U s ω)
    (hU : ∀ s ω, U s ω ≤ c / (m : ℝ) * A s ω * r ^ h * (r⁻¹) ^ s)
    (hUi : ∀ s, Integrable (fun ω => U s ω ^ 2) μ)
    (hAi : ∀ s, Integrable (A s) μ)
    (hmean : (∑ s ∈ Finset.range m, ∫ ω, A s ω ∂μ) ≤ (m : ℝ) * K * V) :
    (∑ s ∈ Finset.range m, ∫ ω, U s ω ^ 2 ∂μ) ≤
      c ^ 2 * C * K * V * r ^ (2 * h) := by
  have hmreal : (0 : ℝ) < m := by exact_mod_cast hm
  have hq : 1 ≤ r⁻¹ := (one_le_inv₀ hr).2 hr1
  have hstep (s : ℕ) (hs : s < m) :
      (∫ ω, U s ω ^ 2 ∂μ) ≤
        (c ^ 2 * C / (m : ℝ)) * r ^ (2 * h) * ∫ ω, A s ω ∂μ := by
    apply integral_sq_early_of_activity_bound hm hc hr hC
      (hA0 s) (hAm s) (hU0 s) (hU s) _ (hUi s) (hAi s)
    exact (pow_le_pow_right₀ hq (Nat.mul_le_mul_left 2 (Nat.le_of_lt hs))).trans hCpow
  have hfac : 0 ≤ (c ^ 2 * C / (m : ℝ)) * r ^ (2 * h) := by positivity
  calc
    (∑ s ∈ Finset.range m, ∫ ω, U s ω ^ 2 ∂μ) ≤
        ∑ s ∈ Finset.range m,
          (c ^ 2 * C / (m : ℝ)) * r ^ (2 * h) * ∫ ω, A s ω ∂μ := by
      apply Finset.sum_le_sum
      intro s hs
      exact hstep s (Finset.mem_range.mp hs)
    _ = ((c ^ 2 * C / (m : ℝ)) * r ^ (2 * h)) *
        ∑ s ∈ Finset.range m, ∫ ω, A s ω ∂μ := by rw [Finset.mul_sum]
    _ ≤ ((c ^ 2 * C / (m : ℝ)) * r ^ (2 * h)) * ((m : ℝ) * K * V) :=
      mul_le_mul_of_nonneg_left hmean hfac
    _ = c ^ 2 * C * K * V * r ^ (2 * h) := by
      field_simp [ne_of_gt hmreal]
      <;> ring

/-- The inverse-power cancellation for the quadratic (`f_s^2`) part of the
late R8 sum. -/
lemma pow_two_mul_inv_pow_two {r : ℝ} (hr : 0 < r) (s : ℕ) :
    r ^ (2 * s) * (r⁻¹) ^ (2 * s) = 1 := by
  have hbase : r ^ 2 * (r⁻¹) ^ 2 = 1 := by
    field_simp [ne_of_gt hr]
  rw [pow_mul, pow_mul, ← mul_pow, hbase, one_pow]

/-- The inverse-power cancellation for the linear (`K*f_s`) part of the late
R8 sum. -/
lemma pow_one_mul_inv_pow_two {r : ℝ} (hr : 0 < r) (s : ℕ) :
    r ^ s * (r⁻¹) ^ (2 * s) = (r⁻¹) ^ s := by
  have hbase : r * (r⁻¹) ^ 2 = r⁻¹ := by
    field_simp [ne_of_gt hr]
  rw [pow_mul, ← mul_pow, hbase]

/-- One late-time expected squared activity.  The first two stochastic inputs
are exactly R6's second-moment estimate and R7's exponential mean estimate. -/
lemma integral_sq_late_of_activity_bound {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {A U : Ω → ℝ} {c r c1 K V : ℝ} {m s h : ℕ}
    (hm : 0 < m) (hc : 0 ≤ c) (hr : 0 < r) (hc1 : 0 ≤ c1)
    (hK : 0 ≤ K) (hV : 0 ≤ V)
    (hU0 : ∀ ω, 0 ≤ U ω)
    (hU : ∀ ω, U ω ≤ c / (m : ℝ) * A ω * r ^ h * (r⁻¹) ^ s)
    (hUi : Integrable (fun ω => U ω ^ 2) μ) (hAi : Integrable A μ)
    (hAsqi : Integrable (fun ω => A ω ^ 2) μ)
    (hmean0 : 0 ≤ ∫ ω, A ω ∂μ)
    (hmean : (∫ ω, A ω ∂μ) ≤ c1 * V * r ^ s)
    (hsecond : (∫ ω, A ω ^ 2 ∂μ) ≤
      (∫ ω, A ω ∂μ) ^ 2 + K * ∫ ω, A ω ∂μ) :
    (∫ ω, U ω ^ 2 ∂μ) ≤
      (c ^ 2 * c1 ^ 2 * V ^ 2 / (m : ℝ) ^ 2) * r ^ (2 * h) +
        (c ^ 2 * K * c1 * V / (m : ℝ) ^ 2) * r ^ (2 * h) * (r⁻¹) ^ s := by
  have hmreal : (0 : ℝ) < m := by exact_mod_cast hm
  have hqs : ((r⁻¹) ^ s) ^ 2 = (r⁻¹) ^ (2 * s) := by
    rw [← pow_mul, Nat.mul_comm s 2]
  have hrs : (r ^ h) ^ 2 = r ^ (2 * h) := by
    rw [← pow_mul, Nat.mul_comm h 2]
  have hpoint (ω : Ω) : U ω ^ 2 ≤
      (c ^ 2 / (m : ℝ) ^ 2) * A ω ^ 2 * r ^ (2 * h) * (r⁻¹) ^ (2 * s) := by
    calc
      U ω ^ 2 ≤ (c / (m : ℝ) * A ω * r ^ h * (r⁻¹) ^ s) ^ 2 :=
        pow_le_pow_left₀ (hU0 ω) (hU ω) 2
      _ = (c ^ 2 / (m : ℝ) ^ 2) * A ω ^ 2 * r ^ (2 * h) *
          (r⁻¹) ^ (2 * s) := by
        rw [← hqs, ← hrs]
        ring
  let L : ℝ := (c ^ 2 / (m : ℝ) ^ 2) * r ^ (2 * h) * (r⁻¹) ^ (2 * s)
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have hmeansq : (∫ ω, A ω ∂μ) ^ 2 ≤ (c1 * V * r ^ s) ^ 2 :=
    pow_le_pow_left₀ hmean0 hmean 2
  have hmeanK : K * (∫ ω, A ω ∂μ) ≤ K * (c1 * V * r ^ s) :=
    mul_le_mul_of_nonneg_left hmean hK
  have hpow1 : (r⁻¹) ^ (2 * s) * r ^ (2 * s) = 1 := by
    rw [mul_comm]
    exact pow_two_mul_inv_pow_two hr s
  have hpow2 : (r⁻¹) ^ (2 * s) * r ^ s = (r⁻¹) ^ s := by
    rw [mul_comm]
    exact pow_one_mul_inv_pow_two hr s
  calc
    (∫ ω, U ω ^ 2 ∂μ) ≤
        ∫ ω, ((c ^ 2 / (m : ℝ) ^ 2) * r ^ (2 * h) * (r⁻¹) ^ (2 * s)) *
          A ω ^ 2 ∂μ := by
      apply integral_mono hUi
        (hAsqi.const_mul ((c ^ 2 / (m : ℝ) ^ 2) * r ^ (2 * h) * (r⁻¹) ^ (2 * s)))
      intro ω
      calc
        U ω ^ 2 ≤ (c ^ 2 / (m : ℝ) ^ 2) * A ω ^ 2 * r ^ (2 * h) *
          (r⁻¹) ^ (2 * s) := hpoint ω
        _ = ((c ^ 2 / (m : ℝ) ^ 2) * r ^ (2 * h) * (r⁻¹) ^ (2 * s)) *
          A ω ^ 2 := by ring
    _ = L * ∫ ω, A ω ^ 2 ∂μ := by
      dsimp [L]
      rw [integral_const_mul]
    _ ≤ L * ((∫ ω, A ω ∂μ) ^ 2 + K * ∫ ω, A ω ∂μ) := by
      exact mul_le_mul_of_nonneg_left hsecond hL
    _ ≤ L * ((c1 * V * r ^ s) ^ 2 + K * (c1 * V * r ^ s)) := by
      apply mul_le_mul_of_nonneg_left _ hL
      exact add_le_add hmeansq hmeanK
    _ = (c ^ 2 * c1 ^ 2 * V ^ 2 / (m : ℝ) ^ 2) * r ^ (2 * h) +
        (c ^ 2 * K * c1 * V / (m : ℝ) ^ 2) * r ^ (2 * h) * (r⁻¹) ^ s := by
      dsimp [L]
      linear_combination
        ((c ^ 2 / (m : ℝ) ^ 2) * r ^ (2 * h) * (c1 * V) ^ 2) * hpow1 +
        ((c ^ 2 / (m : ℝ) ^ 2) * r ^ (2 * h) * K * c1 * V) * hpow2

/-- The complete late block `s = m, ..., H-1` in R8.  Explicit constants
make the two source terms `H*m⁻²*V²*r^(2h)` and
`(δ*m)⁻¹*V*r^(2h)*r⁻¹^H` separately visible. -/
lemma late_sum_integral_sq_le {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {A U : ℕ → Ω → ℝ} {c r c1 K V δ : ℝ} {m h H : ℕ}
    (hm : 0 < m) (hc : 0 ≤ c) (hr : 0 < r) (hc1 : 0 ≤ c1)
    (hK : 0 ≤ K) (hV : 0 ≤ V) (hδ : 0 < δ)
    (hgap : δ / (m : ℝ) ≤ r⁻¹ - 1)
    (hU0 : ∀ s ω, 0 ≤ U s ω)
    (hU : ∀ s ω, U s ω ≤ c / (m : ℝ) * A s ω * r ^ h * (r⁻¹) ^ s)
    (hUi : ∀ s, Integrable (fun ω => U s ω ^ 2) μ)
    (hAi : ∀ s, Integrable (A s) μ)
    (hAsqi : ∀ s, Integrable (fun ω => A s ω ^ 2) μ)
    (hmean0 : ∀ s ∈ Finset.Ico m H, 0 ≤ ∫ ω, A s ω ∂μ)
    (hmean : ∀ s ∈ Finset.Ico m H, (∫ ω, A s ω ∂μ) ≤ c1 * V * r ^ s)
    (hsecond : ∀ s ∈ Finset.Ico m H, (∫ ω, A s ω ^ 2 ∂μ) ≤
      (∫ ω, A s ω ∂μ) ^ 2 + K * ∫ ω, A s ω ∂μ) :
    (∑ s ∈ Finset.Ico m H, ∫ ω, U s ω ^ 2 ∂μ) ≤
      (c ^ 2 * c1 ^ 2 * V ^ 2 / (m : ℝ) ^ 2) * (H : ℝ) * r ^ (2 * h) +
        (c ^ 2 * K * c1 * V / (δ * (m : ℝ))) * r ^ (2 * h) * (r⁻¹) ^ H := by
  have hmreal : (0 : ℝ) < m := by exact_mod_cast hm
  have hδm : 0 < δ / (m : ℝ) := div_pos hδ hmreal
  have hq : 1 < r⁻¹ := by linarith
  let a : ℝ := (c ^ 2 * c1 ^ 2 * V ^ 2 / (m : ℝ) ^ 2) * r ^ (2 * h)
  let b : ℝ := (c ^ 2 * K * c1 * V / (m : ℝ) ^ 2) * r ^ (2 * h)
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hb : 0 ≤ b := by dsimp [b]; positivity
  have hstep (s : ℕ) (hs : s ∈ Finset.Ico m H) :
      (∫ ω, U s ω ^ 2 ∂μ) ≤ a + b * (r⁻¹) ^ s := by
    dsimp [a, b]
    exact integral_sq_late_of_activity_bound hm hc hr hc1 hK hV
      (hU0 s) (hU s) (hUi s) (hAi s) (hAsqi s)
      (hmean0 s hs) (hmean s hs) (hsecond s hs)
  have hcard : ((H - m : ℕ) : ℝ) * a ≤ (H : ℝ) * a := by
    apply mul_le_mul_of_nonneg_right _ ha
    exact_mod_cast Nat.sub_le H m
  have hgeom := geom_sum_Ico_le_mul hq hδ hm hgap H
  calc
    (∑ s ∈ Finset.Ico m H, ∫ ω, U s ω ^ 2 ∂μ) ≤
        ∑ s ∈ Finset.Ico m H, (a + b * (r⁻¹) ^ s) := by
      apply Finset.sum_le_sum
      intro s hs
      exact hstep s hs
    _ = ((H - m : ℕ) : ℝ) * a + b * ∑ s ∈ Finset.Ico m H, (r⁻¹) ^ s := by
      simp only [Finset.sum_add_distrib, Finset.sum_const, Nat.card_Ico,
        nsmul_eq_mul, Finset.mul_sum]
    _ ≤ (H : ℝ) * a + b * (((m : ℝ) / δ) * (r⁻¹) ^ H) := by
      exact add_le_add hcard (mul_le_mul_of_nonneg_left hgeom hb)
    _ = (c ^ 2 * c1 ^ 2 * V ^ 2 / (m : ℝ) ^ 2) * (H : ℝ) * r ^ (2 * h) +
        (c ^ 2 * K * c1 * V / (δ * (m : ℝ))) * r ^ (2 * h) * (r⁻¹) ^ H := by
      dsimp [a, b]
      field_simp [hδ.ne', ne_of_gt hmreal]
      <;> ring

/-- Early R8 with its mean budget proved from the actual initial lifetimes and
positional weights, rather than postulated. -/
lemma early_sum_integral_sq_le_of_D {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {A U : ℕ → Ω → ℝ} {c r C p lambda : ℝ} {m h : ℕ}
    {ι : Type*} (initial : Finset ι) (lifetime : ι → ℕ)
    (hp : 0 < p) (hp1 : p < 1) (hlambda : 0 < lambda)
    (hlifetime : ∀ i ∈ initial, lifetime i ≤ m)
    (hm : 0 < m) (hc : 0 ≤ c) (hr : 0 < r) (hr1 : r ≤ 1) (hC : 0 ≤ C)
    (hCpow : (r⁻¹) ^ (2 * m) ≤ C)
    (hA0 : ∀ s ω, 0 ≤ A s ω) (hAm : ∀ s ω, A s ω ≤ (m : ℝ))
    (hU0 : ∀ s ω, 0 ≤ U s ω)
    (hU : ∀ s ω, U s ω ≤ c / (m : ℝ) * A s ω * r ^ h * (r⁻¹) ^ s)
    (hUi : ∀ s, Integrable (fun ω => U s ω ^ 2) μ)
    (hAi : ∀ s, Integrable (A s) μ)
    (hmeanD : ∀ s, (∫ ω, A s ω ∂μ) =
      ∑ i ∈ initial, D (p / (m : ℝ)) m s (lifetime i)) :
    (∑ s ∈ Finset.range m, ∫ ω, U s ω ^ 2 ∂μ) ≤
      c ^ 2 * C * (p * (1 - p))⁻¹ *
        (∑ i ∈ initial, weight p lambda ((lifetime i : ℝ) / m)) * r ^ (2 * h) := by
  have hp10 : 0 < 1 - p := sub_pos.mpr hp1
  have hmean : (∑ s ∈ Finset.range m, ∫ ω, A s ω ∂μ) ≤
      (m : ℝ) * (p * (1 - p))⁻¹ *
        (∑ i ∈ initial, weight p lambda ((lifetime i : ℝ) / m)) := by
    calc
      (∑ s ∈ Finset.range m, ∫ ω, A s ω ∂μ) =
          ∑ s ∈ Finset.range m, ∑ i ∈ initial,
            D (p / (m : ℝ)) m s (lifetime i) := by
        apply Finset.sum_congr rfl
        intro s _hs
        exact hmeanD s
      _ ≤ (m : ℝ) *
          (∑ i ∈ initial, weight p lambda ((lifetime i : ℝ) / m)) /
            (p * (1 - p)) :=
        window_mean_partial_sum_le hp hp1 hlambda hm initial lifetime hlifetime m
      _ = (m : ℝ) * (p * (1 - p))⁻¹ *
          (∑ i ∈ initial, weight p lambda ((lifetime i : ℝ) / m)) := by
        field_simp [hp.ne', hp10.ne']
  exact early_sum_integral_sq_le hm hc hr hr1 hC hCpow hA0 hAm hU0 hU
    hUi hAi hmean

/-- The joined early/late R8 activity-second-moment bridge.  The time domain
`2 ≤ m`, `2*m ≤ h`, `m ≤ H` is the one in Proposition 4.2.  Only the named
pointwise activity, late R6 and late R7 inputs are assumed; the early budget
is the explicit `K0*V` input used by `early_sum_integral_sq_le`. -/
lemma r8_sum_integral_sq_le {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {A U : ℕ → Ω → ℝ} {c r C c1 K0 K V δ : ℝ} {m h H : ℕ}
    (hm : 2 ≤ m) (_hh : 2 * m ≤ h) (hmH : m ≤ H)
    (hc : 0 ≤ c) (hr : 0 < r) (hr1 : r ≤ 1) (hC : 0 ≤ C)
    (hCpow : (r⁻¹) ^ (2 * m) ≤ C) (hc1 : 0 ≤ c1)
    (hK : 0 ≤ K) (hV : 0 ≤ V) (hδ : 0 < δ)
    (hgap : δ / (m : ℝ) ≤ r⁻¹ - 1)
    (hA0 : ∀ s ω, 0 ≤ A s ω) (hAm : ∀ s ω, A s ω ≤ (m : ℝ))
    (hU0 : ∀ s ω, 0 ≤ U s ω)
    (hU : ∀ s ω, U s ω ≤ c / (m : ℝ) * A s ω * r ^ h * (r⁻¹) ^ s)
    (hUi : ∀ s, Integrable (fun ω => U s ω ^ 2) μ)
    (hAi : ∀ s, Integrable (A s) μ)
    (hAsqi : ∀ s, Integrable (fun ω => A s ω ^ 2) μ)
    (hearlyMean : (∑ s ∈ Finset.range m, ∫ ω, A s ω ∂μ) ≤
      (m : ℝ) * K0 * V)
    (hmean0 : ∀ s ∈ Finset.Ico m H, 0 ≤ ∫ ω, A s ω ∂μ)
    (hmean : ∀ s ∈ Finset.Ico m H, (∫ ω, A s ω ∂μ) ≤ c1 * V * r ^ s)
    (hsecond : ∀ s ∈ Finset.Ico m H, (∫ ω, A s ω ^ 2 ∂μ) ≤
      (∫ ω, A s ω ∂μ) ^ 2 + K * ∫ ω, A s ω ∂μ) :
    (∑ s ∈ Finset.range H, ∫ ω, U s ω ^ 2 ∂μ) ≤
      c ^ 2 * C * K0 * V * r ^ (2 * h) +
        (c ^ 2 * c1 ^ 2 * V ^ 2 / (m : ℝ) ^ 2) * (H : ℝ) * r ^ (2 * h) +
        (c ^ 2 * K * c1 * V / (δ * (m : ℝ))) * r ^ (2 * h) * (r⁻¹) ^ H := by
  have hmpos : 0 < m := by omega
  have he := early_sum_integral_sq_le hmpos hc hr hr1 hC hCpow hA0 hAm hU0 hU
    hUi hAi hearlyMean
  have hl := late_sum_integral_sq_le (H := H) hmpos hc hr hc1 hK hV hδ hgap hU0 hU
    hUi hAi hAsqi hmean0 hmean hsecond
  calc
    (∑ s ∈ Finset.range H, ∫ ω, U s ω ^ 2 ∂μ) =
        (∑ s ∈ Finset.range m, ∫ ω, U s ω ^ 2 ∂μ) +
          ∑ s ∈ Finset.Ico m H, ∫ ω, U s ω ^ 2 ∂μ := by
      rw [Finset.sum_range_add_sum_Ico _ hmH]
    _ ≤ c ^ 2 * C * K0 * V * r ^ (2 * h) +
        ((c ^ 2 * c1 ^ 2 * V ^ 2 / (m : ℝ) ^ 2) * (H : ℝ) * r ^ (2 * h) +
          (c ^ 2 * K * c1 * V / (δ * (m : ℝ))) * r ^ (2 * h) * (r⁻¹) ^ H) :=
      add_le_add he hl
    _ = c ^ 2 * C * K0 * V * r ^ (2 * h) +
        (c ^ 2 * c1 ^ 2 * V ^ 2 / (m : ℝ) ^ 2) * (H : ℝ) * r ^ (2 * h) +
        (c ^ 2 * K * c1 * V / (δ * (m : ℝ))) * r ^ (2 * h) * (r⁻¹) ^ H := by
      ring

/-- Window-specific R8 bridge.  Here `A_s` is literally the occupancy of the
labelled BERW window and `V` is the sum of the initial positional weights.
The first-moment budget is proved from `hmeanD`; the remaining hypotheses are
exactly the pointwise activity estimate and the late R6/R7 moment bounds. -/
lemma r8_sum_occupancy_sq_le_of_D {ι : Type*} [Fintype ι] {m h H : ℕ}
    [MeasurableSpace (Window m ι)] [MeasurableSingletonClass (Window m ι)]
    {μ : Measure (Window m ι)} [IsFiniteMeasure μ]
    {U : ℕ → Window m ι → ℝ} {c r C c1 K p lambda δ : ℝ}
    (initial : Finset ι) (lifetime : ι → ℕ)
    (hp : 0 < p) (hp1 : p < 1) (hlambda : 0 < lambda)
    (hlifetime : ∀ i ∈ initial, lifetime i ≤ m)
    (hm : 2 ≤ m) (_hh : 2 * m ≤ h) (hmH : m ≤ H)
    (hc : 0 ≤ c) (hr : 0 < r) (hr1 : r ≤ 1) (hC : 0 ≤ C)
    (hCpow : (r⁻¹) ^ (2 * m) ≤ C) (hc1 : 0 ≤ c1)
    (hK : 0 ≤ K) (hδ : 0 < δ) (hgap : δ / (m : ℝ) ≤ r⁻¹ - 1)
    (hU0 : ∀ s ω, 0 ≤ U s ω)
    (hU : ∀ s ω, U s ω ≤ c / (m : ℝ) * (occupancy ω : ℝ) * r ^ h * (r⁻¹) ^ s)
    (hUi : ∀ s, Integrable (fun ω => U s ω ^ 2) μ)
    (hmeanD : ∀ s : ℕ, (∫ ω, (occupancy ω : ℝ) ∂μ) =
      ∑ i ∈ initial, D (p / (m : ℝ)) m s (lifetime i))
    (hmean : ∀ s ∈ Finset.Ico m H, (∫ ω, (occupancy ω : ℝ) ∂μ) ≤
      c1 * (∑ i ∈ initial, weight p lambda ((lifetime i : ℝ) / m)) * r ^ s)
    (hsecond : ∀ s ∈ Finset.Ico m H, (∫ ω, (occupancy ω : ℝ) ^ 2 ∂μ) ≤
      (∫ ω, (occupancy ω : ℝ) ∂μ) ^ 2 + K * ∫ ω, (occupancy ω : ℝ) ∂μ) :
    (∑ s ∈ Finset.range H, ∫ ω, U s ω ^ 2 ∂μ) ≤
      c ^ 2 * C * (p * (1 - p))⁻¹ *
          (∑ i ∈ initial, weight p lambda ((lifetime i : ℝ) / m)) * r ^ (2 * h) +
        (c ^ 2 * c1 ^ 2 *
          (∑ i ∈ initial, weight p lambda ((lifetime i : ℝ) / m)) ^ 2 /
            (m : ℝ) ^ 2) * (H : ℝ) * r ^ (2 * h) +
        (c ^ 2 * K * c1 *
          (∑ i ∈ initial, weight p lambda ((lifetime i : ℝ) / m)) /
            (δ * (m : ℝ))) * r ^ (2 * h) * (r⁻¹) ^ H := by
  have hmpos : 0 < m := by omega
  have hp10 : 0 < 1 - p := sub_pos.mpr hp1
  have hmreal : (0 : ℝ) < m := by exact_mod_cast hmpos
  have hA0 : ∀ _s : ℕ, ∀ (ω : Window m ι), 0 ≤ (occupancy ω : ℝ) := by
    intro s ω
    exact Nat.cast_nonneg _
  have hAm : ∀ _s : ℕ, ∀ (ω : Window m ι), (occupancy ω : ℝ) ≤ (m : ℝ) := by
    intro s ω
    exact_mod_cast occupancy_le ω
  have hAi : ∀ _s : ℕ, Integrable (fun ω : Window m ι => (occupancy ω : ℝ)) μ := by
    intro s
    exact .of_finite
  have hAsqi : ∀ _s : ℕ, Integrable (fun ω : Window m ι => (occupancy ω : ℝ) ^ 2) μ := by
    intro s
    exact .of_finite
  have hmean0 : ∀ _s : ℕ, 0 ≤ ∫ ω, (occupancy ω : ℝ) ∂μ := by
    intro s
    exact integral_nonneg fun ω => Nat.cast_nonneg _
  have hearlyMean : (∑ s ∈ Finset.range m, ∫ ω, (occupancy ω : ℝ) ∂μ) ≤
      (m : ℝ) * (p * (1 - p))⁻¹ *
        (∑ i ∈ initial, weight p lambda ((lifetime i : ℝ) / m)) := by
    calc
      (∑ s ∈ Finset.range m, ∫ ω, (occupancy ω : ℝ) ∂μ) =
          ∑ s ∈ Finset.range m, ∑ i ∈ initial,
            D (p / (m : ℝ)) m s (lifetime i) := by
        apply Finset.sum_congr rfl
        intro s _hs
        exact hmeanD s
      _ ≤ (m : ℝ) *
          (∑ i ∈ initial, weight p lambda ((lifetime i : ℝ) / m)) /
            (p * (1 - p)) :=
        window_mean_partial_sum_le hp hp1 hlambda hmpos initial lifetime hlifetime m
      _ = (m : ℝ) * (p * (1 - p))⁻¹ *
          (∑ i ∈ initial, weight p lambda ((lifetime i : ℝ) / m)) := by
        field_simp [hp.ne', hp10.ne']
  have hV : 0 ≤ ∑ i ∈ initial, weight p lambda ((lifetime i : ℝ) / m) := by
    apply Finset.sum_nonneg
    intro i _hi
    have hs : 0 ≤ (lifetime i : ℝ) / m :=
      div_nonneg (Nat.cast_nonneg _) hmreal.le
    exact (mul_nonneg hp.le hs).trans (weight_ge_mul hp.le hlambda hs)
  exact r8_sum_integral_sq_le hm _hh hmH hc hr hr1 hC hCpow hc1 hK hV hδ
    hgap hA0 hAm hU0 hU hUi hAi hAsqi hearlyMean (fun s _hs => hmean0 s) hmean hsecond

/-- Inverse of the manuscript's exponential tilt, without natural-number
truncated subtraction or integer exponents. -/
lemma inv_exp_neg_div (lam : ℝ) (m : ℕ) :
    (Real.exp (-lam / (m : ℝ)))⁻¹ = Real.exp (lam / (m : ℝ)) := by
  have hneg : -lam / (m : ℝ) = -(lam / (m : ℝ)) := by ring
  rw [hneg, Real.exp_neg, inv_inv]

/-- If `lam ≤ Λ`, the early uniform factor for `r = exp(-lam/m)` can be
 taken to be `exp(2*Λ)`. -/
lemma exp_tilt_early_factor {lam Λ : ℝ} {m : ℕ} (hm : 0 < m)
    (hlam : 0 ≤ lam) (hlamΛ : lam ≤ Λ) :
    (Real.exp (-lam / (m : ℝ)))⁻¹ ^ (2 * m) ≤ Real.exp (2 * Λ) := by
  have hmreal : (0 : ℝ) < m := by exact_mod_cast hm
  rw [inv_exp_neg_div, ← Real.exp_nat_mul]
  apply Real.exp_le_exp.mpr
  have hid : ((2 * m : ℕ) : ℝ) * (lam / (m : ℝ)) = 2 * lam := by
    push_cast
    field_simp [ne_of_gt hmreal]
    <;> ring
  rw [hid]
  linarith

/-- A positive lower bound `δ ≤ lam` supplies the geometric gap used in the
late R8 sum for `r = exp(-lam/m)`. -/
lemma exp_tilt_gap {lam δ : ℝ} {m : ℕ} (hm : 0 < m) (hδlam : δ ≤ lam) :
    δ / (m : ℝ) ≤ (Real.exp (-lam / (m : ℝ)))⁻¹ - 1 := by
  have hmreal : (0 : ℝ) < m := by exact_mod_cast hm
  rw [inv_exp_neg_div]
  have hexp := Real.add_one_le_exp (lam / (m : ℝ))
  have hfrac : δ / (m : ℝ) ≤ lam / (m : ℝ) := by gcongr
  linarith

/-- The exponential tilt is at most one for a nonnegative rate. -/
lemma exp_neg_div_le_one {lam : ℝ} {m : ℕ} (hm : 0 < m) (hlam : 0 ≤ lam) :
    Real.exp (-lam / (m : ℝ)) ≤ 1 := by
  have hmreal : (0 : ℝ) < m := by exact_mod_cast hm
  apply Real.exp_le_one_iff.mpr
  exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hlam) hmreal.le

end Berw
