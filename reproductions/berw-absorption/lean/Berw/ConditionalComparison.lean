import Berw.Comparison

namespace Berw

open Filter MeasureTheory
open scoped BigOperators Topology

/-- The history-wise one-step comparison in Lemma 3.2. `Fcur` is `Q` times the
independent-product factor and `Cnext` is the conditional expectation of the
next value. Both inequalities are derived from the finite-product estimate. -/
lemma conditional_product_step_bounds {Ω ι : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} (s : Finset ι) (u : ι → Ω → ℝ)
    (Fcur Cnext Q : Ω → ℝ)
    (hQ : ∀ᵐ ω ∂μ, 0 ≤ Q ω)
    (hu : ∀ᵐ ω ∂μ, ∀ i ∈ s, 0 ≤ u i ω)
    (hF : ∀ᵐ ω ∂μ, Fcur ω = Q ω * ∏ i ∈ s, (1 + u i ω)⁻¹)
    (hC : ∀ᵐ ω ∂μ, Cnext ω = Q ω * (1 - ∑ i ∈ s, u i ω)) :
    ∀ᵐ ω ∂μ,
      -(Q ω * (∑ i ∈ s, u i ω) ^ 2) ≤ Cnext ω - Fcur ω ∧
        Cnext ω - Fcur ω ≤ 0 := by
  classical
  filter_upwards [hQ, hu, hF, hC] with ω hQω huω hFω hCω
  have hb := comparison_product_bounds s (fun i => u i ω) huω
  have hmul_lower := mul_le_mul_of_nonneg_left hb.1 hQω
  have hmul_upper := mul_le_mul_of_nonneg_left hb.2 hQω
  rw [hFω, hCω]
  constructor <;> nlinarith

/-- A one-step unconditional comparison obtained by integrating history-wise
bounds and using the law of total expectation. -/
lemma integral_conditional_step_bounds {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {m : MeasurableSpace Ω}
    (hm : m ≤ mΩ) (Fcur Fnext U Q : Ω → ℝ)
    (hFcur : Integrable Fcur μ)
    (hU2 : Integrable (fun ω => U ω ^ 2) μ)
    (hQmeas : @MeasureTheory.AEStronglyMeasurable Ω ℝ _ mΩ mΩ Q μ)    (hQ0 : ∀ᵐ ω ∂μ, 0 ≤ Q ω) (hQ1 : ∀ᵐ ω ∂μ, Q ω ≤ 1)
    (hupper : ∀ᵐ ω ∂μ, μ[Fnext | m] ω - Fcur ω ≤ 0)
    (hlower : ∀ᵐ ω ∂μ, -(Q ω * U ω ^ 2) ≤ μ[Fnext | m] ω - Fcur ω) :
    0 ≤ (∫ ω, Fcur ω ∂μ) - ∫ ω, Fnext ω ∂μ ∧
      (∫ ω, Fcur ω ∂μ) - ∫ ω, Fnext ω ∂μ ≤ ∫ ω, U ω ^ 2 ∂μ := by
  have hQbound : ∀ᵐ ω ∂μ, ‖Q ω‖ ≤ 1 := by
    filter_upwards [hQ0, hQ1] with ω h0 h1
    simpa [Real.norm_eq_abs, abs_of_nonneg h0] using h1
  have hQU : Integrable (fun ω => Q ω * U ω ^ 2) μ :=
    hU2.bdd_mul hQmeas hQbound
  have hdiff_int : Integrable (fun ω => μ[Fnext | m] ω - Fcur ω) μ :=
    integrable_condExp.sub hFcur
  have hdiff : (∫ ω, μ[Fnext | m] ω - Fcur ω ∂μ) =
      (∫ ω, Fnext ω ∂μ) - ∫ ω, Fcur ω ∂μ := by
    rw [integral_sub integrable_condExp hFcur, integral_condExp hm]
  have hu_int : (∫ ω, μ[Fnext | m] ω - Fcur ω ∂μ) ≤ 0 :=
    integral_nonpos_of_ae hupper
  have hl_int := integral_mono_ae hQU.neg hdiff_int hlower
  simp only [Pi.neg_apply] at hl_int
  rw [integral_neg, hdiff] at hl_int
  have hQUle : (∫ ω, Q ω * U ω ^ 2 ∂μ) ≤ ∫ ω, U ω ^ 2 ∂μ := by
    apply integral_mono_ae hQU hU2
    filter_upwards [hQ0, hQ1] with ω h0 h1
    nlinarith [sq_nonneg (U ω), mul_nonneg (sub_nonneg.mpr h1) (sq_nonneg (U ω))]
  rw [hdiff] at hu_int
  constructor <;> linarith

/-- Elementary finite telescoping with the one-sided quadratic error. -/
lemma telescoping_step_bounds (F E : ℕ → ℝ) (H : ℕ)
    (hstep : ∀ s < H, 0 ≤ F s - F (s + 1) ∧ F s - F (s + 1) ≤ E s) :
    0 ≤ F 0 - F H ∧ F 0 - F H ≤ ∑ s ∈ Finset.range H, E s := by
  induction H with
  | zero => simp
  | succ H ih =>
      have hprev : ∀ s < H, 0 ≤ F s - F (s + 1) ∧ F s - F (s + 1) ≤ E s :=
        fun s hs => hstep s (Nat.lt_succ_of_lt hs)
      have hi := ih hprev
      have hH := hstep H (Nat.lt_succ_self H)
      rw [Finset.sum_range_succ]
      constructor <;> linarith

/-- R5's expectation comparison, with the exact conditional-history bounds
as its local premises. The final sum is over `s = 0, ..., H-1`. -/
lemma expectation_comparison_of_conditional_steps {Ω : Type*}
    [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    (ℱ : ℕ → MeasurableSpace Ω) (hℱ : ∀ s, ℱ s ≤ mΩ)
    (F Q U : ℕ → Ω → ℝ) (H : ℕ)
    (hFint : ∀ s, Integrable (F s) μ)
    (hQmeas : ∀ s, AEStronglyMeasurable (Q s) μ)
    (hQ0 : ∀ s, ∀ᵐ ω ∂μ, 0 ≤ Q s ω)
    (hQ1 : ∀ s, ∀ᵐ ω ∂μ, Q s ω ≤ 1)
    (hU2 : ∀ s, Integrable (fun ω => U s ω ^ 2) μ)
    (hupper : ∀ s < H, ∀ᵐ ω ∂μ,
      μ[F (s + 1) | ℱ s] ω - F s ω ≤ 0)
    (hlower : ∀ s < H, ∀ᵐ ω ∂μ,
      -(Q s ω * U s ω ^ 2) ≤ μ[F (s + 1) | ℱ s] ω - F s ω) :
    0 ≤ (∫ ω, F 0 ω ∂μ) - ∫ ω, F H ω ∂μ ∧
      (∫ ω, F 0 ω ∂μ) - ∫ ω, F H ω ∂μ ≤
        ∑ s ∈ Finset.range H, ∫ ω, U s ω ^ 2 ∂μ := by
  apply telescoping_step_bounds
    (F := fun s => ∫ ω, F s ω ∂μ) (E := fun s => ∫ ω, U s ω ^ 2 ∂μ) H
  intro s hs
  exact integral_conditional_step_bounds (hℱ s) (F s) (F (s + 1))
    (U s) (Q s) (hFint s) (hU2 s) (hQmeas s) (hQ0 s) (hQ1 s)
    (hupper s hs) (hlower s hs)

end Berw
