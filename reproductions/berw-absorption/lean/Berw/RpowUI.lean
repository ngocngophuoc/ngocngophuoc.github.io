import Mathlib

open scoped BigOperators ENNReal NNReal Topology
open Filter MeasureTheory

namespace Berw

set_option maxHeartbeats 600000 in
/-- A real-order de la Vallée Poussin criterion.  The hypothesis is phrased
with ordinary integrals because the application uses exact Gamma moments. -/
lemma uniformIntegrable_of_integral_rpow_bound {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (f : ℕ → Ω → ℝ)
    (hfm : ∀ n, StronglyMeasurable (f n))
    (hfnon : ∀ n, 0 ≤ᵐ[μ] f n) (hfint : ∀ n, Integrable (f n) μ)
    (q B : ℝ) (hq : 1 < q) (hB : 0 ≤ B)
    (hfqint : ∀ n, Integrable (fun ω => (f n ω) ^ q) μ)
    (hbound : ∀ n, (∫ ω, (f n ω) ^ q ∂μ) ≤ B) : UniformIntegrable f 1 μ := by
  apply uniformIntegrable_of le_rfl ENNReal.one_ne_top
    (fun n => (hfm n).aestronglyMeasurable)
  intro ε hε
  have hqsub : 0 < q - 1 := by linarith
  have hz : Tendsto (fun C : ℝ => C ^ (1 - q)) atTop (𝓝 0) := by
    convert tendsto_rpow_neg_atTop hqsub using 1 <;> ring
  have hlim : Tendsto (fun C : ℝ => B * C ^ (1 - q)) atTop (𝓝 0) := by
    simpa using hz.const_mul B
  have hev : ∀ᶠ C : ℝ in atTop, B * C ^ (1 - q) < ε :=
    hlim.eventually (eventually_lt_nhds hε)
  obtain ⟨C, hC, hCε⟩ := ((eventually_ge_atTop (1 : ℝ)).and hev).exists
  have hCpos : 0 < C := by linarith
  let Cnn : ℝ≥0 := C.toNNReal
  refine ⟨Cnn, fun n => ?_⟩
  have hE : MeasurableSet {ω | Cnn ≤ ‖f n ω‖₊} :=
    measurableSet_le measurable_const (hfm n).nnnorm.measurable
  let tail : Ω → ℝ := {ω | Cnn ≤ ‖f n ω‖₊}.indicator (f n)
  have htailint : Integrable tail μ := (hfint n).indicator hE
  have hpoint : tail ≤ᵐ[μ] fun ω => C ^ (1 - q) * (f n ω) ^ q := by
    dsimp [tail]
    filter_upwards [hfnon n] with ω hω
    by_cases hmem : ω ∈ {ω | Cnn ≤ ‖f n ω‖₊}
    · rw [Set.indicator_of_mem hmem]
      have hCf : C ≤ f n ω := by
        have hmem' : (Cnn : ℝ) ≤ ‖f n ω‖ := by exact_mod_cast hmem
        simpa [Cnn, Real.norm_of_nonneg hω, Real.coe_toNNReal C hCpos.le] using hmem'
      have hfpos : 0 < f n ω := lt_of_lt_of_le hCpos hCf
      have hpow : C ^ (q - 1) * f n ω ≤ (f n ω) ^ q := by
        have he : (f n ω) ^ q = (f n ω) ^ (q - 1) * f n ω := by
          calc
            (f n ω) ^ q = (f n ω) ^ (q - 1 + 1) := by congr 1 <;> ring
            _ = (f n ω) ^ (q - 1) * (f n ω) ^ (1 : ℝ) :=
              Real.rpow_add hfpos (q - 1) 1
            _ = (f n ω) ^ (q - 1) * f n ω := by rw [Real.rpow_one]
        rw [he]
        exact mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow hCpos.le hCf hqsub.le) hω
      have hCid : C ^ (1 - q) * C ^ (q - 1) = 1 := by
        rw [← Real.rpow_add hCpos]
        simp
      calc
        f n ω = C ^ (1 - q) * (C ^ (q - 1) * f n ω) := by
          rw [← mul_assoc, hCid, one_mul]
        _ ≤ C ^ (1 - q) * (f n ω) ^ q :=
          mul_le_mul_of_nonneg_left hpow (Real.rpow_nonneg hCpos.le _)
    · rw [Set.indicator_of_notMem hmem]
      exact mul_nonneg (Real.rpow_nonneg hCpos.le _) (Real.rpow_nonneg hω _)
  have htailnon : 0 ≤ᵐ[μ] tail := by
    dsimp [tail]
    filter_upwards [hfnon n] with ω hω
    by_cases hmem : ω ∈ {ω | Cnn ≤ ‖f n ω‖₊}
    · rw [Set.indicator_of_mem hmem]
      exact hω
    · rw [Set.indicator_of_notMem hmem]
      exact le_rfl
  have hnorm : (∫ ω, ‖tail ω‖ ∂μ) = ∫ ω, tail ω ∂μ := by
    apply integral_congr_ae
    filter_upwards [htailnon] with ω hω
    exact Real.norm_of_nonneg hω
  have hreal : (∫ ω, tail ω ∂μ) ≤ B * C ^ (1 - q) := by
    calc
      (∫ ω, tail ω ∂μ) ≤ ∫ ω, C ^ (1 - q) * (f n ω) ^ q ∂μ :=
        integral_mono_ae htailint ((hfqint n).const_mul _) hpoint
      _ = C ^ (1 - q) * ∫ ω, (f n ω) ^ q ∂μ := by rw [integral_const_mul]
      _ ≤ C ^ (1 - q) * B := mul_le_mul_of_nonneg_left (hbound n)
        (Real.rpow_nonneg hCpos.le _)
      _ = B * C ^ (1 - q) := by ring
  rw [eLpNorm_one_eq_lintegral_enorm,
    ← ofReal_integral_norm_eq_lintegral_enorm htailint, hnorm]
  exact (ENNReal.ofReal_le_ofReal (hreal.trans hCε.le))

end Berw
