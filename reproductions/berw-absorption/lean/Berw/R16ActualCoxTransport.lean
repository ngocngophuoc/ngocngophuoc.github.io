import Berw.R16DisappearanceTransport
import Berw.R16GlobalCox

/-!
# Actual disappearance transport to the constructed global R16 Cox law

This file specializes the abstract conditional-mixing theorem to the global
Cox kernel whose every finite Poisson component uses the same full-history
sample.  The conditional disappearance limit remains an explicit hypothesis.
-/

namespace Berw

open scoped BigOperators ENNReal NNReal Topology unitInterval
open Filter MeasureTheory ProbabilityTheory Set
open BoundedContinuousFunction

set_option autoImplicit false

/-- The probability-measure target used below has exactly the underlying
global Cox law constructed from one shared history, not another target law. -/
@[simp] lemma kernelAverage_r16GlobalCoxKernel_toMeasure {p : I}
    (hp : 0 < (p : ℝ)) (q lambda : ℝ) :
    (kernelAverage (fullMeasure p) (r16GlobalCoxKernel hp q lambda) :
      Measure (Measure (I × WithTop ℝ))) = r16GlobalCoxPointLaw hp q lambda := rfl

/-- Actual R16 disappearance transport to the global spatial Cox coupling.
Every slab of the target uses the one history appearing on the right. -/
theorem tendstoInDistribution_switchedDisappearance_to_r16GlobalCox
    [TopologicalSpace (Measure (I × WithTop ℝ))]
    [OpensMeasurableSpace (Measure (I × WithTop ℝ))]
    {p : I} (hp : 0 < (p : ℝ)) (lam q lambda : ℝ)
    (hC : ∀ᵐ ω ∂fullMeasure p, ∀ F : Measure (I × WithTop ℝ) →ᵇ ℝ,
      Tendsto (fun m => ∫ ξ, F (disappearancePointMeasure ξ Finset.univ
        empiricalPoint lam ((m + 1 : ℕ) : ℝ) (((m + 1 : ℕ) : ℝ) ^ (p : ℝ)))
        ∂switchedWindowKernel p m ω) atTop
        (𝓝 (∫ ρ, F ρ ∂r16GlobalCoxKernel hp q lambda ω))) :
    TendstoInDistribution
      (fun m (z : FullPath × (ℕ → Window (m + 1) (Fin (m + 1)))) =>
        disappearancePointMeasure z.2 Finset.univ empiricalPoint lam
          ((m + 1 : ℕ) : ℝ) (((m + 1 : ℕ) : ℝ) ^ (p : ℝ)))
      atTop Prod.snd (fun m => switchedCouplingMeasure p m)
      ((fullMeasure p) ⊗ₘ r16GlobalCoxKernel hp q lambda) := by
  exact tendstoInDistribution_switchedDisappearance_of_conditional p lam
    (r16GlobalCoxKernel hp q lambda) hC

/-- The same result as convergence of the actual unconditional disappearance
laws to the constructed global R16 Cox point law. -/
theorem tendsto_switchedDisappearanceLaw_to_r16GlobalCox
    [TopologicalSpace (Measure (I × WithTop ℝ))]
    [OpensMeasurableSpace (Measure (I × WithTop ℝ))]
    {p : I} (hp : 0 < (p : ℝ)) (lam q lambda : ℝ)
    (hC : ∀ᵐ ω ∂fullMeasure p, ∀ F : Measure (I × WithTop ℝ) →ᵇ ℝ,
      Tendsto (fun m => ∫ ξ, F (disappearancePointMeasure ξ Finset.univ
        empiricalPoint lam ((m + 1 : ℕ) : ℝ) (((m + 1 : ℕ) : ℝ) ^ (p : ℝ)))
        ∂switchedWindowKernel p m ω) atTop
        (𝓝 (∫ ρ, F ρ ∂r16GlobalCoxKernel hp q lambda ω))) :
    Tendsto (fun m => (⟨switchedDisappearanceLaw p lam m, inferInstance⟩ :
      ProbabilityMeasure (Measure (I × WithTop ℝ)))) atTop
      (@nhds (ProbabilityMeasure (Measure (I × WithTop ℝ))) inferInstance
        (kernelAverage (fullMeasure p) (r16GlobalCoxKernel hp q lambda))) := by
  have h := (tendstoInDistribution_switchedDisappearance_to_r16GlobalCox
    hp lam q lambda hC).tendsto
  have hlimit : (⟨((fullMeasure p) ⊗ₘ r16GlobalCoxKernel hp q lambda).map Prod.snd,
      Measure.isProbabilityMeasure_map measurable_snd.aemeasurable⟩ :
      ProbabilityMeasure (Measure (I × WithTop ℝ))) =
      kernelAverage (fullMeasure p) (r16GlobalCoxKernel hp q lambda) := by
    apply ProbabilityMeasure.toMeasure_injective
    change ((fullMeasure p) ⊗ₘ r16GlobalCoxKernel hp q lambda).map Prod.snd =
      (fullMeasure p).bind (r16GlobalCoxKernel hp q lambda)
    rw [← Measure.snd_compProd]
    rfl
  rw [hlimit] at h
  exact h

end Berw

#print axioms Berw.tendstoInDistribution_switchedDisappearance_to_r16GlobalCox
#print axioms Berw.tendsto_switchedDisappearanceLaw_to_r16GlobalCox
#print axioms Berw.kernelAverage_r16GlobalCoxKernel_toMeasure
