import Berw.R16SampledPosition
import Berw.R16SpatialPPP
import Berw.SwitchedWindow
import Berw.TheoremCHighestTopology

/-!
# Transport of conditional disappearance limits to unconditional Cox laws

This file contains the measure-theoretic mixing step in the proof of R16.
Conditional laws are represented by Markov kernels on one common full-history
space.  Almost-sure weak convergence of the kernel fibres, together with
boundedness of continuous test functions, gives weak convergence of the mixed
probability laws.  No disappearance-process limit is asserted here.
-/

namespace Berw

open scoped BigOperators ENNReal NNReal Topology unitInterval
open Filter MeasureTheory ProbabilityTheory Set
open BoundedContinuousFunction

set_option autoImplicit false

/-- The probability law obtained by sampling a history and then a point from
its conditional Markov kernel. -/
noncomputable def kernelAverage {Ω X : Type*} [MeasurableSpace Ω]
    [MeasurableSpace X] (P : Measure Ω) [IsProbabilityMeasure P]
    (K : Kernel Ω X) [IsMarkovKernel K] : ProbabilityMeasure X :=
  ⟨P.bind K, isProbabilityMeasure_bind K.aemeasurable
    (Filter.Eventually.of_forall fun _ => inferInstance)⟩

@[simp] lemma kernelAverage_toMeasure {Ω X : Type*} [MeasurableSpace Ω]
    [MeasurableSpace X] (P : Measure Ω) [IsProbabilityMeasure P]
    (K : Kernel Ω X) [IsMarkovKernel K] :
    (kernelAverage P K : Measure X) = P.bind K := rfl

/-- Integrating a bounded continuous test against a kernel average is the
iterated conditional expectation. -/
lemma integral_kernelAverage {Ω X : Type*} [MeasurableSpace Ω]
    [TopologicalSpace Ω] [OpensMeasurableSpace Ω]
    [MeasurableSpace X] [TopologicalSpace X] [OpensMeasurableSpace X]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (K : Kernel Ω X) [IsMarkovKernel K] (F : X →ᵇ ℝ) :
    (∫ x, F x ∂(kernelAverage P K : Measure X)) =
      ∫ ω, ∫ x, F x ∂K ω ∂P := by
  letI : IsProbabilityMeasure (P ⊗ₘ K) := by infer_instance
  have hG : Integrable (fun z : Ω × X => F z.2) (P ⊗ₘ K) := by
    apply Integrable.of_bound
      (F.measurable.comp measurable_snd).aestronglyMeasurable ‖F‖
    filter_upwards with z
    exact (F.norm_coe_le_norm z.2)
  change (∫ x, F x ∂P.bind K) = _
  rw [← Measure.snd_compProd]
  change (∫ x, F x ∂Measure.map Prod.snd (P ⊗ₘ K)) = _
  rw [integral_map measurable_snd.aemeasurable F.continuous.aestronglyMeasurable]
  exact (Measure.integral_compProd hG)

/-- **Almost-sure conditional weak limits mix.**  Almost-sure weak convergence
of the fibres of a sequence of Markov kernels implies weak convergence of
their unconditional laws in the usual bounded-continuous topology.  This is
dominated convergence, not an asserted BERW disappearance limit. -/
theorem tendsto_kernelAverage {Ω X : Type*} [MeasurableSpace Ω]
    [TopologicalSpace Ω] [OpensMeasurableSpace Ω]
    [MeasurableSpace X] [TopologicalSpace X] [OpensMeasurableSpace X]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (K : ℕ → Kernel Ω X) [∀ n, IsMarkovKernel (K n)]
    (Q : Kernel Ω X) [IsMarkovKernel Q]
    (h : ∀ᵐ ω ∂P, ∀ F : X →ᵇ ℝ, Tendsto
      (fun n => ∫ x, F x ∂K n ω) atTop (𝓝 (∫ x, F x ∂Q ω))) :
    Tendsto (fun n => kernelAverage P (K n)) atTop
      (𝓝 (kernelAverage P Q)) := by
  apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.2
  intro F
  simp_rw [integral_kernelAverage]
  apply tendsto_integral_of_dominated_convergence (fun _ => ‖F‖)
  · intro n
    exact F.continuous.stronglyMeasurable.integral_kernel.aestronglyMeasurable
  · exact (integrable_const _)
  · intro n
    filter_upwards with ω
    calc
      ‖∫ x, F x ∂K n ω‖ ≤ ‖F‖ * (K n ω).real Set.univ := by
        apply norm_integral_le_of_norm_le_const
        filter_upwards with x
        exact (F.norm_coe_le_norm x)
      _ = ‖F‖ := by simp
  · filter_upwards [h] with ω hω
    exact (hω F)

/-! ## Measurability of the actual finite-window disappearance map -/

local instance disappearanceOptionFinMeasurableSpace (m : ℕ) :
    MeasurableSpace (Option (Fin m)) := ⊤

local instance r16TransportWindowMeasurableSpace (m : ℕ) (ι : Type*) :
    MeasurableSpace (Window m ι) := ⊤

/-- The finite-death deadline events are measurable without assuming that the
path follows the BERW update. -/
lemma measurableSet_familyDeath_le_nat_forSwitched {m : ℕ} (i : Fin (m + 1)) (n : ℕ) :
    MeasurableSet {ξ : ℕ → Window (m + 1) (Fin (m + 1)) |
      familyDeath ξ i ≤ (n : WithTop ℕ)} := by
  have hmeas (j : ℕ) : MeasurableSet
      {ξ : ℕ → Window (m + 1) (Fin (m + 1)) | familyCount (ξ j) i = 0} := by
    exact (measurable_of_finite (fun η : Window (m + 1) (Fin (m + 1)) =>
      familyCount η i)).comp (measurable_pi_apply j) (MeasurableSet.singleton 0)
  have hset : {ξ : ℕ → Window (m + 1) (Fin (m + 1)) |
      familyDeath ξ i ≤ (n : WithTop ℕ)} =
      ⋃ j ∈ Finset.range (n + 1), {ξ | familyCount (ξ j) i = 0} := by
    ext ξ
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_range, exists_prop]
    calc
      _ ↔ ∃ j ≤ n, familyCount (ξ j) i ∈ ({0} : Set ℕ) :=
        MeasureTheory.hittingAfter_bot_le_iff
      _ ↔ _ := by
        constructor
        · rintro ⟨j, hj, hzero⟩
          exact ⟨j, by omega, hzero⟩
        · rintro ⟨j, hj, hzero⟩
          exact ⟨j, by omega, hzero⟩
  rw [hset]
  exact Finset.measurableSet_biUnion _ fun j _hj => hmeas j

lemma measurableSet_familyDeath_lt_nat_forSwitched {m : ℕ} (i : Fin (m + 1)) (n : ℕ) :
    MeasurableSet {ξ : ℕ → Window (m + 1) (Fin (m + 1)) |
      familyDeath ξ i < (n : WithTop ℕ)} := by
  have hmeas (j : ℕ) : MeasurableSet
      {ξ : ℕ → Window (m + 1) (Fin (m + 1)) | familyCount (ξ j) i = 0} := by
    exact (measurable_of_finite (fun η : Window (m + 1) (Fin (m + 1)) =>
      familyCount η i)).comp (measurable_pi_apply j) (MeasurableSet.singleton 0)
  have hset : {ξ : ℕ → Window (m + 1) (Fin (m + 1)) |
      familyDeath ξ i < (n : WithTop ℕ)} =
      ⋃ j ∈ Finset.range n, {ξ | familyCount (ξ j) i = 0} := by
    ext ξ
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_range, exists_prop]
    calc
      _ ↔ ∃ j ∈ Set.Ico (0 : ℕ) n, familyCount (ξ j) i ∈ ({0} : Set ℕ) :=
        MeasureTheory.hittingAfter_lt_iff
      _ ↔ _ := by
        constructor
        · rintro ⟨j, ⟨_hj0, hjn⟩, hzero⟩
          exact ⟨j, hjn, hzero⟩
        · rintro ⟨j, hjn, hzero⟩
          exact ⟨j, ⟨Nat.zero_le _, hjn⟩, hzero⟩
  rw [hset]
  exact Finset.measurableSet_biUnion _ fun j _hj => hmeas j

/-- Each actual family extinction time is measurable as an extended natural
number. -/
lemma measurable_familyDeath_forSwitched {m : ℕ} (i : Fin (m + 1)) :
    Measurable (fun ξ : ℕ → Window (m + 1) (Fin (m + 1)) => familyDeath ξ i) := by
  apply measurable_to_countable'
  intro x
  induction x using WithTop.recTopCoe with
  | top =>
      have hmeas (j : ℕ) : MeasurableSet
          {ξ : ℕ → Window (m + 1) (Fin (m + 1)) | familyCount (ξ j) i = 0} := by
        exact (measurable_of_finite (fun η : Window (m + 1) (Fin (m + 1)) =>
          familyCount η i)).comp (measurable_pi_apply j) (MeasurableSet.singleton 0)
      have hset : {ξ : ℕ → Window (m + 1) (Fin (m + 1)) | familyDeath ξ i = ⊤} =
          ⋂ j : ℕ, {ξ | familyCount (ξ j) i ≠ 0} := by
        ext ξ
        simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_iInter]
        change MeasureTheory.hittingAfter
          (fun n (η : ℕ → Window (m + 1) (Fin (m + 1))) => familyCount (η n) i)
          {0} 0 ξ = ⊤ ↔ _
        rw [MeasureTheory.hittingAfter_eq_top_iff]
        simp
      change MeasurableSet {ξ : ℕ → Window (m + 1) (Fin (m + 1)) |
        familyDeath ξ i = ⊤}
      rw [hset]
      exact MeasurableSet.iInter fun j => (hmeas j).compl
  | coe n =>
      have hle := measurableSet_familyDeath_le_nat_forSwitched i n
      have hlt := measurableSet_familyDeath_lt_nat_forSwitched i n
      have hset : {ξ : ℕ → Window (m + 1) (Fin (m + 1)) |
          familyDeath ξ i = (n : WithTop ℕ)} =
          {ξ | familyDeath ξ i ≤ (n : WithTop ℕ)} \
            {ξ | familyDeath ξ i < (n : WithTop ℕ)} := by
        ext ξ
        simp only [Set.mem_ofPred_eq, Set.mem_diff]
        constructor
        · intro h
          rw [h]
          exact ⟨le_rfl, lt_irrefl _⟩
        · rintro ⟨hle, hnlt⟩
          exact (le_antisymm hle (not_lt.mp hnlt))
      change MeasurableSet {ξ : ℕ → Window (m + 1) (Fin (m + 1)) |
        familyDeath ξ i = (n : WithTop ℕ)}
      rw [hset]
      exact (hle.diff hlt)

/-- The affine rescaling of discrete extinction times is measurable, including
the non-extinction point at `+∞`. -/
lemma measurable_rescaledDeathTime_forSwitched (lam memory scale : ℝ) :
    Measurable (rescaledDeathTime lam memory scale) := by
  apply WithTop.measurable_of_measurable_comp_coe
  change Measurable (fun n : ℕ =>
    (((lam * (n : ℝ) / memory - Real.log scale : ℝ)) : WithTop ℝ))
  fun_prop

/-- The actual marked disappearance configuration is measurable for the Giry
sigma algebra on counting measures. -/
lemma measurable_disappearancePointMeasure_forSwitched {m : ℕ} {β : Type*}
    [MeasurableSpace β] (J : Finset (Fin (m + 1))) (pos : Fin (m + 1) → β)
    (lam memory scale : ℝ) :
    Measurable (fun ξ : ℕ → Window (m + 1) (Fin (m + 1)) =>
      disappearancePointMeasure ξ J pos lam memory scale) := by
  unfold disappearancePointMeasure
  apply Finset.measurable_sum
  intro i _hi
  apply Measure.measurable_dirac.comp
  exact (measurable_const.prodMk
    ((measurable_rescaledDeathTime_forSwitched lam memory scale).comp (measurable_familyDeath_forSwitched i)))

/-- Conditional law of the actual R16 disappearance point measure on one
full-history path.  Positions and the `m^p` scale are the exact ones already
used by the empirical profile and switched absorption results. -/
noncomputable def switchedDisappearanceKernel (p : I) (lam : ℝ) (m : ℕ) :
    Kernel FullPath (Measure (I × WithTop ℝ)) :=
  Kernel.map (switchedWindowKernel p m)
    (fun ξ => disappearancePointMeasure ξ Finset.univ empiricalPoint lam
      ((m + 1 : ℕ) : ℝ) (((m + 1 : ℕ) : ℝ) ^ (p : ℝ)))

instance isMarkovKernel_switchedDisappearanceKernel (p : I) (lam : ℝ) (m : ℕ) :
    IsMarkovKernel (switchedDisappearanceKernel p lam m) := by
  unfold switchedDisappearanceKernel
  apply Kernel.IsMarkovKernel.map
  exact (measurable_disappearancePointMeasure_forSwitched Finset.univ empiricalPoint lam
    ((m + 1 : ℕ) : ℝ) (((m + 1 : ℕ) : ℝ) ^ (p : ℝ)))

@[simp] lemma switchedDisappearanceKernel_apply (p : I) (lam : ℝ) (m : ℕ)
    (ω : FullPath) :
    switchedDisappearanceKernel p lam m ω =
      (switchedWindowKernel p m ω).map
        (fun ξ => disappearancePointMeasure ξ Finset.univ empiricalPoint lam
          ((m + 1 : ℕ) : ℝ) (((m + 1 : ℕ) : ℝ) ^ (p : ℝ))) := by
  apply Kernel.map_apply
  exact (measurable_disappearancePointMeasure_forSwitched Finset.univ empiricalPoint lam
    ((m + 1 : ℕ) : ℝ) (((m + 1 : ℕ) : ℝ) ^ (p : ℝ)))

/-- Fibre-wise, the new kernel is just the fresh BERW continuation law pushed
forward by its actual disappearance configuration. -/
lemma switchedDisappearanceKernel_eq_map_berwPathMeasure (p : I) (lam : ℝ)
    (m : ℕ) (ω : FullPath) :
    switchedDisappearanceKernel p lam m ω =
      (berwPathMeasure (switchedInitialWindow m ω)
        (unitInterval.toNNReal p / ((m + 1 : ℕ) : NNReal))
        (birthParam_mul_le (unitInterval.toNNReal p) p.2.2)).map
        (fun ξ => disappearancePointMeasure ξ Finset.univ empiricalPoint lam
          ((m + 1 : ℕ) : ℝ) (((m + 1 : ℕ) : ℝ) ^ (p : ℝ))) := by
  rw [switchedDisappearanceKernel_apply, switchedWindowKernel_apply]

/-- The unconditional disappearance law on the common preparation/continuation
probability space. -/
noncomputable def switchedDisappearanceLaw (p : I) (lam : ℝ) (m : ℕ) :
    Measure (Measure (I × WithTop ℝ)) :=
  (switchedCouplingMeasure p m).map (fun z =>
    disappearancePointMeasure z.2 Finset.univ empiricalPoint lam
      ((m + 1 : ℕ) : ℝ) (((m + 1 : ℕ) : ℝ) ^ (p : ℝ)))

instance isProbabilityMeasure_switchedDisappearanceLaw (p : I) (lam : ℝ)
    (m : ℕ) : IsProbabilityMeasure (switchedDisappearanceLaw p lam m) := by
  unfold switchedDisappearanceLaw
  apply Measure.isProbabilityMeasure_map
  exact (measurable_disappearancePointMeasure_forSwitched Finset.univ empiricalPoint lam
    ((m + 1 : ℕ) : ℝ) (((m + 1 : ℕ) : ℝ) ^ (p : ℝ))).comp measurable_snd |>.aemeasurable

/-- The two constructions of the unconditional law agree exactly: mixing the
conditional disappearance kernels is the pushforward of the genuine switched
coupling, with one shared preparation history and no fresh history per mark. -/
theorem kernelAverage_switchedDisappearanceKernel (p : I) (lam : ℝ) (m : ℕ) :
    (kernelAverage (fullMeasure p) (switchedDisappearanceKernel p lam m) :
      Measure (Measure (I × WithTop ℝ))) = switchedDisappearanceLaw p lam m := by
  have hf : Measurable (fun ξ : ℕ → Window (m + 1) (Fin (m + 1)) =>
      disappearancePointMeasure ξ Finset.univ empiricalPoint lam
        ((m + 1 : ℕ) : ℝ) (((m + 1 : ℕ) : ℝ) ^ (p : ℝ))) :=
    measurable_disappearancePointMeasure_forSwitched Finset.univ empiricalPoint lam
      ((m + 1 : ℕ) : ℝ) (((m + 1 : ℕ) : ℝ) ^ (p : ℝ))
  change (fullMeasure p).bind (Kernel.map (switchedWindowKernel p m) _) = _
  rw [← Measure.map_comp (fullMeasure p) (switchedWindowKernel p m) hf]
  unfold switchedDisappearanceLaw switchedCouplingMeasure
  rw [← Measure.snd_compProd]
  change (((fullMeasure p) ⊗ₘ (switchedWindowKernel p m)).map Prod.snd).map _ = _
  rw [Measure.map_map hf measurable_snd]
  rfl

/-- Bounded-continuous expectations under the actual conditional
 disappearance kernel are expectations on its fresh BERW continuation. -/
lemma integral_switchedDisappearanceKernel
    [TopologicalSpace (Measure (I × WithTop ℝ))]
    [OpensMeasurableSpace (Measure (I × WithTop ℝ))]
    (p : I) (lam : ℝ) (m : ℕ) (ω : FullPath)
    (F : Measure (I × WithTop ℝ) →ᵇ ℝ) :
    (∫ ρ, F ρ ∂switchedDisappearanceKernel p lam m ω) =
      ∫ ξ, F (disappearancePointMeasure ξ Finset.univ empiricalPoint lam
        ((m + 1 : ℕ) : ℝ) (((m + 1 : ℕ) : ℝ) ^ (p : ℝ)))
        ∂switchedWindowKernel p m ω := by
  rw [switchedDisappearanceKernel_apply]
  exact integral_map
    (measurable_disappearancePointMeasure_forSwitched Finset.univ empiricalPoint lam
      ((m + 1 : ℕ) : ℝ) (((m + 1 : ℕ) : ℝ) ^ (p : ℝ))).aemeasurable
    F.continuous.aestronglyMeasurable

/-- **R16 disappearance transport.**  If, almost surely on the genuine
full-history path, the actual switched disappearance configurations converge
weakly to a conditional kernel `Q`, then the actual random disappearance
measures on the switched couplings converge in distribution to a sample from
`Q` on the *same* history.  The topology on counting measures is an explicit
parameter: it can be the vague topology once its open sets are proved Giry
measurable.  No positional sample is substituted for the disappearance
configuration and no limiting law is presupposed. -/
theorem tendstoInDistribution_switchedDisappearance_of_conditional
    [TopologicalSpace (Measure (I × WithTop ℝ))]
    [OpensMeasurableSpace (Measure (I × WithTop ℝ))]
    (p : I) (lam : ℝ)
    (Q : Kernel FullPath (Measure (I × WithTop ℝ))) [IsMarkovKernel Q]
    (hQ : ∀ᵐ ω ∂fullMeasure p, ∀ F : Measure (I × WithTop ℝ) →ᵇ ℝ,
      Tendsto (fun m => ∫ ξ, F (disappearancePointMeasure ξ Finset.univ
        empiricalPoint lam ((m + 1 : ℕ) : ℝ) (((m + 1 : ℕ) : ℝ) ^ (p : ℝ)))
        ∂switchedWindowKernel p m ω) atTop (𝓝 (∫ ρ, F ρ ∂Q ω))) :
    TendstoInDistribution
      (fun m (z : FullPath × (ℕ → Window (m + 1) (Fin (m + 1)))) =>
        disappearancePointMeasure z.2 Finset.univ empiricalPoint lam
          ((m + 1 : ℕ) : ℝ) (((m + 1 : ℕ) : ℝ) ^ (p : ℝ)))
      atTop Prod.snd (fun m => switchedCouplingMeasure p m)
      ((fullMeasure p) ⊗ₘ Q) := by
  have hf (m : ℕ) : Measurable (fun ξ : ℕ → Window (m + 1) (Fin (m + 1)) =>
      disappearancePointMeasure ξ Finset.univ empiricalPoint lam
        ((m + 1 : ℕ) : ℝ) (((m + 1 : ℕ) : ℝ) ^ (p : ℝ))) :=
    measurable_disappearancePointMeasure_forSwitched Finset.univ empiricalPoint lam
      ((m + 1 : ℕ) : ℝ) (((m + 1 : ℕ) : ℝ) ^ (p : ℝ))
  have hmixed : Tendsto
      (fun m => kernelAverage (fullMeasure p) (switchedDisappearanceKernel p lam m))
      atTop (𝓝 (kernelAverage (fullMeasure p) Q)) := by
    apply tendsto_kernelAverage
    filter_upwards [hQ] with ω hω F
    simp_rw [integral_switchedDisappearanceKernel]
    exact (hω F)
  refine {
    forall_aemeasurable := fun m => ((hf m).comp measurable_snd).aemeasurable
    aemeasurable_limit := measurable_snd.aemeasurable
    tendsto := ?_ }
  have hlimlaw : (⟨((fullMeasure p) ⊗ₘ Q).map Prod.snd,
      Measure.isProbabilityMeasure_map measurable_snd.aemeasurable⟩ :
      ProbabilityMeasure (Measure (I × WithTop ℝ))) = kernelAverage (fullMeasure p) Q := by
    apply ProbabilityMeasure.toMeasure_injective
    change ((fullMeasure p) ⊗ₘ Q).map Prod.snd = (fullMeasure p).bind Q
    rw [← Measure.snd_compProd]
    rfl
  rw [hlimlaw]
  apply hmixed.congr'
  filter_upwards with m
  apply ProbabilityMeasure.toMeasure_injective
  exact (kernelAverage_switchedDisappearanceKernel p lam m)

end Berw

#print axioms Berw.kernelAverage
#print axioms Berw.integral_kernelAverage
#print axioms Berw.tendsto_kernelAverage
#print axioms Berw.measurableSet_familyDeath_le_nat_forSwitched
#print axioms Berw.measurableSet_familyDeath_lt_nat_forSwitched
#print axioms Berw.measurable_familyDeath_forSwitched
#print axioms Berw.measurable_rescaledDeathTime_forSwitched
#print axioms Berw.measurable_disappearancePointMeasure_forSwitched
#print axioms Berw.switchedDisappearanceKernel
#print axioms Berw.switchedDisappearanceKernel_eq_map_berwPathMeasure
#print axioms Berw.switchedDisappearanceLaw
#print axioms Berw.isProbabilityMeasure_switchedDisappearanceLaw
#print axioms Berw.kernelAverage_switchedDisappearanceKernel
#print axioms Berw.isMarkovKernel_switchedDisappearanceKernel
#print axioms Berw.integral_switchedDisappearanceKernel
#print axioms Berw.tendstoInDistribution_switchedDisappearance_of_conditional
