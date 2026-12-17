import Berw.TheoremCGlobalVague

/-!
# Tightness of the global Theorem C vague-coordinate law

This is a supporting target-law component, not a convergence theorem for the
actual disappearance process. Compact count boxes come directly from the
canonical independent-slab realization of the global Poisson process.
-/

namespace Berw

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators BoundedContinuousFunction ENNReal NNReal Topology unitInterval OnePoint

set_option autoImplicit false
set_option maxHeartbeats 800000

section CanonicalCountBounds

variable {X : Type*} [MeasurableSpace X] [Inhabited X]

/-- Projection to a slab count is the original Poisson count law. -/
lemma map_count_sigmaFinitePPPBaseMeasure
    (μ : ℕ → Measure X) [∀ n, IsFiniteMeasure (μ n)] (n : ℕ) :
    Measure.map (fun ω : ℕ → (ℕ × (ℕ → X)) => (ω n).1)
      (sigmaFinitePPPBaseMeasure μ) = poissonMeasure (finitePPPRate (μ n)) := by
  have heval : Measure.map (fun ω : ℕ → (ℕ × (ℕ → X)) => ω n)
      (sigmaFinitePPPBaseMeasure μ) =
      finitePPPBaseMeasure (finitePPPRate (μ n)) (finitePPPMarkLaw (μ n)) := by
    exact (measurePreserving_eval_infinitePi
      (fun n => finitePPPBaseMeasure (finitePPPRate (μ n)) (finitePPPMarkLaw (μ n)))
      n).map_eq
  have hfst : Measure.map Prod.fst
      (finitePPPBaseMeasure (finitePPPRate (μ n)) (finitePPPMarkLaw (μ n))) =
        poissonMeasure (finitePPPRate (μ n)) := by
    rw [finitePPPBaseMeasure, Measure.map_fst_prod, measure_univ, one_smul]
  rw [← hfst, ← heval, Measure.map_map measurable_fst (measurable_pi_apply n)]
  rfl

@[simp] lemma finitePPPConfiguration_univ (ω : ℕ × (ℕ → X)) :
    finitePPPConfiguration ω Set.univ = (ω.1 : ℝ≥0∞) := by
  rw [finitePPPConfiguration_apply ω Set.univ MeasurableSet.univ]
  simp

lemma sigmaFinitePPPInitialConfiguration_univ [MeasurableSingletonClass X]
    (N : ℕ) (ω : ℕ → (ℕ × (ℕ → X))) :
    sigmaFinitePPPInitialConfiguration N ω Set.univ =
      ∑ n ∈ Finset.range N, ((ω n).1 : ℝ≥0∞) := by
  simp only [sigmaFinitePPPInitialConfiguration, Measure.finsetSum_apply,
    finitePPPConfiguration_univ]

end CanonicalCountBounds

section TargetTightness

variable {β : Type*} [TopologicalSpace β] [MeasurableSpace β] [BorelSpace β]
  [T2Space β] [MeasurableSingletonClass β] [CompactSpace β] [Inhabited β]

/-- Every discrete Poisson law has compact finite-count approximations. -/
lemma exists_compact_poisson_compl_le (r : ℝ≥0) {δ : ℝ≥0∞} (hδ : 0 < δ) :
    ∃ K : Set ℕ, IsCompact K ∧ poissonMeasure r Kᶜ ≤ δ := by
  have ht : IsTightMeasureSet {poissonMeasure r} := isTightMeasureSet_singleton
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le] at ht
  obtain ⟨K, hK, h⟩ := ht δ hδ
  exact ⟨K, hK, h _ (by simp)⟩

/-- The constructed global target law is tight on the exact projective vague
state. No metrizability or second-countability of `β` is used. -/
theorem isTightMeasureSet_theoremCGlobalVagueLaw
    (κ : ℝ≥0) (ν : Measure β) [IsFiniteMeasure ν] :
    IsTightMeasureSet
      {(theoremCGlobalVagueLaw κ ν : Measure
        (VagueCoordinates (theoremCVagueRegion (β := β))))} := by
  classical
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
  intro ε hε
  obtain ⟨δ, hδpos, hδsum⟩ := ENNReal.exists_pos_sum_of_countable hε.ne' ℕ
  have htight (n : ℕ) : ∃ K : Set ℕ, IsCompact K ∧
      poissonMeasure (finitePPPRate (theoremCIntensitySlab κ ν n)) Kᶜ ≤ (δ n : ℝ≥0∞) :=
    exists_compact_poisson_compl_le _ (ENNReal.coe_pos.mpr (hδpos n))
  choose K hKcompact hKtail using htight
  have hKbounded (n : ℕ) : ∃ b : ℕ, ∀ j ∈ K n, j ≤ b :=
    (isCompact_iff_finite.mp (hKcompact n)).exists_le
  choose b hb using hKbounded
  let N : ℕ → NNReal := fun k => ∑ n ∈ Finset.range (k + 1), (b n : NNReal)
  refine ⟨vagueMassBounded (U := theoremCVagueRegion (β := β)) N,
    isCompact_vagueMassBounded isOpen_theoremCVagueRegion
      locallyCompactSpace_theoremCVagueRegion N, ?_⟩
  intro ρ hρ
  rw [Set.mem_singleton_iff] at hρ
  subst ρ
  let P := sigmaFinitePPPBaseMeasure (theoremCIntensitySlab κ ν)
  let F : (ℕ → (ℕ × (ℕ → (β × WithTop ℝ)))) →
      VagueCoordinates (theoremCVagueRegion (β := β)) := fun ω =>
    globalVagueCoordinates (sigmaFinitePPPConfiguration ω)
  have hF : Measurable F :=
    measurable_globalVagueCoordinates.comp measurable_sigmaFinitePPPConfiguration
  have hgood : ∀ᵐ ω ∂P, ∀ n, (ω n).1 = 0 ∨
      ∀ i, (ω n).2 i ∈ (Set.univ : Set β) ×ˢ theoremCHeightSlab n :=
    ae_sigmaFinitePPPBase_count_zero_or_marks_mem (theoremCIntensitySlab κ ν)
      (fun n => (Set.univ : Set β) ×ˢ theoremCHeightSlab n)
      (fun n => MeasurableSet.univ.prod (measurableSet_theoremCHeightSlab n))
      (restrict_theoremCIntensitySlab_support κ ν)
  let D' : Set (ℕ → (ℕ × (ℕ → (β × WithTop ℝ)))) :=
    {ω | (∀ n, (ω n).1 ∈ K n) ∧
      (∀ n, (ω n).1 = 0 ∨ ∀ i, (ω n).2 i ∈
        (Set.univ : Set β) ×ˢ theoremCHeightSlab n)}
  have hDmem (ω) (hω : ω ∈ D') :
      F ω ∈ vagueMassBounded (U := theoremCVagueRegion (β := β)) N := by
    intro k'
    change vagueAliveMass (globalVagueCoordinates (sigmaFinitePPPConfiguration ω) k') ≤ N k'
    have hgeom := theoremCIntegerUpperRegion_slabs (β := β) k'
    have hrestrict :
        (sigmaFinitePPPConfiguration ω).restrict (theoremCIntegerUpperRegion (β := β) k') =
          sigmaFinitePPPInitialConfiguration (k' + 1) ω :=
      restrict_sigmaFinitePPPConfiguration_eq_initial
        (fun n => (Set.univ : Set β) ×ˢ theoremCHeightSlab n) (k' + 1)
        (measurableSet_theoremCIntegerUpperRegion k') hgeom.1 hgeom.2 ω hω.2
    have hmass : sigmaFinitePPPConfiguration ω (theoremCVagueRegion (β := β) k') =
        ∑ n ∈ Finset.range (k' + 1), ((ω n).1 : ℝ≥0∞) := by
      rw [show theoremCVagueRegion (β := β) k' = theoremCIntegerUpperRegion (β := β) k' from rfl,
        ← Measure.restrict_apply_univ, hrestrict,
        sigmaFinitePPPInitialConfiguration_univ]
    have hfin : sigmaFinitePPPConfiguration ω (theoremCVagueRegion (β := β) k') <
        (⊤ : ℝ≥0∞) := by
      apply lt_top_iff_ne_top.mpr
      rw [hmass]
      exact ENNReal.sum_ne_top.mpr fun n hn => ENNReal.natCast_ne_top _
    rw [← ENNReal.coe_le_coe]
    change (vagueAliveMass (vagueOfFiniteMeasure (theoremCVagueRegion (β := β) k')
      (finiteMeasureRestrict (theoremCVagueRegion (β := β) k')
        (sigmaFinitePPPConfiguration ω))) : ℝ≥0∞) ≤ (N k' : ℝ≥0∞)
    rw [vagueOfFiniteMeasure_aliveMass_ennreal (isOpen_theoremCVagueRegion k'),
      finiteMeasureRestrict_toMeasure_of_lt_top hfin,
      Measure.restrict_apply (isOpen_theoremCVagueRegion k').measurableSet,
      Set.inter_self, hmass]
    calc
      (∑ n ∈ Finset.range (k' + 1), ((ω n).1 : ℝ≥0∞)) ≤
          ∑ n ∈ Finset.range (k' + 1), (b n : ℝ≥0∞) := by
        apply Finset.sum_le_sum
        intro n hn
        exact_mod_cast hb n _ (hω.1 n)
      _ = (N k' : ℝ≥0∞) := by simp [N]
  have hpre : F ⁻¹' (vagueMassBounded (U := theoremCVagueRegion (β := β)) N)ᶜ ⊆ D'ᶜ := by
    intro ω hω hωD
    exact hω (hDmem ω hωD)
  have hDcompl : D'ᶜ ⊆ {ω | ∃ n, (ω n).1 ∉ K n} ∪
      {ω | ¬ (∀ n, (ω n).1 = 0 ∨ ∀ i, (ω n).2 i ∈
        (Set.univ : Set β) ×ˢ theoremCHeightSlab n)} := by
    intro ω hω
    by_cases hg : ∀ n, (ω n).1 = 0 ∨ ∀ i, (ω n).2 i ∈
        (Set.univ : Set β) ×ˢ theoremCHeightSlab n
    · left
      have hk : ∃ n, (ω n).1 ∉ K n := by
        by_contra! h
        exact hω ⟨h, hg⟩
      exact hk
    · exact Or.inr hg
  have hcount_event (n : ℕ) : P {ω | (ω n).1 ∉ K n} ≤ (δ n : ℝ≥0∞) := by
    have hmap := map_count_sigmaFinitePPPBaseMeasure (theoremCIntensitySlab κ ν) n
    calc
      P {ω | (ω n).1 ∉ K n} =
          Measure.map (fun ω : ℕ → (ℕ × (ℕ → (β × WithTop ℝ))) => (ω n).1) P (K n)ᶜ := by
        rw [Measure.map_apply _ MeasurableSet.of_discrete]
        · rfl
        · exact measurable_fst.comp (measurable_pi_apply n)
      _ = poissonMeasure (finitePPPRate (theoremCIntensitySlab κ ν n)) (K n)ᶜ := by rw [hmap]
      _ ≤ (δ n : ℝ≥0∞) := hKtail n
  have hDsmall : P D'ᶜ ≤ ∑' n, (δ n : ℝ≥0∞) := by
    calc
      P D'ᶜ ≤ P ({ω | ∃ n, (ω n).1 ∉ K n} ∪
          {ω | ¬ (∀ n, (ω n).1 = 0 ∨ ∀ i, (ω n).2 i ∈
            (Set.univ : Set β) ×ˢ theoremCHeightSlab n)}) := measure_mono hDcompl
      _ ≤ P {ω | ∃ n, (ω n).1 ∉ K n} +
          P {ω | ¬ (∀ n, (ω n).1 = 0 ∨ ∀ i, (ω n).2 i ∈
            (Set.univ : Set β) ×ˢ theoremCHeightSlab n)} := measure_union_le _ _
      _ = P {ω | ∃ n, (ω n).1 ∉ K n} := by
        have hnull : P {ω | ¬ (∀ n, (ω n).1 = 0 ∨ ∀ i, (ω n).2 i ∈
            (Set.univ : Set β) ×ˢ theoremCHeightSlab n)} = 0 := by
          exact ae_iff.mp hgood
        rw [hnull, add_zero]
      _ = P (⋃ n, {ω | (ω n).1 ∉ K n}) := by congr 1; ext ω; simp
      _ ≤ ∑' n, P {ω | (ω n).1 ∉ K n} := measure_iUnion_le _
      _ ≤ ∑' n, (δ n : ℝ≥0∞) := ENNReal.tsum_le_tsum hcount_event
  change (Measure.map globalVagueCoordinates (theoremCGlobalPointProcess κ ν))
    (vagueMassBounded (U := theoremCVagueRegion (β := β)) N)ᶜ ≤ ε
  rw [theoremCGlobalPointProcess, sigmaFinitePPPLaw,
    Measure.map_map measurable_globalVagueCoordinates measurable_sigmaFinitePPPConfiguration]
  change (Measure.map F P) (vagueMassBounded (U := theoremCVagueRegion (β := β)) N)ᶜ ≤ ε
  rw [Measure.map_apply hF (measurableSet_compl_vagueMassBounded N)]
  exact ((measure_mono hpre).trans hDsmall).trans hδsum.le

end TargetTightness

end Berw

#print axioms Berw.map_count_sigmaFinitePPPBaseMeasure
#print axioms Berw.finitePPPConfiguration_univ
#print axioms Berw.sigmaFinitePPPInitialConfiguration_univ
#print axioms Berw.exists_compact_poisson_compl_le
#print axioms Berw.isTightMeasureSet_theoremCGlobalVagueLaw
