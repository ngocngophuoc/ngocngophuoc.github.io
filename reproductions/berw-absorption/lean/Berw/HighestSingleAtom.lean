import Berw.R16HighestTransfer
import Berw.TheoremCVagueAssembly
import Mathlib.MeasureTheory.Measure.DiracProba

/-!
# Stability of the highest point from a one-atom upper restriction

This file isolates the counting-measure argument which is not contained in
`TheoremCHighestTopology`: weak convergence of finite counting measures to a
single Dirac atom forces, eventually, exactly one point in the restriction.
No claim about arbitrary non-simple limiting configurations is made.
-/

namespace Berw

open scoped BigOperators ENNReal NNReal Topology
open Filter MeasureTheory Set

set_option autoImplicit false

attribute [local instance] Classical.propDecidable

/-- The finite counting measure carried by a labelled finite selection. -/
noncomputable def labelledConfiguration {ι X : Type*} [MeasurableSpace X]
    (I : Finset ι) (p : ι → X) : FiniteMeasure X :=
  ⟨∑ i ∈ I, Measure.dirac (p i), by
    classical
    constructor
    simp⟩

@[simp] lemma labelledConfiguration_toMeasure {ι X : Type*} [MeasurableSpace X]
    (I : Finset ι) (p : ι → X) :
    (labelledConfiguration I p : Measure X) = ∑ i ∈ I, Measure.dirac (p i) := rfl

lemma labelledConfiguration_restrict {ι X : Type*} [MeasurableSpace X]
    [MeasurableSingletonClass X] (I : Finset ι) (p : ι → X) (A : Set X) :
    (labelledConfiguration I p).restrict A =
      labelledConfiguration (I.filter fun i => p i ∈ A) p := by
  classical
  apply FiniteMeasure.toMeasure_injective
  ext B hB
  simp only [FiniteMeasure.restrict_measure_eq, labelledConfiguration_toMeasure,
    Measure.restrict_apply hB,
    Measure.finsetSum_apply, Measure.dirac_apply]
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i hi
  by_cases hiB : p i ∈ B <;> by_cases hiA : p i ∈ A <;> simp [hiB, hiA]

@[simp] lemma labelledConfiguration_mass {ι X : Type*} [MeasurableSpace X]
    [MeasurableSingletonClass X] (I : Finset ι) (p : ι → X) :
    (labelledConfiguration I p).mass = I.card := by
  classical
  simp [FiniteMeasure.mass, labelledConfiguration, Measure.finsetSum_apply]

@[simp] lemma labelledConfiguration_restrict_mass {ι X : Type*} [MeasurableSpace X]
    [MeasurableSingletonClass X] (I : Finset ι) (p : ι → X) (A : Set X) :
    ((labelledConfiguration I p).restrict A).mass =
      (I.filter fun i => p i ∈ A).card := by
  rw [labelledConfiguration_restrict, labelledConfiguration_mass]


lemma labelledConfiguration_singleton {ι X : Type*} [MeasurableSpace X]
    [MeasurableSingletonClass X] (i : ι) (p : ι → X) :
    labelledConfiguration {i} p = (diracProba (p i)).toFiniteMeasure := by
  apply FiniteMeasure.toMeasure_injective
  change (labelledConfiguration {i} p : Measure X) = Measure.dirac (p i)
  simp [labelledConfiguration]

/-- If finite labelled counting measures, after restriction to `A`, converge
weakly to a single Dirac atom, then eventually the restriction consists of
exactly one point and that point converges.  The extra existential records the
label and hence preserves the combinatorial information lost by the measure. -/
theorem exists_eventually_single_point_of_tendsto_restrict_dirac
    {γ ι X : Type*} {l : Filter γ} [MeasurableSpace X] [MeasurableSingletonClass X]
    [TopologicalSpace X] [OpensMeasurableSpace X] [CompletelyRegularSpace X]
    (I : γ → Finset ι) (p : (a : γ) → ι → X) (A : Set X) (q : X)
    (h : Tendsto (fun a => (labelledConfiguration (I a) (p a)).restrict A) l
      (𝓝 (diracProba q).toFiniteMeasure)) :
    ∃ y : γ → X, Tendsto y l (𝓝 q) ∧
      ∀ᶠ a in l, (labelledConfiguration (I a) (p a)).restrict A =
          (diracProba (y a)).toFiniteMeasure ∧
        ∃ i, i ∈ I a ∧ p a i ∈ A ∧
          (∀ j ∈ I a, p a j ∈ A → j = i) ∧ y a = p a i := by
  let J : γ → Finset ι := fun a => (I a).filter (fun j => p a j ∈ A)
  have hmass : Tendsto (fun a => ((J a).card : ℝ≥0)) l (𝓝 1) := by
    simpa only [J, labelledConfiguration_restrict_mass,
      ProbabilityMeasure.mass_toFiniteMeasure] using h.mass
  have hmassR : Tendsto (fun a => ((J a).card : ℝ)) l (𝓝 1) := by
    have hc := (NNReal.continuous_coe.tendsto (1 : ℝ≥0)).comp hmass
    change Tendsto (fun a => ((J a).card : ℝ)) l (𝓝 (1 : ℝ)) at hc
    exact hc
  have he := (Metric.tendsto_nhds.mp hmassR) (1 / 2 : ℝ) (by norm_num)
  have hcard : ∀ᶠ a in l, (J a).card = 1 := by
    filter_upwards [he] with a ha
    rw [Real.dist_eq] at ha
    have hab := abs_lt.mp ha
    have hposR : (0 : ℝ) < ((J a).card : ℝ) := by linarith [hab.1]
    have htwoR : ((J a).card : ℝ) < 2 := by linarith [hab.2]
    have hpos : 0 < (J a).card := by exact_mod_cast hposR
    have htwo : (J a).card < 2 := by exact_mod_cast htwoR
    omega
  let i : (a : γ) → (J a).card = 1 → ι := fun a ha =>
    Classical.choose (Finset.card_eq_one.mp ha)
  let y : γ → X := fun a => if ha : (J a).card = 1 then p a (i a ha) else q
  have hy : ∀ᶠ a in l, (labelledConfiguration (I a) (p a)).restrict A =
        (diracProba (y a)).toFiniteMeasure ∧
      ∃ j, J a = {j} ∧ y a = p a j := by
    filter_upwards [hcard] with a ha
    have hi : J a = {i a ha} := Classical.choose_spec (Finset.card_eq_one.mp ha)
    have hya : y a = p a (i a ha) := by simp [y, ha]
    constructor
    · rw [labelledConfiguration_restrict]
      change labelledConfiguration (J a) (p a) = _
      rw [hi, hya, labelledConfiguration_singleton]
    · exact ⟨i a ha, hi, hya⟩
  have hfm : Tendsto (fun a => (diracProba (y a)).toFiniteMeasure) l
      (𝓝 (diracProba q).toFiniteMeasure) := by
    apply h.congr'
    filter_upwards [hy] with a ha
    exact ha.1
  have hp : Tendsto (fun a => diracProba (y a)) l (𝓝 (diracProba q)) := by
    apply (ProbabilityMeasure.tendsto_nhds_iff_toFiniteMeasure_tendsto_nhds l).2
    simpa only [Function.comp_def] using hfm
  have hp' : Tendsto diracProba (l.map y) (𝓝 (diracProba q)) := by
    simpa only [tendsto_map'_iff, Function.comp_def] using hp
  have hy_tendsto : Tendsto y l (𝓝 q) := by
    have ht := (tendsto_diracProba_iff_tendsto (l.map y)).mp hp'
    simpa only [tendsto_map'_iff, Function.comp_def, id_eq] using ht
  refine ⟨y, hy_tendsto, hy.mono fun a ha => ⟨ha.1, ?_⟩⟩
  obtain ⟨j, hj, hyj⟩ := ha.2
  have hjJ : j ∈ J a := by rw [hj]; exact Finset.mem_singleton_self j
  have hjfilter : j ∈ (I a).filter (fun k => p a k ∈ A) := by
    simpa only [J] using hjJ
  have hjparts := Finset.mem_filter.mp hjfilter
  refine ⟨j, hjparts.1, hjparts.2, ?_, hyj⟩
  intro k hkI hkA
  have hkfilter : k ∈ (I a).filter (fun l => p a l ∈ A) :=
    Finset.mem_filter.mpr ⟨hkI, hkA⟩
  have hkJ : k ∈ J a := by simpa only [J] using hkfilter
  have hksingle : k ∈ ({j} : Finset ι) := by rw [← hj]; exact hkJ
  exact Finset.mem_singleton.mp hksingle


/-- A one-atom weak limit above a strict upper-height cutoff identifies the
actual highest point.  Every other labelled point is below the cutoff and
hence strictly below the unique point above it. -/
theorem exists_tendsto_selectedHighestPoint_of_tendsto_upper_dirac
    {γ ι β : Type*} {l : Filter γ}
    [MeasurableSpace (β × WithTop ℝ)] [MeasurableSingletonClass (β × WithTop ℝ)]
    [TopologicalSpace (β × WithTop ℝ)] [OpensMeasurableSpace (β × WithTop ℝ)]
    [CompletelyRegularSpace (β × WithTop ℝ)]
    (I : γ → Finset ι) (p : (a : γ) → ι → β × WithTop ℝ)
    (c : WithTop ℝ) (q : β × WithTop ℝ)
    (h : Tendsto (fun a =>
      (labelledConfiguration (I a) (p a)).restrict {z | c < z.2}) l
      (𝓝 (diracProba q).toFiniteMeasure)) :
    ∃ y : γ → β × WithTop ℝ, Tendsto y l (𝓝 q) ∧
      ∀ᶠ a in l, selectedHighestPoint (I a) (p a) = some (y a) := by
  obtain ⟨y, hy, hsingle⟩ := exists_eventually_single_point_of_tendsto_restrict_dirac
    I p {z | c < z.2} q h
  refine ⟨y, hy, ?_⟩
  filter_upwards [hsingle] with a ha
  obtain ⟨hmeasure, i, hiI, hiA, huniqueA, hyi⟩ := ha
  have hic : c < (p a i).2 := hiA
  rw [hyi]
  apply selectedHighestPoint_eq_some_of_unique (i := i) hiI
  · intro j hj
    by_cases hji : j = i
    · subst j
      exact le_rfl
    · have hjc : ¬c < (p a j).2 := by
        intro hjc
        exact hji (huniqueA j hj hjc)
      exact (le_of_not_gt hjc).trans hic.le
  · intro j hj heq
    by_contra hji
    have hjc : ¬c < (p a j).2 := by
      intro hjc
      exact hji (huniqueA j hj hjc)
    have hjlt : (p a j).2 < (p a i).2 := (le_of_not_gt hjc).trans_lt hic
    exact (ne_of_lt hjlt) heq


/-- The actual disappearance configuration is the labelled configuration of
its genuine rescaled death marks. -/
lemma disappearanceFinitePointMeasureGiry_eq_labelledConfiguration
    {m : ℕ} {ι β : Type*} [DecidableEq ι] [MeasurableSpace β]
    (ξ : ℕ → Window (m + 1) ι) (I : Finset ι) (pos : ι → β)
    (lam memory scale : ℝ) :
    disappearanceFinitePointMeasureGiry ξ I pos lam memory scale =
      labelledConfiguration I (fun i =>
        (pos i, rescaledDeathTime lam memory scale (familyDeath ξ i))) := rfl

/-- Actual-source form of the one-atom upper-cutoff stability theorem. -/
theorem exists_tendsto_selectedHighestDisappearance_of_tendsto_upper_dirac
    {γ : Type*} {m : ℕ} {ι β : Type*} {l : Filter γ} [DecidableEq ι] [MeasurableSpace β] [TopologicalSpace β]
    [MeasurableSingletonClass (β × WithTop ℝ)]
    [OpensMeasurableSpace (β × WithTop ℝ)]
    [CompletelyRegularSpace (β × WithTop ℝ)]
    (ξ : γ → ℕ → Window (m + 1) ι) (I : γ → Finset ι)
    (pos : (a : γ) → ι → β) (lam memory : ℝ) (scale : γ → ℝ)
    (c : WithTop ℝ) (q : β × WithTop ℝ)
    (h : Tendsto (fun a =>
      (disappearanceFinitePointMeasureGiry (ξ a) (I a) (pos a) lam memory
        (scale a)).restrict {z | c < z.2}) l
      (𝓝 (diracProba q).toFiniteMeasure)) :
    ∃ y : γ → β × WithTop ℝ, Tendsto y l (𝓝 q) ∧
      ∀ᶠ a in l, selectedHighestDisappearance (ξ a) (I a) (pos a) lam memory
        (scale a) = some (y a) := by
  apply exists_tendsto_selectedHighestPoint_of_tendsto_upper_dirac
    I (fun a i => (pos a i,
      rescaledDeathTime lam memory (scale a) (familyDeath (ξ a) i))) c q
  simpa only [disappearanceFinitePointMeasureGiry_eq_labelledConfiguration,
    selectedHighestDisappearance] using h

/-- Real-valued actual highest-pair stability, including the empty-selection
and `⊤` conventions of `realHighestDisappearancePair`.  The limiting height is
finite, so `WithTop.untopD 0` is continuous there. -/
theorem exists_tendsto_realHighestDisappearancePair_of_tendsto_upper_dirac
    {γ : Type*} {m : ℕ} {ι β : Type*} {l : Filter γ} [DecidableEq ι] [MeasurableSpace β] [TopologicalSpace β]
    [MeasurableSingletonClass (β × WithTop ℝ)]
    [OpensMeasurableSpace (β × WithTop ℝ)]
    [CompletelyRegularSpace (β × WithTop ℝ)]
    (default : β × ℝ)
    (ξ : γ → ℕ → Window (m + 1) ι) (I : γ → Finset ι)
    (pos : (a : γ) → ι → β) (lam memory : ℝ) (scale : γ → ℝ)
    (c : WithTop ℝ) (b : β) (r : ℝ)
    (h : Tendsto (fun a =>
      (disappearanceFinitePointMeasureGiry (ξ a) (I a) (pos a) lam memory
        (scale a)).restrict {z | c < z.2}) l
      (𝓝 (diracProba (b, (r : WithTop ℝ))).toFiniteMeasure)) :
    ∃ z : γ → β × ℝ, Tendsto z l (𝓝 (b, r)) ∧
      ∀ᶠ a in l, realHighestDisappearancePair default (ξ a) (I a) (pos a)
        lam memory (scale a) = z a := by
  obtain ⟨y, hy, hsel⟩ :=
    exists_tendsto_selectedHighestDisappearance_of_tendsto_upper_dirac
      ξ I pos lam memory scale c (b, (r : WithTop ℝ)) h
  let z : γ → β × ℝ := fun a => ((y a).1, (y a).2.untopD 0)
  have hy' := (Prod.tendsto_iff y (b, (r : WithTop ℝ))).mp hy
  have hreal : Tendsto (fun a => (y a).2.untopD 0) l (𝓝 r) := by
    have ht := WithTop.tendsto_untopD (ι := ℝ) 0
      (a := (r : WithTop ℝ)) (by simp)
    have hc := ht.comp hy'.2
    change Tendsto (fun a => (y a).2.untopD 0) l (𝓝 r) at hc
    exact hc
  have hz : Tendsto z l (𝓝 (b, r)) := by
    apply (Prod.tendsto_iff z (b, r)).mpr
    exact ⟨hy'.1, hreal⟩
  refine ⟨z, hz, ?_⟩
  filter_upwards [hsel] with a ha
  simp [realHighestDisappearancePair, ha, z]

#print axioms Berw.exists_eventually_single_point_of_tendsto_restrict_dirac
#print axioms Berw.exists_tendsto_selectedHighestPoint_of_tendsto_upper_dirac
#print axioms Berw.exists_tendsto_selectedHighestDisappearance_of_tendsto_upper_dirac
#print axioms Berw.exists_tendsto_realHighestDisappearancePair_of_tendsto_upper_dirac

end Berw
