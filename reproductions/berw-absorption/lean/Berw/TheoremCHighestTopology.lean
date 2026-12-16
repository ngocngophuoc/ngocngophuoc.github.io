import Berw.TheoremCHighest

/-!
# Theorem C, Step 3: stability of a unique highest marked point

This file proves the deterministic topology step for highest-point transfer.
For a fixed finite set of labels, coordinatewise convergence of marked points
and a unique highest limiting mark imply that the maximizing label eventually
stabilizes.  Consequently the actual selected highest marked point converges
in the product topology.  Empty selections return `none`; a top height is an
ordinary allowed value of the height coordinate.

No convergence of disappearance point processes is assumed here.  The theorem
is precisely the continuous-mapping ingredient to which such a convergence
result can be applied after it has been established on labelled configurations.
-/

namespace Berw

open scoped BigOperators Topology ENNReal NNReal
open MeasureTheory ProbabilityTheory Set Filter Preorder

set_option autoImplicit false

section SelectedHighestPoint

variable {ι β : Type*} [DecidableEq ι]

/-- A maximizing label in a finite selection, or `none` for the empty
selection.  The arbitrary choice among tied maximizers is immaterial under
the unique-maximum hypothesis used below. -/
noncomputable def selectedHighestLabel (I : Finset ι)
    (h : ι → WithTop ℝ) : Option ι :=
  if hI : I.Nonempty then
    some (Classical.choose (Finset.exists_max_image I h hI))
  else
    none

/-- The selected highest marked point.  Its height is allowed to be `⊤`, while
an empty configuration is represented by `none`, not by a fictitious point. -/
noncomputable def selectedHighestPoint (I : Finset ι)
    (p : ι → β × WithTop ℝ) : Option (β × WithTop ℝ) :=
  (selectedHighestLabel I (fun i => (p i).2)).map p

@[simp] lemma selectedHighestLabel_empty (h : ι → WithTop ℝ) :
    selectedHighestLabel ∅ h = none := by
  simp [selectedHighestLabel]

@[simp] lemma selectedHighestPoint_empty (p : ι → β × WithTop ℝ) :
    selectedHighestPoint ∅ p = none := by
  simp [selectedHighestPoint]

lemma selectedHighestLabel_eq_some_of_unique {I : Finset ι}
    {h : ι → WithTop ℝ} {i : ι} (hi : i ∈ I)
    (hmax : ∀ j ∈ I, h j ≤ h i)
    (hunique : ∀ j ∈ I, h j = h i → j = i) :
    selectedHighestLabel I h = some i := by
  have hI : I.Nonempty := ⟨i, hi⟩
  rw [selectedHighestLabel, dif_pos hI]
  have hspec := Classical.choose_spec (Finset.exists_max_image I h hI)
  have hchosen : Classical.choose (Finset.exists_max_image I h hI) = i := by
    apply hunique _ hspec.1
    exact le_antisymm (hmax _ hspec.1) (hspec.2 _ hi)
  rw [hchosen]

lemma selectedHighestPoint_eq_some_of_unique {I : Finset ι}
    {p : ι → β × WithTop ℝ} {i : ι} (hi : i ∈ I)
    (hmax : ∀ j ∈ I, (p j).2 ≤ (p i).2)
    (hunique : ∀ j ∈ I, (p j).2 = (p i).2 → j = i) :
    selectedHighestPoint I p = some (p i) := by
  rw [selectedHighestPoint,
    selectedHighestLabel_eq_some_of_unique hi hmax hunique, Option.map_some]

@[simp] lemma selectedHighestLabel_singleton (i : ι) (h : ι → WithTop ℝ) :
    selectedHighestLabel {i} h = some i := by
  apply selectedHighestLabel_eq_some_of_unique (by simp)
  · intro j hj
    simp only [Finset.mem_singleton] at hj
    subst j
    exact le_rfl
  · intro j hj _
    simpa only [Finset.mem_singleton] using hj

@[simp] lemma selectedHighestPoint_singleton (i : ι)
    (p : ι → β × WithTop ℝ) :
    selectedHighestPoint {i} p = some (p i) := by
  simp [selectedHighestPoint]

/-- The highest point in a known nonempty selection, without the outer
`Option`.  This is the function whose continuity is proved below. -/
noncomputable def highestPointOfNonempty (I : Finset ι) (hI : I.Nonempty)
    (p : ι → β × WithTop ℝ) : β × WithTop ℝ :=
  p (Classical.choose (Finset.exists_max_image I (fun i => (p i).2) hI))

lemma selectedHighestPoint_of_nonempty (I : Finset ι) (hI : I.Nonempty)
    (p : ι → β × WithTop ℝ) :
    selectedHighestPoint I p = some (highestPointOfNonempty I hI p) := by
  simp [selectedHighestPoint, selectedHighestLabel, highestPointOfNonempty, hI]

/-- **Unique-highest-point stability.**  Coordinatewise convergence and a
unique highest limiting mark force the selected label to be eventually equal
to that mark.  In particular this includes a limiting mark of height `⊤`. -/
theorem selectedHighestLabel_eventually_eq
    {γ : Type*} {l : Filter γ} [Finite ι] [TopologicalSpace β]
    (P : γ → ι → β × WithTop ℝ) (p : ι → β × WithTop ℝ)
    (hP : ∀ j, Tendsto (fun a => P a j) l (𝓝 (p j)))
    {I : Finset ι} {i : ι} (hi : i ∈ I)
    (hmax : ∀ j ∈ I, (p j).2 ≤ (p i).2)
    (hunique : ∀ j ∈ I, (p j).2 = (p i).2 → j = i) :
    ∀ᶠ a in l, selectedHighestLabel I (fun j => (P a j).2) = some i := by
  have hseparated : ∀ᶠ a in l, ∀ j, j ∈ I →
      (P a j).2 < (P a i).2 ∨ j = i := by
    apply Filter.eventually_all.mpr
    intro j
    by_cases hjI : j ∈ I
    · by_cases hji : j = i
      · filter_upwards [] with a
        exact fun _ => Or.inr hji
      · have hjlt : (p j).2 < (p i).2 := by
          apply lt_of_le_of_ne (hmax j hjI)
          intro heq
          exact hji (hunique j hjI heq)
        have hopen : IsOpen {q : WithTop ℝ × WithTop ℝ | q.1 < q.2} :=
          isOpen_lt continuous_fst continuous_snd
        have hevent : ∀ᶠ q in 𝓝 ((p j).2, (p i).2), q.1 < q.2 :=
          hopen.mem_nhds hjlt
        have hjP := ((Prod.tendsto_iff (fun a => P a j) (p j)).mp (hP j)).2
        have hiP := ((Prod.tendsto_iff (fun a => P a i) (p i)).mp (hP i)).2
        have hpair : Tendsto (fun a => ((P a j).2, (P a i).2)) l
            (𝓝 ((p j).2, (p i).2)) := hjP.prodMk_nhds hiP
        filter_upwards [hpair.eventually hevent] with a ha
        exact fun _ => Or.inl ha
    · filter_upwards [] with a
      exact fun hj => (hjI hj).elim
  filter_upwards [hseparated] with a ha
  apply selectedHighestLabel_eq_some_of_unique hi
  · intro j hj
    rcases ha j hj with hlt | rfl
    · exact hlt.le
    · exact le_rfl
  · intro j hj heq
    rcases ha j hj with hlt | hji
    · exact ((ne_of_lt hlt) heq).elim
    · exact hji

/-- The `Option`-valued selected marked point is eventually the unique
highest mark.  This formulation also records exactly what happens on the
empty-selection/top-marker boundary without imposing a topology on `Option`. -/
theorem selectedHighestPoint_eventually_eq
    {γ : Type*} {l : Filter γ} [Finite ι] [TopologicalSpace β]
    (P : γ → ι → β × WithTop ℝ) (p : ι → β × WithTop ℝ)
    (hP : ∀ j, Tendsto (fun a => P a j) l (𝓝 (p j)))
    {I : Finset ι} {i : ι} (hi : i ∈ I)
    (hmax : ∀ j ∈ I, (p j).2 ≤ (p i).2)
    (hunique : ∀ j ∈ I, (p j).2 = (p i).2 → j = i) :
    ∀ᶠ a in l, selectedHighestPoint I (P a) = some (P a i) := by
  filter_upwards [selectedHighestLabel_eventually_eq P p hP hi hmax hunique] with a ha
  simp [selectedHighestPoint, ha]

/-- **Highest-point convergence.**  For every fixed nonempty finite selection,
the actual maximizing marked point converges in `β × WithTop ℝ` whenever the
limit has a unique highest marked point.  No tie-breaking or continuity of an
argmax at tied configurations is needed. -/
theorem tendsto_highestPointOfNonempty_of_unique
    {γ : Type*} {l : Filter γ} [Finite ι] [TopologicalSpace β]
    (P : γ → ι → β × WithTop ℝ) (p : ι → β × WithTop ℝ)
    (hP : ∀ j, Tendsto (fun a => P a j) l (𝓝 (p j)))
    {I : Finset ι} (hI : I.Nonempty) {i : ι} (hi : i ∈ I)
    (hmax : ∀ j ∈ I, (p j).2 ≤ (p i).2)
    (hunique : ∀ j ∈ I, (p j).2 = (p i).2 → j = i) :
    Tendsto (fun a => highestPointOfNonempty I hI (P a)) l
      (𝓝 (highestPointOfNonempty I hI p)) := by
  have hlabel : selectedHighestLabel I (fun j => (p j).2) = some i :=
    selectedHighestLabel_eq_some_of_unique hi hmax hunique
  have hlabel_i : Classical.choose
      (Finset.exists_max_image I (fun j => (p j).2) hI) = i := by
    simpa [selectedHighestLabel, hI] using hlabel
  have hevent := selectedHighestLabel_eventually_eq P p hP hi hmax hunique
  have heq : (fun a => P a i) =ᶠ[l]
      (fun a => highestPointOfNonempty I hI (P a)) := by
    filter_upwards [hevent] with a ha
    have hai : Classical.choose
        (Finset.exists_max_image I (fun j => (P a j).2) hI) = i := by
      simpa [selectedHighestLabel, hI] using ha
    simp [highestPointOfNonempty, hai]
  rw [highestPointOfNonempty, hlabel_i]
  exact Filter.Tendsto.congr' heq (hP i)

/-- On the product space of all labelled marks, the highest-point functional
is continuous at every configuration with a unique highest mark. -/
theorem continuousAt_highestPointOfNonempty_of_unique
    [Finite ι] [TopologicalSpace β] {I : Finset ι} (hI : I.Nonempty)
    (p : ι → β × WithTop ℝ) {i : ι} (hi : i ∈ I)
    (hmax : ∀ j ∈ I, (p j).2 ≤ (p i).2)
    (hunique : ∀ j ∈ I, (p j).2 = (p i).2 → j = i) :
    ContinuousAt (fun q => highestPointOfNonempty I hI q) p := by
  apply tendsto_highestPointOfNonempty_of_unique
    (fun q : ι → β × WithTop ℝ => q) p
      (fun j => (continuous_apply j).continuousAt) hI hi hmax hunique

end SelectedHighestPoint

section ActualHighestDisappearance

variable {m : ℕ} {ι β : Type*} [DecidableEq ι] [MeasurableSpace β]

/-- The selected highest point of the genuine BERW disappearance
configuration.  This is the highest-point functional on exactly the same
labelled marks used by `disappearancePointMeasure`. -/
noncomputable def selectedHighestDisappearance
    (ξ : ℕ → Window (m + 1) ι) (I : Finset ι) (pos : ι → β)
    (lam memory scale : ℝ) : Option (β × WithTop ℝ) :=
  selectedHighestPoint I (fun i =>
    (pos i, rescaledDeathTime lam memory scale (familyDeath ξ i)))

@[simp] lemma selectedHighestDisappearance_empty
    (ξ : ℕ → Window (m + 1) ι) (pos : ι → β) (lam memory scale : ℝ) :
    selectedHighestDisappearance ξ ∅ pos lam memory scale = none := by
  simp [selectedHighestDisappearance]

@[simp] lemma selectedHighestDisappearance_singleton
    (ξ : ℕ → Window (m + 1) ι) (pos : ι → β) (lam memory scale : ℝ) (i : ι) :
    selectedHighestDisappearance ξ {i} pos lam memory scale =
      some (pos i, rescaledDeathTime lam memory scale (familyDeath ξ i)) := by
  simp [selectedHighestDisappearance]

/-- Transfer criterion for the genuine BERW highest disappearance mark.  It is
a deterministic theorem about an arbitrary net of paths and positions; the
hypotheses are coordinate convergence and uniqueness in the limit, not the
highest-point convergence conclusion itself. -/
theorem tendsto_selectedHighestDisappearance_of_unique
    {γ : Type*} {l : Filter γ} [Finite ι] [TopologicalSpace β]
    (ξ : γ → ℕ → Window (m + 1) ι) (ξlim : ℕ → Window (m + 1) ι)
    (pos : γ → ι → β) (poslim : ι → β)
    (lam memory scale : ℝ)
    (hmarks : ∀ j, Tendsto (fun a =>
      (pos a j, rescaledDeathTime lam memory scale (familyDeath (ξ a) j))) l
      (𝓝 (poslim j, rescaledDeathTime lam memory scale (familyDeath ξlim j))))
    {I : Finset ι} (hI : I.Nonempty) {i : ι} (hi : i ∈ I)
    (hmax : ∀ j ∈ I,
      rescaledDeathTime lam memory scale (familyDeath ξlim j) ≤
        rescaledDeathTime lam memory scale (familyDeath ξlim i))
    (hunique : ∀ j ∈ I,
      rescaledDeathTime lam memory scale (familyDeath ξlim j) =
        rescaledDeathTime lam memory scale (familyDeath ξlim i) → j = i) :
    Tendsto (fun a => highestPointOfNonempty I hI (fun j =>
      (pos a j, rescaledDeathTime lam memory scale (familyDeath (ξ a) j)))) l
      (𝓝 (poslim i, rescaledDeathTime lam memory scale (familyDeath ξlim i))) := by
  have ht := tendsto_highestPointOfNonempty_of_unique
    (fun a j => (pos a j,
      rescaledDeathTime lam memory scale (familyDeath (ξ a) j)))
    (fun j => (poslim j,
      rescaledDeathTime lam memory scale (familyDeath ξlim j)))
    hmarks hI hi hmax hunique
  have hlabel : selectedHighestLabel I (fun j =>
      rescaledDeathTime lam memory scale (familyDeath ξlim j)) = some i :=
    selectedHighestLabel_eq_some_of_unique hi hmax hunique
  have hlabel_i : Classical.choose (Finset.exists_max_image I (fun j =>
      rescaledDeathTime lam memory scale (familyDeath ξlim j)) hI) = i := by
    simpa [selectedHighestLabel, hI] using hlabel
  simpa [highestPointOfNonempty, hlabel_i] using ht

/-- On a BERW path with positive finite absorption, the selected highest
actual disappearance mark over all labels is exactly the mark of the unique
last family, with height given by total absorption time. -/
theorem selectedHighestDisappearance_univ_of_absorption
    [Fintype ι] {ξ : ℕ → Window (m + 1) ι} (hξ : IsBERWPath ξ) (N : ℕ)
    (hT : absorptionTime ξ = ((N + 1 : ℕ) : WithTop ℕ))
    {lam memory scale : ℝ} (hlam : 0 < lam) (hmemory : 0 < memory)
    (pos : ι → β) :
    ∃ i, selectedHighestDisappearance ξ Finset.univ pos lam memory scale =
      some (pos i, rescaledDeathTime lam memory scale (absorptionTime ξ)) := by
  obtain ⟨i, ⟨hmaxi, hiAbs⟩, hunique⟩ :=
    existsUnique_highestRescaledDeath hξ N hT hlam hmemory
  refine ⟨i, ?_⟩
  rw [selectedHighestDisappearance]
  have hpoint : selectedHighestPoint Finset.univ (fun j =>
      (pos j, rescaledDeathTime lam memory scale (familyDeath ξ j))) =
      some (pos i, rescaledDeathTime lam memory scale (familyDeath ξ i)) := by
    apply selectedHighestPoint_eq_some_of_unique (Finset.mem_univ i)
    · intro j _
      exact hmaxi j
    · intro j _ hj
      apply hunique j
      constructor
      · intro k
        exact (hmaxi k).trans_eq hj.symm
      · exact hj.trans hiAbs
  rw [hpoint, hiAbs]

end ActualHighestDisappearance

end Berw
