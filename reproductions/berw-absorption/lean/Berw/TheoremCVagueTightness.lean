import Berw.TheoremCTightness
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.Topology.Compactification.OnePoint.Basic

/-!
# A projective vague topology and tightness for Theorem C

Open upper-height regions are one-point compactified.  The extra point records
all mass below the cutoff; this makes the truncation maps continuous and makes
mass-bounded families compact.  Compatible truncations form the projective
vague configuration space used below.
-/

namespace Berw

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology unitInterval OnePoint

set_option autoImplicit false
set_option maxHeartbeats 800000

section OpenCompactification

variable {X : Type*} [TopologicalSpace X]

/-- Collapse the complement of an open region to the point at infinity of its
one-point compactification. -/
noncomputable def openOnePoint (U : Set X) (x : X) : OnePoint U := by
  classical
  exact if hx : x ∈ U then (⟨x, hx⟩ : U) else ∞

@[simp] lemma openOnePoint_of_mem {U : Set X} {x : X} (hx : x ∈ U) :
    openOnePoint U x = (⟨x, hx⟩ : U) := dif_pos hx

@[simp] lemma openOnePoint_of_notMem {U : Set X} {x : X} (hx : x ∉ U) :
    openOnePoint U x = (OnePoint.infty : OnePoint U) := dif_neg hx

lemma openOnePoint_preimage_of_infty_notMem {U : Set X}
    {s : Set (OnePoint U)} (hs : (OnePoint.infty : OnePoint U) ∉ s) :
    openOnePoint U ⁻¹' s = Subtype.val '' (((↑) : U → OnePoint U) ⁻¹' s) := by
  classical
  ext x
  constructor
  · intro hx
    change openOnePoint U x ∈ s at hx
    have hxU : x ∈ U := by
      by_contra hxU
      rw [openOnePoint_of_notMem hxU] at hx
      exact hs hx
    refine ⟨⟨x, hxU⟩, ?_, rfl⟩
    simpa [openOnePoint_of_mem hxU] using hx
  · rintro ⟨u, hu, rfl⟩
    change openOnePoint U u ∈ s
    rw [openOnePoint_of_mem u.property]
    exact hu

/-- The complement-collapsing map associated with an open region is
continuous.  Compactness of the exceptional set at infinity is exactly what
is needed outside the region. -/
theorem continuous_openOnePoint [T2Space X] {U : Set X} (hU : IsOpen U) :
    Continuous (openOnePoint U) := by
  rw [continuous_def]
  intro s hs
  by_cases htop : (OnePoint.infty : OnePoint U) ∈ s
  · have hnot : (OnePoint.infty : OnePoint U) ∉ sᶜ := by simpa
    rw [← isClosed_compl_iff, ← preimage_compl,
      openOnePoint_preimage_of_infty_notMem hnot]
    have hc : IsCompact (((↑) : U → OnePoint U) ⁻¹' s)ᶜ := hs.1 htop
    rw [preimage_compl]
    exact (hc.image continuous_subtype_val).isClosed
  · rw [openOnePoint_preimage_of_infty_notMem htop]
    exact hU.isOpenMap_subtype_val _ hs.2

end OpenCompactification

end Berw


namespace Berw

/-- The one-point compactifications in this development always carry their
Borel sigma algebra. -/
instance onePointMeasurableSpace (Y : Type*) [TopologicalSpace Y] :
    MeasurableSpace (OnePoint Y) := borel (OnePoint Y)

instance onePointBorelSpace (Y : Type*) [TopologicalSpace Y] :
    BorelSpace (OnePoint Y) := ⟨rfl⟩

section ProjectiveCuts

variable {X : Type*} [TopologicalSpace X]

/-- Restriction from the `l`-th compactified open region to the `k`-th one.
Points outside the smaller region go to its cemetery point. -/
noncomputable def projectiveCut (U : ℕ → Set X) (k l : ℕ)
    (x : OnePoint (U l)) : OnePoint (U k) :=
  x.elim OnePoint.infty (fun z => openOnePoint (U k) z.1)

@[simp] lemma projectiveCut_infty (U : ℕ → Set X) (k l : ℕ) :
    projectiveCut U k l OnePoint.infty = OnePoint.infty := rfl

@[simp] lemma projectiveCut_coe (U : ℕ → Set X) (k l : ℕ) (z : U l) :
    projectiveCut U k l (z : OnePoint (U l)) = openOnePoint (U k) z.1 := rfl

/-- Compactified restriction is continuous whenever the smaller open region
is contained in the larger one. -/
theorem continuous_projectiveCut [T2Space X]
    {U : ℕ → Set X} (hU : ∀ k, IsOpen (U k)) {k l : ℕ} (hkl : U k ⊆ U l) :
    Continuous (projectiveCut U k l) := by
  classical
  have hbase : Continuous (fun z : U l => openOnePoint (U k) z.1) :=
    (continuous_openOnePoint (hU k)).comp continuous_subtype_val
  rw [continuous_def]
  intro s hs
  rw [OnePoint.isOpen_def]
  constructor
  · intro htop
    have htop' : (OnePoint.infty : OnePoint (U k)) ∈ s := htop
    let incl : U k → U l := fun z => ⟨z.1, hkl z.2⟩
    have hincl : Continuous incl := continuous_subtype_val.subtype_mk _
    have hc : IsCompact (incl '' (((↑) : U k → OnePoint (U k)) ⁻¹' s)ᶜ) :=
      (hs.1 htop').image hincl
    have hset : incl '' (((↑) : U k → OnePoint (U k)) ⁻¹' s)ᶜ =
        ((((↑) : U l → OnePoint (U l)) ⁻¹' (projectiveCut U k l ⁻¹' s))ᶜ) := by
      ext z
      constructor
      · rintro ⟨v, hv, rfl⟩
        change projectiveCut U k l ((incl v : U l) : OnePoint (U l)) ∉ s
        simpa [projectiveCut_coe, openOnePoint_of_mem v.2, incl] using hv
      · intro hz
        change projectiveCut U k l (z : OnePoint (U l)) ∉ s at hz
        by_cases hzU : z.1 ∈ U k
        · let w : U k := ⟨z.1, hzU⟩
          refine ⟨w, ?_, ?_⟩
          · change (w : OnePoint (U k)) ∉ s
            simpa [projectiveCut_coe, openOnePoint_of_mem hzU, w, incl] using hz
          · ext
            rfl
        · rw [projectiveCut_coe, openOnePoint_of_notMem hzU] at hz
          exact (hz htop').elim
    rw [← hset]
    exact hc
  · change IsOpen ((fun z : U l => openOnePoint (U k) z.1) ⁻¹' s)
    exact hs.preimage hbase

end ProjectiveCuts

end Berw


namespace Berw

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology unitInterval OnePoint

section VagueCoordinates

variable {X : Type*} [TopologicalSpace X]

/-- Two compactified finite measures have the same vague coordinate when they
agree away from the cemetery point. -/
def cemeteryFreeSetoid (Y : Type*) [TopologicalSpace Y] :
    Setoid (MeasureTheory.FiniteMeasure (OnePoint Y)) where
  r μ ν := (μ : Measure (OnePoint Y)).restrict
      (Set.range ((↑) : Y → OnePoint Y)) =
    (ν : Measure (OnePoint Y)).restrict (Set.range ((↑) : Y → OnePoint Y))
  iseqv := ⟨fun _ => rfl, fun h => h.symm, fun h₁ h₂ => h₁.trans h₂⟩

/-- One vague coordinate: compactified mass modulo the cemetery. -/
abbrev VagueClass (Y : Type*) [TopologicalSpace Y] :=
  Quotient (cemeteryFreeSetoid Y)

/-- Mass outside the cemetery, here the mass in the open upper-height region. -/
noncomputable def vagueAliveMass {Y : Type*} [TopologicalSpace Y]
    (x : VagueClass Y) : NNReal :=
  Quotient.lift (fun μ : MeasureTheory.FiniteMeasure (OnePoint Y) =>
      μ (Set.range ((↑) : Y → OnePoint Y))) (by
    intro μ ν h
    have h' := congrArg (fun ρ : Measure (OnePoint Y) =>
      (ρ (Set.range ((↑) : Y → OnePoint Y))).toNNReal) h
    change ((μ : Measure (OnePoint Y)) (Set.range ((↑) : Y → OnePoint Y))).toNNReal =
      ((ν : Measure (OnePoint Y)) (Set.range ((↑) : Y → OnePoint Y))).toNNReal
    simpa only [Measure.restrict_apply OnePoint.isOpen_range_coe.measurableSet,
      Set.inter_self] using h') x

@[simp] lemma vagueAliveMass_mk {Y : Type*} [TopologicalSpace Y]
    (μ : MeasureTheory.FiniteMeasure (OnePoint Y)) :
    vagueAliveMass (Quotient.mk'' μ : VagueClass Y) =
      μ (Set.range ((↑) : Y → OnePoint Y)) := rfl

/-- Canonical representative with zero cemetery mass. -/
noncomputable def aliveFiniteMeasure {Y : Type*} [TopologicalSpace Y]
    (μ : MeasureTheory.FiniteMeasure (OnePoint Y)) :
    MeasureTheory.FiniteMeasure (OnePoint Y) :=
  ⟨(μ : Measure (OnePoint Y)).restrict (Set.range ((↑) : Y → OnePoint Y)),
    isFiniteMeasure_restrict.2 (measure_ne_top _ _)⟩

lemma aliveFiniteMeasure_mass {Y : Type*} [TopologicalSpace Y]
    (μ : MeasureTheory.FiniteMeasure (OnePoint Y)) :
    (aliveFiniteMeasure μ).mass = vagueAliveMass (Quotient.mk'' μ : VagueClass Y) := by
  change (((μ : Measure (OnePoint Y)).restrict
    (Set.range ((↑) : Y → OnePoint Y))) Set.univ).toNNReal = _
  rw [Measure.restrict_apply_univ]
  rfl

lemma mk_aliveFiniteMeasure {Y : Type*} [TopologicalSpace Y]
    (μ : MeasureTheory.FiniteMeasure (OnePoint Y)) :
    (Quotient.mk'' (aliveFiniteMeasure μ) : VagueClass Y) = Quotient.mk'' μ := by
  apply Quotient.sound
  change ((μ : Measure (OnePoint Y)).restrict (Set.range ((↑) : Y → OnePoint Y))).restrict
    (Set.range ((↑) : Y → OnePoint Y)) = _
  exact Measure.restrict_restrict_of_subset Set.Subset.rfl

/-- Coordinates of a vague configuration at all height cutoffs. -/
abbrev VagueCoordinates (U : ℕ → Set X) := ∀ k, VagueClass (U k)

/-- The usual alive-count-bounded boxes in vague coordinates. -/
def vagueMassBounded {U : ℕ → Set X} (N : ℕ → NNReal) :
    Set (VagueCoordinates U) := {v | ∀ k : ℕ, vagueAliveMass (v k) ≤ N k}

/-- Alive-count-bounded coordinate boxes are genuinely compact.  They are
continuous quotient images of the compact total-mass balls of compactified
finite measures. -/
theorem isCompact_vagueMassBounded [T2Space X]
    {U : ℕ → Set X} (hU : ∀ k, IsOpen (U k))
    (hloc : ∀ k, LocallyCompactSpace (U k)) (N : ℕ → NNReal) :
    IsCompact (vagueMassBounded (U := U) N) := by
  have hcoord (k : ℕ) : IsCompact {x : VagueClass (U k) | vagueAliveMass x ≤ N k} := by
    letI : LocallyCompactSpace (U k) := hloc k
    have hset : {x : VagueClass (U k) | vagueAliveMass x ≤ N k} =
        (Quotient.mk'' : MeasureTheory.FiniteMeasure (OnePoint (U k)) → VagueClass (U k)) ''
          {μ | μ.mass ≤ N k} := by
      ext x
      induction x using Quotient.inductionOn with
      | _ μ =>
        constructor
        · intro hμ
          change vagueAliveMass (Quotient.mk'' μ : VagueClass (U k)) ≤ N k at hμ
          refine ⟨aliveFiniteMeasure μ, ?_, mk_aliveFiniteMeasure μ⟩
          change (aliveFiniteMeasure μ).mass ≤ N k
          rw [aliveFiniteMeasure_mass]
          exact hμ
        · rintro ⟨ν, hν, hμν⟩
          rw [← hμν]
          change vagueAliveMass (Quotient.mk'' ν : VagueClass (U k)) ≤ N k
          rw [vagueAliveMass_mk]
          exact (ν.apply_le_mass _).trans hν
    rw [hset]
    exact (isCompact_setOfPred_finiteMeasure_le_of_compactSpace _ _).image
      continuous_quotient_mk'
  have hset : vagueMassBounded (U := U) N = Set.pi Set.univ
      (fun k => {x : VagueClass (U k) | vagueAliveMass x ≤ N k}) := by
    ext v
    simp [vagueMassBounded]
  rw [hset]
  exact isCompact_univ_pi hcoord

end VagueCoordinates

end Berw



namespace Berw

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology unitInterval OnePoint

section ActualBerwCoordinates

variable {β : Type*} [TopologicalSpace β] [MeasurableSpace β] [BorelSpace β]
  [T2Space β] [MeasurableSingletonClass β] [CompactSpace β]

/-- Open upper-height regions used as the compact-test exhaustion. -/
def theoremCVagueRegion (k : ℕ) : Set (β × WithTop ℝ) :=
  Set.univ ×ˢ Set.Ioi ((-(k : ℝ) : ℝ) : WithTop ℝ)

lemma isOpen_theoremCVagueRegion (k : ℕ) : IsOpen (theoremCVagueRegion (β := β) k) :=
  isOpen_univ.prod isOpen_Ioi

lemma theoremCVagueRegion_mono {k l : ℕ} (hkl : k ≤ l) :
    theoremCVagueRegion (β := β) k ⊆ theoremCVagueRegion (β := β) l := by
  rintro ⟨s, x⟩ ⟨-, hx⟩
  refine ⟨Set.mem_univ _, ?_⟩
  apply Set.Ioi_subset_Ioi _ hx
  apply WithTop.coe_le_coe.mpr
  exact neg_le_neg (Nat.cast_le.mpr hkl)

/-- Every open upper region is locally compact: it embeds openly into the
compact closed rectangle with the same lower endpoint. -/
theorem locallyCompactSpace_theoremCVagueRegion (k : ℕ) :
    LocallyCompactSpace (theoremCVagueRegion (β := β) k) := by
  let C : Set (β × WithTop ℝ) := Set.univ ×ˢ Set.Ici ((-(k : ℝ) : ℝ) : WithTop ℝ)
  have hC : IsCompact C := isCompact_prod_withTop_Ici isCompact_univ _
  have hUC : theoremCVagueRegion (β := β) k ⊆ C := by
    apply Set.prod_mono Set.Subset.rfl
    exact Set.Ioi_subset_Ici_self
  letI : CompactSpace C := isCompact_iff_compactSpace.mp hC
  letI : LocallyCompactSpace C := WeaklyLocallyCompactSpace.locallyCompactSpace
  have hf : Topology.IsOpenEmbedding (Set.inclusion hUC) :=
    Topology.IsOpenEmbedding.inclusion hUC
      ((isOpen_theoremCVagueRegion (β := β) k).preimage continuous_subtype_val)
  exact hf.locallyCompactSpace

@[simp] lemma openOnePoint_preimage_range_coe {X : Type*} [TopologicalSpace X]
    (U : Set X) :
    openOnePoint U ⁻¹' Set.range ((↑) : U → OnePoint U) = U := by
  classical
  rw [openOnePoint_preimage_of_infty_notMem OnePoint.infty_notMem_range_coe]
  simp

/-- Vague coordinate obtained from any finite marked configuration. -/
noncomputable def vagueOfFiniteMeasure {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    (U : Set X) (μ : MeasureTheory.FiniteMeasure X) : VagueClass U :=
  Quotient.mk'' (μ.map (openOnePoint U))

lemma measurable_vagueOfFiniteMeasure {X : Type*} [TopologicalSpace X]
    [MeasurableSpace X] [BorelSpace X] {U : Set X} (hU : IsOpen U) [T2Space X] :
    Measurable (vagueOfFiniteMeasure U) := by
  apply measurable_quotient_mk''.comp
  apply Measurable.subtype_mk
  exact (Measure.measurable_map _ (continuous_openOnePoint hU).measurable).comp
    measurable_subtype_coe

/-- Exact alive-mass formula for a finite marked configuration. -/
lemma vagueOfFiniteMeasure_aliveMass_ennreal {X : Type*} [TopologicalSpace X]
    [MeasurableSpace X] [BorelSpace X] {U : Set X} (hU : IsOpen U) [T2Space X]
    (μ : MeasureTheory.FiniteMeasure X) :
    (vagueAliveMass (vagueOfFiniteMeasure U μ) : ℝ≥0∞) = (μ : Measure X) U := by
  rw [vagueOfFiniteMeasure, vagueAliveMass_mk,
    MeasureTheory.FiniteMeasure.ennreal_coeFn_eq_coeFn_toMeasure]
  change (Measure.map (openOnePoint U) (μ : Measure X))
    (Set.range ((↑) : U → OnePoint U)) = _
  rw [Measure.map_apply (continuous_openOnePoint hU).measurable
    OnePoint.isOpen_range_coe.measurableSet, openOnePoint_preimage_range_coe]

lemma vagueOfFiniteMeasure_aliveMass_real {X : Type*} [TopologicalSpace X]
    [MeasurableSpace X] [BorelSpace X] {U : Set X} (hU : IsOpen U) [T2Space X]
    (μ : MeasureTheory.FiniteMeasure X) :
    (vagueAliveMass (vagueOfFiniteMeasure U μ) : ℝ) = (μ : Measure X).real U := by
  rw [Measure.real_def, ← vagueOfFiniteMeasure_aliveMass_ennreal hU]
  simp

/-- The actual finite disappearance configuration as a finite measure. -/
noncomputable def disappearanceFinitePointMeasure {m : ℕ}
    (ξ : ℕ → Window (m + 1) (Fin (m + 1))) (pos : Fin (m + 1) → β)
    (lam memory scale : ℝ) : MeasureTheory.FiniteMeasure (β × WithTop ℝ) :=
  ⟨disappearancePointMeasure ξ Finset.univ pos lam memory scale, inferInstance⟩

/-- The actual Theorem C configuration in compactified vague coordinates. -/
noncomputable def disappearanceVagueCoordinates {m : ℕ}
    (ξ : ℕ → Window (m + 1) (Fin (m + 1))) (pos : Fin (m + 1) → β)
    (lam memory scale : ℝ) : VagueCoordinates (theoremCVagueRegion (β := β)) :=
  fun k => vagueOfFiniteMeasure (theoremCVagueRegion (β := β) k)
    (disappearanceFinitePointMeasure ξ pos lam memory scale)

lemma disappearanceVagueCoordinates_aliveMass_ennreal {m : ℕ}
    (ξ : ℕ → Window (m + 1) (Fin (m + 1))) (pos : Fin (m + 1) → β)
    (lam memory scale : ℝ) (k : ℕ) :
    (vagueAliveMass (disappearanceVagueCoordinates ξ pos lam memory scale k) : ℝ≥0∞) =
      disappearancePointMeasure ξ Finset.univ pos lam memory scale
        (theoremCVagueRegion (β := β) k) := by
  exact vagueOfFiniteMeasure_aliveMass_ennreal (isOpen_theoremCVagueRegion k) _

lemma disappearanceVagueCoordinates_aliveMass_real {m : ℕ}
    (ξ : ℕ → Window (m + 1) (Fin (m + 1))) (pos : Fin (m + 1) → β)
    (lam memory scale : ℝ) (k : ℕ) :
    (vagueAliveMass (disappearanceVagueCoordinates ξ pos lam memory scale k) : ℝ) =
      (disappearancePointMeasure ξ Finset.univ pos lam memory scale).real
        (theoremCVagueRegion (β := β) k) := by
  exact vagueOfFiniteMeasure_aliveMass_real (isOpen_theoremCVagueRegion k) _

lemma measurable_vagueAliveMass {Y : Type*} [TopologicalSpace Y] :
    Measurable (@vagueAliveMass Y _) := by
  apply measurable_from_quotient.mpr
  exact ((Measure.measurable_coe OnePoint.isOpen_range_coe.measurableSet).comp
    measurable_subtype_coe).ennreal_toNNReal

lemma measurable_vagueAliveMass_apply {U : ℕ → Set (β × WithTop ℝ)} (k : ℕ) :
    Measurable (fun v : VagueCoordinates U => vagueAliveMass (v k)) :=
  measurable_vagueAliveMass.comp (measurable_pi_apply k)

/-- The bad complement of a count-bounded box is measurable in the product of
the quotient (Giry) sigma algebras. -/
lemma measurableSet_compl_vagueMassBounded {U : ℕ → Set (β × WithTop ℝ)}
    (N : ℕ → NNReal) : MeasurableSet (vagueMassBounded (U := U) N)ᶜ := by
  have hset : (vagueMassBounded (U := U) N)ᶜ =
      ⋃ k, {v : VagueCoordinates U | N k < vagueAliveMass (v k)} := by
    ext v
    simp [vagueMassBounded, not_forall]
  rw [hset]
  exact MeasurableSet.iUnion fun k =>
    measurableSet_lt measurable_const (measurable_vagueAliveMass_apply k)

end ActualBerwCoordinates

end Berw



namespace Berw

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology unitInterval OnePoint

set_option maxHeartbeats 1000000

section ActualTightCounts

variable {β : Type*} [TopologicalSpace β] [MeasurableSpace β] [BorelSpace β]
  [T2Space β] [MeasurableSingletonClass β] [CompactSpace β]

local instance vagueTightOptionFinMeasurableSpace (m : ℕ) :
    MeasurableSpace (Option (Fin m)) := ⊤

local instance vagueTightWindowMeasurableSpace (m : ℕ) :
    MeasurableSpace (Window m (Fin m)) := ⊤

/-- Fixed-root tight counts for the exact open regions of the projective vague
coordinates. -/
theorem exists_uniform_disappearancePointMeasure_vagueRegion_tail
    {p M lam : ℝ} (hp : 0 < p) (hp1 : p < 1) (hM : 0 < M)
    (hlam : 0 < lam) (hroot : p * (Real.exp lam - 1) = lam)
    (a : ℕ → ℝ) (ha : Tendsto a atTop atTop)
    (ha_le : ∀ m, a m ≤ (((m + 1 : ℕ) : ℝ)))
    (J : ℕ → Finset ℕ)
    (hJ : ∀ m, ∀ j ∈ J m, 1 ≤ j ∧ j ≤ m + 1)
    (pos : (m : ℕ) → Fin (m + 1) → β)
    (hV : ∀ m, ∑ j ∈ J m, weight p lam ((j : ℝ) / (((m + 1 : ℕ) : ℝ))) ≤ M * a m)
    (k : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ K : ℕ, ∀ m : ℕ,
      (selectedBerwPathMeasure hp.le hp1.le m (J m)).real
        {ξ | (K : ℝ) < (disappearancePointMeasure ξ Finset.univ (pos m) lam
          (((m + 1 : ℕ) : ℝ)) (a m)).real (theoremCVagueRegion (β := β) k)} ≤ δ := by
  let R : ℝ := |(-(k : ℝ) : ℝ) - 1| + 1
  have hR : 0 < R := by dsimp [R]; positivity
  obtain ⟨lam', hlam', hroot', htail⟩ :=
    exists_uniform_disappearancePointMeasure_upperRectangle_tail
      hp hp1 hR hM a ha ha_le J hJ pos (-(k : ℝ)) (by
        dsimp [R]
        linarith [abs_nonneg ((-(k : ℝ) : ℝ) - 1)]) hδ
  have heq : lam' = lam := (exists_unique_lambda hp hp1).unique
    ⟨hlam', hroot'⟩ ⟨hlam, hroot⟩
  subst lam'
  obtain ⟨K, hK⟩ := htail hV
  refine ⟨K, fun m => (measureReal_mono ?_).trans (hK m)⟩
  intro ξ hξ
  change (K : ℝ) < (disappearancePointMeasure ξ Finset.univ (pos m) lam
    (((m + 1 : ℕ) : ℝ)) (a m)).real (theoremCVagueRegion (β := β) k) at hξ
  change (K : ℝ) < (disappearancePointMeasure ξ Finset.univ (pos m) lam
    (((m + 1 : ℕ) : ℝ)) (a m)).real (Set.univ ×ˢ Set.Ici ((-(k : ℝ) : ℝ) : WithTop ℝ))
  apply hξ.trans_le
  apply measureReal_mono _ (measure_ne_top _ _)
  apply Set.prod_mono Set.Subset.rfl
  exact Set.Ioi_subset_Ici_self

/-- One exceptional event, uniformly over all height levels, with summable
height-wise errors.  This is the probabilistic content of vague tightness. -/
theorem exists_uniform_disappearanceVagueCoordinates_exception
    {p M lam : ℝ} (hp : 0 < p) (hp1 : p < 1) (hM : 0 < M)
    (hlam : 0 < lam) (hroot : p * (Real.exp lam - 1) = lam)
    (a : ℕ → ℝ) (ha : Tendsto a atTop atTop)
    (ha_le : ∀ m, a m ≤ (((m + 1 : ℕ) : ℝ)))
    (J : ℕ → Finset ℕ)
    (hJ : ∀ m, ∀ j ∈ J m, 1 ≤ j ∧ j ≤ m + 1)
    (pos : (m : ℕ) → Fin (m + 1) → β)
    (hV : ∀ m, ∑ j ∈ J m, weight p lam ((j : ℝ) / (((m + 1 : ℕ) : ℝ))) ≤ M * a m)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℕ → ℕ, ∀ m : ℕ,
      (selectedBerwPathMeasure hp.le hp1.le m (J m))
        {ξ | ∃ k : ℕ, (K k : NNReal) < vagueAliveMass
          (disappearanceVagueCoordinates ξ (pos m) lam (((m + 1 : ℕ) : ℝ)) (a m) k)} ≤
        ENNReal.ofReal ε := by
  let δ : ℕ → ℝ := fun k => (ε / 2) / 2 / 2 ^ k
  have hδpos (k : ℕ) : 0 < δ k := by dsimp [δ]; positivity
  have hδnonneg (k : ℕ) : 0 ≤ δ k := (hδpos k).le
  have hδsummable : Summable δ := by
    simpa only [δ] using summable_geometric_two' (ε / 2)
  have hδsum : ∑' k, δ k = ε / 2 := by
    simpa only [δ] using tsum_geometric_two' (ε / 2)
  have hk (k : ℕ) : ∃ K : ℕ, ∀ m : ℕ,
      (selectedBerwPathMeasure hp.le hp1.le m (J m)).real
        {ξ | (K : ℝ) < (disappearancePointMeasure ξ Finset.univ (pos m) lam
          (((m + 1 : ℕ) : ℝ)) (a m)).real (theoremCVagueRegion (β := β) k)} ≤ δ k :=
    exists_uniform_disappearancePointMeasure_vagueRegion_tail
      hp hp1 hM hlam hroot a ha ha_le J hJ pos hV k (hδpos k)
  choose K hK using hk
  refine ⟨K, fun m => ?_⟩
  let μ := selectedBerwPathMeasure hp.le hp1.le m (J m)
  let A : ℕ → Set (ℕ → Window (m + 1) (Fin (m + 1))) := fun k =>
    {ξ | (K k : NNReal) < vagueAliveMass
      (disappearanceVagueCoordinates ξ (pos m) lam (((m + 1 : ℕ) : ℝ)) (a m) k)}
  have hAeq (k : ℕ) : A k =
      {ξ | (K k : ℝ) < (disappearancePointMeasure ξ Finset.univ (pos m) lam
        (((m + 1 : ℕ) : ℝ)) (a m)).real (theoremCVagueRegion (β := β) k)} := by
    ext ξ
    change (K k : NNReal) < vagueAliveMass
      (disappearanceVagueCoordinates ξ (pos m) lam (((m + 1 : ℕ) : ℝ)) (a m) k) ↔
        (K k : ℝ) < (disappearancePointMeasure ξ Finset.univ (pos m) lam
          (((m + 1 : ℕ) : ℝ)) (a m)).real (theoremCVagueRegion (β := β) k)
    rw [← disappearanceVagueCoordinates_aliveMass_real ξ (pos m) lam
      (((m + 1 : ℕ) : ℝ)) (a m) k]
    exact_mod_cast Iff.rfl
  have hbound (k : ℕ) : μ (A k) ≤ ENNReal.ofReal (δ k) := by
    have hr : μ.real (A k) ≤ δ k := by
      rw [hAeq]
      exact hK k m
    apply (ENNReal.toReal_le_toReal (measure_ne_top _ _)
      ENNReal.ofReal_ne_top).mp
    rw [ENNReal.toReal_ofReal (hδnonneg k)]
    exact hr
  calc
    μ {ξ | ∃ k : ℕ, (K k : NNReal) < vagueAliveMass
        (disappearanceVagueCoordinates ξ (pos m) lam (((m + 1 : ℕ) : ℝ)) (a m) k)} =
        μ (⋃ k, A k) := by
      congr 1
      ext ξ
      simp only [Set.mem_setOf_eq, Set.mem_iUnion]
      rfl
    _ ≤ ∑' k, μ (A k) := measure_iUnion_le _
    _ ≤ ∑' k, ENNReal.ofReal (δ k) := ENNReal.tsum_le_tsum hbound
    _ = ENNReal.ofReal (ε / 2) := by
      rw [← ENNReal.ofReal_tsum_of_nonneg hδnonneg hδsummable, hδsum]
    _ ≤ ENNReal.ofReal ε := ENNReal.ofReal_le_ofReal (by linarith)

end ActualTightCounts

end Berw



namespace Berw

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology unitInterval OnePoint

set_option maxHeartbeats 1000000

section ActualVagueTightness

variable {β : Type*} [TopologicalSpace β] [MeasurableSpace β] [BorelSpace β]
  [T2Space β] [MeasurableSingletonClass β] [CompactSpace β]

local instance vagueFinalOptionFinMeasurableSpace (m : ℕ) :
    MeasurableSpace (Option (Fin m)) := ⊤

local instance vagueFinalWindowMeasurableSpace (m : ℕ) :
    MeasurableSpace (Window m (Fin m)) := ⊤

/-- The actual family extinction time is measurable. -/
theorem measurable_familyDeath {m : ℕ} (i : Fin (m + 1)) :
    Measurable (fun ξ : ℕ → Window (m + 1) (Fin (m + 1)) => familyDeath ξ i) := by
  let f : Filtration ℕ (inferInstance : MeasurableSpace
    (ℕ → Window (m + 1) (Fin (m + 1)))) := ⊤
  have hu : Adapted f (fun n (ξ : ℕ → Window (m + 1) (Fin (m + 1))) =>
      familyCount (ξ n) i) := by
    intro n
    change Measurable (fun ξ : ℕ → Window (m + 1) (Fin (m + 1)) => familyCount (ξ n) i)
    have hw : Measurable (fun w : Window (m + 1) (Fin (m + 1)) => familyCount w i) :=
      measurable_of_countable _
    exact hw.comp (measurable_pi_apply n)
  have hs : IsStoppingTime f (fun ξ : ℕ → Window (m + 1) (Fin (m + 1)) =>
      familyDeath ξ i) := by
    unfold familyDeath
    exact hu.isStoppingTime_hittingAfter (measurableSet_singleton 0)
  exact hs.measurable'

/-- The extended-real extinction-height rescaling is measurable. -/
theorem measurable_rescaledDeathTime_comp {Ω : Type*} [MeasurableSpace Ω]
    {T : Ω → WithTop ℕ} (hT : Measurable T) (lam memory scale : ℝ) :
    Measurable (fun ω => rescaledDeathTime lam memory scale (T ω)) := by
  have hg : Measurable (fun t : WithTop ℕ => rescaledDeathTime lam memory scale t) := by
    apply WithTop.measurable_of_measurable_comp_coe
    apply WithTop.measurable_coe.comp
    fun_prop
  exact hg.comp hT

/-- The actual finite marked disappearance configuration is Giry-measurable. -/
theorem measurable_disappearanceFinitePointMeasure {m : ℕ}
    (pos : Fin (m + 1) → β) (lam memory scale : ℝ) :
    Measurable (fun ξ : ℕ → Window (m + 1) (Fin (m + 1)) =>
      disappearanceFinitePointMeasure ξ pos lam memory scale) := by
  classical
  apply Measurable.subtype_mk
  unfold disappearancePointMeasure
  apply Finset.measurable_sum
  intro i hi
  apply Measure.measurable_dirac.comp
  exact measurable_const.prodMk
    (measurable_rescaledDeathTime_comp (measurable_familyDeath i) lam memory scale)

/-- The actual marked disappearance configuration is measurable into the
projective vague coordinates. -/
theorem measurable_disappearanceVagueCoordinates {m : ℕ}
    (pos : Fin (m + 1) → β) (lam memory scale : ℝ) :
    Measurable (fun ξ : ℕ → Window (m + 1) (Fin (m + 1)) =>
      disappearanceVagueCoordinates ξ pos lam memory scale) := by
  unfold disappearanceVagueCoordinates
  apply measurable_pi_lambda
  intro k
  exact (measurable_vagueOfFiniteMeasure (isOpen_theoremCVagueRegion k)).comp
    (measurable_disappearanceFinitePointMeasure pos lam memory scale)

/-- **Actual Theorem C vague tightness.**  The range consists of the laws of
the actual disappearance point configurations, pushed into the compactified
compact-test coordinates.  The compact sets are the standard alive-count
boxes. -/
theorem isTightMeasureSet_disappearanceVagueCoordinates
    {p M lam : ℝ} (hp : 0 < p) (hp1 : p < 1) (hM : 0 < M)
    (hlam : 0 < lam) (hroot : p * (Real.exp lam - 1) = lam)
    (a : ℕ → ℝ) (ha : Tendsto a atTop atTop)
    (ha_le : ∀ m, a m ≤ (((m + 1 : ℕ) : ℝ)))
    (J : ℕ → Finset ℕ)
    (hJ : ∀ m, ∀ j ∈ J m, 1 ≤ j ∧ j ≤ m + 1)
    (pos : (m : ℕ) → Fin (m + 1) → β)
    (hV : ∀ m, ∑ j ∈ J m, weight p lam ((j : ℝ) / (((m + 1 : ℕ) : ℝ))) ≤ M * a m) :
    IsTightMeasureSet (Set.range (fun m =>
      Measure.map (fun ξ : ℕ → Window (m + 1) (Fin (m + 1)) =>
        disappearanceVagueCoordinates ξ (pos m) lam (((m + 1 : ℕ) : ℝ)) (a m))
        (selectedBerwPathMeasure hp.le hp1.le m (J m)))) := by
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
  intro ε hε
  let εr : ℝ := if ε = (⊤ : ℝ≥0∞) then 1 else ε.toReal
  have hεr : 0 < εr := by
    dsimp [εr]
    split_ifs with htop
    · norm_num
    · exact ENNReal.toReal_pos hε.ne' htop
  obtain ⟨K, hK⟩ := exists_uniform_disappearanceVagueCoordinates_exception
    hp hp1 hM hlam hroot a ha ha_le J hJ pos hV hεr
  let N : ℕ → NNReal := fun k => K k
  refine ⟨vagueMassBounded (U := theoremCVagueRegion (β := β)) N,
    isCompact_vagueMassBounded isOpen_theoremCVagueRegion
      locallyCompactSpace_theoremCVagueRegion N, ?_⟩
  rintro ρ ⟨m, rfl⟩
  have hmeas : MeasurableSet
      (vagueMassBounded (U := theoremCVagueRegion (β := β)) N)ᶜ :=
    measurableSet_compl_vagueMassBounded N
  rw [Measure.map_apply (measurable_disappearanceVagueCoordinates (pos m) lam
    (((m + 1 : ℕ) : ℝ)) (a m)) hmeas]
  have hpre : (fun ξ : ℕ → Window (m + 1) (Fin (m + 1)) =>
      disappearanceVagueCoordinates ξ (pos m) lam (((m + 1 : ℕ) : ℝ)) (a m)) ⁻¹'
      (vagueMassBounded (U := theoremCVagueRegion (β := β)) N)ᶜ =
      {ξ | ∃ k : ℕ, (K k : NNReal) < vagueAliveMass
        (disappearanceVagueCoordinates ξ (pos m) lam (((m + 1 : ℕ) : ℝ)) (a m) k)} := by
    ext ξ
    simp [vagueMassBounded, N, not_forall]
  rw [hpre]
  apply (hK m).trans
  dsimp [εr]
  split_ifs with htop
  · simp [htop]
  · exact ENNReal.ofReal_le_of_le_toReal le_rfl

/-- Existential root packaging matching the other Theorem C interfaces. -/
theorem exists_isTightMeasureSet_disappearanceVagueCoordinates
    {p M : ℝ} (hp : 0 < p) (hp1 : p < 1) (hM : 0 < M)
    (a : ℕ → ℝ) (ha : Tendsto a atTop atTop)
    (ha_le : ∀ m, a m ≤ (((m + 1 : ℕ) : ℝ)))
    (J : ℕ → Finset ℕ)
    (hJ : ∀ m, ∀ j ∈ J m, 1 ≤ j ∧ j ≤ m + 1)
    (pos : (m : ℕ) → Fin (m + 1) → β) :
    ∃ lam : ℝ, 0 < lam ∧ p * (Real.exp lam - 1) = lam ∧
      ((∀ m, ∑ j ∈ J m, weight p lam ((j : ℝ) / (((m + 1 : ℕ) : ℝ))) ≤ M * a m) →
        IsTightMeasureSet (Set.range (fun m =>
          Measure.map (fun ξ : ℕ → Window (m + 1) (Fin (m + 1)) =>
            disappearanceVagueCoordinates ξ (pos m) lam (((m + 1 : ℕ) : ℝ)) (a m))
            (selectedBerwPathMeasure hp.le hp1.le m (J m))))) := by
  obtain ⟨lam, hlam, hroot⟩ := (exists_unique_lambda hp hp1).exists
  refine ⟨lam, hlam, hroot, fun hV =>
    isTightMeasureSet_disappearanceVagueCoordinates
      hp hp1 hM hlam hroot a ha ha_le J hJ pos hV⟩

end ActualVagueTightness

end Berw


#print axioms Berw.continuous_openOnePoint
#print axioms Berw.locallyCompactSpace_theoremCVagueRegion
#print axioms Berw.isCompact_vagueMassBounded
#print axioms Berw.measurable_familyDeath
#print axioms Berw.measurable_disappearanceVagueCoordinates
#print axioms Berw.exists_uniform_disappearanceVagueCoordinates_exception
#print axioms Berw.isTightMeasureSet_disappearanceVagueCoordinates
#print axioms Berw.exists_isTightMeasureSet_disappearanceVagueCoordinates



namespace Berw

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology unitInterval OnePoint BoundedContinuousFunction

section VagueTestEvaluations

variable {Y : Type*} [TopologicalSpace Y]

/-- A bounded continuous test on the original space, extended by zero to the
cemetery point. -/
noncomputable def zeroExtendedTest {X : Type*} [TopologicalSpace X]
    (U : Set X) (f : X →ᵇ ℝ) : OnePoint U → ℝ :=
  fun x => x.elim 0 (fun u => f u.1)

lemma zeroExtendedTest_infty {X : Type*} [TopologicalSpace X]
    (U : Set X) (f : X →ᵇ ℝ) : zeroExtendedTest U f OnePoint.infty = 0 := rfl

@[simp] lemma zeroExtendedTest_coe {X : Type*} [TopologicalSpace X]
    (U : Set X) (f : X →ᵇ ℝ) (u : U) :
    zeroExtendedTest U f (u : OnePoint (U)) = f u.1 := rfl

/-- A compactly supported continuous test extends continuously by zero to the
one-point compactification of any open region containing its compact support. -/
theorem continuous_zeroExtendedTest {X : Type*} [TopologicalSpace X] [T2Space X]
    {U K : Set X} (hK : IsCompact K) (hKU : K ⊆ U)
    (f : X →ᵇ ℝ) (hfK : ∀ x, x ∉ K → f x = 0) :
    Continuous (zeroExtendedTest U f) := by
  let T : Set U := Subtype.val ⁻¹' K
  have hTclosed : IsClosed T := hK.isClosed.preimage continuous_subtype_val
  have hTimage : Subtype.val '' T = K := by
    ext x
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact hu
    · intro hx
      exact ⟨⟨x, hKU hx⟩, hx, rfl⟩
  have hTcompact : IsCompact T := by
    rw [Subtype.isCompact_iff, hTimage]
    exact hK
  have hinf : ContinuousAt (zeroExtendedTest U f) OnePoint.infty := by
    rw [OnePoint.continuousAt_infty]
    intro s hs
    refine ⟨T, hTclosed, hTcompact, ?_⟩
    intro u hu
    have huK : u.1 ∉ K := hu
    change zeroExtendedTest U f (u : OnePoint U) ∈ s
    rw [zeroExtendedTest_coe, hfK u.1 huK]
    exact mem_of_mem_nhds hs
  rw [continuous_iff_continuousAt]
  intro x
  induction x using OnePoint.rec with
  | infty => exact hinf
  | coe u =>
      rw [OnePoint.continuousAt_coe]
      exact (f.continuous.comp continuous_subtype_val).continuousAt

/-- The zero extension is bounded by the norm of the original test. -/
noncomputable def zeroExtendedBoundedTest {X : Type*} [TopologicalSpace X] [T2Space X]
    {U K : Set X} (hK : IsCompact K) (hKU : K ⊆ U)
    (f : X →ᵇ ℝ) (hfK : ∀ x, x ∉ K → f x = 0) :
    OnePoint U →ᵇ ℝ where
  toFun := zeroExtendedTest U f
  continuous_toFun := continuous_zeroExtendedTest hK hKU f hfK
  map_bounded' := by
    refine ⟨2 * ‖f‖, BoundedContinuousFunction.dist_le_two_norm' ?_ ⟩
    intro x
    induction x using OnePoint.rec with
    | infty => simp [zeroExtendedTest_infty]
    | coe u => exact f.norm_coe_le_norm u.1

@[simp] lemma zeroExtendedBoundedTest_infty {X : Type*} [TopologicalSpace X] [T2Space X]
    {U K : Set X} (hK : IsCompact K) (hKU : K ⊆ U)
    (f : X →ᵇ ℝ) (hfK : ∀ x, x ∉ K → f x = 0) :
    zeroExtendedBoundedTest hK hKU f hfK OnePoint.infty = 0 := rfl

/-- Integration against a measure on the one-point compactification is
unchanged by restricting away from the cemetery when the test vanishes there. -/
lemma integral_eq_restrict_range_of_test_infty_eq_zero
    (μ : Measure (OnePoint Y)) (g : OnePoint Y →ᵇ ℝ)
    (hg : g OnePoint.infty = 0) :
    (∫ z, g z ∂μ) = ∫ z, g z ∂μ.restrict (Set.range ((↑) : Y → OnePoint Y)) := by
  have hR : MeasurableSet (Set.range ((↑) : Y → OnePoint Y)) :=
    OnePoint.isOpen_range_coe.measurableSet
  have hind : (Set.range ((↑) : Y → OnePoint Y)).indicator g = g := by
    funext z
    by_cases hz : z ∈ Set.range ((↑) : Y → OnePoint Y)
    · simp [Set.indicator_of_mem hz]
    · have hzinf : z = OnePoint.infty := by
        by_contra hne
        obtain ⟨y, hy⟩ := OnePoint.ne_infty_iff_exists.mp hne
        exact hz ⟨y, hy⟩
      simp [Set.indicator_of_notMem hz, hzinf, hg]
  calc
    (∫ z, g z ∂μ) = ∫ z, (Set.range ((↑) : Y → OnePoint Y)).indicator g z ∂μ := by
      rw [hind]
    _ = ∫ z, g z ∂μ.restrict (Set.range ((↑) : Y → OnePoint Y)) :=
      integral_indicator hR

/-- Real evaluation of a cemetery-free test on a vague coordinate. -/
noncomputable def vagueIntegral (g : OnePoint Y →ᵇ ℝ) (hg : g OnePoint.infty = 0)
    (x : VagueClass Y) : ℝ :=
  Quotient.lift (fun μ : MeasureTheory.FiniteMeasure (OnePoint Y) =>
    ∫ z, g z ∂(μ : Measure (OnePoint Y))) (by
      intro μ ν h
      calc
        (∫ z, g z ∂(μ : Measure (OnePoint Y))) =
            ∫ z, g z ∂(μ : Measure (OnePoint Y)).restrict
              (Set.range ((↑) : Y → OnePoint Y)) :=
          integral_eq_restrict_range_of_test_infty_eq_zero _ g hg
        _ = ∫ z, g z ∂(ν : Measure (OnePoint Y)).restrict
              (Set.range ((↑) : Y → OnePoint Y)) := by rw [h]
        _ = ∫ z, g z ∂(ν : Measure (OnePoint Y)) :=
          (integral_eq_restrict_range_of_test_infty_eq_zero _ g hg).symm) x

@[simp] lemma vagueIntegral_mk (g : OnePoint Y →ᵇ ℝ) (hg : g OnePoint.infty = 0)
    (μ : MeasureTheory.FiniteMeasure (OnePoint Y)) :
    vagueIntegral g hg (Quotient.mk'' μ : VagueClass Y) = ∫ z, g z ∂(μ : Measure (OnePoint Y)) :=
  rfl

/-- Cemetery-free compact-test evaluations are continuous in the quotient
vague topology. -/
theorem continuous_vagueIntegral (g : OnePoint Y →ᵇ ℝ) (hg : g OnePoint.infty = 0) :
    Continuous (vagueIntegral g hg) := by
  unfold vagueIntegral
  exact (MeasureTheory.FiniteMeasure.continuous_integral_boundedContinuousFunction g).quotient_lift _

/-- Evaluation of the original test against a finite marked configuration is
exactly evaluation of its zero extension in vague coordinates. -/
theorem vagueIntegral_vagueOfFiniteMeasure {X : Type*} [TopologicalSpace X] [T2Space X]
    [MeasurableSpace X] [BorelSpace X]
    {U K : Set X} (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U)
    (f : X →ᵇ ℝ) (hfK : ∀ x, x ∉ K → f x = 0)
    (μ : MeasureTheory.FiniteMeasure X) :
    vagueIntegral (zeroExtendedBoundedTest hK hKU f hfK)
      (zeroExtendedBoundedTest_infty hK hKU f hfK) (vagueOfFiniteMeasure U μ) =
        ∫ x, f x ∂(μ : Measure X) := by
  rw [vagueOfFiniteMeasure, vagueIntegral_mk]
  change (∫ z, zeroExtendedTest U f z ∂Measure.map (openOnePoint U) (μ : Measure X)) = _
  rw [integral_map (continuous_openOnePoint hU).aemeasurable
    (continuous_zeroExtendedTest hK hKU f hfK).aestronglyMeasurable]
  apply integral_congr_ae
  filter_upwards [] with x
  by_cases hx : x ∈ U
  · rw [openOnePoint_of_mem hx]
    exact zeroExtendedTest_coe U f ⟨x, hx⟩
  · have hxK : x ∉ K := fun h => hx (hKU h)
    rw [openOnePoint_of_notMem hx]
    exact (hfK x hxK).symm

end VagueTestEvaluations

end Berw

#print axioms Berw.vagueIntegral
#print axioms Berw.continuous_vagueIntegral
#print axioms Berw.vagueIntegral_vagueOfFiniteMeasure



namespace Berw

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology unitInterval OnePoint BoundedContinuousFunction

section CompactTestExhaustion

variable {β : Type*} [TopologicalSpace β] [MeasurableSpace β] [BorelSpace β]
  [T2Space β] [MeasurableSingletonClass β] [CompactSpace β]

/-- Theorem C's upper regions exhaust every compact support in the marked
position-height space. -/
theorem exists_theoremCVagueRegion_tsupport {f : β × WithTop ℝ → ℝ}
    (hf : HasCompactSupport f) :
    ∃ k : ℕ, tsupport f ⊆ theoremCVagueRegion (β := β) k := by
  obtain ⟨a, ha⟩ := (hf.isCompact.image continuous_snd).bddBelow
  induction a using WithTop.recTopCoe with
  | top =>
      refine ⟨0, ?_⟩
      intro z hz
      have htop : (⊤ : WithTop ℝ) ≤ z.2 := ha ⟨z, hz, rfl⟩
      have hztop : z.2 = ⊤ := top_unique htop
      simp [theoremCVagueRegion, hztop]
  | coe a =>
      obtain ⟨k, hk⟩ := exists_nat_gt (-a)
      refine ⟨k, ?_⟩
      intro z hz
      refine ⟨Set.mem_univ _, ?_⟩
      have hza : (a : WithTop ℝ) ≤ z.2 := ha ⟨z, hz, rfl⟩
      apply lt_of_lt_of_le _ hza
      apply WithTop.coe_lt_coe.mpr
      linarith

/-- Every compactly supported bounded continuous marked test is represented
as a cemetery-free evaluation in one of the projective coordinates, with the
same integral against every finite configuration. -/
theorem exists_vagueIntegral_vagueOfFiniteMeasure_of_hasCompactSupport
    (f : β × WithTop ℝ →ᵇ ℝ) (hf : HasCompactSupport f)
    (μ : MeasureTheory.FiniteMeasure (β × WithTop ℝ)) :
    ∃ k : ℕ, ∃ (g : OnePoint (theoremCVagueRegion (β := β) k) →ᵇ ℝ)
      (hg : g OnePoint.infty = 0),
      vagueIntegral g hg (vagueOfFiniteMeasure (theoremCVagueRegion (β := β) k) μ) =
        ∫ z, f z ∂(μ : Measure (β × WithTop ℝ)) := by
  obtain ⟨k, hk⟩ := exists_theoremCVagueRegion_tsupport hf
  have hfK : ∀ z, z ∉ tsupport (f : β × WithTop ℝ → ℝ) → f z = 0 :=
    fun _ hz => image_eq_zero_of_notMem_tsupport hz
  let g := zeroExtendedBoundedTest (U := theoremCVagueRegion (β := β) k)
    hf.isCompact hk f hfK
  have hg : g OnePoint.infty = 0 := by
    exact zeroExtendedBoundedTest_infty hf.isCompact hk f hfK
  refine ⟨k, g, hg, ?_⟩
  exact vagueIntegral_vagueOfFiniteMeasure (isOpen_theoremCVagueRegion k)
    hf.isCompact hk f hfK μ

end CompactTestExhaustion

end Berw

#print axioms Berw.exists_theoremCVagueRegion_tsupport
#print axioms Berw.exists_vagueIntegral_vagueOfFiniteMeasure_of_hasCompactSupport


#check Berw.isTightMeasureSet_disappearanceVagueCoordinates
#check Berw.exists_isTightMeasureSet_disappearanceVagueCoordinates
#check Berw.exists_uniform_disappearanceVagueCoordinates_exception
#check Berw.exists_vagueIntegral_vagueOfFiniteMeasure_of_hasCompactSupport
