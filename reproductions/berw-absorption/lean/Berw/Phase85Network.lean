import Berw.NetworkBorel
import Berw.VagueClassMassSection

/-!
# Phase 8.5: countable Borel networks on cemetery quotients

All topological statements concern the original quotient vague topology.  The
fixed-mass sections are used only on their alive-mass boxes.  No equivalence
between the global vague topology and the weak finite-measure topology is
asserted.
-/

namespace Berw.Phase85

open Filter MeasureTheory ProbabilityTheory Set TopologicalSpace
open scoped BigOperators ENNReal NNReal Topology OnePoint BoundedContinuousFunction
set_option autoImplicit false
set_option maxHeartbeats 800000

section FiniteMeasureTopology

variable {Z : Type*} [TopologicalSpace Z] [MeasurableSpace Z] [BorelSpace Z]
  [CompactSpace Z] [SecondCountableTopology Z] [LocallyCompactSpace Z]
  [HasOuterApproxClosed Z]

/-- The dense countable integral evaluations make compact-host finite measures
second countable. -/
noncomputable instance secondCountableTopology_finiteMeasure :
    SecondCountableTopology (FiniteMeasure Z) := by
  apply Topology.IsEmbedding.secondCountableTopology
    (f := Phase84Host.finiteMeasureEval)
  exact ⟨Phase84Host.isInducing_finiteMeasureEval,
    Phase84Host.finiteMeasureEval_injective⟩

end FiniteMeasureTopology

section OneCoordinate

variable {Y : Type*} [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y]
  [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y]
  [HasOuterApproxClosed (OnePoint Y)]

/-- The global mass-filled representative is Giry measurable. -/
lemma measurable_massFilledVagueMeasure (N : NNReal) :
    Measurable (massFilledVagueMeasure N : VagueClass Y →
      FiniteMeasure (OnePoint Y)) := by
  have hmap : Measurable (fun μ : FiniteMeasure Y =>
      μ.map ((↑) : Y → OnePoint Y)) := by
    apply Measurable.subtype_mk
    exact (Measure.measurable_map _
      OnePoint.isOpenEmbedding_coe.continuous.measurable).comp measurable_subtype_coe
  have hbase : Measurable (fun x : VagueClass Y =>
      (vagueClassToFiniteMeasure x).map ((↑) : Y → OnePoint Y)) :=
    hmap.comp measurable_vagueClassToFiniteMeasure
  apply Measurable.subtype_mk
  apply Measure.measurable_of_measurable_coe
  intro A hA
  have hbaseA : Measurable (fun x : VagueClass Y =>
      (((vagueClassToFiniteMeasure x).map ((↑) : Y → OnePoint Y) :
        FiniteMeasure (OnePoint Y)) : Measure (OnePoint Y)) A) :=
    ((Measure.measurable_coe hA).comp measurable_subtype_coe).comp hbase
  have hmass : Measurable (fun x : VagueClass Y =>
      ((N - vagueAliveMass x : NNReal) : ENNReal)) :=
    (measurable_const.sub measurable_vagueAliveMass).coe_nnreal_ennreal
  have heq : (fun x : VagueClass Y =>
      ((massFilledVagueMeasure N x : FiniteMeasure (OnePoint Y)) :
        Measure (OnePoint Y)) A) =
      (fun x : VagueClass Y =>
        (((vagueClassToFiniteMeasure x).map ((↑) : Y → OnePoint Y) :
          FiniteMeasure (OnePoint Y)) : Measure (OnePoint Y)) A +
        ((N - vagueAliveMass x : NNReal) : ENNReal) *
          Measure.dirac OnePoint.infty A) := by
    funext x
    simp only [massFilledVagueMeasure, FiniteMeasure.toMeasure_add,
      FiniteMeasure.toMeasure_smul, Measure.coe_add, Measure.coe_smul,
      Pi.add_apply, Pi.smul_apply, cemeteryDirac_toMeasure,
      ENNReal.smul_def, smul_eq_mul]
  change Measurable (fun x : VagueClass Y =>
    ((massFilledVagueMeasure N x : FiniteMeasure (OnePoint Y)) :
      Measure (OnePoint Y)) A)
  rw [heq]
  exact hbaseA.add (hmass.mul measurable_const)

/-- Cemetery-free evaluations make a vague coordinate Hausdorff. -/
noncomputable def t2Space_vagueClass : T2Space (VagueClass Y) := by
  constructor
  intro x y hxy
  obtain ⟨g, hg, hne⟩ : ∃ (g : OnePoint Y →ᵇ ℝ)
      (hg : g OnePoint.infty = 0), vagueIntegral g hg x ≠ vagueIntegral g hg y := by
    by_contra! hall
    apply hxy
    apply vagueClass_eq_of_vagueIntegral_eq
    intro g hg hnonneg
    exact hall g hg
  obtain ⟨s, t, hs, ht, hgs, hgt, hst⟩ := t2_separation hne
  exact ⟨vagueIntegral g hg ⁻¹' s, vagueIntegral g hg ⁻¹' t,
    hs.preimage (continuous_vagueIntegral g hg),
    ht.preimage (continuous_vagueIntegral g hg), hgs, hgt,
    hst.preimage (vagueIntegral g hg)⟩

/-- A one-coordinate alive-mass box is compact for the original quotient
vague topology. -/
theorem isCompact_vagueAliveMassBounded (N : NNReal) :
    IsCompact (vagueAliveMassBounded (Y := Y) N) := by
  have hset : vagueAliveMassBounded (Y := Y) N =
      (Quotient.mk'' : FiniteMeasure (OnePoint Y) → VagueClass Y) ''
        {μ | μ.mass ≤ N} := by
    ext x
    induction x using Quotient.inductionOn with
    | _ μ =>
      constructor
      · intro hμ
        refine ⟨aliveFiniteMeasure μ, ?_, mk_aliveFiniteMeasure μ⟩
        change (aliveFiniteMeasure μ).mass ≤ N
        rw [aliveFiniteMeasure_mass]
        exact hμ
      · rintro ⟨ν, hν, hμν⟩
        rw [← hμν]
        exact (ν.apply_le_mass _).trans hν
  rw [hset]
  exact (isCompact_setOfPred_finiteMeasure_le_of_compactSpace _ _).image
    continuous_quotient_mk'

/-- Mass boxes are second countable because the fixed-mass section embeds them
in an ordinary compact-host finite-measure space. -/
noncomputable instance secondCountableTopology_vagueAliveMassBounded (N : NNReal) :
    SecondCountableTopology (vagueAliveMassBounded (Y := Y) N) := by
  letI : SecondCountableTopology (OnePoint Y) :=
    Phase84Host.secondCountableTopology_onePoint
  letI : SecondCountableTopology (FiniteMeasure (OnePoint Y)) :=
    secondCountableTopology_finiteMeasure
  letI : SecondCountableTopology {μ : FiniteMeasure (OnePoint Y) // μ.mass = N} :=
    Topology.IsInducing.subtypeVal.secondCountableTopology
  exact (isEmbedding_massFilledVagueMeasureOn (Y := Y) N).secondCountableTopology

/-- The union of the images of countable box bases in the original space. -/
noncomputable def vagueClassNetwork : Set (Set (VagueClass Y)) :=
  ⋃ n : ℕ, (fun B : Set (vagueAliveMassBounded (Y := Y) (n : NNReal)) =>
    Subtype.val '' B) '' countableBasis
      (vagueAliveMassBounded (Y := Y) (n : NNReal))

theorem countable_vagueClassNetwork : (vagueClassNetwork (Y := Y)).Countable := by
  apply Set.countable_iUnion
  intro n
  exact (countable_countableBasis _).image _

/-- The box bases form a network for the original, non-relativized quotient
topology. -/
theorem isNetwork_vagueClassNetwork :
    Phase84Host.IsNetwork (vagueClassNetwork (Y := Y)) := by
  intro U hU
  ext x
  constructor
  · intro hxU
    obtain ⟨n, hn⟩ := exists_nat_ge (vagueAliveMass x)
    let xn : vagueAliveMassBounded (Y := Y) (n : NNReal) := ⟨x, hn⟩
    have hxpre : xn ∈ Subtype.val ⁻¹' U := hxU
    obtain ⟨B, hB, hxB, hBU⟩ :=
      (isBasis_countableBasis _).exists_subset_of_mem_open hxpre
        (hU.preimage continuous_subtype_val)
    refine Set.mem_sUnion.mpr ⟨Subtype.val '' B, ?_, ⟨xn, hxB, rfl⟩⟩
    refine ⟨?_, ?_⟩
    · simp only [vagueClassNetwork, Set.mem_iUnion]
      exact ⟨n, B, hB, rfl⟩
    · rintro z ⟨y, hy, rfl⟩
      exact hBU hy
  · intro hx
    obtain ⟨C, ⟨hCn, hCU⟩, hxC⟩ := Set.mem_sUnion.mp hx
    exact hCU hxC

/-- Every network member is globally Giry measurable, not merely measurable
in its mass box. -/
theorem measurable_vagueClassNetwork :
    ∀ C ∈ vagueClassNetwork (Y := Y), MeasurableSet C := by
  letI : SecondCountableTopology (OnePoint Y) :=
    Phase84Host.secondCountableTopology_onePoint
  letI : BorelSpace (FiniteMeasure (OnePoint Y)) :=
    Phase84Host.borelSpace_finiteMeasure
  intro C hC
  simp only [vagueClassNetwork, Set.mem_iUnion] at hC
  obtain ⟨n, B, hB, rfl⟩ := hC
  let s : vagueAliveMassBounded (Y := Y) (n : NNReal) →
      FiniteMeasure (OnePoint Y) := fun x => massFilledVagueMeasure (n : NNReal) x.1
  have he : Topology.IsEmbedding s := by
    simpa only [s, Function.comp_def, massFilledVagueMeasureOn] using
      (Topology.IsEmbedding.subtypeVal.comp
        (isEmbedding_massFilledVagueMeasureOn (Y := Y) (n : NNReal)))
  obtain ⟨V, hV, hVB⟩ := he.isInducing.isOpen_iff.mp
    (isOpen_of_mem_countableBasis hB)
  have hset : Subtype.val '' B =
      vagueAliveMassBounded (Y := Y) (n : NNReal) ∩
        massFilledVagueMeasure (n : NNReal) ⁻¹' V := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      have hy' : y ∈ s ⁻¹' V := by rw [hVB]; exact hy
      exact ⟨y.2, hy'⟩
    · rintro ⟨hxN, hxV⟩
      let y : vagueAliveMassBounded (Y := Y) (n : NNReal) := ⟨x, hxN⟩
      have hyB : y ∈ B := by rw [← hVB]; exact hxV
      exact ⟨y, hyB, rfl⟩
  change MeasurableSet (Subtype.val '' B)
  rw [hset]
  exact (measurableSet_le measurable_vagueAliveMass measurable_const).inter
    (measurable_massFilledVagueMeasure (Y := Y) (n : NNReal) hV.measurableSet)

theorem opensMeasurableSpace_vagueClass : OpensMeasurableSpace (VagueClass Y) := by
  apply opensMeasurableSpace_iff_forall_measurableSet.mpr
  intro U hU
  rw [isNetwork_vagueClassNetwork (Y := Y) U hU]
  apply MeasurableSet.sUnion
    (countable_vagueClassNetwork.mono (fun C hC => hC.1))
  intro C hC
  exact measurable_vagueClassNetwork C hC.1

/-- The compact mass boxes are closed in the original vague topology. -/
theorem isClosed_vagueAliveMassBounded (N : NNReal) :
    IsClosed (vagueAliveMassBounded (Y := Y) N) := by
  letI : T2Space (VagueClass Y) := t2Space_vagueClass
  exact (isCompact_vagueAliveMassBounded N).isClosed

/-- Closed sets are measurable for an explicitly supplied Borel algebra. -/
lemma borelMeasurableSet_of_isClosed {Z : Type*} [TopologicalSpace Z]
    {s : Set Z} (hs : IsClosed s) : @MeasurableSet Z (borel Z) s := by
  apply @MeasurableSet.of_compl Z s (borel Z)
  exact MeasurableSpace.GenerateMeasurable.basic sᶜ hs.isOpen_compl

/-- Cemetery filling disappears when the representative is pulled back to `Y`. -/
lemma comap_massFilledVagueMeasure (N : NNReal) (x : VagueClass Y) :
    (massFilledVagueMeasure N x).comap ((↑) : Y → OnePoint Y) =
      vagueClassToFiniteMeasure x := by
  let e : MeasurableEmbedding ((↑) : Y → OnePoint Y) :=
    OnePoint.isOpenEmbedding_coe.measurableEmbedding
  apply FiniteMeasure.toMeasure_injective
  apply Measure.ext
  intro A hA
  rw [FiniteMeasure.toMeasure_comap, e.comap_apply]
  have hAi : MeasurableSet (((↑) : Y → OnePoint Y) '' A) :=
    e.measurableSet_image' hA
  simp only [massFilledVagueMeasure, FiniteMeasure.toMeasure_add,
    FiniteMeasure.toMeasure_smul, FiniteMeasure.toMeasure_map,
    Measure.coe_add, Measure.coe_smul, Pi.add_apply, Pi.smul_apply]
  rw [Measure.map_apply e.measurable hAi,
    cemeteryDirac_toMeasure, Measure.dirac_apply' _ hAi]
  simp [ENNReal.smul_def, Set.preimage_image_eq _ e.injective,
    OnePoint.infty_notMem_image_coe]

/-- The cemetery-free representative is Borel measurable, even though it is
not globally continuous for the vague topology. -/
lemma borel_measurable_vagueClassToFiniteMeasure :
    @Measurable (VagueClass Y) (FiniteMeasure Y) (borel (VagueClass Y))
      inferInstance vagueClassToFiniteMeasure := by
  letI : SecondCountableTopology (OnePoint Y) :=
    Phase84Host.secondCountableTopology_onePoint
  letI : BorelSpace (FiniteMeasure (OnePoint Y)) :=
    Phase84Host.borelSpace_finiteMeasure
  intro S hS
  let s : ∀ n : ℕ, vagueAliveMassBounded (Y := Y) (n : NNReal) → FiniteMeasure Y :=
    fun n x => (massFilledVagueMeasure (n : NNReal) x.1).comap
      ((↑) : Y → OnePoint Y)
  have hs (n : ℕ) : @Measurable
      (vagueAliveMassBounded (Y := Y) (n : NNReal)) (FiniteMeasure Y)
      (borel (vagueAliveMassBounded (Y := Y) (n : NNReal))) inferInstance (s n) := by
    have hc : Continuous (fun x : vagueAliveMassBounded (Y := Y) (n : NNReal) =>
        massFilledVagueMeasure (n : NNReal) x.1) :=
      continuous_subtype_val.comp
        (continuous_massFilledVagueMeasureOn (Y := Y) (n : NNReal))
    have hm := hc.borel_measurable
    rw [← BorelSpace.measurable_eq (α := FiniteMeasure (OnePoint Y))] at hm
    simpa only [s, Function.comp_def] using measurable_comap_onePoint_coe.comp hm
  have heq (n : ℕ) : s n = fun x => vagueClassToFiniteMeasure x.1 := by
    funext x
    exact comap_massFilledVagueMeasure (n : NNReal) x.1
  have hbox (n : ℕ) : @MeasurableSet (VagueClass Y) (borel (VagueClass Y))
      (vagueAliveMassBounded (Y := Y) (n : NNReal)) :=
    borelMeasurableSet_of_isClosed (isClosed_vagueAliveMassBounded (Y := Y) (n : NNReal))
  have hpre : vagueClassToFiniteMeasure ⁻¹' S =
      ⋃ n : ℕ, Subtype.val '' (s n ⁻¹' S) := by
    ext x
    constructor
    · intro hx
      obtain ⟨n, hn⟩ := exists_nat_ge (vagueAliveMass x)
      let y : vagueAliveMassBounded (Y := Y) (n : NNReal) := ⟨x, hn⟩
      have hy : y ∈ s n ⁻¹' S := by rw [heq n]; exact hx
      exact Set.mem_iUnion.mpr ⟨n, y, hy, rfl⟩
    · intro hx
      obtain ⟨n, y, hy, rfl⟩ := Set.mem_iUnion.mp hx
      rw [heq n] at hy
      exact hy
  rw [hpre]
  apply MeasurableSet.iUnion
  intro n
  apply MeasurableSet.subtype_image (hbox n)
  have hs' := hs n hS
  have heq : @borel (vagueAliveMassBounded (Y := Y) (n : NNReal))
      (TopologicalSpace.induced Subtype.val inferInstance) =
      @MeasurableSpace.comap (vagueAliveMassBounded (Y := Y) (n : NNReal))
        (VagueClass Y) Subtype.val (borel (VagueClass Y)) := by
    exact borel_comap
  rw [heq] at hs'
  exact hs'

lemma image_vagueClassToFiniteMeasure (S : Set (VagueClass Y)) :
    vagueClassToFiniteMeasure '' S = finiteMeasureToVagueClass ⁻¹' S := by
  ext μ
  constructor
  · rintro ⟨x, hx, rfl⟩
    change finiteMeasureToVagueClass (vagueClassToFiniteMeasure x) ∈ S
    rwa [finiteMeasureToVagueClass_toFiniteMeasure]
  · intro hμ
    exact ⟨finiteMeasureToVagueClass μ, hμ,
      vagueClassToFiniteMeasure_toVagueClass μ⟩

/-- The quotient Giry algebra is exactly the Borel algebra of the original
vague topology. -/
theorem borelSpace_vagueClass : BorelSpace (VagueClass Y) := by
  letI : OpensMeasurableSpace (VagueClass Y) := opensMeasurableSpace_vagueClass
  constructor
  apply le_antisymm ?_ OpensMeasurableSpace.borel_le
  intro S hS
  have hT : MeasurableSet (vagueClassToFiniteMeasure '' S) := by
    rw [image_vagueClassToFiniteMeasure]
    exact measurable_finiteMeasureToVagueClass hS
  have hpre := borel_measurable_vagueClassToFiniteMeasure (Y := Y) hT
  rwa [Set.preimage_image_eq _
    (Function.LeftInverse.injective finiteMeasureToVagueClass_toFiniteMeasure)] at hpre

end OneCoordinate

section AllCoordinates

variable {X : Type*} [TopologicalSpace X] (U : ℕ → Set X)
variable [∀ k, MeasurableSpace (U k)] [∀ k, BorelSpace (U k)]
  [∀ k, T2Space (U k)] [∀ k, LocallyCompactSpace (U k)]
  [∀ k, SecondCountableTopology (U k)]
  [∀ k, HasOuterApproxClosed (OnePoint (U k))]

/-- Countable products of the vague coordinates have their product Giry
algebra equal to the Borel algebra. -/
theorem borelSpace_vagueCoordinates : BorelSpace (VagueCoordinates U) := by
  letI (k : ℕ) : BorelSpace (VagueClass (U k)) := borelSpace_vagueClass
  exact Phase84Host.borelSpace_pi_of_countable_network
    (fun k => vagueClassNetwork (Y := U k))
    (fun k => countable_vagueClassNetwork)
    (fun k => isNetwork_vagueClassNetwork)
    (fun k => measurable_vagueClassNetwork)

end AllCoordinates
end Berw.Phase85

#print axioms Berw.Phase85.secondCountableTopology_finiteMeasure
#print axioms Berw.Phase85.secondCountableTopology_vagueAliveMassBounded
#print axioms Berw.Phase85.measurable_massFilledVagueMeasure
#print axioms Berw.Phase85.vagueClassNetwork
#print axioms Berw.Phase85.t2Space_vagueClass
#print axioms Berw.Phase85.isCompact_vagueAliveMassBounded
#print axioms Berw.Phase85.countable_vagueClassNetwork
#print axioms Berw.Phase85.isNetwork_vagueClassNetwork
#print axioms Berw.Phase85.measurable_vagueClassNetwork
#print axioms Berw.Phase85.opensMeasurableSpace_vagueClass
#print axioms Berw.Phase85.isClosed_vagueAliveMassBounded
#print axioms Berw.Phase85.comap_massFilledVagueMeasure
#print axioms Berw.Phase85.borel_measurable_vagueClassToFiniteMeasure
#print axioms Berw.Phase85.borelSpace_vagueClass
#print axioms Berw.Phase85.borelSpace_vagueCoordinates
