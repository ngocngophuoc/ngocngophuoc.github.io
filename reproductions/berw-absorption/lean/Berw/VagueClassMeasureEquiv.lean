import Berw.TheoremCVagueTightness
import Mathlib.MeasureTheory.Measure.FiniteMeasureExt

/-!
# The cemetery quotient as finite measures on the uncompactified space

This file identifies the *measurable* structures exactly.  It does not assert
that the quotient vague topology is the weak topology on `FiniteMeasure Y`.
-/

namespace Berw

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology OnePoint

set_option autoImplicit false
set_option maxHeartbeats 400000

section OneCoordinate

variable {Y : Type*} [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y]

/-- The canonical cemetery-free representative, viewed as a finite measure on
`Y` by pulling back along the open embedding into its one-point
compactification. -/
noncomputable def vagueClassToFiniteMeasure (x : VagueClass Y) : FiniteMeasure Y :=
  Quotient.lift (fun μ : FiniteMeasure (OnePoint Y) =>
      μ.comap ((↑) : Y → OnePoint Y)) (by
    intro μ ν h
    apply FiniteMeasure.toMeasure_injective
    apply Measure.ext
    intro s hs
    have he : MeasurableEmbedding ((↑) : Y → OnePoint Y) :=
      OnePoint.isOpenEmbedding_coe.measurableEmbedding
    have h' := congrArg (Measure.comap ((↑) : Y → OnePoint Y)) h
    simpa only [FiniteMeasure.toMeasure_comap, he.comap_restrict,
      Set.preimage_range, Measure.restrict_univ] using
        congrArg (fun ρ : Measure Y => ρ s) h') x

@[simp] lemma vagueClassToFiniteMeasure_mk (μ : FiniteMeasure (OnePoint Y)) :
    vagueClassToFiniteMeasure (Quotient.mk'' μ : VagueClass Y) =
      μ.comap ((↑) : Y → OnePoint Y) := rfl

/-- A finite measure on `Y`, pushed into the compactification and then
regarded modulo the cemetery. -/
noncomputable def finiteMeasureToVagueClass (μ : FiniteMeasure Y) : VagueClass Y :=
  Quotient.mk'' (μ.map ((↑) : Y → OnePoint Y))

@[simp] lemma vagueClassToFiniteMeasure_toVagueClass (μ : FiniteMeasure Y) :
    vagueClassToFiniteMeasure (finiteMeasureToVagueClass μ) = μ := by
  apply FiniteMeasure.toMeasure_injective
  exact OnePoint.isOpenEmbedding_coe.measurableEmbedding.comap_map (μ : Measure Y)

@[simp] lemma finiteMeasureToVagueClass_toFiniteMeasure (x : VagueClass Y) :
    finiteMeasureToVagueClass (vagueClassToFiniteMeasure x) = x := by
  induction x using Quotient.inductionOn with
  | _ μ =>
      apply Quotient.sound
      change ((vagueClassToFiniteMeasure (Quotient.mk'' μ : VagueClass Y)).map
        ((↑) : Y → OnePoint Y) : Measure (OnePoint Y)).restrict
          (Set.range ((↑) : Y → OnePoint Y)) =
        (μ : Measure (OnePoint Y)).restrict (Set.range ((↑) : Y → OnePoint Y))
      rw [vagueClassToFiniteMeasure_mk, FiniteMeasure.toMeasure_map,
        FiniteMeasure.toMeasure_comap,
        OnePoint.isOpenEmbedding_coe.measurableEmbedding.map_comap]
      exact Measure.restrict_restrict_of_subset Set.Subset.rfl

/-- The exact equivalence between cemetery classes and their cemetery-free
finite-measure representatives. -/
noncomputable def vagueClassEquivFiniteMeasure : VagueClass Y ≃ FiniteMeasure Y where
  toFun := vagueClassToFiniteMeasure
  invFun := finiteMeasureToVagueClass
  left_inv := finiteMeasureToVagueClass_toFiniteMeasure
  right_inv := vagueClassToFiniteMeasure_toVagueClass

lemma measurable_comap_onePoint_coe_measure :
    Measurable (fun μ : Measure (OnePoint Y) =>
      μ.comap ((↑) : Y → OnePoint Y)) := by
  apply Measure.measurable_of_measurable_coe
  intro s hs
  have he : MeasurableEmbedding ((↑) : Y → OnePoint Y) :=
    OnePoint.isOpenEmbedding_coe.measurableEmbedding
  simpa only [he.comap_apply] using
    Measure.measurable_coe (he.measurableSet_image' hs)

lemma measurable_comap_onePoint_coe :
    Measurable (fun μ : FiniteMeasure (OnePoint Y) =>
      μ.comap ((↑) : Y → OnePoint Y)) := by
  apply Measurable.subtype_mk
  exact measurable_comap_onePoint_coe_measure.comp measurable_subtype_coe

lemma measurable_vagueClassToFiniteMeasure :
    Measurable (vagueClassToFiniteMeasure : VagueClass Y → FiniteMeasure Y) := by
  exact measurable_comap_onePoint_coe

lemma measurable_finiteMeasureToVagueClass :
    Measurable (finiteMeasureToVagueClass : FiniteMeasure Y → VagueClass Y) := by
  apply measurable_quotient_mk''.comp
  apply Measurable.subtype_mk
  exact (Measure.measurable_map _ OnePoint.isOpenEmbedding_coe.continuous.measurable).comp
    measurable_subtype_coe

/-- The inherited quotient Giry algebra on one vague coordinate is precisely
the finite-measure Giry algebra on the uncompactified coordinate space. -/
noncomputable def vagueClassMeasurableEquivFiniteMeasure :
    VagueClass Y ≃ᵐ FiniteMeasure Y where
  toEquiv := vagueClassEquivFiniteMeasure
  measurable_toFun := measurable_vagueClassToFiniteMeasure
  measurable_invFun := measurable_finiteMeasureToVagueClass

@[simp] lemma vagueClassMeasurableEquivFiniteMeasure_apply (x : VagueClass Y) :
    vagueClassMeasurableEquivFiniteMeasure x = vagueClassToFiniteMeasure x := rfl

@[simp] lemma vagueClassMeasurableEquivFiniteMeasure_symm_apply (μ : FiniteMeasure Y) :
    vagueClassMeasurableEquivFiniteMeasure.symm μ = finiteMeasureToVagueClass μ := rfl

/-- The canonical representative lives on the cemetery-free range: pushing it
back into the compactification is exactly the original measure restricted to
that range. -/
lemma map_vagueClassToFiniteMeasure_mk (μ : FiniteMeasure (OnePoint Y)) :
    ((vagueClassToFiniteMeasure (Quotient.mk'' μ : VagueClass Y)).map
      ((↑) : Y → OnePoint Y) : Measure (OnePoint Y)) =
      (μ : Measure (OnePoint Y)).restrict (Set.range ((↑) : Y → OnePoint Y)) := by
  rw [vagueClassToFiniteMeasure_mk, FiniteMeasure.toMeasure_map,
    FiniteMeasure.toMeasure_comap,
    OnePoint.isOpenEmbedding_coe.measurableEmbedding.map_comap]

end OneCoordinate

section AllCoordinates

variable {X : Type*} [TopologicalSpace X]
variable (U : ℕ → Set X)
variable [∀ k, MeasurableSpace (U k)] [∀ k, BorelSpace (U k)]

/-- Coordinatewise form of the measurable representative identification. -/
noncomputable def vagueCoordinatesMeasurableEquiv :
    VagueCoordinates U ≃ᵐ (∀ k, FiniteMeasure (U k)) :=
  MeasurableEquiv.piCongrRight (fun _ => vagueClassMeasurableEquivFiniteMeasure)

end AllCoordinates

#print axioms Berw.vagueClassToFiniteMeasure
#print axioms Berw.finiteMeasureToVagueClass
#print axioms Berw.vagueClassEquivFiniteMeasure
#print axioms Berw.measurable_vagueClassToFiniteMeasure
#print axioms Berw.measurable_finiteMeasureToVagueClass
#print axioms Berw.vagueClassMeasurableEquivFiniteMeasure
#print axioms Berw.vagueCoordinatesMeasurableEquiv

end Berw
