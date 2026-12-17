import Berw.VagueClassMeasureEquiv

/-!
# Continuous total-mass sections over vague mass boxes

On alive-mass at most `N`, a cemetery class has a canonical representative of
total mass `N`, obtained by filling the cemetery.  The quotient map is its
continuous left inverse.  Consequently the section is a topological embedding.
-/

namespace Berw

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology OnePoint BoundedContinuousFunction

set_option autoImplicit false
set_option maxHeartbeats 800000

section OneCoordinate

variable {Y : Type*} [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y]

/-- Unit mass at the cemetery, as a finite measure. -/
noncomputable def cemeteryDirac : FiniteMeasure (OnePoint Y) :=
  ⟨Measure.dirac OnePoint.infty, inferInstance⟩

@[simp] lemma cemeteryDirac_toMeasure :
    ((cemeteryDirac : FiniteMeasure (OnePoint Y)) : Measure (OnePoint Y)) =
      Measure.dirac OnePoint.infty := rfl

/-- Fill a cemetery-free representative to prescribed total mass `N` (with
truncated subtraction if its alive mass is larger than `N`). -/
noncomputable def massFilledVagueMeasure (N : NNReal) (x : VagueClass Y) :
    FiniteMeasure (OnePoint Y) :=
  (vagueClassToFiniteMeasure x).map ((↑) : Y → OnePoint Y) +
    (N - vagueAliveMass x) • (cemeteryDirac : FiniteMeasure (OnePoint Y))

@[simp] lemma mass_vagueClassToFiniteMeasure (x : VagueClass Y) :
    (vagueClassToFiniteMeasure x).mass = vagueAliveMass x := by
  induction x using Quotient.inductionOn with
  | _ μ =>
      have he : MeasurableEmbedding ((↑) : Y → OnePoint Y) :=
        OnePoint.isOpenEmbedding_coe.measurableEmbedding
      change ((Measure.comap ((↑) : Y → OnePoint Y) (μ : Measure (OnePoint Y)))
        Set.univ).toNNReal = _
      rw [he.comap_apply, Set.image_univ]
      rfl

lemma restrict_cemeteryDirac :
    ((cemeteryDirac : FiniteMeasure (OnePoint Y)) : Measure (OnePoint Y)).restrict
      (Set.range ((↑) : Y → OnePoint Y)) = 0 := by
  apply Measure.ext
  intro s hs
  rw [Measure.restrict_apply hs]
  rw [cemeteryDirac_toMeasure, Measure.dirac_apply' _
    (hs.inter OnePoint.isOpen_range_coe.measurableSet)]
  simp [OnePoint.infty_notMem_range_coe]

/-- Adding mass at the cemetery does not change a vague class. -/
lemma quotient_add_cemeteryDirac (μ : FiniteMeasure (OnePoint Y)) (c : NNReal) :
    (Quotient.mk'' (μ + c • (cemeteryDirac : FiniteMeasure (OnePoint Y))) :
      VagueClass Y) = Quotient.mk'' μ := by
  apply Quotient.sound
  change ((μ + c • (cemeteryDirac : FiniteMeasure (OnePoint Y)) :
    FiniteMeasure (OnePoint Y)) : Measure (OnePoint Y)).restrict
      (Set.range ((↑) : Y → OnePoint Y)) = _
  rw [FiniteMeasure.toMeasure_add, FiniteMeasure.toMeasure_smul,
    Measure.restrict_add, Measure.restrict_smul, restrict_cemeteryDirac]
  simp

@[simp] lemma quotient_massFilledVagueMeasure (N : NNReal) (x : VagueClass Y) :
    (Quotient.mk'' (massFilledVagueMeasure N x) : VagueClass Y) = x := by
  rw [massFilledVagueMeasure, quotient_add_cemeteryDirac]
  exact finiteMeasureToVagueClass_toFiniteMeasure x

/-- The integral of a cemetery-zero test is the same against the canonical
representative and its pushforward into the compactification. -/
lemma integral_map_toFinite_cemeteryZero (x : VagueClass Y)
    (g : OnePoint Y →ᵇ ℝ) (hg : g OnePoint.infty = 0) :
    (∫ z, g z ∂((vagueClassToFiniteMeasure x).map
      ((↑) : Y → OnePoint Y) : Measure (OnePoint Y))) = vagueIntegral g hg x := by
  induction x using Quotient.inductionOn with
  | _ μ =>
      rw [vagueIntegral_mk]
      rw [FiniteMeasure.toMeasure_map, vagueClassToFiniteMeasure_mk,
        FiniteMeasure.toMeasure_comap,
        OnePoint.isOpenEmbedding_coe.measurableEmbedding.map_comap]
      exact (integral_eq_restrict_range_of_test_infty_eq_zero _ g hg).symm

/-- Decompose an arbitrary compactified test into a cemetery-zero part and its
cemetery value. -/
lemma integral_map_toFinite (x : VagueClass Y) (g : OnePoint Y →ᵇ ℝ) :
    (∫ z, g z ∂((vagueClassToFiniteMeasure x).map
      ((↑) : Y → OnePoint Y) : Measure (OnePoint Y))) =
      vagueIntegral (g - BoundedContinuousFunction.const _ (g OnePoint.infty))
        (by simp) x + (vagueAliveMass x : ℝ) * g OnePoint.infty := by
  let g₀ : OnePoint Y →ᵇ ℝ :=
    g - BoundedContinuousFunction.const _ (g OnePoint.infty)
  have hg₀ : g₀ OnePoint.infty = 0 := by simp [g₀]
  have hdecomp : g = g₀ + BoundedContinuousFunction.const _ (g OnePoint.infty) := by
    ext z
    simp [g₀]
  let ρ := (vagueClassToFiniteMeasure x).map ((↑) : Y → OnePoint Y)
  have hmass : ρ.mass = vagueAliveMass x := by
    change ((ρ : Measure (OnePoint Y)) Set.univ).toNNReal = _
    dsimp [ρ]
    rw [Measure.map_apply OnePoint.isOpenEmbedding_coe.continuous.measurable
      MeasurableSet.univ]
    simp only [Set.preimage_univ]
    change (vagueClassToFiniteMeasure x).mass = vagueAliveMass x
    exact mass_vagueClassToFiniteMeasure x
  change (∫ z, g z ∂(ρ : Measure (OnePoint Y))) = _
  conv_lhs => rw [hdecomp]
  simp only [BoundedContinuousFunction.add_apply, BoundedContinuousFunction.const_apply]
  rw [integral_add (BoundedContinuousFunction.integrable _ _)
    (integrable_const _)]
  rw [show (∫ z, g₀ z ∂(ρ : Measure (OnePoint Y))) = vagueIntegral g₀ hg₀ x by
    dsimp [ρ]
    exact integral_map_toFinite_cemeteryZero x g₀ hg₀]
  rw [integral_const]
  have hmassR : (ρ.mass : ℝ) = (vagueAliveMass x : ℝ) :=
    congrArg ((↑) : NNReal → ℝ) hmass
  have hreal : (ρ : Measure (OnePoint Y)).real Set.univ = (vagueAliveMass x : ℝ) := by
    rw [FiniteMeasure.measureReal_eq_coe_coeFn]
    exact hmassR
  rw [hreal]
  change vagueIntegral g₀ hg₀ x + _ = vagueIntegral
    (g - BoundedContinuousFunction.const _ (g OnePoint.infty)) (by simp) x + _
  simp only [smul_eq_mul]
  congr 2

/-- Remove the cemetery value from a compactified bounded continuous test. -/
def cemeteryZeroPart (g : OnePoint Y →ᵇ ℝ) : OnePoint Y →ᵇ ℝ :=
  g - BoundedContinuousFunction.const _ (g OnePoint.infty)

@[simp] lemma cemeteryZeroPart_infty (g : OnePoint Y →ᵇ ℝ) :
    cemeteryZeroPart g OnePoint.infty = 0 := by simp [cemeteryZeroPart]

/-- On the alive-mass `≤ N` box, integration against the cemetery-filled
representative is continuous in the vague class by an explicit formula. -/
lemma integral_massFilledVagueMeasure_of_aliveMass_le {N : NNReal} {x : VagueClass Y}
    (hx : vagueAliveMass x ≤ N) (g : OnePoint Y →ᵇ ℝ) :
    (∫ z, g z ∂(massFilledVagueMeasure N x : Measure (OnePoint Y))) =
      vagueIntegral (cemeteryZeroPart g) (cemeteryZeroPart_infty g) x +
        (N : ℝ) * g OnePoint.infty := by
  have hbase := integral_map_toFinite x g
  change (∫ z, g z ∂((vagueClassToFiniteMeasure x).map
    ((↑) : Y → OnePoint Y) : Measure (OnePoint Y))) =
      vagueIntegral (cemeteryZeroPart g) (cemeteryZeroPart_infty g) x +
        (vagueAliveMass x : ℝ) * g OnePoint.infty at hbase
  rw [massFilledVagueMeasure, FiniteMeasure.toMeasure_add,
    FiniteMeasure.toMeasure_smul]
  rw [integral_add_measure (BoundedContinuousFunction.integrable _ _)
    (BoundedContinuousFunction.integrable _ _)]
  rw [integral_smul_nnreal_measure]
  have hdirac : (∫ z, g z ∂((cemeteryDirac : FiniteMeasure (OnePoint Y)) :
      Measure (OnePoint Y))) = g OnePoint.infty := by
    rw [cemeteryDirac_toMeasure]
    exact integral_dirac' g OnePoint.infty g.continuous.stronglyMeasurable
  rw [hdirac, hbase]
  simp only [NNReal.smul_def]
  rw [NNReal.coe_sub hx]
  ring

/-- Alive-mass bound defining one of the standard compact coordinate boxes. -/
def vagueAliveMassBounded (N : NNReal) : Set (VagueClass Y) :=
  {x | vagueAliveMass x ≤ N}

/-- The filled representative has exactly mass `N` on its defining box. -/
lemma mass_massFilledVagueMeasure_of_aliveMass_le {N : NNReal} {x : VagueClass Y}
    (hx : vagueAliveMass x ≤ N) :
    (massFilledVagueMeasure N x).mass = N := by
  have h := integral_massFilledVagueMeasure_of_aliveMass_le hx
    (BoundedContinuousFunction.const (OnePoint Y) 1)
  have hreal : ((massFilledVagueMeasure N x).mass : ℝ) = (N : ℝ) := by
    calc
      ((massFilledVagueMeasure N x).mass : ℝ) =
          (massFilledVagueMeasure N x : Measure (OnePoint Y)).real Set.univ := by
            rw [FiniteMeasure.measureReal_eq_coe_coeFn]
            rfl
      _ = ∫ z, (1 : ℝ) ∂(massFilledVagueMeasure N x : Measure (OnePoint Y)) := by
            rw [integral_const]
            simp only [smul_eq_mul, mul_one]
      _ = (N : ℝ) := by
            have hv : vagueIntegral
                (cemeteryZeroPart (BoundedContinuousFunction.const (OnePoint Y) 1))
                (cemeteryZeroPart_infty _) x = 0 := by
              induction x using Quotient.inductionOn with
              | _ μ => simp [vagueIntegral, cemeteryZeroPart]
            simpa only [hv, zero_add, BoundedContinuousFunction.const_apply, mul_one] using h
  exact NNReal.coe_injective hreal

/-- The cemetery-filled representative as a point of the total-mass-`N`
subtype, defined on the alive-mass box. -/
noncomputable def massFilledVagueMeasureOn (N : NNReal)
    (x : vagueAliveMassBounded (Y := Y) N) :
    {μ : FiniteMeasure (OnePoint Y) // μ.mass = N} :=
  ⟨massFilledVagueMeasure N x.1, mass_massFilledVagueMeasure_of_aliveMass_le x.2⟩

/-- The quotient representative on the total-mass-`N` subtype lands in the
alive-mass box. -/
noncomputable def quotientOnMass (N : NNReal)
    (μ : {μ : FiniteMeasure (OnePoint Y) // μ.mass = N}) :
    vagueAliveMassBounded (Y := Y) N := by
  refine ⟨Quotient.mk'' μ.1, ?_⟩
  change (μ.1 (Set.range ((↑) : Y → OnePoint Y)) : ℝ≥0) ≤ N
  exact (μ.1.apply_le_mass _).trans_eq μ.2

lemma continuous_quotientOnMass (N : NNReal) : Continuous (quotientOnMass (Y := Y) N) := by
  apply Continuous.subtype_mk
  exact continuous_quotient_mk'.comp continuous_subtype_val

@[simp] lemma quotientOnMass_massFilledVagueMeasureOn (N : NNReal)
    (x : vagueAliveMassBounded (Y := Y) N) :
    quotientOnMass N (massFilledVagueMeasureOn N x) = x := by
  apply Subtype.ext
  exact quotient_massFilledVagueMeasure N x.1

lemma continuous_massFilledVagueMeasureOn (N : NNReal) :
    Continuous (massFilledVagueMeasureOn (Y := Y) N) := by
  apply Continuous.subtype_mk
  rw [FiniteMeasure.continuous_iff_forall_continuous_integral]
  intro g
  have hcont : Continuous (fun x : vagueAliveMassBounded (Y := Y) N =>
      vagueIntegral (cemeteryZeroPart g) (cemeteryZeroPart_infty g) x.1 +
        (N : ℝ) * g OnePoint.infty) :=
    ((continuous_vagueIntegral (cemeteryZeroPart g)
      (cemeteryZeroPart_infty g)).comp continuous_subtype_val).add continuous_const
  apply hcont.congr
  intro x
  exact (integral_massFilledVagueMeasure_of_aliveMass_le x.2 g).symm

/-- The total-mass section identifies each alive-mass box topologically with a
subset of the ordinary weak finite-measure space. -/
lemma isEmbedding_massFilledVagueMeasureOn (N : NNReal) :
    Topology.IsEmbedding (massFilledVagueMeasureOn (Y := Y) N) :=
  Function.LeftInverse.isEmbedding (quotientOnMass_massFilledVagueMeasureOn N)
    (continuous_quotientOnMass N) (continuous_massFilledVagueMeasureOn N)

#print axioms Berw.massFilledVagueMeasure
#print axioms Berw.integral_massFilledVagueMeasure_of_aliveMass_le
#print axioms Berw.mass_massFilledVagueMeasure_of_aliveMass_le
#print axioms Berw.quotientOnMass
#print axioms Berw.massFilledVagueMeasureOn
#print axioms Berw.continuous_massFilledVagueMeasureOn
#print axioms Berw.isEmbedding_massFilledVagueMeasureOn

end OneCoordinate
end Berw
