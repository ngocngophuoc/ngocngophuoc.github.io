import Berw.TheoremCGlobalVague

/-!
# Finite additive families of cemetery-free vague tests

This is a supporting component for the actual weak-convergence theorem, not a
weak-convergence theorem itself.  A test index is a list, so concatenation gives
literal additive closure without identifying different product coordinates.
For an honest finite configuration, the whole list is reduced to one raw test.
-/

namespace Berw

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators BoundedContinuousFunction Topology ENNReal NNReal OnePoint

set_option autoImplicit false

/-- A nonnegative continuous cemetery-free test in one projective coordinate. -/
structure VagueCoordinateTest {X : Type*} [TopologicalSpace X]
    (U : ℕ → Set X) where
  cutoff : ℕ
  test : OnePoint (U cutoff) →ᵇ ℝ
  test_infty : test OnePoint.infty = 0
  nonneg : ∀ z, 0 ≤ test z

namespace VagueCoordinateTest

variable {X : Type*} [TopologicalSpace X] {U : ℕ → Set X}

/-- Real evaluation of a finite formal sum of coordinate tests. -/
noncomputable def eval (t : VagueCoordinateTest U)
    (v : VagueCoordinates U) : ℝ :=
  vagueIntegral t.test t.test_infty (v t.cutoff)

/-- A list of coordinate tests, the additive index used for Laplace tests. -/
abbrev Family (U : ℕ → Set X) := List (VagueCoordinateTest U)

/-- Evaluation of the formal finite sum. -/
noncomputable def evalFamily (L : Family U) (v : VagueCoordinates U) : ℝ :=
  (L.map fun t => eval t v).sum

@[simp] lemma evalFamily_nil (v : VagueCoordinates U) :
    evalFamily ([] : Family U) v = 0 := rfl

@[simp] lemma evalFamily_cons (t : VagueCoordinateTest U) (L : Family U)
    (v : VagueCoordinates U) :
    evalFamily (t :: L) v = eval t v + evalFamily L v := rfl

lemma continuous_eval (t : VagueCoordinateTest U) : Continuous (eval t) :=
  (continuous_vagueIntegral t.test t.test_infty).comp (continuous_apply t.cutoff)

lemma measurable_eval [MeasurableSpace X] [BorelSpace X]
    (t : VagueCoordinateTest U) : Measurable (eval t) :=
  (measurable_vagueIntegral t.test t.test_infty).comp (measurable_pi_apply t.cutoff)

lemma eval_nonneg (t : VagueCoordinateTest U) (v : VagueCoordinates U) :
    0 ≤ eval t v := by
  unfold eval vagueIntegral
  induction v t.cutoff using Quotient.inductionOn with
  | _ μ => exact integral_nonneg (fun z => t.nonneg z)

lemma continuous_evalFamily (L : Family U) : Continuous (evalFamily L) := by
  induction L with
  | nil =>
      change Continuous (fun _ : VagueCoordinates U => (0 : ℝ))
      exact continuous_const
  | cons t L ih =>
      change Continuous (fun v => eval t v + evalFamily L v)
      exact (continuous_eval t).add ih

lemma measurable_evalFamily [MeasurableSpace X] [BorelSpace X]
    (L : Family U) : Measurable (evalFamily L) := by
  induction L with
  | nil =>
      change Measurable (fun _ : VagueCoordinates U => (0 : ℝ))
      exact measurable_const
  | cons t L ih =>
      change Measurable (fun v => eval t v + evalFamily L v)
      exact (measurable_eval t).add ih

lemma evalFamily_nonneg (L : Family U) (v : VagueCoordinates U) :
    0 ≤ evalFamily L v := by
  induction L with
  | nil => simp
  | cons t L ih => simp only [evalFamily_cons]; exact add_nonneg (eval_nonneg t v) ih

/-- Concatenation is exact additive closure; no coherence between different
coordinates is used. -/
lemma evalFamily_append (L M : Family U) :
    evalFamily (L ++ M) = evalFamily L + evalFamily M := by
  funext v
  simp only [evalFamily, List.map_append, List.sum_append, Pi.add_apply]

lemma evalFamily_add (L M : Family U) :
    ∃ N : Family U, evalFamily N = evalFamily L + evalFamily M :=
  ⟨L ++ M, evalFamily_append L M⟩

end VagueCoordinateTest

/-- Real-valued bounded continuous function associated to an `ℝ≥0`-valued one. -/
noncomputable def nnrealBCFToReal {Y : Type*} [TopologicalSpace Y]
    (f : Y →ᵇ ℝ≥0) : Y →ᵇ ℝ :=
  ⟨⟨fun x => (f x : ℝ), NNReal.continuous_coe.comp f.continuous⟩, f.map_bounded'⟩

@[simp] lemma nnrealBCFToReal_apply {Y : Type*} [TopologicalSpace Y]
    (f : Y →ᵇ ℝ≥0) (x : Y) : nnrealBCFToReal f x = (f x : ℝ) := rfl

section VagueSeparation

variable {Y : Type*} [TopologicalSpace Y] [HasOuterApproxClosed (OnePoint Y)]

/-- On a space with outer continuous approximation of closed indicators,
cemetery-free tests determine the restriction away from the cemetery. -/
theorem finiteMeasure_restrict_range_eq_of_cemeteryFree_integral_eq
    (μ ν : FiniteMeasure (OnePoint Y))
    (h : ∀ (g : OnePoint Y →ᵇ ℝ), g OnePoint.infty = 0 → (∀ z, 0 ≤ g z) →
      (∫ z, g z ∂(μ : Measure _)) = ∫ z, g z ∂(ν : Measure _)) :
    (μ : Measure (OnePoint Y)).restrict (Set.range ((↑) : Y → OnePoint Y)) =
      (ν : Measure (OnePoint Y)).restrict (Set.range ((↑) : Y → OnePoint Y)) := by
  let R : Set (OnePoint Y) := Set.range ((↑) : Y → OnePoint Y)
  let hinf : IsClosed ({OnePoint.infty} : Set (OnePoint Y)) := OnePoint.isClosed_infty
  have hReal : ∀ q : OnePoint Y →ᵇ ℝ≥0,
      (∫ z, (q z : ℝ) ∂(μ : Measure _).restrict R) =
        ∫ z, (q z : ℝ) ∂(ν : Measure _).restrict R := by
    intro q
    let F : OnePoint Y →ᵇ ℝ := nnrealBCFToReal q
    let A : ℕ → (OnePoint Y →ᵇ ℝ) := fun n => nnrealBCFToReal (hinf.apprSeq n)
    let g : ℕ → (OnePoint Y →ᵇ ℝ) := fun n => F * (1 - A n)
    have hA0 (n : ℕ) (x : OnePoint Y) : 0 ≤ A n x := by
      exact NNReal.coe_nonneg _
    have hA1 (n : ℕ) (x : OnePoint Y) : A n x ≤ 1 := by
      exact_mod_cast HasOuterApproxClosed.apprSeq_apply_le_one hinf n x
    have hF0 (x : OnePoint Y) : 0 ≤ F x := NNReal.coe_nonneg _
    have hg0 (n : ℕ) (x : OnePoint Y) : 0 ≤ g n x := by
      exact mul_nonneg (hF0 x) (sub_nonneg.mpr (hA1 n x))
    have hginf (n : ℕ) : g n OnePoint.infty = 0 := by
      have hAi : A n OnePoint.infty = 1 := by
        change ((hinf.apprSeq n OnePoint.infty : ℝ≥0) : ℝ) = 1
        rw [HasOuterApproxClosed.apprSeq_apply_eq_one hinf n (Set.mem_singleton _)]
        rfl
      simp [g, hAi]
    have hA_tendsto (x : OnePoint Y) :
        Tendsto (fun n => A n x) atTop
          (𝓝 (({OnePoint.infty} : Set (OnePoint Y)).indicator (fun _ => (1 : ℝ)) x)) := by
      have hx := (tendsto_pi_nhds.1 (HasOuterApproxClosed.tendsto_apprSeq hinf)) x
      have hx' := NNReal.tendsto_coe.2 hx
      have heq : (((({OnePoint.infty} : Set (OnePoint Y)).indicator
          (fun _ => (1 : ℝ≥0)) x : ℝ≥0) : ℝ)) =
          ({OnePoint.infty} : Set (OnePoint Y)).indicator (fun _ => (1 : ℝ)) x := by
        by_cases hi : x = OnePoint.infty
        · subst x
          simp
        · simp [Set.indicator_of_notMem hi]
      change Tendsto (fun n => ((hinf.apprSeq n x : ℝ≥0) : ℝ)) atTop _
      rw [← heq]
      exact hx'
    have hg_tendsto (x : OnePoint Y) :
        Tendsto (fun n => g n x) atTop (𝓝 (R.indicator F x)) := by
      have ht := Tendsto.const_mul (F x) (Tendsto.const_sub (1 : ℝ) (hA_tendsto x))
      change Tendsto (fun n => F x * (1 - A n x)) atTop (𝓝 (R.indicator F x))
      convert ht using 1
      by_cases hx : x = OnePoint.infty
      · subst x
        simp [R]
      · obtain ⟨y, rfl⟩ := OnePoint.ne_infty_iff_exists.mp hx
        simp [R]
    have hnorm (n : ℕ) (x : OnePoint Y) : ‖g n x‖ ≤ ‖F‖ := by
      have hfactor : ‖1 - A n x‖ ≤ 1 := by
        rw [Real.norm_of_nonneg (sub_nonneg.mpr (hA1 n x))]
        linarith [hA0 n x]
      calc
        ‖g n x‖ = ‖F x‖ * ‖1 - A n x‖ := norm_mul _ _
        _ ≤ ‖F‖ * 1 := mul_le_mul (F.norm_coe_le_norm x) hfactor
          (norm_nonneg _) (norm_nonneg _)
        _ = ‖F‖ := mul_one _
    have hlim (ρ : FiniteMeasure (OnePoint Y)) :
        Tendsto (fun n => ∫ z, g n z ∂(ρ : Measure _)) atTop
          (𝓝 (∫ z, F z ∂(ρ : Measure _).restrict R)) := by
      have hdom := tendsto_integral_filter_of_norm_le_const
        (μ := (ρ : Measure (OnePoint Y))) (F := fun n => g n) (f := R.indicator F)
        (Filter.Eventually.of_forall fun n => (g n).continuous.aestronglyMeasurable)
        ⟨‖F‖, Filter.Eventually.of_forall fun n =>
          Filter.Eventually.of_forall fun x => hnorm n x⟩
        (Filter.Eventually.of_forall hg_tendsto)
      rw [← integral_indicator
        (show MeasurableSet R from OnePoint.isOpen_range_coe.measurableSet)]
      exact hdom
    have hseq : (fun n => ∫ z, g n z ∂(μ : Measure _)) =
        (fun n => ∫ z, g n z ∂(ν : Measure _)) := by
      funext n
      exact h (g n) (hginf n) (hg0 n)
    have hμlim := hlim μ
    have hνlim := hlim ν
    rw [hseq] at hμlim
    exact tendsto_nhds_unique hμlim hνlim
  have hfinite : aliveFiniteMeasure μ = aliveFiniteMeasure ν := by
    apply FiniteMeasure.ext_of_forall_lintegral_eq
    intro q
    apply (ENNReal.toReal_eq_toReal_iff'
      (BoundedContinuousFunction.lintegral_lt_top_of_nnreal
        (aliveFiniteMeasure μ : Measure _) q).ne
      (BoundedContinuousFunction.lintegral_lt_top_of_nnreal
        (aliveFiniteMeasure ν : Measure _) q).ne).mp
    rw [BoundedContinuousFunction.toReal_lintegral_coe_eq_integral q,
      BoundedContinuousFunction.toReal_lintegral_coe_eq_integral q]
    exact hReal q
  exact congrArg Subtype.val hfinite

/-- Nonnegative cemetery-free evaluations separate each vague coordinate. -/
theorem vagueClass_eq_of_vagueIntegral_eq
    (x y : VagueClass Y)
    (h : ∀ (g : OnePoint Y →ᵇ ℝ) (hg : g OnePoint.infty = 0),
      (∀ z, 0 ≤ g z) → vagueIntegral g hg x = vagueIntegral g hg y) : x = y := by
  induction x using Quotient.inductionOn with
  | _ μ =>
    induction y using Quotient.inductionOn with
    | _ ν =>
      apply Quotient.sound
      apply finiteMeasure_restrict_range_eq_of_cemeteryFree_integral_eq
      intro g hg hg0
      exact h g hg hg0

end VagueSeparation

/-- If each one-point compactification has outer continuous approximation,
the finite list family separates points of the exact product coordinate type. -/
theorem VagueCoordinateTest.evalFamily_separatesPoints
    {X : Type*} [TopologicalSpace X] {U : ℕ → Set X}
    [∀ k, HasOuterApproxClosed (OnePoint (U k))]
    (v w : VagueCoordinates U) (h : ∀ L : Family U, evalFamily L v = evalFamily L w) :
    v = w := by
  funext k
  apply vagueClass_eq_of_vagueIntegral_eq
  intro g hg hg0
  let t : VagueCoordinateTest U := ⟨k, g, hg, hg0⟩
  have ht := h [t]
  simpa only [evalFamily_cons, evalFamily_nil, add_zero, eval] using ht

section RawReduction

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
  [T2Space X] {U : ℕ → Set X} (hU : ∀ k, IsOpen (U k))

/-- Pull a cemetery-free coordinate test back to the raw marked space. -/
noncomputable def VagueCoordinateTest.rawTest (t : VagueCoordinateTest U) : X →ᵇ ℝ :=
  t.test.compContinuous ⟨openOnePoint (U t.cutoff), continuous_openOnePoint (hU t.cutoff)⟩

@[simp] lemma VagueCoordinateTest.rawTest_apply (t : VagueCoordinateTest U) (x : X) :
    t.rawTest hU x = t.test (openOnePoint (U t.cutoff) x) := rfl

lemma VagueCoordinateTest.rawTest_nonneg (t : VagueCoordinateTest U) (x : X) :
    0 ≤ t.rawTest hU x := t.nonneg _

lemma VagueCoordinateTest.rawTest_eq_zero_of_notMem (t : VagueCoordinateTest U)
    {x : X} (hx : x ∉ U t.cutoff) : t.rawTest hU x = 0 := by
  rw [t.rawTest_apply hU, openOnePoint_of_notMem hx, t.test_infty]

/-- The raw sum associated with a finite formal coordinate sum. -/
noncomputable def VagueCoordinateTest.rawFamily (L : Family U) : X →ᵇ ℝ :=
  (L.map fun t => t.rawTest hU).sum

@[simp] lemma VagueCoordinateTest.rawFamily_nil :
    rawFamily hU ([] : Family U) = 0 := rfl

@[simp] lemma VagueCoordinateTest.rawFamily_cons (t : VagueCoordinateTest U)
    (L : Family U) : rawFamily hU (t :: L) = t.rawTest hU + rawFamily hU L := rfl

lemma VagueCoordinateTest.rawFamily_nonneg (L : Family U) (x : X) :
    0 ≤ rawFamily hU L x := by
  induction L with
  | nil => simp
  | cons t L ih =>
      simp only [rawFamily_cons, BoundedContinuousFunction.add_apply]
      exact add_nonneg (t.rawTest_nonneg hU x) ih

lemma VagueCoordinateTest.integral_rawFamily (L : Family U)
    (μ : MeasureTheory.FiniteMeasure X) :
    (∫ x, rawFamily hU L x ∂(μ : Measure X)) =
      (L.map fun t => ∫ x, t.rawTest hU x ∂(μ : Measure X)).sum := by
  induction L with
  | nil => simp
  | cons t L ih =>
      simp only [rawFamily_cons, BoundedContinuousFunction.add_apply, List.map_cons,
        List.sum_cons]
      rw [integral_add ((t.rawTest hU).integrable _) ((rawFamily hU L).integrable _), ih]

/-- Exact compatibility on coordinates made from one finite raw configuration. -/
theorem VagueCoordinateTest.evalFamily_vagueOfFiniteMeasure (L : Family U)
    (μ : MeasureTheory.FiniteMeasure X) :
    evalFamily (U := U) L (fun k => vagueOfFiniteMeasure (U k) μ) =
      ∫ x, rawFamily hU L x ∂(μ : Measure X) := by
  induction L with
  | nil => simp
  | cons t L ih =>
      simp only [evalFamily_cons, rawFamily_cons, BoundedContinuousFunction.add_apply]
      rw [integral_add ((t.rawTest hU).integrable _) ((rawFamily hU L).integrable _), ← ih]
      congr 1
      exact vagueIntegral_vagueOfFiniteMeasure_comp_openOnePoint
        (hU t.cutoff) t.test t.test_infty μ

namespace VagueCoordinateTest

include hU

/-- Measurability of the full projective coordinates of a measurable finite
configuration-valued map. -/
lemma measurable_vagueOfFiniteMeasure_coordinates {δ : Type*} [MeasurableSpace δ]
    (F : δ → FiniteMeasure X) (hF : Measurable F) :
    Measurable (fun ω k => vagueOfFiniteMeasure (U k) (F ω)) := by
  apply measurable_pi_lambda
  intro k
  exact (measurable_vagueOfFiniteMeasure (hU k)).comp hF

/-- Exact Laplace-expectation transport for laws of full finite
configurations. -/
theorem integral_map_vagueOfFiniteMeasure_coordinates_exp_neg_evalFamily
    {δ : Type*} [MeasurableSpace δ] (P : Measure δ)
    (F : δ → FiniteMeasure X) (hF : Measurable F) (L : Family U) :
    (∫ v, Real.exp (-(evalFamily L v))
      ∂Measure.map (fun ω k => vagueOfFiniteMeasure (U k) (F ω)) P) =
    ∫ ω, Real.exp (-(∫ z, rawFamily hU L z ∂(F ω : Measure X))) ∂P := by
  have hcoord := measurable_vagueOfFiniteMeasure_coordinates hU F hF
  have htest : AEStronglyMeasurable (fun v => Real.exp (-(evalFamily L v)))
      (Measure.map (fun ω k => vagueOfFiniteMeasure (U k) (F ω)) P) :=
    (Real.continuous_exp.measurable.comp (measurable_evalFamily L).neg).aestronglyMeasurable
  rw [integral_map hcoord.aemeasurable htest]
  apply integral_congr_ae
  filter_upwards [] with ω
  rw [evalFamily_vagueOfFiniteMeasure hU L (F ω)]

end VagueCoordinateTest

end RawReduction

section BERWCompactSupport

variable {β : Type*} [TopologicalSpace β] [MeasurableSpace β] [BorelSpace β]
  [T2Space β] [MeasurableSingletonClass β] [CompactSpace β]

/-- A single BERW coordinate test pulls back to a compactly supported raw test.
The compact carrier is the closed rectangle above the same lower endpoint. -/
theorem VagueCoordinateTest.hasCompactSupport_rawTest
    (t : VagueCoordinateTest (theoremCVagueRegion (β := β))) :
    HasCompactSupport (t.rawTest isOpen_theoremCVagueRegion :
      β × WithTop ℝ → ℝ) := by
  let C : Set (β × WithTop ℝ) :=
    Set.univ ×ˢ Set.Ici ((-(t.cutoff : ℝ) : ℝ) : WithTop ℝ)
  have hC : IsCompact C := isCompact_prod_withTop_Ici isCompact_univ _
  apply HasCompactSupport.intro hC
  intro z hz
  apply t.rawTest_eq_zero_of_notMem
  intro hzU
  apply hz
  refine ⟨Set.mem_univ _, ?_⟩
  exact Set.Ioi_subset_Ici_self hzU.2

/-- Every finite list of BERW coordinate tests has one nonnegative continuous
compact-support raw representative. -/
theorem VagueCoordinateTest.hasCompactSupport_rawFamily
    (L : Family (theoremCVagueRegion (β := β))) :
    HasCompactSupport (rawFamily isOpen_theoremCVagueRegion L :
      β × WithTop ℝ → ℝ) := by
  induction L with
  | nil => simp only [rawFamily_nil]; exact HasCompactSupport.zero
  | cons t L ih =>
      simp only [rawFamily_cons]
      exact (t.hasCompactSupport_rawTest.add ih)

/-- A common-cutoff cemetery-free representative exists for every finite
coordinate sum.  Its evaluation on every finite raw configuration is exactly
integration of the nonnegative continuous compact-support `rawFamily`. -/
theorem VagueCoordinateTest.exists_commonCutoff_rawFamily
    (L : Family (theoremCVagueRegion (β := β))) :
    ∃ k : ℕ, ∃ (g : OnePoint (theoremCVagueRegion (β := β) k) →ᵇ ℝ)
      (hg : g OnePoint.infty = 0), ∀ μ : FiniteMeasure (β × WithTop ℝ),
      vagueIntegral g hg (vagueOfFiniteMeasure (theoremCVagueRegion k) μ) =
        ∫ z, rawFamily isOpen_theoremCVagueRegion L z ∂(μ : Measure _) := by
  let hf := hasCompactSupport_rawFamily (β := β) L
  obtain ⟨k, hk⟩ := exists_theoremCVagueRegion_tsupport hf
  let g := zeroExtendedBoundedTest (U := theoremCVagueRegion k) hf.isCompact hk
    (rawFamily isOpen_theoremCVagueRegion L)
    (fun z hz => image_eq_zero_of_notMem_tsupport hz)
  have hg : g OnePoint.infty = 0 := zeroExtendedBoundedTest_infty hf.isCompact hk _ _
  refine ⟨k, g, hg, fun μ => ?_⟩
  exact vagueIntegral_vagueOfFiniteMeasure (isOpen_theoremCVagueRegion k)
    hf.isCompact hk _ _ μ

/-- Actual finite disappearance configurations satisfy the same raw reduction,
by specialization of `evalFamily_vagueOfFiniteMeasure`. -/
theorem VagueCoordinateTest.evalFamily_disappearanceVagueCoordinates
    {m : ℕ} (L : Family (theoremCVagueRegion (β := β)))
    (ξ : ℕ → Window (m + 1) (Fin (m + 1))) (pos : Fin (m + 1) → β)
    (lam memory scale : ℝ) :
    evalFamily L (disappearanceVagueCoordinates ξ pos lam memory scale) =
      ∫ z, rawFamily isOpen_theoremCVagueRegion L z
        ∂disappearancePointMeasure ξ Finset.univ pos lam memory scale := by
  exact evalFamily_vagueOfFiniteMeasure isOpen_theoremCVagueRegion L
    (disappearanceFinitePointMeasure ξ pos lam memory scale)

section GlobalTarget

variable [Inhabited β]

/-- On a locally finite global configuration, one coordinate evaluation is
integration of its raw pullback; the finite-restriction fallback is removed by
the supplied finiteness proof. -/
theorem VagueCoordinateTest.eval_globalVagueCoordinates_of_ne_top
    (t : VagueCoordinateTest (theoremCVagueRegion (β := β)))
    (ξ : Measure (β × WithTop ℝ))
    (hξ : ξ (theoremCVagueRegion (β := β) t.cutoff) < ⊤) :
    eval t (globalVagueCoordinates ξ) =
      ∫ z, t.rawTest isOpen_theoremCVagueRegion z ∂ξ := by
  change vagueIntegral t.test t.test_infty
    (vagueOfFiniteMeasure (theoremCVagueRegion t.cutoff)
      (finiteMeasureRestrict (theoremCVagueRegion t.cutoff) ξ)) = _
  rw [vagueIntegral_vagueOfFiniteMeasure_comp_openOnePoint
    (isOpen_theoremCVagueRegion t.cutoff) t.test t.test_infty]
  change (∫ z, t.rawTest isOpen_theoremCVagueRegion z ∂
    (finiteMeasureRestrict (theoremCVagueRegion t.cutoff) ξ : Measure _)) = _
  rw [finiteMeasureRestrict_toMeasure_of_lt_top hξ]
  rw [← integral_indicator (isOpen_theoremCVagueRegion t.cutoff).measurableSet]
  apply integral_congr_ae
  filter_upwards [] with z
  by_cases hz : z ∈ theoremCVagueRegion (β := β) t.cutoff
  · simp only [Set.indicator_of_mem hz]
  · simp only [Set.indicator_of_notMem hz]
    exact (t.rawTest_eq_zero_of_notMem isOpen_theoremCVagueRegion hz).symm

/-- The upper-region finiteness hypothesis gives finiteness on every compact
set of the marked space. -/
theorem isFiniteMeasureOnCompacts_of_forall_vagueRegion_ne_top
    (ξ : Measure (β × WithTop ℝ))
    (hξ : ∀ k, ξ (theoremCVagueRegion (β := β) k) < ⊤) :
    IsFiniteMeasureOnCompacts ξ := by
  constructor
  intro K hK
  obtain ⟨a, ha⟩ := (hK.image continuous_snd).bddBelow
  have hsub : ∃ k : ℕ, K ⊆ theoremCVagueRegion (β := β) k := by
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
  obtain ⟨k, hk⟩ := hsub
  exact (measure_mono hk).trans_lt (hξ k)

/-- A finite coordinate sum is the raw Laplace test on every global
configuration with finite upper-region restrictions. -/
theorem VagueCoordinateTest.evalFamily_globalVagueCoordinates_of_ne_top
    (L : Family (theoremCVagueRegion (β := β))) (ξ : Measure (β × WithTop ℝ))
    (hξ : ∀ k, ξ (theoremCVagueRegion (β := β) k) < ⊤) :
    evalFamily L (globalVagueCoordinates ξ) =
      ∫ z, rawFamily isOpen_theoremCVagueRegion L z ∂ξ := by
  letI := isFiniteMeasureOnCompacts_of_forall_vagueRegion_ne_top ξ hξ
  induction L with
  | nil => simp
  | cons t L ih =>
      simp only [evalFamily_cons, rawFamily_cons,
        BoundedContinuousFunction.add_apply]
      rw [integral_add
        ((t.rawTest isOpen_theoremCVagueRegion).continuous.integrable_of_hasCompactSupport
          t.hasCompactSupport_rawTest)
        ((rawFamily isOpen_theoremCVagueRegion L).continuous.integrable_of_hasCompactSupport
          (hasCompactSupport_rawFamily L)), ← ih]
      congr 1
      exact t.eval_globalVagueCoordinates_of_ne_top ξ (hξ t.cutoff)

/-- On the constructed global target law, every finite coordinate sum has the
raw global PPP Laplace expectation.  All finite-restriction fallbacks are
removed on the proved full-measure local-finiteness event. -/
theorem VagueCoordinateTest.integral_globalVagueLaw_exp_neg_evalFamily
    (κ : ℝ≥0) (ν : Measure β) [IsFiniteMeasure ν]
    (L : Family (theoremCVagueRegion (β := β))) :
    (∫ v, Real.exp (-(evalFamily L v))
      ∂(theoremCGlobalVagueLaw κ ν : Measure _)) =
    ∫ ξ, finitePPPLaplaceIntegrand
      (rawFamily isOpen_theoremCVagueRegion L) ξ ∂theoremCGlobalPointProcess κ ν := by
  have htest : AEStronglyMeasurable
      (fun v => Real.exp (-(evalFamily L v)))
      (Measure.map globalVagueCoordinates (theoremCGlobalPointProcess κ ν)) :=
    (Real.continuous_exp.measurable.comp (measurable_evalFamily L).neg).aestronglyMeasurable
  change (∫ v, Real.exp (-(evalFamily L v))
    ∂Measure.map globalVagueCoordinates (theoremCGlobalPointProcess κ ν)) = _
  rw [integral_map measurable_globalVagueCoordinates.aemeasurable htest]
  have hfin : ∀ᵐ ξ ∂theoremCGlobalPointProcess κ ν,
      ∀ k, ξ (theoremCVagueRegion (β := β) k) < ⊤ := by
    rw [ae_all_iff]
    intro k
    exact ae_theoremCGlobalPointProcess_ne_top_of_subset_Ioi κ ν
      (isOpen_theoremCVagueRegion k).measurableSet (x := -(k : ℝ)) (fun _ hz => hz)
  apply integral_congr_ae
  filter_upwards [hfin] with ξ hξ
  rw [evalFamily_globalVagueCoordinates_of_ne_top L ξ hξ]
  rfl

end GlobalTarget

end BERWCompactSupport

end Berw

#print axioms Berw.VagueCoordinateTest.continuous_evalFamily
#print axioms Berw.VagueCoordinateTest.measurable_evalFamily
#print axioms Berw.VagueCoordinateTest.evalFamily_nonneg
#print axioms Berw.VagueCoordinateTest.evalFamily_append
#print axioms Berw.VagueCoordinateTest.evalFamily_vagueOfFiniteMeasure
#print axioms Berw.VagueCoordinateTest.hasCompactSupport_rawTest
#print axioms Berw.VagueCoordinateTest.hasCompactSupport_rawFamily
#print axioms Berw.VagueCoordinateTest.evalFamily_add
#print axioms Berw.VagueCoordinateTest.measurable_vagueOfFiniteMeasure_coordinates
#print axioms Berw.VagueCoordinateTest.integral_map_vagueOfFiniteMeasure_coordinates_exp_neg_evalFamily
#print axioms Berw.finiteMeasure_restrict_range_eq_of_cemeteryFree_integral_eq
#print axioms Berw.vagueClass_eq_of_vagueIntegral_eq
#print axioms Berw.VagueCoordinateTest.evalFamily_separatesPoints
#print axioms Berw.VagueCoordinateTest.exists_commonCutoff_rawFamily
#print axioms Berw.VagueCoordinateTest.evalFamily_disappearanceVagueCoordinates
#print axioms Berw.VagueCoordinateTest.eval_globalVagueCoordinates_of_ne_top
#print axioms Berw.isFiniteMeasureOnCompacts_of_forall_vagueRegion_ne_top
#print axioms Berw.VagueCoordinateTest.evalFamily_globalVagueCoordinates_of_ne_top
#print axioms Berw.VagueCoordinateTest.integral_globalVagueLaw_exp_neg_evalFamily
