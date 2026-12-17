import Berw.TheoremCVagueLawAssembly
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable

/-!
Compact second-countable state spaces: the topology and Giry sigma algebra
of finite measures, and the induced facts for cemetery quotients.  No Polish
instance on a measure space is assumed.
-/

namespace Berw.Phase84Host

open Filter MeasureTheory ProbabilityTheory Set TopologicalSpace
open scoped BigOperators BoundedContinuousFunction Topology ENNReal NNReal OnePoint unitInterval

set_option autoImplicit false
set_option maxHeartbeats 800000

/-- A one-point compactification of a second-countable locally compact
Hausdorff space is second countable. -/
theorem secondCountableTopology_onePoint
    {X : Type*} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
    [SecondCountableTopology X] : SecondCountableTopology (OnePoint X) := by
  let K : CompactExhaustion X := default
  let b : Set (Set (OnePoint X)) :=
    (fun s => ((↑) : X → OnePoint X) '' s) '' countableBasis X ∪
      Set.range (fun n => (((↑) : X → OnePoint X) '' K n)ᶜ)
  have hb : IsTopologicalBasis b := by
    apply isTopologicalBasis_of_isOpen_of_nhds
    · intro s hs
      rcases hs with ⟨t, ht, rfl⟩ | ⟨n, rfl⟩
      · exact OnePoint.isOpen_image_coe.mpr (isOpen_of_mem_countableBasis ht)
      · exact OnePoint.isOpen_compl_image_coe.mpr ⟨(K.isCompact n).isClosed, K.isCompact n⟩
    · intro x U hxU hU
      have hU' := OnePoint.isOpen_def.mp hU
      induction x using OnePoint.rec with
      | infty =>
          let C : Set X := (((↑) : X → OnePoint X) ⁻¹' U)ᶜ
          have hCcomp : IsCompact C := hU'.1 hxU
          obtain ⟨n, hn⟩ := K.exists_superset_of_isCompact hCcomp
          refine ⟨(((↑) : X → OnePoint X) '' K n)ᶜ,
            Or.inr ⟨n, rfl⟩, mem_compl OnePoint.infty_notMem_image_coe, ?_⟩
          intro z hz
          induction z using OnePoint.rec with
          | infty => exact hxU
          | coe y =>
              have hyK : y ∉ K n := by
                intro hy
                exact hz ⟨y, hy, rfl⟩
              have hyC : y ∉ C := fun hyc => hyK (hn hyc)
              simpa [C] using hyC
      | coe y =>
          obtain ⟨t, ht, hyt, htU⟩ := (isBasis_countableBasis X).exists_subset_of_mem_open
            (show y ∈ ((↑) : X → OnePoint X) ⁻¹' U from hxU) hU'.2
          refine ⟨((↑) : X → OnePoint X) '' t, Or.inl ⟨t, ht, rfl⟩,
            ⟨y, hyt, rfl⟩, ?_⟩
          rintro z ⟨w, hw, rfl⟩
          exact htU hw
  apply hb.secondCountableTopology
  exact ((countable_countableBasis X).image _).union (countable_range _)

/-- Its compact Hausdorff topology is therefore pseudo-metrizable. -/
noncomputable instance pseudoMetrizableSpace_onePoint
    {X : Type*} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
    [SecondCountableTopology X] :
    TopologicalSpace.PseudoMetrizableSpace (OnePoint X) := by
  letI := secondCountableTopology_onePoint (X := X)
  exact TopologicalSpace.PseudoMetrizableSpace.of_regularSpace_secondCountableTopology (OnePoint X)

/-- A countable norm-dense family of real tests, with the constant test at
index zero.  Compactness identifies the norm and compact-open topologies. -/
noncomputable def denseRealTests (X : Type*) [TopologicalSpace X] [CompactSpace X]
    [SecondCountableTopology X] [LocallyCompactSpace X] : ℕ → (X →ᵇ ℝ)
  | 0 => 1
  | n + 1 => ContinuousMap.isometryEquivBoundedOfCompact X ℝ
      (TopologicalSpace.denseSeq C(X, ℝ) n)

theorem denseRange_denseRealTests (X : Type*) [TopologicalSpace X] [CompactSpace X]
    [SecondCountableTopology X] [LocallyCompactSpace X] : DenseRange (denseRealTests X) := by
  let e := ContinuousMap.isometryEquivBoundedOfCompact X ℝ
  let d : ℕ → (X →ᵇ ℝ) := e ∘ TopologicalSpace.denseSeq C(X, ℝ)
  have hd : DenseRange d := e.surjective.denseRange.comp
    (TopologicalSpace.denseRange_denseSeq C(X, ℝ)) e.continuous
  apply (show Dense (Set.range d) from hd).mono
  rintro f ⟨n, rfl⟩
  exact ⟨n + 1, by simp only [denseRealTests, d, e, Function.comp_apply]⟩

@[simp] lemma denseRealTests_zero (X : Type*) [TopologicalSpace X] [CompactSpace X]
    [SecondCountableTopology X] [LocallyCompactSpace X] : denseRealTests X 0 = 1 := rfl

section FiniteMeasureEvaluations

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
  [CompactSpace X] [SecondCountableTopology X] [LocallyCompactSpace X]
  [HasOuterApproxClosed X]

/-- Evaluation of countable dense continuous integrals on finite measures. -/
noncomputable def finiteMeasureEval (μ : FiniteMeasure X) : ℕ → ℝ :=
  fun n => ∫ x, denseRealTests X n x ∂(μ : Measure X)

lemma continuous_finiteMeasureEval : Continuous (finiteMeasureEval (X := X)) := by
  apply continuous_pi
  intro n
  exact FiniteMeasure.continuous_integral_boundedContinuousFunction _

/-- A fixed finite measure is Lipschitz as a functional on bounded continuous
real tests with the uniform norm. -/
theorem lipschitz_integral (μ : FiniteMeasure X) :
    LipschitzWith μ.mass (fun f : X →ᵇ ℝ => ∫ x, f x ∂(μ : Measure X)) := by
  apply LipschitzWith.of_dist_le_mul
  intro f g
  rw [dist_eq_norm, ← integral_sub (f.integrable _) (g.integrable _)]
  calc
    ‖∫ x, (f - g) x ∂(μ : Measure X)‖
        ≤ (μ : Measure X).real Set.univ * ‖f - g‖ :=
      (f - g).norm_integral_le_mul_norm _
    _ = (μ.mass : ℝ) * dist f g := by
      rw [dist_eq_norm]
      rfl

/-- Measurability of integral evaluations is closed under uniform limits of
bounded continuous tests. -/
theorem isClosed_measurable_integral {m : MeasurableSpace (FiniteMeasure X)} :
    IsClosed {f : X →ᵇ ℝ | @Measurable (FiniteMeasure X) ℝ m _
      (fun μ => ∫ x, f x ∂(μ : Measure X))} := by
  apply IsSeqClosed.isClosed
  intro fs f hfs hlim
  apply measurable_of_tendsto_metrizable hfs
  rw [tendsto_pi_nhds]
  intro μ
  exact ((lipschitz_integral μ).continuous.tendsto f).comp hlim

/-- The Borel structure of the host makes every bounded continuous integral
Giry-measurable. -/
theorem measurable_integral (f : X →ᵇ ℝ) :
    Measurable (fun μ : FiniteMeasure X => ∫ x, f x ∂(μ : Measure X)) := by
  have hpos : Measurable (fun μ : FiniteMeasure X =>
      ∫⁻ x, ENNReal.ofReal (f x) ∂(μ : Measure X)) :=
    (Measure.measurable_lintegral f.continuous.measurable.ennreal_ofReal).comp
      measurable_subtype_coe
  have hneg : Measurable (fun μ : FiniteMeasure X =>
      ∫⁻ x, ENNReal.ofReal (-f x) ∂(μ : Measure X)) :=
    (Measure.measurable_lintegral f.continuous.measurable.neg.ennreal_ofReal).comp
      measurable_subtype_coe
  have heq : (fun μ : FiniteMeasure X => ∫ x, f x ∂(μ : Measure X)) =
      (fun μ : FiniteMeasure X =>
        (∫⁻ x, ENNReal.ofReal (f x) ∂(μ : Measure X)).toReal -
        (∫⁻ x, ENNReal.ofReal (-f x) ∂(μ : Measure X)).toReal) := by
    funext μ
    exact integral_eq_lintegral_pos_part_sub_lintegral_neg_part (f.integrable _)
  rw [heq]
  exact hpos.ennreal_toReal.sub hneg.ennreal_toReal


/-- All real integral evaluations are measurable for the comap of the dense
countable evaluation map. -/
theorem measurable_integral_comap (f : X →ᵇ ℝ) :
    @Measurable (FiniteMeasure X) ℝ
      (MeasurableSpace.comap (finiteMeasureEval (X := X)) inferInstance) _
      (fun μ => ∫ x, f x ∂(μ : Measure X)) := by
  let m : MeasurableSpace (FiniteMeasure X) :=
    MeasurableSpace.comap (finiteMeasureEval (X := X)) inferInstance
  have hE : @Measurable (FiniteMeasure X) (ℕ → ℝ) m _ (finiteMeasureEval (X := X)) :=
    Measurable.of_comap_le le_rfl
  change @Measurable (FiniteMeasure X) ℝ m _
    (fun μ => ∫ x, f x ∂(μ : Measure X))
  refine (denseRange_denseRealTests X).induction_on (p := fun f : X →ᵇ ℝ =>
    @Measurable (FiniteMeasure X) ℝ m _
      (fun μ => ∫ x, f x ∂(μ : Measure X))) f
    (isClosed_measurable_integral (m := m)) ?_
  intro n
  exact (measurable_pi_apply n).comp hE

/-- The countable dense evaluations generate exactly the Giry sigma algebra. -/
theorem comap_finiteMeasureEval :
    MeasurableSpace.comap (finiteMeasureEval (X := X)) inferInstance =
      (inferInstance : MeasurableSpace (FiniteMeasure X)) := by
  apply le_antisymm
  · have hmeas : Measurable (finiteMeasureEval (X := X)) :=
      measurable_pi_lambda _ (fun n => measurable_integral (denseRealTests X n))
    exact hmeas.comap_le
  · have hnn (q : X →ᵇ ℝ≥0) :
        @Measurable (FiniteMeasure X) ℝ≥0∞ (MeasurableSpace.comap (finiteMeasureEval (X := X)) inferInstance) _
          (fun μ => ∫⁻ x, (q x : ℝ≥0∞) ∂(μ : Measure X)) := by
      have hr := measurable_integral_comap (Berw.nnrealBCFToReal q)
      have heq : (fun μ : FiniteMeasure X => ∫⁻ x, (q x : ℝ≥0∞) ∂(μ : Measure X)) =
          fun μ : FiniteMeasure X => ENNReal.ofReal
            (∫ x, Berw.nnrealBCFToReal q x ∂(μ : Measure X)) := by
        funext μ
        calc
          (∫⁻ x, (q x : ℝ≥0∞) ∂(μ : Measure X)) =
              ENNReal.ofReal ((∫⁻ x, (q x : ℝ≥0∞) ∂(μ : Measure X)).toReal) :=
            (ENNReal.ofReal_toReal (q.lintegral_lt_top_of_nnreal _).ne).symm
          _ = ENNReal.ofReal (∫ x, Berw.nnrealBCFToReal q x ∂(μ : Measure X)) := by
            rw [BoundedContinuousFunction.toReal_lintegral_coe_eq_integral]
            rfl
      rw [heq]
      exact hr.ennreal_ofReal
    have hclosed (F : Set X) (hF : IsClosed F) :
        @Measurable (FiniteMeasure X) ℝ≥0∞ (MeasurableSpace.comap (finiteMeasureEval (X := X)) inferInstance) _
          (fun μ => (μ : Measure X) F) := by
      refine ENNReal.measurable_of_tendsto
        (g := fun μ : FiniteMeasure X => (μ : Measure X) F)
        (f := fun n (μ : FiniteMeasure X) => ∫⁻ x, (hF.apprSeq n x : ℝ≥0∞) ∂(μ : Measure X)) ?_ ?_
      · intro n
        exact hnn (hF.apprSeq n)
      · rw [tendsto_pi_nhds]
        intro μ
        exact HasOuterApproxClosed.tendsto_lintegral_apprSeq hF (μ : Measure X)
    have hval : @Measurable (FiniteMeasure X) (Measure X) (MeasurableSpace.comap (finiteMeasureEval (X := X)) inferInstance) _
        (fun μ => (μ : Measure X)) := by
      apply Measurable.measure_of_isPiSystem
        (BorelSpace.measurable_eq.trans borel_eq_generateFrom_isClosed)
        isPiSystem_isClosed
      · intro F hF
        exact hclosed F hF
      · exact hclosed Set.univ isClosed_univ
    change MeasurableSpace.comap (fun μ : FiniteMeasure X => (μ : Measure X)) inferInstance ≤ MeasurableSpace.comap (finiteMeasureEval (X := X)) inferInstance
    exact hval.comap_le

lemma finiteMeasureEval_injective : Function.Injective (finiteMeasureEval (X := X)) := by
  intro μ ν h
  apply FiniteMeasure.ext_of_forall_integral_eq
  intro f
  have heq : (fun g : X →ᵇ ℝ => ∫ x, g x ∂(μ : Measure X)) ∘ denseRealTests X =
      (fun g : X →ᵇ ℝ => ∫ x, g x ∂(ν : Measure X)) ∘ denseRealTests X := by
    funext n
    exact congrFun h n
  have hall := (denseRange_denseRealTests X).equalizer
    (lipschitz_integral μ).continuous (lipschitz_integral ν).continuous heq
  exact congrFun hall f

/-- Dense continuous integrals induce the weak topology on finite measures. -/
theorem isInducing_finiteMeasureEval :
    Topology.IsInducing (finiteMeasureEval (X := X)) := by
  rw [Topology.isInducing_iff_nhds]
  intro μ
  apply le_antisymm
  · exact ((continuous_finiteMeasureEval (X := X)).tendsto μ).le_comap
  · let F : Filter (FiniteMeasure X) :=
      Filter.comap (finiteMeasureEval (X := X)) (𝓝 (finiteMeasureEval (X := X) μ))
    change F ≤ 𝓝 μ
    have hE : Tendsto (finiteMeasureEval (X := X)) F
        (𝓝 (finiteMeasureEval (X := X) μ)) := tendsto_comap
    have hbase (n : ℕ) : Tendsto
        (fun ν : FiniteMeasure X => ∫ x, denseRealTests X n x ∂(ν : Measure X)) F
        (𝓝 (∫ x, denseRealTests X n x ∂(μ : Measure X))) := by
      have hn := ((continuous_apply n).tendsto (finiteMeasureEval (X := X) μ)).comp hE
      exact hn
    have hmass : Tendsto (fun ν : FiniteMeasure X => (ν.mass : ℝ)) F
        (𝓝 (μ.mass : ℝ)) := by
      have real_mass (ν : FiniteMeasure X) : (ν : Measure X).real Set.univ = (ν.mass : ℝ) := by
        rw [Measure.real]
        exact (ENNReal.coe_toNNReal_eq_toReal _).symm
      simpa [denseRealTests_zero, integral_const, real_mass] using hbase 0
    show Tendsto (fun ν : FiniteMeasure X => ν) F (𝓝 μ)
    apply FiniteMeasure.tendsto_of_forall_integral_tendsto
    intro f
    rw [Metric.tendsto_nhds]
    intro ε hε
    let M : ℝ := (μ.mass : ℝ) + 1
    have hM : 0 < M := by dsimp [M]; positivity
    let δ : ℝ := ε / (4 * M)
    have hδ : 0 < δ := by dsimp [δ]; positivity
    have hfmem : f ∈ closure (Set.range (denseRealTests X)) := by
      rw [(denseRange_denseRealTests X).closure_range]
      exact Set.mem_univ f
    obtain ⟨g, hg, hfg⟩ := Metric.mem_closure_iff.mp hfmem δ hδ
    obtain ⟨n, rfl⟩ := hg
    have hmid : ∀ᶠ (ν : FiniteMeasure X) in F, dist
        (∫ x, denseRealTests X n x ∂(ν : Measure X))
        (∫ x, denseRealTests X n x ∂(μ : Measure X)) < ε / 3 :=
      (Metric.tendsto_nhds.mp (hbase n)) (ε / 3) (by positivity)
    have hm : ∀ᶠ ν in F, (ν.mass : ℝ) ≤ M := by
      filter_upwards [hmass.eventually (Iio_mem_nhds (show (μ.mass : ℝ) < M by
        dsimp [M]; linarith))] with ν hν
      exact hν.le
    filter_upwards [hm, hmid] with ν hν hmiddle
    have hleft : dist (∫ x, f x ∂(ν : Measure X))
        (∫ x, denseRealTests X n x ∂(ν : Measure X)) ≤ M * δ := by
      rw [dist_eq_norm, ← integral_sub (f.integrable _) ((denseRealTests X n).integrable _)]
      calc
        ‖∫ x, (f - denseRealTests X n) x ∂(ν : Measure X)‖
            ≤ (ν : Measure X).real Set.univ * ‖f - denseRealTests X n‖ :=
          (f - denseRealTests X n).norm_integral_le_mul_norm _
        _ ≤ M * δ := by
          have hnorm : ‖f - denseRealTests X n‖ ≤ δ := by
            simpa only [dist_eq_norm] using hfg.le
          exact mul_le_mul hν hnorm (norm_nonneg _) (le_of_lt hM)
    have hright : dist (∫ x, denseRealTests X n x ∂(μ : Measure X))
        (∫ x, f x ∂(μ : Measure X)) ≤ M * δ := by
      rw [dist_eq_norm, ← integral_sub ((denseRealTests X n).integrable _) (f.integrable _)]
      calc
        ‖∫ x, (denseRealTests X n - f) x ∂(μ : Measure X)‖
            ≤ (μ : Measure X).real Set.univ * ‖denseRealTests X n - f‖ :=
          (denseRealTests X n - f).norm_integral_le_mul_norm _
        _ ≤ M * δ := by
          have hnorm : ‖denseRealTests X n - f‖ ≤ δ := by
            rw [norm_sub_rev]
            simpa only [dist_eq_norm] using hfg.le
          have hμM : (μ.mass : ℝ) ≤ M := by dsimp [M]; linarith
          exact mul_le_mul hμM hnorm (norm_nonneg _) (le_of_lt hM)
    calc
      dist (∫ x, f x ∂(ν : Measure X)) (∫ x, f x ∂(μ : Measure X))
          ≤ dist (∫ x, f x ∂(ν : Measure X))
              (∫ x, denseRealTests X n x ∂(ν : Measure X)) +
            dist (∫ x, denseRealTests X n x ∂(ν : Measure X))
              (∫ x, f x ∂(μ : Measure X)) := dist_triangle _ _ _
      _ ≤ dist (∫ x, f x ∂(ν : Measure X))
              (∫ x, denseRealTests X n x ∂(ν : Measure X)) +
            (dist (∫ x, denseRealTests X n x ∂(ν : Measure X))
              (∫ x, denseRealTests X n x ∂(μ : Measure X)) +
            dist (∫ x, denseRealTests X n x ∂(μ : Measure X))
              (∫ x, f x ∂(μ : Measure X))) := by
          gcongr
          exact dist_triangle _ _ _
      _ ≤ M * δ + (ε / 3 + M * δ) := by gcongr
      _ < ε := by
        have hδval : M * δ + M * δ = ε / 2 := by
          dsimp [δ]
          field_simp
          <;> ring
        linarith

/-- Finite measures on a compact second-countable Borel space have the Borel
sigma algebra for their weak topology. -/
theorem borelSpace_finiteMeasure : BorelSpace (FiniteMeasure X) := by
  let htop := isInducing_finiteMeasureEval (X := X)
  constructor
  calc
    (inferInstance : MeasurableSpace (FiniteMeasure X)) =
        MeasurableSpace.comap (finiteMeasureEval (X := X)) inferInstance :=
      comap_finiteMeasureEval.symm
    _ = MeasurableSpace.comap (finiteMeasureEval (X := X)) (borel (ℕ → ℝ)) := by
      rw [BorelSpace.measurable_eq (α := ℕ → ℝ)]
    _ = borel (FiniteMeasure X) := by
      rw [← borel_comap, ← htop.eq_induced]

end FiniteMeasureEvaluations

end Berw.Phase84Host
