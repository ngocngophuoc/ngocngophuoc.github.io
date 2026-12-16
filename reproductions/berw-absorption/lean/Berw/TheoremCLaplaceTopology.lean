import Berw.TheoremCVagueAssembly

/-!
# Tight Laplace convergence without an automatic Polish-state assumption

Prokhorov compactness only needs the Hausdorff/Borel hypotheses.  The Polish
hypothesis in the standard separating-algebra criterion is used to identify a
subsequential limit.  We expose that identification step as a precise premise.
-/

namespace Berw

open Filter MeasureTheory ProbabilityTheory Set Real RCLike NNReal ENNReal BoundedContinuousFunction
open scoped BigOperators BoundedContinuousFunction Topology ENNReal NNReal

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

/-- Tightness and convergence on a real star algebra give weak convergence as
soon as those algebra integrals identify the proposed limit among probability
laws.  Unlike the standard criterion, no Polish structure on the state is
required. -/
theorem ProbabilityMeasure.tendsto_of_tight_of_separatesPoints_of_unique
    {E ι : Type*} [MeasurableSpace E] [TopologicalSpace E]
    [T2Space E] [BorelSpace E] {F : Filter ι}
    {μ : ι → ProbabilityMeasure E} {μ₀ : ProbabilityMeasure E}
    (h_tight : IsTightMeasureSet {(μ n : Measure E) | n})
    {A : StarSubalgebra ℝ (E →ᵇ ℝ)}
    (h_unique : ∀ ν : ProbabilityMeasure E,
      (∀ g ∈ A, ∫ x, g x ∂(ν : Measure E) = ∫ x, g x ∂(μ₀ : Measure E)) → ν = μ₀)
    (hμ : ∀ g ∈ A, Tendsto (fun n => ∫ x, g x ∂(μ n : Measure E)) F
      (𝓝 (∫ x, g x ∂(μ₀ : Measure E)))) :
    Tendsto μ F (𝓝 μ₀) := by
  obtain rfl | _ := F.eq_or_neBot
  · simp
  refine (Filter.tendsto_iff_ultrafilter _ _ _).2 fun U hU => ?_
  have h_compact : IsCompact (closure {μ n | n}) :=
    isCompact_closure_of_isTightMeasureSet (by simpa using h_tight)
  obtain ⟨ν, -, hν : Tendsto _ _ _⟩ := h_compact.ultrafilter_le_nhds (U.map μ)
    (.trans (by simp) (monotone_principal subset_closure))
  have hEq : ν = μ₀ := by
    apply h_unique
    intro g hg
    rw [ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto ℝ] at hν
    exact tendsto_nhds_unique (hν g) ((hμ g hg).comp hU)
  simpa [hEq] using hν

/-- Equality of all Laplace-algebra integrals follows from equality of the
integrals of its generators.  This is the deterministic counterpart of
`tendsto_integral_laplaceAlgebra`. -/
lemma integral_laplaceAlgebra_eq_of_generators
    {E ι : Type*} [TopologicalSpace E] [MeasurableSpace E] [BorelSpace E]
    (ν μ₀ : ProbabilityMeasure E) (T : ι → E → ℝ)
    (hTc : ∀ i, Continuous (T i)) (hT0 : ∀ i x, 0 ≤ T i x)
    (hadd : ∀ i j, ∃ k, T k = T i + T j)
    (h : ∀ i, ∫ x, Real.exp (-T i x) ∂(ν : Measure E) =
      ∫ x, Real.exp (-T i x) ∂(μ₀ : Measure E))
    {g : E →ᵇ ℝ} (hg : g ∈ laplaceAlgebra T hTc hT0) :
    ∫ x, g x ∂(ν : Measure E) = ∫ x, g x ∂(μ₀ : Measure E) := by
  have ht := tendsto_integral_laplaceAlgebra (γ := Unit) (F := atTop)
    (fun _ => ν) μ₀ T hTc hT0 hadd (fun i => by
      simpa only [laplaceExpNeg_apply] using
        (tendsto_const_nhds_iff.mpr (h i)))
  exact tendsto_const_nhds_iff.mp (ht g hg)

/-- Tight Laplace-functional convergence with an explicit uniqueness premise.
This has the same input/output interface as the Polish-state Laplace criterion,
but isolates exactly the law-identification fact needed when that structure is
not available. -/
theorem ProbabilityMeasure.tendsto_of_tight_of_laplace_of_unique
    {E ι γ : Type*} [MeasurableSpace E] [TopologicalSpace E]
    [T2Space E] [BorelSpace E] {F : Filter γ}
    {μ : γ → ProbabilityMeasure E} {μ₀ : ProbabilityMeasure E}
    (h_tight : IsTightMeasureSet {(μ n : Measure E) | n})
    (T : ι → E → ℝ) (hTc : ∀ i, Continuous (T i)) (hT0 : ∀ i x, 0 ≤ T i x)
    (hadd : ∀ i j, ∃ k, T k = T i + T j)
    (h_unique : ∀ ν : ProbabilityMeasure E,
      (∀ i, ∫ x, Real.exp (-T i x) ∂(ν : Measure E) =
        ∫ x, Real.exp (-T i x) ∂(μ₀ : Measure E)) → ν = μ₀)
    (hμ : ∀ i, Tendsto (fun n => ∫ x, Real.exp (-T i x) ∂(μ n : Measure E)) F
      (𝓝 (∫ x, Real.exp (-T i x) ∂(μ₀ : Measure E)))) :
    Tendsto μ F (𝓝 μ₀) := by
  refine ProbabilityMeasure.tendsto_of_tight_of_separatesPoints_of_unique h_tight
    (A := laplaceAlgebra T hTc hT0) ?_ ?_
  · intro ν hAlg
    apply h_unique
    intro i
    exact hAlg (laplaceExpNeg (T i) (hTc i) (hT0 i))
      (laplaceExpNeg_mem_laplaceAlgebra T hTc hT0 i)
  · apply tendsto_integral_laplaceAlgebra μ μ₀ T hTc hT0 hadd
    intro i
    simpa only [laplaceExpNeg_apply] using hμ i

/-- The compact-approximation estimate behind finite-measure extensionality,
with the automatic tightness of Polish spaces replaced by a tight-pair
hypothesis. -/
theorem dist_integral_mulExpNegMulSq_comp_le_of_tight
    {E : Type*} [MeasurableSpace E] [TopologicalSpace E] [T2Space E] [BorelSpace E]
    {P P' : Measure E} [IsFiniteMeasure P] [IsFiniteMeasure P'] {ε : ℝ}
    (h_tight : IsTightMeasureSet {P, P'}) (f : E →ᵇ ℝ)
    {A : Subalgebra ℝ (E →ᵇ ℝ)} (hA : (A.map (toContinuousMapₐ ℝ)).SeparatesPoints)
    (heq : ∀ g ∈ A, ∫ x, (g : E → ℝ) x ∂P = ∫ x, (g : E → ℝ) x ∂P') (hε : 0 < ε) :
    |∫ x, mulExpNegMulSq ε (f x) ∂P - ∫ x, mulExpNegMulSq ε (f x) ∂P'| ≤ 6 * √ε := by
  by_cases hPP' : P = 0 ∧ P' = 0
  · simp only [hPP', integral_zero_measure, sub_self, abs_zero, Nat.ofNat_pos,
    mul_nonneg_iff_of_pos_left, (le_of_lt (sqrt_pos_of_pos hε))]
  let const : ℝ := (max (P.real Set.univ) (P'.real Set.univ))
  have pos_of_measure : 0 < const := by
    rw [not_and_or] at hPP'
    rcases hPP' with hP0 | hP'0
    · exact lt_max_of_lt_left
        (toReal_pos ((Measure.measure_univ_ne_zero).mpr hP0) (by finiteness))
    · exact lt_max_of_lt_right
        (toReal_pos ((Measure.measure_univ_ne_zero).mpr hP'0) (by finiteness))
  have hhalf : ENNReal.ofReal (ε / 2) < (ε.toNNReal : ℝ≥0∞) := by
    have heq : (ε.toNNReal : ℝ≥0∞) = ENNReal.ofReal ε := by
      rw [ENNReal.ofReal_eq_coe_nnreal hε.le, Real.toNNReal_of_nonneg hε.le]
    rw [heq, ENNReal.ofReal_lt_ofReal_iff hε]
    linarith
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le] at h_tight
  obtain ⟨K, hKco, hK⟩ := h_tight (ENNReal.ofReal (ε / 2))
    (ENNReal.ofReal_pos.mpr (half_pos hε))
  have hKcl : IsClosed K := hKco.isClosed
  have hKPbound : P Kᶜ < ε.toNNReal := (hK P (by simp)).trans_lt hhalf
  have hKP'bound : P' Kᶜ < ε.toNNReal := (hK P' (by simp)).trans_lt hhalf
  obtain ⟨g', hg'A, hg'approx⟩ :=
      ContinuousMap.exists_mem_subalgebra_near_continuous_of_isCompact_of_separatesPoints
      hA f hKco (Left.mul_pos (sqrt_pos_of_pos hε) (inv_pos_of_pos pos_of_measure))
  simp only [Subalgebra.mem_map] at hg'A
  let g := hg'A.choose
  have hgA : g ∈ A := hg'A.choose_spec.1
  have hgapprox : ∀ x ∈ K, ‖g x - f x‖ < √ε * const⁻¹ := by
    rw [← coe_toContinuousMapₐ ℝ g, hg'A.choose_spec.2]
    exact hg'approx
  -- collect the results needed in the decomposition at the end of the proof
  have line1 : |∫ x, mulExpNegMulSq ε (f x) ∂P
      - ∫ x in K, mulExpNegMulSq ε (f x) ∂P| < √ε :=
    abs_integral_sub_setIntegral_mulExpNegMulSq_comp_lt
      f (IsClosed.measurableSet hKcl) hε hKPbound
  have line3 : |∫ x in K, mulExpNegMulSq ε (g x) ∂P
      - ∫ x, mulExpNegMulSq ε (g x) ∂P| < √ε := by
    rw [abs_sub_comm]
    exact (abs_integral_sub_setIntegral_mulExpNegMulSq_comp_lt
      g (IsClosed.measurableSet hKcl) hε hKPbound)
  have line5 : |∫ x, mulExpNegMulSq ε (g x) ∂P'
      - ∫ x in K, mulExpNegMulSq ε (g x) ∂P'| < √ε :=
    (abs_integral_sub_setIntegral_mulExpNegMulSq_comp_lt
      g (IsClosed.measurableSet hKcl) hε hKP'bound)
  have line7 : |∫ x in K, mulExpNegMulSq ε (f x) ∂P'
      - ∫ x, mulExpNegMulSq ε (f x) ∂P'| < √ε := by
    rw [abs_sub_comm]
    exact (abs_integral_sub_setIntegral_mulExpNegMulSq_comp_lt
      f (IsClosed.measurableSet hKcl) hε hKP'bound)
  have line2 : |∫ x in K, mulExpNegMulSq ε (f x) ∂P
      - ∫ x in K, mulExpNegMulSq ε (g x) ∂P| ≤ √ε := by
    rw [abs_sub_comm]
    apply le_trans (abs_setIntegral_mulExpNegMulSq_comp_sub_le_mul_measure hKco
      (IsClosed.measurableSet hKcl) f g hε hgapprox)
    rw [mul_assoc]
    apply mul_le_of_le_one_right (le_of_lt (sqrt_pos_of_pos hε))
    apply inv_mul_le_one_of_le₀ (le_max_of_le_left _) (le_of_lt pos_of_measure)
    exact (toReal_le_toReal (by finiteness) (by finiteness)).mpr
        (measure_mono (Set.subset_univ _))
  have line6 : |∫ x in K, mulExpNegMulSq ε (g x) ∂P'
      - ∫ x in K, mulExpNegMulSq ε (f x) ∂P'| ≤ √ε := by
    apply le_trans (abs_setIntegral_mulExpNegMulSq_comp_sub_le_mul_measure hKco
      (IsClosed.measurableSet hKcl) f g hε hgapprox)
    rw [mul_assoc]
    apply mul_le_of_le_one_right (le_of_lt (sqrt_pos_of_pos hε))
    apply inv_mul_le_one_of_le₀ (le_max_of_le_right _) (le_of_lt pos_of_measure)
    exact (toReal_le_toReal (by finiteness) (by finiteness)).mpr
        (measure_mono (Set.subset_univ _))
  have line4 : |∫ x, mulExpNegMulSq ε (g x) ∂P
      - ∫ x, mulExpNegMulSq ε (g x) ∂P'| = 0 := by
    rw [abs_eq_zero, sub_eq_zero]
    exact integral_mulExpNegMulSq_comp_eq hε heq hgA
  calc
      |∫ x, mulExpNegMulSq ε (f x) ∂P - ∫ x, mulExpNegMulSq ε (f x) ∂P'|
    ≤ |∫ x, mulExpNegMulSq ε (f x) ∂P - ∫ x in K, mulExpNegMulSq ε (f x) ∂P|
      + |∫ x in K, mulExpNegMulSq ε (f x) ∂P - ∫ x in K, mulExpNegMulSq ε (g x) ∂P|
      + |∫ x in K, mulExpNegMulSq ε (g x) ∂P - ∫ x, mulExpNegMulSq ε (g x) ∂P|
      + |∫ x, mulExpNegMulSq ε (g x) ∂P - ∫ x, mulExpNegMulSq ε (g x) ∂P'|
      + |∫ x, mulExpNegMulSq ε (g x) ∂P' - ∫ x in K, mulExpNegMulSq ε (g x) ∂P'|
      + |∫ x in K, mulExpNegMulSq ε (g x) ∂P' - ∫ x in K, mulExpNegMulSq ε (f x) ∂P'|
      + |∫ x in K, mulExpNegMulSq ε (f x) ∂P' - ∫ x, mulExpNegMulSq ε (f x) ∂P'| :=
        @dist_triangle8 ℝ _ _ _ _ _ _ _ _ _
  _ ≤ 6 * √ε := by linarith

/-- A point-separating real subalgebra separates any tight pair of finite
measures.  No complete metric or second-countability assumption is needed. -/
theorem ext_of_forall_mem_subalgebra_integral_eq_of_tight
    {E : Type*} [MeasurableSpace E] [TopologicalSpace E]
    [T2Space E] [HasOuterApproxClosed E] [BorelSpace E]
    {P P' : Measure E} [IsFiniteMeasure P] [IsFiniteMeasure P']
    (h_tight : IsTightMeasureSet {P, P'})
    {A : Subalgebra ℝ (E →ᵇ ℝ)} (hA : (A.map (toContinuousMapₐ ℝ)).SeparatesPoints)
    (heq : ∀ g ∈ A, ∫ x, (g : E → ℝ) x ∂P = ∫ x, (g : E → ℝ) x ∂P') : P = P' := by
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro f
  have h0 : Tendsto (fun ε : ℝ => 6 * √ε) (𝓝[>] 0) (𝓝 0) := by
    nth_rewrite 3 [← mul_zero 6]
    apply tendsto_nhdsWithin_of_tendsto_nhds (Tendsto.const_mul 6 _)
    nth_rewrite 2 [← Real.sqrt_zero]
    exact Continuous.tendsto Real.continuous_sqrt 0
  have lim1 : Tendsto (fun ε => |∫ x, mulExpNegMulSq ε (f x) ∂P - ∫ x, mulExpNegMulSq ε (f x) ∂P'|)
      (𝓝[>] 0) (𝓝 0) := by
    apply squeeze_zero' (eventually_nhdsWithin_of_forall (fun x _ => abs_nonneg _))
      (eventually_nhdsWithin_of_forall _) h0
    exact fun ε hε => dist_integral_mulExpNegMulSq_comp_le_of_tight h_tight f hA heq hε
  have lim2 : Tendsto (fun ε => |∫ x, mulExpNegMulSq ε (f x) ∂P
      - ∫ x, mulExpNegMulSq ε (f x) ∂P'|) (𝓝[>] 0)
      (𝓝 |∫ x, f x ∂↑P - ∫ x, f x ∂↑P'|) :=
    Tendsto.abs (Tendsto.sub (tendsto_integral_mulExpNegMulSq_comp f)
      (tendsto_integral_mulExpNegMulSq_comp f))
  exact eq_of_abs_sub_eq_zero (tendsto_nhds_unique lim2 lim1)

/-- The real Laplace subalgebra separates points whenever the original tests
do. -/
lemma laplaceSubalgebra_separatesPoints
    {E ι : Type*} [TopologicalSpace E] (T : ι → E → ℝ)
    (hTc : ∀ i, Continuous (T i)) (hT0 : ∀ i x, 0 ≤ T i x)
    (hsep : ∀ x y, (∀ i, T i x = T i y) → x = y) :
    ((laplaceAlgebra T hTc hT0).toSubalgebra.map
      (BoundedContinuousFunction.toContinuousMapₐ ℝ)).SeparatesPoints := by
  intro x y hxy
  obtain ⟨i, hi⟩ : ∃ i, T i x ≠ T i y := by
    by_contra! h
    exact hxy (hsep x y h)
  use laplaceExpNeg (T i) (hTc i) (hT0 i)
  simp only [Subalgebra.mem_map, Set.mem_image, SetLike.mem_coe,
    exists_exists_and_eq_and]
  refine ⟨⟨laplaceExpNeg (T i) (hTc i) (hT0 i),
    laplaceExpNeg_mem_laplaceAlgebra T hTc hT0 i, rfl⟩, ?_⟩
  intro h
  exact hi (neg_inj.mp (Real.exp_injective h))

/-- Uniform tightness passes to every weak cluster law. -/
theorem ProbabilityMeasure.isTightMeasureSet_singleton_of_tendsto_of_tight
    {E γ : Type*} [MeasurableSpace E] [TopologicalSpace E]
    [T2Space E] [BorelSpace E] [HasOuterApproxClosed E]
    {F : Filter γ} [NeBot F] {μ : γ → ProbabilityMeasure E} {ν : ProbabilityMeasure E}
    (h_tight : IsTightMeasureSet {(μ n : Measure E) | n})
    (hν : Tendsto μ F (𝓝 ν)) :
    IsTightMeasureSet {ν.toMeasure} := by
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le] at h_tight ⊢
  intro ε hε
  obtain ⟨K, hK, hbound⟩ := h_tight ε hε
  refine ⟨K, hK, ?_⟩
  intro ρ hρ
  rw [Set.mem_singleton_iff] at hρ
  subst ρ
  calc
    (ν : Measure E) Kᶜ ≤ F.liminf (fun n => (μ n : Measure E) Kᶜ) :=
      ProbabilityMeasure.le_liminf_measure_open_of_tendsto hν hK.isClosed.isOpen_compl
    _ ≤ ε := by
      refine Filter.liminf_le_of_le
        (hf := Filter.isBoundedUnder_of ⟨0, fun _ => bot_le⟩) ?_
      intro b hb
      obtain ⟨n, hn⟩ := (hb.and (Filter.Eventually.of_forall
        (fun n => hbound _ ⟨n, rfl⟩))).exists
      exact hn.1.trans hn.2

/-- **Tight Laplace convergence without a Polish-state premise.**  The state is
Hausdorff, has Borel measurable sets and the usual closed-set approximation
property.  Tightness of both the source family and the proposed limit, together
with convergence for a point-separating additive family of nonnegative tests,
implies genuine weak convergence of probability laws. -/
theorem ProbabilityMeasure.tendsto_of_tight_of_laplace_of_tight
    {E ι γ : Type*} [MeasurableSpace E] [TopologicalSpace E]
    [T2Space E] [BorelSpace E] [HasOuterApproxClosed E]
    {F : Filter γ} {μ : γ → ProbabilityMeasure E} {μ₀ : ProbabilityMeasure E}
    (h_tight : IsTightMeasureSet {(μ n : Measure E) | n})
    (h_tight₀ : IsTightMeasureSet {μ₀.toMeasure})
    (T : ι → E → ℝ) (hTc : ∀ i, Continuous (T i)) (hT0 : ∀ i x, 0 ≤ T i x)
    (hadd : ∀ i j, ∃ k, T k = T i + T j)
    (hsep : ∀ x y, (∀ i, T i x = T i y) → x = y)
    (hμ : ∀ i, Tendsto (fun n => ∫ x, Real.exp (-T i x) ∂(μ n : Measure E)) F
      (𝓝 (∫ x, Real.exp (-T i x) ∂(μ₀ : Measure E)))) :
    Tendsto μ F (𝓝 μ₀) := by
  obtain rfl | _ := F.eq_or_neBot
  · simp
  have hμA : ∀ g ∈ laplaceAlgebra T hTc hT0,
      Tendsto (fun n => ∫ x, g x ∂(μ n : Measure E)) F
        (𝓝 (∫ x, g x ∂(μ₀ : Measure E))) := by
    apply tendsto_integral_laplaceAlgebra μ μ₀ T hTc hT0 hadd
    intro i
    simpa only [laplaceExpNeg_apply] using hμ i
  refine (Filter.tendsto_iff_ultrafilter _ _ _).2 fun U hU => ?_
  have h_compact : IsCompact (closure {μ n | n}) :=
    isCompact_closure_of_isTightMeasureSet (by simpa using h_tight)
  obtain ⟨ν, -, hν : Tendsto _ _ _⟩ := h_compact.ultrafilter_le_nhds (U.map μ)
    (.trans (by simp) (monotone_principal subset_closure))
  have htν := ProbabilityMeasure.isTightMeasureSet_singleton_of_tendsto_of_tight
    h_tight hν
  have ht_pair : IsTightMeasureSet {ν.toMeasure, μ₀.toMeasure} := by
    have hset : ({ν.toMeasure} ∪ {μ₀.toMeasure} : Set (Measure E)) =
        {ν.toMeasure, μ₀.toMeasure} := by
      ext ρ
      simp [or_comm]
    rw [← hset]
    exact htν.union h_tight₀
  have hEq : ν = μ₀ := by
    apply ProbabilityMeasure.toMeasure_injective
    apply ext_of_forall_mem_subalgebra_integral_eq_of_tight ht_pair
      (laplaceSubalgebra_separatesPoints T hTc hT0 hsep)
    intro g hg
    have hν_integrals : ∀ f : E →ᵇ ℝ,
        Tendsto (fun n => ∫ x, f x ∂(μ n : Measure E)) U
          (𝓝 (∫ x, f x ∂(ν : Measure E))) := by
      rw [← ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto ℝ]
      exact hν
    exact tendsto_nhds_unique (hν_integrals g) ((hμA g hg).comp hU)
  simpa [hEq] using hν

#print axioms Berw.ProbabilityMeasure.tendsto_of_tight_of_separatesPoints_of_unique
#print axioms Berw.integral_laplaceAlgebra_eq_of_generators
#print axioms Berw.ProbabilityMeasure.tendsto_of_tight_of_laplace_of_unique
#print axioms Berw.dist_integral_mulExpNegMulSq_comp_le_of_tight
#print axioms Berw.ext_of_forall_mem_subalgebra_integral_eq_of_tight
#print axioms Berw.laplaceSubalgebra_separatesPoints
#print axioms Berw.ProbabilityMeasure.isTightMeasureSet_singleton_of_tendsto_of_tight
#print axioms Berw.ProbabilityMeasure.tendsto_of_tight_of_laplace_of_tight
