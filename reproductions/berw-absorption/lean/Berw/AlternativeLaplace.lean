import Berw.TheoremCLaplaceTopology

/-!
# Tight separating-test convergence without outer closed approximation

The argument uses Prokhorov compact boxes directly. In particular, the chosen
cluster law satisfies the compact-tail bounds by construction. We only identify
its bounded-continuous integrals with those of the proposed limit, not the
underlying measures.
-/

namespace Berw

open Filter MeasureTheory ProbabilityTheory Set Real RCLike NNReal ENNReal BoundedContinuousFunction
open scoped BigOperators BoundedContinuousFunction Topology ENNReal NNReal

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

/-- Every ultrafilter image of a tight family has a tight weak cluster law.
The Prokhorov compact set built from increasing compact-tail boxes supplies
the witness directly; no Portmanteau theorem is used. -/
theorem ProbabilityMeasure.exists_tight_tendsto_ultrafilter_of_tight
    {E γ : Type*} [MeasurableSpace E] [TopologicalSpace E]
    [T2Space E] [BorelSpace E] {U : Ultrafilter γ}
    {μ : γ → ProbabilityMeasure E}
    (h_tight : IsTightMeasureSet {(μ n : Measure E) | n}) :
    ∃ ν : ProbabilityMeasure E, IsTightMeasureSet {ν.toMeasure} ∧
      Tendsto μ (U : Filter γ) (𝓝 ν) := by
  obtain ⟨u, -, u_pos, u_lim⟩ :
      ∃ u : ℕ → ℝ≥0, StrictAnti u ∧ (∀ n, 0 < u n) ∧ Tendsto u atTop (𝓝 0) :=
    exists_seq_strictAnti_tendsto 0
  have hK (n : ℕ) : ∃ K : Set E, IsCompact K ∧
      ∀ j, (μ j : Measure E) Kᶜ ≤ u n := by
    obtain ⟨K, hK, hbound⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp
      h_tight (u n) (by exact_mod_cast u_pos n)
    exact ⟨K, hK, fun n => hbound _ ⟨n, rfl⟩⟩
  choose K hK_compact hK_bound using hK
  let L : ℕ → Set E := fun n => ⋃ i ∈ Iic n, K i
  have hL_compact (n : ℕ) : IsCompact (L n) :=
    (finite_Iic n).isCompact_biUnion (fun i _ => hK_compact i)
  have hL_mono : Monotone L := by
    intro n m hnm x hx
    simp only [L, mem_iUnion] at hx ⊢
    obtain ⟨i, hi, hxi⟩ := hx
    exact ⟨i, hi.trans hnm, hxi⟩
  have hsource : {μ n | n} ⊆ {ρ : ProbabilityMeasure E |
      ∀ n, ρ (L n)ᶜ ≤ u n} := by
    rintro ρ ⟨n, rfl⟩ j
    apply ENNReal.coe_le_coe.1
    rw [ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure]
    calc
      (μ n : Measure E) (L j)ᶜ ≤ (μ n : Measure E) (K j)ᶜ :=
        measure_mono (compl_subset_compl.mpr (subset_biUnion_of_mem
          (show j ∈ Iic j by simp) : K j ⊆ L j))
      _ ≤ (u j : ℝ≥0∞) := hK_bound j n
  let B : Set (ProbabilityMeasure E) := {ρ | ∀ n, ρ (L n)ᶜ ≤ u n}
  have hB_compact : IsCompact B :=
    isCompact_setOfPred_probabilityMeasure_mass_eq_compl_isCompact_le
      u_lim hL_compact (Or.inr hL_mono)
  have htight_of_mem {ρ : ProbabilityMeasure E} (hρ : ρ ∈ B) :
      IsTightMeasureSet {ρ.toMeasure} := by
    rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
    intro ε hε
    have hlim : Tendsto (fun n => (u n : ℝ≥0∞)) atTop (𝓝 0) := by
      exact ENNReal.tendsto_coe.mpr u_lim
    obtain ⟨n, hn⟩ := (hlim.eventually (gt_mem_nhds hε)).exists
    refine ⟨L n, hL_compact n, ?_⟩
    intro η hη
    rw [Set.mem_singleton_iff] at hη
    subst η
    calc
      (ρ : Measure E) (L n)ᶜ = (ρ (L n)ᶜ : ℝ≥0) :=
        (ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure _ _).symm
      _ ≤ (u n : ℝ≥0∞) := ENNReal.coe_le_coe.mpr (hρ n)
      _ ≤ ε := hn.le
  obtain ⟨ν, hνB, hν⟩ := hB_compact.ultrafilter_le_nhds
    (U.map μ) (.trans (by simp) (monotone_principal hsource))
  exact ⟨ν, htight_of_mem hνB, hν⟩

/-- Tight convergence on a point-separating real algebra needs no
`HasOuterApproxClosed` assumption. We identify bounded-continuous integrals,
not underlying nonregular cluster measures. -/
theorem ProbabilityMeasure.tendsto_of_tight_of_mem_subalgebra
    {E γ : Type*} [MeasurableSpace E] [TopologicalSpace E]
    [T2Space E] [BorelSpace E] {F : Filter γ}
    {μ : γ → ProbabilityMeasure E} {μ₀ : ProbabilityMeasure E}
    (h_tight : IsTightMeasureSet {(μ n : Measure E) | n})
    (h_tight₀ : IsTightMeasureSet {μ₀.toMeasure})
    {A : Subalgebra ℝ (E →ᵇ ℝ)}
    (hA : (A.map (toContinuousMapₐ ℝ)).SeparatesPoints)
    (hμ : ∀ g ∈ A, Tendsto (fun n => ∫ x, g x ∂(μ n : Measure E)) F
      (𝓝 (∫ x, g x ∂(μ₀ : Measure E)))) :
    Tendsto μ F (𝓝 μ₀) := by
  obtain rfl | _ := F.eq_or_neBot
  · simp
  refine (Filter.tendsto_iff_ultrafilter _ _ _).2 fun U hU => ?_
  obtain ⟨ν, htν, hν⟩ :=
    ProbabilityMeasure.exists_tight_tendsto_ultrafilter_of_tight (U := U) h_tight
  have hν_integrals : ∀ f : E →ᵇ ℝ,
      Tendsto (fun n => ∫ x, f x ∂(μ n : Measure E)) U
        (𝓝 (∫ x, f x ∂(ν : Measure E))) := by
    rw [← ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto ℝ]
    exact hν
  have ht_pair : IsTightMeasureSet {ν.toMeasure, μ₀.toMeasure} := by
    have hset : ({ν.toMeasure} ∪ {μ₀.toMeasure} : Set (Measure E)) =
        {ν.toMeasure, μ₀.toMeasure} := by
      ext ρ
      simp [or_comm]
    rw [← hset]
    exact htν.union h_tight₀
  have heq : ∀ g ∈ A, ∫ x, (g : E → ℝ) x ∂(ν : Measure E) =
      ∫ x, (g : E → ℝ) x ∂(μ₀ : Measure E) := by
    intro g hg
    exact tendsto_nhds_unique (hν_integrals g) ((hμ g hg).comp hU)
  have hInt (f : E →ᵇ ℝ) : ∫ x, f x ∂(ν : Measure E) = ∫ x, f x ∂(μ₀ : Measure E) := by
    have h0 : Tendsto (fun ε : ℝ => 6 * √ε) (𝓝[>] 0) (𝓝 0) := by
      nth_rewrite 3 [← mul_zero 6]
      apply tendsto_nhdsWithin_of_tendsto_nhds (Tendsto.const_mul 6 _)
      nth_rewrite 2 [← Real.sqrt_zero]
      exact Continuous.tendsto Real.continuous_sqrt 0
    have lim1 : Tendsto (fun ε => |∫ x, mulExpNegMulSq ε (f x) ∂(ν : Measure E) -
        ∫ x, mulExpNegMulSq ε (f x) ∂(μ₀ : Measure E)|) (𝓝[>] 0) (𝓝 0) := by
      apply squeeze_zero' (eventually_nhdsWithin_of_forall (fun x _ => abs_nonneg _))
        (eventually_nhdsWithin_of_forall _) h0
      exact fun ε hε => dist_integral_mulExpNegMulSq_comp_le_of_tight
        ht_pair f hA heq hε
    have lim2 : Tendsto (fun ε => |∫ x, mulExpNegMulSq ε (f x) ∂(ν : Measure E) -
        ∫ x, mulExpNegMulSq ε (f x) ∂(μ₀ : Measure E)|) (𝓝[>] 0)
        (𝓝 |∫ x, f x ∂(ν : Measure E) - ∫ x, f x ∂(μ₀ : Measure E)|) :=
      Tendsto.abs (Tendsto.sub (tendsto_integral_mulExpNegMulSq_comp f)
        (tendsto_integral_mulExpNegMulSq_comp f))
    exact eq_of_abs_sub_eq_zero (tendsto_nhds_unique lim2 lim1)
  rw [ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto ℝ]
  intro f
  simpa only [hInt f] using hν_integrals f

/-- **Tight Laplace convergence without outer closed approximation.** This has
all the other inputs of the Phase 8.1 criterion. -/
theorem ProbabilityMeasure.tendsto_of_tight_of_laplace_of_tight_noOuter
    {E ι γ : Type*} [MeasurableSpace E] [TopologicalSpace E]
    [T2Space E] [BorelSpace E]
    {F : Filter γ} {μ : γ → ProbabilityMeasure E} {μ₀ : ProbabilityMeasure E}
    (h_tight : IsTightMeasureSet {(μ n : Measure E) | n})
    (h_tight₀ : IsTightMeasureSet {μ₀.toMeasure})
    (T : ι → E → ℝ) (hTc : ∀ i, Continuous (T i)) (hT0 : ∀ i x, 0 ≤ T i x)
    (hadd : ∀ i j, ∃ k, T k = T i + T j)
    (hsep : ∀ x y, (∀ i, T i x = T i y) → x = y)
    (hμ : ∀ i, Tendsto (fun n => ∫ x, Real.exp (-T i x) ∂(μ n : Measure E)) F
      (𝓝 (∫ x, Real.exp (-T i x) ∂(μ₀ : Measure E)))) :
    Tendsto μ F (𝓝 μ₀) := by
  have hμA : ∀ g ∈ laplaceAlgebra T hTc hT0,
      Tendsto (fun n => ∫ x, g x ∂(μ n : Measure E)) F
        (𝓝 (∫ x, g x ∂(μ₀ : Measure E))) := by
    apply tendsto_integral_laplaceAlgebra μ μ₀ T hTc hT0 hadd
    intro i
    simpa only [laplaceExpNeg_apply] using hμ i
  exact ProbabilityMeasure.tendsto_of_tight_of_mem_subalgebra h_tight h_tight₀
    (laplaceSubalgebra_separatesPoints T hTc hT0 hsep) hμA

#print axioms Berw.ProbabilityMeasure.exists_tight_tendsto_ultrafilter_of_tight
#print axioms Berw.ProbabilityMeasure.tendsto_of_tight_of_mem_subalgebra
#print axioms Berw.ProbabilityMeasure.tendsto_of_tight_of_laplace_of_tight_noOuter

end Berw
