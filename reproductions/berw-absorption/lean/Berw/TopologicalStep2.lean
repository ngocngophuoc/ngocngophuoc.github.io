import Berw.TheoremCStep2Approx
import Mathlib.Topology.MetricSpace.Equicontinuity

namespace Berw

open scoped BigOperators BoundedContinuousFunction Topology
open MeasureTheory ProbabilityTheory Set Filter Preorder Uniformity

set_option autoImplicit false
set_option maxHeartbeats 800000

/-- A continuous function on a product of a compact topological space and a
compact uniform space has a uniform continuity modulus in its second variable,
shared by all sections over the first variable.  No separation or metric
hypothesis is needed on the first factor. -/
lemma uniformEquicontinuous_sections_of_compact_left
    {P Q E : Type*} [TopologicalSpace P] [CompactSpace P]
    [UniformSpace Q] [CompactSpace Q] [UniformSpace E]
    {G : P × Q → E} (hG : Continuous G) :
    UniformEquicontinuous (fun s (x : Q) => G (s, x)) := by
  apply CompactSpace.uniformEquicontinuous_of_equicontinuous
  intro x₀ U hU
  have hU' : Prod.swap ⁻¹' U ∈ 𝓤 E := UniformSpace.symm hU
  obtain ⟨v, hv, hclose⟩ := isCompact_univ.mem_uniformity_of_prod
    (f := fun (x : Q) (s : P) => G (s, x)) (s := Set.univ) (k := Set.univ)
    (q := x₀) (u := Prod.swap ⁻¹' U)
      (hG.comp continuous_swap).continuousOn (Set.mem_univ x₀) hU'
  rw [nhdsWithin_univ] at hv
  filter_upwards [hv] with x hx
  intro s
  exact hclose x hx s (Set.mem_univ s)


/-- The finite strict-tail staircase approximation needs no metric or
separation hypothesis on the position space.  Compactness alone supplies one
mesh shared by every position section. -/
theorem exists_step2Staircase_approx_at_level_topological
    {P : Type*} [TopologicalSpace P] [CompactSpace P]
    {g : P × WithTop ℝ → ℝ} (hg : Continuous g) {L : ℝ}
    {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ,
      (∀ (s : P) (x : WithTop ℝ), x ≤ (L : WithTop ℝ) →
        step2Staircase g L N s x = 0) ∧
      (∀ (s : P) (x : WithTop ℝ), (L : WithTop ℝ) < x →
        |g (s, x) - step2Staircase g L N s x| ≤ ε) := by
  let T : ℝ := Real.exp (-L)
  have hT : 0 < T := Real.exp_pos _
  let Q := ↥(Set.Icc (0 : ℝ) T)
  let G : P × Q → ℝ := fun z => g (z.1, heightOfExpCoordinate z.2.1)
  have hheight : Continuous (fun t : Q => heightOfExpCoordinate t.1) := by
    exact (continuousOn_heightOfExpCoordinate T).domRestrict
  have hG : Continuous G := by
    apply hg.comp
    exact continuous_fst.prodMk (hheight.comp continuous_snd)
  have huni : UniformEquicontinuous (fun s (t : Q) => G (s, t)) :=
    uniformEquicontinuous_sections_of_compact_left hG
  obtain ⟨δ, hδ, huniform⟩ := Metric.uniformEquicontinuous_iff.mp huni ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt (T / δ)
  have hTN : T < (N : ℝ) * δ := (div_lt_iff₀ hδ).mp hN
  have hmeshδ : T / ((N : ℝ) + 1) < δ := by
    apply (div_lt_iff₀ (show 0 < (N : ℝ) + 1 by positivity)).2
    have hNnon : (0 : ℝ) ≤ N := Nat.cast_nonneg _
    nlinarith [mul_nonneg hNnon hδ.le]
  refine ⟨N, ?_, ?_⟩
  · intro s x hx
    exact step2Staircase_eq_zero_of_le hx
  · intro s x hx
    obtain ⟨j, hjN, hleft, hright, hmesh⟩ :=
      exists_step2_cell (L := L) (N := N) hx
    have htmem : expCoordinate x ∈ Set.Icc (0 : ℝ) T := by
      refine ⟨expCoordinate_nonneg x, ?_⟩
      have ht : expCoordinate x < Real.exp (-L) := by
        apply (expCoordinate_lt_iff_height_lt (Real.exp_pos (-L))).2
        simpa only [heightOfExpCoordinate_exp_neg] using hx
      exact ht.le
    have hqmem : step2TimeNode L N (j + 1) ∈ Set.Icc (0 : ℝ) T := by
      exact ⟨step2TimeNode_succ_nonneg_of_le hjN,
        step2TimeNode_le_exp L N (j + 1)⟩
    let tx : Q := ⟨expCoordinate x, htmem⟩
    let tq : Q := ⟨step2TimeNode L N (j + 1), hqmem⟩
    have hdist : dist tx tq < δ := by
      change dist (expCoordinate x) (step2TimeNode L N (j + 1)) < δ
      exact hmesh.trans hmeshδ
    have hu := huniform tx tq hdist s
    rw [step2Staircase_eq_section_of_cell hjN hleft hright]
    have habs : |g (s, x) - step2Section g L N j s| < ε := by
      simpa [Real.dist_eq, G, tx, tq, step2Section, step2Height] using hu
    exact habs.le


/-- Compact support supplies the fixed level needed by the topological
version of the finite staircase approximation. -/
theorem exists_step2Staircase_compactSupport_approx_topological
    {P : Type*} [TopologicalSpace P] [CompactSpace P]
    {g : P × WithTop ℝ → ℝ} (hg : Continuous g)
    (hgsupp : HasCompactSupport g) {ε : ℝ} (hε : 0 < ε) :
    ∃ (L : ℝ) (N : ℕ),
      (∀ z : P × WithTop ℝ, z.2 ≤ (L : WithTop ℝ) → g z = 0) ∧
      (∀ (s : P) (x : WithTop ℝ), x ≤ (L : WithTop ℝ) →
        step2Staircase g L N s x = 0) ∧
      (∀ (s : P) (x : WithTop ℝ), (L : WithTop ℝ) < x →
        |g (s, x) - step2Staircase g L N s x| ≤ ε) := by
  obtain ⟨L, hL⟩ := exists_real_level_eq_zero_of_hasCompactSupport hgsupp
  obtain ⟨N, hzero, happrox⟩ :=
    exists_step2Staircase_approx_at_level_topological hg hε
  exact ⟨L, N, hL, hzero, happrox⟩


/-- A single support level and a single sequence of meshes, independent of
all BERW window indices.  The last bound is deterministic and includes every
window, including the early ones. -/
theorem exists_step2Staircase_approx_sequence_topological
    {β : Type*} [TopologicalSpace β] [CompactSpace β]
    [MeasurableSpace β] [MeasurableSingletonClass β]
    {g : β × WithTop ℝ → ℝ} (hg : Continuous g)
    (hgsupp : HasCompactSupport g) :
    ∃ (L : ℝ) (N : ℕ → ℕ),
      (∀ z : β × WithTop ℝ, z.2 ≤ (L : WithTop ℝ) → g z = 0) ∧
      (∀ q (s : β) (x : WithTop ℝ), x ≤ (L : WithTop ℝ) →
        step2Staircase g L (N q) s x = 0) ∧
      (∀ q (s : β) (x : WithTop ℝ), (L : WithTop ℝ) < x →
        |g (s, x) - step2Staircase g L (N q) s x| ≤ 1 / ((q : ℝ) + 1)) ∧
      (∀ q (m : ℕ) (ξ : ℕ → Window (m + 1) (Fin (m + 1)))
        (pos : Fin (m + 1) → β) (lam memory scale : ℝ),
        |(∫ z, g z ∂disappearancePointMeasure ξ Finset.univ pos
            lam memory scale) -
            ∫ z, step2Staircase g L (N q) z.1 z.2
              ∂disappearancePointMeasure ξ Finset.univ pos lam memory scale| ≤
          (1 / ((q : ℝ) + 1)) *
            (marksAbove ξ Finset.univ pos lam memory scale L).card) := by
  obtain ⟨L, hL⟩ := exists_real_level_eq_zero_of_hasCompactSupport hgsupp
  have hchoice : ∀ q : ℕ, ∃ N : ℕ,
      (∀ (s : β) (x : WithTop ℝ), x ≤ (L : WithTop ℝ) →
        step2Staircase g L N s x = 0) ∧
      (∀ (s : β) (x : WithTop ℝ), (L : WithTop ℝ) < x →
        |g (s, x) - step2Staircase g L N s x| ≤ 1 / ((q : ℝ) + 1)) := by
    intro q
    exact exists_step2Staircase_approx_at_level_topological hg (by positivity)
  choose N hzero happrox using hchoice
  refine ⟨L, N, hL, hzero, happrox, ?_⟩
  intro q m ξ pos lam memory scale
  apply integral_disappearancePointMeasure_approx_le ξ Finset.univ pos
    lam memory scale L (1 / ((q : ℝ) + 1)) (by positivity) g
      (fun z => step2Staircase g L (N q) z.1 z.2) hL
  · rintro ⟨s, x⟩ hx
    exact hzero q s x hx
  · rintro ⟨s, x⟩ hx
    exact happrox q s x hx

lemma tendsto_step2ApproxError :
    Tendsto (fun q : ℕ => 1 / ((q : ℝ) + 1)) atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

end Berw

#print axioms Berw.uniformEquicontinuous_sections_of_compact_left
#print axioms Berw.exists_step2Staircase_approx_at_level_topological
#print axioms Berw.exists_step2Staircase_compactSupport_approx_topological
#print axioms Berw.exists_step2Staircase_approx_sequence_topological
#print axioms Berw.tendsto_step2ApproxError
