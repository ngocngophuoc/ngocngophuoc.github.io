import Berw.TheoremCStep2Approx
import Berw.TheoremCStep1

/-!
# Finite-staircase interface for Theorem C

The mesh staircase has signed successive coefficients.  This file records its
exact representation by `markedTailTest`, proves the measurability and support
facts needed on the Poisson side, and turns joint convergence in distribution
of simple tests into convergence of bounded Laplace expectations.  No limit is
assumed for the actual BERW process.
-/

namespace Berw

open scoped BigOperators BoundedContinuousFunction Topology NNReal ENNReal
open MeasureTheory ProbabilityTheory Set Filter Preorder

set_option autoImplicit false

/-- A marked tail test, with no sign restriction on its coefficients, is the
finite sum of its weighted strict-tail indicators. -/
lemma markedTailTest_eq_sum_strictTailIndicator
    {δ P : Type*} [Fintype δ] (f : δ → P → ℝ) (τ : δ → ℝ)
    (s : P) (x : WithTop ℝ) :
    markedTailTest f τ (s, x) =
      ∑ j, f j s * strictTailIndicator (τ j) x := by
  induction x using WithTop.recTopCoe with
  | top =>
      simp [markedTailTest, tailFWithTop, strictTailIndicator]
  | coe x =>
      simp only [markedTailTest, tailFWithTop_coe, tailF, strictTailIndicator,
        Set.indicator, Set.mem_Ioi, WithTop.coe_lt_coe]
      apply Finset.sum_congr rfl
      intro j hj
      by_cases h : τ j < x <;> simp [h]

/-- The successive signed coefficients of `tailStaircase`, indexed by
`Fin (N+1)`. -/
noncomputable def tailStaircaseCoefficient {P : Type*} (N : ℕ)
    (v : ℕ → P → ℝ) : Fin (N + 1) → P → ℝ :=
  Fin.cases (v 0) (fun k : Fin N => v (k + 1) - v k)

/-- The finite tail staircase is literally a `markedTailTest`, including at
`+∞`.  In particular, the discontinuous strict-tail indicators require no
continuous-indicator substitute. -/
lemma tailStaircase_eq_markedTailTest {P : Type*} (N : ℕ)
    (τ : ℕ → ℝ) (v : ℕ → P → ℝ) (s : P) (x : WithTop ℝ) :
    tailStaircase N τ v s x =
      markedTailTest (tailStaircaseCoefficient N v)
        (fun k : Fin (N + 1) => τ k) (s, x) := by
  rw [markedTailTest_eq_sum_strictTailIndicator]
  unfold tailStaircase tailStaircaseCoefficient
  rw [Fin.sum_univ_succ]
  simp only [Fin.cases_zero, Fin.cases_succ, Fin.val_succ, Fin.val_zero]
  congr 1
  symm
  exact Fin.sum_univ_eq_sum_range
    (fun k : ℕ => (v (k + 1) s - v k s) * strictTailIndicator (τ (k + 1)) x) N

/-- Exact actual-configuration integral of a finite staircase, with arbitrary
observed label set and signed coefficients. -/
lemma integral_disappearancePointMeasure_tailStaircase
    {m : ℕ} {ι P : Type*} [DecidableEq ι] [MeasurableSpace P]
    [MeasurableSingletonClass P]
    (ξ : ℕ → Window (m + 1) ι) (I : Finset ι) (pos : ι → P)
    (lam memory scale : ℝ) (N : ℕ) (τ : ℕ → ℝ) (v : ℕ → P → ℝ) :
    (∫ z, tailStaircase N τ v z.1 z.2
        ∂disappearancePointMeasure ξ I pos lam memory scale) =
      ∑ i ∈ I, tailStaircase N τ v (pos i)
        (rescaledDeathTime lam memory scale (familyDeath ξ i)) := by
  exact integral_disappearancePointMeasure_any ξ I pos lam memory scale _

/-- The same actual integral written in the finite linear-combination form
used after joint convergence of the simple marked tail tests. -/
lemma integral_disappearancePointMeasure_tailStaircase_eq_sum
    {m : ℕ} {ι P : Type*} [DecidableEq ι] [MeasurableSpace P]
    [MeasurableSingletonClass P]
    (ξ : ℕ → Window (m + 1) ι) (I : Finset ι) (pos : ι → P)
    (lam memory scale : ℝ) (N : ℕ) (τ : ℕ → ℝ) (v : ℕ → P → ℝ) :
    (∫ z, tailStaircase N τ v z.1 z.2
        ∂disappearancePointMeasure ξ I pos lam memory scale) =
      ∑ k : Fin (N + 1), ∫ z,
        tailStaircaseCoefficient N v k z.1 *
          strictTailIndicator (τ k) z.2
        ∂disappearancePointMeasure ξ I pos lam memory scale := by
  classical
  rw [integral_disappearancePointMeasure_tailStaircase]
  simp_rw [tailStaircase_eq_markedTailTest,
    markedTailTest_eq_sum_strictTailIndicator]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k hk
  rw [integral_disappearancePointMeasure_any]

lemma measurable_strictTailIndicator (τ : ℝ) :
    Measurable (strictTailIndicator τ) := by
  unfold strictTailIndicator
  exact measurable_const.indicator measurableSet_Ioi

/-- Measurability of a signed finite staircase follows from measurability of
its cell sections, not from continuity of the height indicators. -/
lemma measurable_tailStaircase {P : Type*} [MeasurableSpace P]
    (N : ℕ) (τ : ℕ → ℝ) (v : ℕ → P → ℝ)
    (hv : ∀ k ≤ N, Measurable (v k)) :
    Measurable (fun z : P × WithTop ℝ => tailStaircase N τ v z.1 z.2) := by
  unfold tailStaircase
  apply Measurable.add
  · exact ((hv 0 (Nat.zero_le N)).comp measurable_fst).mul
      ((measurable_strictTailIndicator (τ 0)).comp measurable_snd)
  · apply Finset.measurable_sum
    intro k hk
    apply Measurable.mul
    · exact (((hv (k + 1) (Nat.succ_le_of_lt (Finset.mem_range.mp hk))).sub
        (hv k (Nat.le_of_lt (Finset.mem_range.mp hk)))).comp measurable_fst)
    · exact (measurable_strictTailIndicator (τ (k + 1))).comp measurable_snd

lemma measurable_step2Staircase
    {P : Type*} [TopologicalSpace P] [MeasurableSpace P] [BorelSpace P]
    {g : P × WithTop ℝ → ℝ} (hg : Continuous g) (L : ℝ) (N : ℕ) :
    Measurable (fun z : P × WithTop ℝ => step2Staircase g L N z.1 z.2) := by
  apply measurable_tailStaircase
  intro k hk
  exact (continuous_step2Section hg L N k).measurable

/-- The mesh staircase of a nonnegative function is nonnegative.  The proof
uses its cell values, so no false assertion that all successive differences
are nonnegative is made. -/
lemma step2Staircase_nonneg {P : Type*} {g : P × WithTop ℝ → ℝ}
    (hg : ∀ z, 0 ≤ g z) (L : ℝ) (N : ℕ) (s : P) (x : WithTop ℝ) :
    0 ≤ step2Staircase g L N s x := by
  by_cases hx : x ≤ (L : WithTop ℝ)
  · rw [step2Staircase_eq_zero_of_le hx]
  · have hx' : (L : WithTop ℝ) < x := lt_of_not_ge hx
    obtain ⟨j, hjN, hleft, hright, hdist⟩ := exists_step2_cell hx'
    rw [step2Staircase_eq_section_of_cell hjN hleft hright]
    exact hg _

/-- Vanishing at and below a finite height gives the mesh staircase compact
support whenever the position space is compact.  Continuity in height is not
needed for this support statement. -/
lemma hasCompactSupport_step2Staircase
    {P : Type*} [TopologicalSpace P] [CompactSpace P]
    (g : P × WithTop ℝ → ℝ) (L : ℝ) (N : ℕ) :
    HasCompactSupport (fun z : P × WithTop ℝ => step2Staircase g L N z.1 z.2) := by
  apply HasCompactSupport.intro'
    (isCompact_univ.prod (isCompact_withTop_Ici L))
    (isClosed_univ.prod isClosed_Ici)
  intro z hz
  apply step2Staircase_eq_zero_of_le
  apply le_of_not_gt
  intro hLz
  exact hz ⟨Set.mem_univ _, hLz.le⟩

/-- The bounded continuous extension of `x ↦ exp (-x)` from `[0,∞)` to the
whole real line.  It is the correct bounded test for nonnegative staircase
integrals with signed coefficient representations. -/
noncomputable def expNegNonneg (x : ℝ) : ℝ := Real.exp (-(max x 0))

@[simp] lemma expNegNonneg_of_nonneg {x : ℝ} (hx : 0 ≤ x) :
    expNegNonneg x = Real.exp (-x) := by simp [expNegNonneg, max_eq_left hx]

lemma continuous_expNegNonneg : Continuous expNegNonneg := by
  exact Real.continuous_exp.comp ((continuous_id.max continuous_const).neg)

lemma expNegNonneg_mem_Icc (x : ℝ) : expNegNonneg x ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr ?_⟩
  exact neg_nonpos.mpr (le_max_right _ _)

/-- `exp (-x)` on nonnegative arguments, as a bounded continuous map on `ℝ`. -/
noncomputable def expNegNonnegBCF : ℝ →ᵇ ℝ := by
  apply BoundedContinuousFunction.mkOfBound
    ⟨expNegNonneg, continuous_expNegNonneg⟩ 2
  intro x y
  rw [Real.dist_eq]
  change |expNegNonneg x - expNegNonneg y| ≤ 2
  obtain ⟨hx0, hx1⟩ := expNegNonneg_mem_Icc x
  obtain ⟨hy0, hy1⟩ := expNegNonneg_mem_Icc y
  have habs : |expNegNonneg x - expNegNonneg y| ≤
      |expNegNonneg x| + |expNegNonneg y| := abs_sub _ _
  rw [abs_of_nonneg hx0, abs_of_nonneg hy0] at habs
  linarith

@[simp] lemma expNegNonnegBCF_apply (x : ℝ) :
    expNegNonnegBCF x = expNegNonneg x := rfl

/-- Bounded-continuous expectations for convergence in distribution, with the
source probability spaces allowed to vary along the filter. -/
lemma tendsto_integral_BCF_of_tendstoInDistribution_eqOn
    {γ : Type*} {Ω : γ → Type*} {Ω' : Type*} {l : Filter γ}
    [∀ n, MeasurableSpace (Ω n)] [MeasurableSpace Ω']
    (μ : ∀ n, Measure (Ω n)) (ν : Measure Ω') [∀ n, IsProbabilityMeasure (μ n)]
    [IsProbabilityMeasure ν] {X : ∀ n, Ω n → ℝ} {Z : Ω' → ℝ}
    (h : TendstoInDistribution X l Z μ ν) (F : ℝ →ᵇ ℝ) :
    Tendsto (fun n => ∫ ω, F (X n ω) ∂μ n) l
      (𝓝 (∫ ω, F (Z ω) ∂ν)) := by
  have ht := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp h.tendsto) F
  simp only [ProbabilityMeasure.coe_mk] at ht
  have heq : (fun n => ∫ r, F r ∂(μ n).map (X n)) =
      (fun n => ∫ ω, F (X n ω) ∂μ n) := by
    funext n
    exact integral_map (h.forall_aemeasurable n) F.continuous.aestronglyMeasurable
  rw [heq, integral_map h.aemeasurable_limit F.continuous.aestronglyMeasurable] at ht
  exact ht

/-- Once a sequence of nonnegative real staircase integrals is proved to
converge in distribution, its actual Laplace expectations converge.  This is
bounded continuous mapping; it does not assume the distributional input. -/
theorem tendsto_integral_exp_neg_of_tendstoInDistribution_nonneg
    {γ : Type*} {Ω : γ → Type*} {Ω' : Type*} {l : Filter γ}
    [∀ n, MeasurableSpace (Ω n)] [MeasurableSpace Ω']
    (μ : ∀ n, Measure (Ω n)) (ν : Measure Ω') [∀ n, IsProbabilityMeasure (μ n)]
    [IsProbabilityMeasure ν] {X : ∀ n, Ω n → ℝ} {Z : Ω' → ℝ}
    (h : TendstoInDistribution X l Z μ ν)
    (hX : ∀ n ω, 0 ≤ X n ω) (hZ : ∀ ω, 0 ≤ Z ω) :
    Tendsto (fun n => ∫ ω, Real.exp (-(X n ω)) ∂μ n) l
      (𝓝 (∫ ω, Real.exp (-(Z ω)) ∂ν)) := by
  have ht := tendsto_integral_BCF_of_tendstoInDistribution_eqOn μ ν h expNegNonnegBCF
  have hXe : (fun n => ∫ ω, expNegNonnegBCF (X n ω) ∂μ n) =
      (fun n => ∫ ω, Real.exp (-(X n ω)) ∂μ n) := by
    funext n
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun ω => expNegNonneg_of_nonneg (hX n ω)
  have hZe : (∫ ω, expNegNonnegBCF (Z ω) ∂ν) =
      ∫ ω, Real.exp (-(Z ω)) ∂ν := by
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun ω => expNegNonneg_of_nonneg (hZ ω)
  rwa [hXe, hZe] at ht

/-- Finite signed linear combinations are continuous.  Hence joint
convergence of all simple tail-test integrals yields the Laplace limit of a
nonnegative finite staircase, with no nonnegativity requirement on the
successive coefficients themselves. -/
theorem tendsto_integral_exp_neg_sum_of_tendstoInDistribution
    {γ : Type*} {Ω : γ → Type*} {Ω' δ : Type*} {l : Filter γ} [Fintype δ]
    [∀ n, MeasurableSpace (Ω n)] [MeasurableSpace Ω']
    (μ : ∀ n, Measure (Ω n)) (ν : Measure Ω') [∀ n, IsProbabilityMeasure (μ n)]
    [IsProbabilityMeasure ν] (X : ∀ n, Ω n → δ → ℝ) (Z : Ω' → δ → ℝ)
    (h : TendstoInDistribution X l Z μ ν) (c : δ → ℝ)
    (hX : ∀ n ω, 0 ≤ ∑ j, c j * X n ω j)
    (hZ : ∀ ω, 0 ≤ ∑ j, c j * Z ω j) :
    Tendsto (fun n => ∫ ω, Real.exp (-(∑ j, c j * X n ω j)) ∂μ n) l
      (𝓝 (∫ ω, Real.exp (-(∑ j, c j * Z ω j)) ∂ν)) := by
  have hc : Continuous (fun x : δ → ℝ => ∑ j, c j * x j) := by
    apply continuous_finsetSum
    intro j hj
    exact continuous_const.mul (continuous_apply j)
  have hd := h.continuous_comp hc
  exact tendsto_integral_exp_neg_of_tendstoInDistribution_nonneg μ ν hd hX hZ


section NonnegativeVectorLaplace

variable {δ : Type*} [Fintype δ]

/-- Real dot product on finite nonnegative vectors. -/
noncomputable def nnDotProduct (c x : δ → ℝ≥0) : ℝ :=
  ∑ j, (c j : ℝ) * (x j : ℝ)

lemma nnDotProduct_nonneg (c x : δ → ℝ≥0) : 0 ≤ nnDotProduct c x := by
  apply Finset.sum_nonneg
  intro j hj
  positivity

lemma continuous_nnDotProduct (c : δ → ℝ≥0) :
    Continuous (nnDotProduct c) := by
  apply continuous_finsetSum
  intro j hj
  exact continuous_const.mul (NNReal.continuous_coe.comp (continuous_apply j))

/-- The bounded Laplace exponential on the finite nonnegative quadrant. -/
noncomputable def nnLaplaceBCF (c : δ → ℝ≥0) : (δ → ℝ≥0) →ᵇ ℝ := by
  apply BoundedContinuousFunction.mkOfBound
    ⟨fun x => expNegNonneg (nnDotProduct c x),
      continuous_expNegNonneg.comp (continuous_nnDotProduct c)⟩ 2
  intro x y
  rw [Real.dist_eq]
  change |expNegNonneg (nnDotProduct c x) - expNegNonneg (nnDotProduct c y)| ≤ 2
  obtain ⟨hx0, hx1⟩ := expNegNonneg_mem_Icc (nnDotProduct c x)
  obtain ⟨hy0, hy1⟩ := expNegNonneg_mem_Icc (nnDotProduct c y)
  have habs : |expNegNonneg (nnDotProduct c x) - expNegNonneg (nnDotProduct c y)| ≤
      |expNegNonneg (nnDotProduct c x)| + |expNegNonneg (nnDotProduct c y)| :=
    abs_sub _ _
  rw [abs_of_nonneg hx0, abs_of_nonneg hy0] at habs
  linarith

@[simp] lemma nnLaplaceBCF_apply (c x : δ → ℝ≥0) :
    nnLaplaceBCF c x = expNegNonneg (nnDotProduct c x) := rfl

lemma nnLaplaceBCF_eq_exp (c x : δ → ℝ≥0) :
    nnLaplaceBCF c x = Real.exp (-(nnDotProduct c x)) := by
  exact expNegNonneg_of_nonneg (nnDotProduct_nonneg c x)

lemma nnDotProduct_zero (x : δ → ℝ≥0) : nnDotProduct 0 x = 0 := by
  simp [nnDotProduct]

lemma nnDotProduct_add (c d x : δ → ℝ≥0) :
    nnDotProduct (c + d) x = nnDotProduct c x + nnDotProduct d x := by
  simp only [nnDotProduct, Pi.add_apply, NNReal.coe_add, add_mul, Finset.sum_add_distrib]

lemma nnLaplaceBCF_zero : nnLaplaceBCF (δ := δ) 0 = 1 := by
  ext x
  rw [nnLaplaceBCF_eq_exp, nnDotProduct_zero, neg_zero, Real.exp_zero]
  rfl

lemma nnLaplaceBCF_add (c d : δ → ℝ≥0) :
    nnLaplaceBCF (c + d) = nnLaplaceBCF c * nnLaplaceBCF d := by
  ext x
  rw [nnLaplaceBCF_eq_exp, BoundedContinuousFunction.mul_apply,
    nnLaplaceBCF_eq_exp, nnLaplaceBCF_eq_exp, nnDotProduct_add, ← Real.exp_add]
  congr 1
  ring

lemma nnDotProduct_single [DecidableEq δ] (j : δ) (x : δ → ℝ≥0) :
    nnDotProduct (Pi.single j 1) x = (x j : ℝ) := by
  classical
  simp only [nnDotProduct, Pi.single_apply]
  rw [Finset.sum_eq_single j]
  · simp
  · intro b hb hbj
    simp [hbj]
  · simp

/-- The real star-subalgebra generated by all nonnegative Laplace
exponentials.  Star is trivial on real-valued functions. -/
noncomputable def nnLaplaceAlgebra : StarSubalgebra ℝ ((δ → ℝ≥0) →ᵇ ℝ) where
  toSubalgebra := Algebra.adjoin ℝ (Set.range nnLaplaceBCF)
  star_mem' := by
    intro f hf
    have hstar : star f = f := by
      ext x
      simp
    rwa [hstar]

lemma mem_span_of_mem_nnLaplaceAlgebra {f : (δ → ℝ≥0) →ᵇ ℝ}
    (hf : f ∈ nnLaplaceAlgebra) :
    f ∈ Submodule.span ℝ (Set.range nnLaplaceBCF) := by
  change f ∈ Algebra.adjoin ℝ (Set.range nnLaplaceBCF) at hf
  have hclosure :
      ((Submonoid.closure (Set.range (nnLaplaceBCF (δ := δ))) :
        Submonoid ((δ → ℝ≥0) →ᵇ ℝ)) : Set ((δ → ℝ≥0) →ᵇ ℝ)) =
      Set.range nnLaplaceBCF := by
    apply Set.Subset.antisymm
    · intro g hg
      induction hg using Submonoid.closure_induction with
      | mem g hg => exact hg
      | one => exact ⟨0, nnLaplaceBCF_zero⟩
      | mul g h _ _ gh hh =>
          obtain ⟨c, rfl⟩ := gh
          obtain ⟨d, rfl⟩ := hh
          exact ⟨c + d, nnLaplaceBCF_add c d⟩
    · exact Submonoid.subset_closure
  change f ∈ (Algebra.adjoin ℝ (Set.range nnLaplaceBCF)).toSubmodule at hf
  rw [Algebra.adjoin_eq_span, hclosure] at hf
  exact hf

/-- Tightness on a finite nonnegative product follows from tightness of
all coordinate laws.  The compact test set is an explicit finite rectangle. -/
theorem isTightMeasureSet_range_of_nn_coordinate
    {γ : Type*} (ρ : γ → Measure (δ → ℝ≥0))
    (htight : ∀ j : δ, IsTightMeasureSet
      {η : Measure ℝ≥0 | ∃ n, (ρ n).map (fun x => x j) = η}) :
    IsTightMeasureSet (Set.range ρ) := by
  classical
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
  intro ε hε
  let e : ℝ≥0∞ := ε / ((Fintype.card δ + 1 : ℕ) : ℝ≥0∞)
  have he : 0 < e := ENNReal.div_pos hε.ne' (ENNReal.natCast_ne_top _)
  have hcoord : ∀ j : δ, ∃ K : Set ℝ≥0, IsCompact K ∧
      ∀ η ∈ {η : Measure ℝ≥0 | ∃ n, (ρ n).map (fun x => x j) = η},
        η (Kᶜ) ≤ e := by
    intro j
    exact isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp (htight j) e he
  choose K hKcomp hKbound using hcoord
  refine ⟨Set.univ.pi K, isCompact_univ_pi hKcomp, ?_⟩
  intro η hη
  obtain ⟨n, rfl⟩ := hη
  have hmap (j : δ) : ((ρ n).map (fun x => x j)) ((K j)ᶜ) =
      ρ n ((fun x => x j) ⁻¹' (K j)ᶜ) := by
    exact Measure.map_apply (measurable_pi_apply j) (hKcomp j).measurableSet.compl
  have hsub : (Set.univ.pi K)ᶜ ⊆
      ⋃ j : δ, (fun x : δ → ℝ≥0 => x j) ⁻¹' (K j)ᶜ := by
    intro x hx
    simp only [Set.mem_compl_iff, Set.mem_univ_pi, not_forall] at hx
    obtain ⟨j, hj⟩ := hx
    simp only [Set.mem_iUnion, Set.mem_preimage, Set.mem_compl_iff]
    exact ⟨j, hj⟩
  calc
    ρ n (Set.univ.pi K)ᶜ ≤
        ρ n (⋃ j : δ, (fun x : δ → ℝ≥0 => x j) ⁻¹' (K j)ᶜ) :=
      measure_mono hsub
    _ ≤ ∑ j : δ, ρ n ((fun x : δ → ℝ≥0 => x j) ⁻¹' (K j)ᶜ) := by
      have h := measure_biUnion_finset_le (μ := ρ n) Finset.univ
        (fun j : δ => (fun x : δ → ℝ≥0 => x j) ⁻¹' (K j)ᶜ)
      simpa using h
    _ ≤ ∑ _j : δ, e := by
      apply Finset.sum_le_sum
      intro j hj
      have hb := hKbound j ((ρ n).map (fun x => x j)) ⟨n, rfl⟩
      simpa only [hmap j] using hb
    _ = (Fintype.card δ : ℝ≥0∞) * e := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ ≤ (((Fintype.card δ + 1 : ℕ) : ℝ≥0∞)) * e := by
      gcongr
      exact_mod_cast Nat.le_succ (Fintype.card δ)
    _ = ε := by
      dsimp only [e]
      apply ENNReal.mul_div_cancel
      · exact_mod_cast (Nat.succ_ne_zero (Fintype.card δ))
      · exact ENNReal.natCast_ne_top _

/-- **Laplace convergence theorem on a finite nonnegative quadrant.**  Tight
image laws and convergence of every nonnegative-vector Laplace transform imply
joint convergence in distribution.  The proof uses the separating real
subalgebra generated by the Laplace exponentials; no scalar-marginal-only
hypothesis is allowed in the conclusion. -/
theorem tendstoInDistribution_nn_of_laplace
    {γ : Type*} {Ω : γ → Type*} {Ω' : Type*} {l : Filter γ}
    [DecidableEq δ] [∀ n, MeasurableSpace (Ω n)] [MeasurableSpace Ω']
    (μ : ∀ n, Measure (Ω n)) (ν : Measure Ω') [∀ n, IsProbabilityMeasure (μ n)]
    [IsProbabilityMeasure ν] (X : ∀ n, Ω n → (δ → ℝ≥0)) (Z : Ω' → (δ → ℝ≥0))
    (hX : ∀ n, AEMeasurable (X n) (μ n)) (hZ : AEMeasurable Z ν)
    (htight : IsTightMeasureSet
      {ρ : Measure (δ → ℝ≥0) | ∃ n, (μ n).map (X n) = ρ})
    (hlap : ∀ c : δ → ℝ≥0,
      Tendsto (fun n => ∫ ω, Real.exp (-(nnDotProduct c (X n ω))) ∂μ n) l
        (𝓝 (∫ ω, Real.exp (-(nnDotProduct c (Z ω))) ∂ν))) :
    TendstoInDistribution X l Z μ ν := by
  let P : γ → ProbabilityMeasure (δ → ℝ≥0) := fun n =>
    ⟨(μ n).map (X n), Measure.isProbabilityMeasure_map (hX n)⟩
  let P0 : ProbabilityMeasure (δ → ℝ≥0) :=
    ⟨ν.map Z, Measure.isProbabilityMeasure_map hZ⟩
  have hlaw (c : δ → ℝ≥0) :
      Tendsto (fun n => ∫ x, nnLaplaceBCF c x ∂(P n : Measure (δ → ℝ≥0))) l
        (𝓝 (∫ x, nnLaplaceBCF c x ∂(P0 : Measure (δ → ℝ≥0)))) := by
    have hm (n : γ) :
        (∫ x, nnLaplaceBCF c x ∂(P n : Measure (δ → ℝ≥0))) =
          ∫ ω, Real.exp (-(nnDotProduct c (X n ω))) ∂μ n := by
      change (∫ x, nnLaplaceBCF c x ∂(μ n).map (X n)) = _
      calc
        _ = ∫ ω, nnLaplaceBCF c (X n ω) ∂μ n :=
          integral_map (hX n) (nnLaplaceBCF c).continuous.aestronglyMeasurable
        _ = _ := by
          apply integral_congr_ae
          exact Filter.Eventually.of_forall fun ω => nnLaplaceBCF_eq_exp c (X n ω)
    have hm0 : (∫ x, nnLaplaceBCF c x ∂(P0 : Measure (δ → ℝ≥0))) =
        ∫ ω, Real.exp (-(nnDotProduct c (Z ω))) ∂ν := by
      change (∫ x, nnLaplaceBCF c x ∂ν.map Z) = _
      calc
        _ = ∫ ω, nnLaplaceBCF c (Z ω) ∂ν :=
          integral_map hZ (nnLaplaceBCF c).continuous.aestronglyMeasurable
        _ = _ := by
          apply integral_congr_ae
          exact Filter.Eventually.of_forall fun ω => nnLaplaceBCF_eq_exp c (Z ω)
    simp only [hm, hm0]
    exact hlap c
  have hall : ∀ g ∈ (nnLaplaceAlgebra (δ := δ)),
      Tendsto (fun n => ∫ x, g x ∂(P n : Measure (δ → ℝ≥0))) l
        (𝓝 (∫ x, g x ∂(P0 : Measure (δ → ℝ≥0)))) := by
    intro g hg
    have hgspan := mem_span_of_mem_nnLaplaceAlgebra hg
    refine Submodule.span_induction
      (s := Set.range (nnLaplaceBCF (δ := δ)))
      (p := fun g _ =>
        Tendsto (fun n => ∫ x, g x ∂(P n : Measure (δ → ℝ≥0))) l
          (𝓝 (∫ x, g x ∂(P0 : Measure (δ → ℝ≥0))))) ?_ ?_ ?_ ?_ hgspan
    · intro f hf
      obtain ⟨c, rfl⟩ := hf
      exact hlaw c
    · simpa using (tendsto_const_nhds :
        Tendsto (fun _ : γ => (0 : ℝ)) l (𝓝 0))
    · intro f g _ _ hf hg
      have hadd := hf.add hg
      simpa only [BoundedContinuousFunction.add_apply,
        integral_add (f.integrable _) (g.integrable _)] using hadd
    · intro r f _ hf
      have hmul := hf.const_mul r
      simpa only [BoundedContinuousFunction.smul_apply, smul_eq_mul,
        integral_const_mul] using hmul
  have hsep : ((nnLaplaceAlgebra (δ := δ)).map
      (BoundedContinuousFunction.toContinuousMapStarₐ ℝ)).SeparatesPoints := by
    intro x y hxy
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hxy
    let c : δ → ℝ≥0 := Pi.single j 1
    have hne : nnLaplaceBCF c x ≠ nnLaplaceBCF c y := by
      intro heq
      apply hj
      apply NNReal.coe_injective
      have hexp : Real.exp (-(nnDotProduct c x)) =
          Real.exp (-(nnDotProduct c y)) := by
        simpa only [nnLaplaceBCF_eq_exp] using heq
      have hdot : nnDotProduct c x = nnDotProduct c y := by
        exact neg_injective (Real.exp_injective hexp)
      simpa only [c, nnDotProduct_single] using hdot
    use nnLaplaceBCF c
    simp only [StarSubalgebra.coe_toSubalgebra, StarSubalgebra.coe_map, Set.mem_image,
      SetLike.mem_coe, exists_exists_and_eq_and, ne_eq]
    refine ⟨⟨nnLaplaceBCF c, ?_, rfl⟩, hne⟩
    change nnLaplaceBCF c ∈ Algebra.adjoin ℝ (Set.range nnLaplaceBCF)
    exact Algebra.subset_adjoin ⟨c, rfl⟩
  refine ⟨hX, hZ, ?_⟩
  apply ProbabilityMeasure.tendsto_of_tight_of_separatesPoints ℝ
    (μ := P) (μ₀ := P0) (A := nnLaplaceAlgebra)
  · simpa only [P, ProbabilityMeasure.coe_mk] using htight
  · exact hsep
  · exact hall


/-- Source-space form of the Laplace convergence theorem, with tightness
required only for each actual coordinate law. -/
theorem tendstoInDistribution_nn_of_laplace_of_coordinate_tight
    {γ : Type*} {Ω : γ → Type*} {Ω' : Type*} {l : Filter γ}
    [DecidableEq δ] [∀ n, MeasurableSpace (Ω n)] [MeasurableSpace Ω']
    (μ : ∀ n, Measure (Ω n)) (ν : Measure Ω') [∀ n, IsProbabilityMeasure (μ n)]
    [IsProbabilityMeasure ν] (X : ∀ n, Ω n → (δ → ℝ≥0)) (Z : Ω' → (δ → ℝ≥0))
    (hX : ∀ n, AEMeasurable (X n) (μ n)) (hZ : AEMeasurable Z ν)
    (hcoord : ∀ j : δ, IsTightMeasureSet
      {η : Measure ℝ≥0 | ∃ n, (μ n).map (fun ω => X n ω j) = η})
    (hlap : ∀ c : δ → ℝ≥0,
      Tendsto (fun n => ∫ ω, Real.exp (-(nnDotProduct c (X n ω))) ∂μ n) l
        (𝓝 (∫ ω, Real.exp (-(nnDotProduct c (Z ω))) ∂ν))) :
    TendstoInDistribution X l Z μ ν := by
  apply tendstoInDistribution_nn_of_laplace μ ν X Z hX hZ ?_ hlap
  apply isTightMeasureSet_range_of_nn_coordinate
  intro j
  have hset : {η : Measure ℝ≥0 |
      ∃ n, ((μ n).map (X n)).map (fun x => x j) = η} =
      {η : Measure ℝ≥0 | ∃ n, (μ n).map (fun ω => X n ω j) = η} := by
    ext η
    apply exists_congr
    intro n
    rw [AEMeasurable.map_map_of_aemeasurable
      (measurable_pi_apply j).aemeasurable (hX n)]
    rfl
  rw [hset]
  exact hcoord j


/-- Full Laplace-to-finite-staircase interface.  Nonnegative joint transforms
and coordinate tightness give convergence for a signed linear combination,
provided that the combination itself is nonnegative on the actual and target
paths (as it is for a staircase of a nonnegative test). -/
theorem tendsto_integral_exp_neg_sum_nn_of_laplace_of_coordinate_tight
    {γ : Type*} {Ω : γ → Type*} {Ω' : Type*} {l : Filter γ}
    [DecidableEq δ] [∀ n, MeasurableSpace (Ω n)] [MeasurableSpace Ω']
    (μ : ∀ n, Measure (Ω n)) (ν : Measure Ω') [∀ n, IsProbabilityMeasure (μ n)]
    [IsProbabilityMeasure ν] (X : ∀ n, Ω n → (δ → ℝ≥0)) (Z : Ω' → (δ → ℝ≥0))
    (hX : ∀ n, AEMeasurable (X n) (μ n)) (hZ : AEMeasurable Z ν)
    (hcoord : ∀ j : δ, IsTightMeasureSet
      {η : Measure ℝ≥0 | ∃ n, (μ n).map (fun ω => X n ω j) = η})
    (hlap : ∀ c : δ → ℝ≥0,
      Tendsto (fun n => ∫ ω, Real.exp (-(nnDotProduct c (X n ω))) ∂μ n) l
        (𝓝 (∫ ω, Real.exp (-(nnDotProduct c (Z ω))) ∂ν)))
    (c : δ → ℝ)
    (hsumX : ∀ n ω, 0 ≤ ∑ j, c j * (X n ω j : ℝ))
    (hsumZ : ∀ ω, 0 ≤ ∑ j, c j * (Z ω j : ℝ)) :
    Tendsto (fun n => ∫ ω, Real.exp (-(∑ j, c j * (X n ω j : ℝ))) ∂μ n) l
      (𝓝 (∫ ω, Real.exp (-(∑ j, c j * (Z ω j : ℝ))) ∂ν)) := by
  have hdist := tendstoInDistribution_nn_of_laplace_of_coordinate_tight
    μ ν X Z hX hZ hcoord hlap
  have hcoe : Continuous (fun x : δ → ℝ≥0 => fun j => (x j : ℝ)) := by
    apply continuous_pi
    intro j
    exact NNReal.continuous_coe.comp (continuous_apply j)
  have hreal := hdist.continuous_comp hcoe
  exact tendsto_integral_exp_neg_sum_of_tendstoInDistribution
    μ ν _ _ hreal c hsumX hsumZ

end NonnegativeVectorLaplace

end Berw
