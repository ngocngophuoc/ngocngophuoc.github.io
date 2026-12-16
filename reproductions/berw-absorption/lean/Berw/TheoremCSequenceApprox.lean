import Berw.TheoremCCompactLimit
import Berw.TheoremCFiniteStaircase
import Berw.CompactMoments

/-!
# Sequence-level approximation for Theorem C

Actual-path tightness and approximation after the finite marked-tail limit.
No unfinished arbitrary compact-support theorem is imported.
-/

namespace Berw

open scoped BigOperators BoundedContinuousFunction Topology NNReal ENNReal
open MeasureTheory ProbabilityTheory Set Filter Preorder

set_option autoImplicit false
set_option maxHeartbeats 800000

local instance sequenceWindowMeasurableSpace (m : ℕ) (ι : Type*) :
    MeasurableSpace (Window m ι) := ⊤

/-- The positive root of the R25 equation is unique. -/
lemma lambda_unique_of_roots_sequence {p lam mu : ℝ} (hp : 0 < p) (hp1 : p < 1)
    (hlam : 0 < lam) (hlamroot : p * (Real.exp lam - 1) = lam)
    (hmu : 0 < mu) (hmuroot : p * (Real.exp mu - 1) = mu) : lam = mu := by
  exact (exists_unique_lambda hp hp1).unique ⟨hlam, hlamroot⟩ ⟨hmu, hmuroot⟩

/-- Tightness, over all window indices including the early ones, of every
bounded finite family of actual nonnegative marked-tail integrals. -/
theorem isTightMeasureSet_actualTailVector_sequence
    {p B M : ℝ} {α δ β : Type*} [Fintype α] [DecidableEq α]
    [Fintype δ] [DecidableEq δ] [MeasurableSpace β] [MeasurableSingletonClass β]
    (hp : 0 < p) (hp1 : p < 1) (hB : 0 < B) (hM : 0 < M)
    (lam : ℝ) (hlam : 0 < lam) (hlamroot : p * (Real.exp lam - 1) = lam)
    (a : ℕ → ℝ) (ha : Tendsto a atTop atTop)
    (ha_le : ∀ m, a m ≤ (((m + 1 : ℕ) : ℝ)))
    (J : ℕ → Finset ℕ)
    (hJ : ∀ m, ∀ j ∈ J m, 1 ≤ j ∧ j ≤ m + 1)
    (pos : (m : ℕ) → Fin (m + 1) → β)
    (f : α → δ → β → ℝ) (τ : δ → ℝ) (C : α → δ → ℝ) (L : ℝ)
    (hf : ∀ r k s, 0 ≤ f r k s) (hC : ∀ r k s, f r k s ≤ C r k)
    (hC0 : ∀ r k, 0 ≤ C r k) (hL : ∀ k, L ≤ τ k)
    (hV : ∀ m, ∑ j ∈ J m, weight p lam ((j : ℝ) / (((m + 1 : ℕ) : ℝ))) ≤
      M * a m) :
    IsTightMeasureSet {ρ : Measure (NonnegativeRealVector α) | ∃ m,
      ρ = (selectedBerwPathMeasure hp.le hp1.le m (J m)).map
        (fun ξ => (⟨fun r =>
          ∫ z, markedTailTest (f r) τ z ∂disappearancePointMeasure ξ
            Finset.univ (pos m) lam (((m + 1 : ℕ) : ℝ)) (a m),
          fun r => integral_nonneg (fun z => markedTailTest_nonneg (f r) τ (hf r) z)⟩ :
          NonnegativeRealVector α)) } := by
  let R : ℝ := max B |L|
  have hR : 0 < R := lt_of_lt_of_le hB (le_max_left _ _)
  let X : ∀ m, (ℕ → Window (m + 1) (Fin (m + 1))) → α → ℝ := fun m ξ r =>
    ∫ z, markedTailTest (f r) τ z ∂disappearancePointMeasure ξ Finset.univ (pos m)
      lam (((m + 1 : ℕ) : ℝ)) (a m)
  let N : ∀ m, (ℕ → Window (m + 1) (Fin (m + 1))) → ℝ := fun m ξ =>
    (marksAbove ξ Finset.univ (pos m) lam (((m + 1 : ℕ) : ℝ)) (a m) L).card
  have hX0 : ∀ m ξ r, 0 ≤ X m ξ r := fun m ξ r =>
    integral_nonneg (fun z => markedTailTest_nonneg (f r) τ (hf r) z)
  have hcs0 : ∀ r, 0 ≤ ∑ k, C r k := fun r => Finset.sum_nonneg fun k _ => hC0 r k
  let D : ℝ := 1 + ∑ r, ∑ k, C r k
  have hD : 0 < D := by
    dsimp [D]
    have hs : 0 ≤ ∑ r, ∑ k, C r k := Finset.sum_nonneg fun r _ => hcs0 r
    linarith
  have hbound : ∀ m ξ, ‖nonnegativeRealVectorOf (X m ξ) (hX0 m ξ)‖ ≤ D * N m ξ := by
    intro m ξ
    have hN0 : 0 ≤ N m ξ := by exact Nat.cast_nonneg _
    have hDN0 : 0 ≤ D * N m ξ := mul_nonneg hD.le hN0
    apply (pi_norm_le_iff_of_nonneg hDN0).2
    intro r
    change |X m ξ r| ≤ D * N m ξ
    rw [abs_of_nonneg (hX0 m ξ r)]
    have hbase : X m ξ r ≤ (∑ k, C r k) * N m ξ :=
      integral_markedTailTest_le_card_marksAbove (f r) τ (C r) L (hC r) (hC0 r)
        hL ξ (pos m) lam (a m)
    refine hbase.trans (mul_le_mul_of_nonneg_right ?_ hN0)
    have hr : (∑ k, C r k) ≤ ∑ r, ∑ k, C r k :=
      Finset.single_le_sum (fun q _ => hcs0 q) (Finset.mem_univ r)
    dsimp [D]
    linarith
  have htail' : ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, ∀ m,
      (selectedBerwPathMeasure hp.le hp1.le m (J m)).real {ξ | K < N m ξ} ≤ ε := by
    intro ε hε
    obtain ⟨lam', hlam', hlamroot', htail⟩ := exists_uniform_marksAbove_tail_of_theoremB
      hp hp1 hR hM a ha ha_le J hJ pos L (le_max_right _ |L|) hε
    have heq : lam' = lam := lambda_unique_of_roots_sequence hp hp1 hlam' hlamroot'
      hlam hlamroot
    subst lam'
    obtain ⟨K, hK⟩ := htail hV
    refine ⟨(K : ℝ), fun m => ?_⟩
    have heq : {ξ | (K : ℝ) < N m ξ} =ᵐ[selectedBerwPathMeasure hp.le hp1.le m (J m)]
        {ξ | K < (marksAbove ξ Finset.univ (pos m) lam (((m + 1 : ℕ) : ℝ))
          (a m) L).card} := by
      filter_upwards [] with ξ
      apply propext
      change ((K : ℝ) < N m ξ ↔
        K < (marksAbove ξ Finset.univ (pos m) lam (((m + 1 : ℕ) : ℝ))
          (a m) L).card)
      dsimp [N]
      exact_mod_cast Iff.rfl
    rw [measureReal_congr heq]
    exact hK m
  exact isTightMeasureSet_nonnegativeVector_of_bounded_count
    (fun m => selectedBerwPathMeasure hp.le hp1.le m (J m)) X N
    (fun m => (measurable_actualTailVector f τ (pos m) lam (a m))) hX0 hD hbound htail'

end Berw

#print axioms Berw.isTightMeasureSet_actualTailVector_sequence
#print axioms Berw.lambda_unique_of_roots_sequence

namespace Berw

open scoped BigOperators BoundedContinuousFunction Topology NNReal ENNReal
open MeasureTheory ProbabilityTheory Set Filter Preorder

local instance sequenceWindowMeasurableSpace₂ (m : ℕ) (ι : Type*) :
    MeasurableSpace (Window m ι) := ⊤

/-- Actual finite marked-tail vectors converge in distribution as soon as the
candidate target has the joint Laplace transform selected by the actual-path
limit.  The target is an arbitrary probability-space random vector; no
construction of a target point process is hidden in this statement. -/
theorem tendstoInDistribution_actualTailVector_sequence
    {p B M : ℝ} {α δ β : Type*} [Fintype α] [DecidableEq α]
    [Fintype δ] [DecidableEq δ] [MeasurableSpace β] [MeasurableSingletonClass β]
    [TopologicalSpace β] [OpensMeasurableSpace β]
    [CompactSpace β] [FirstCountableTopology β]
    {Ωt : Type*} [MeasurableSpace Ωt] (Pt : Measure Ωt) [IsProbabilityMeasure Pt]
    (hp : 0 < p) (hp1 : p < 1) (hB : 0 < B) (hM : 0 < M)
    (lam : ℝ) (hlam : 0 < lam) (hlamroot : p * (Real.exp lam - 1) = lam)
    (a : ℕ → ℝ) (ha : Tendsto a atTop atTop)
    (ha_le : ∀ m, a m ≤ (((m + 1 : ℕ) : ℝ)))
    (J : ℕ → Finset ℕ)
    (hJ : ∀ m, ∀ j ∈ J m, 1 ≤ j ∧ j ≤ m + 1)
    (pos : (m : ℕ) → Fin (m + 1) → β) (ν : FiniteMeasure β)
    (f : α → δ → β → ℝ) (τ : δ → ℝ) (C : α → δ → ℝ) (L : ℝ)
    (Z : Ωt → α → ℝ)
    (hZ : AEMeasurable Z Pt) (hZ0 : ∀ ω r, 0 ≤ Z ω r)
    (hfc : ∀ r k, Continuous (f r k)) (hf : ∀ r k s, 0 ≤ f r k s)
    (hC : ∀ r k s, f r k s ≤ C r k) (hC0 : ∀ r k, 0 ≤ C r k)
    (hτB : ∀ k, |τ k| ≤ B) (hL : ∀ k, L ≤ τ k)
    (hV : ∀ m, ∑ j ∈ J m, weight p lam ((j : ℝ) / (((m + 1 : ℕ) : ℝ))) ≤
      M * a m)
    (hprofile : Tendsto (fun m => initialProfileFiniteMeasure (a m)
      (initialPositionWeights p lam (J m)) (pos m)) atTop (𝓝 ν))
    (hZlap : ∀ u : α → ℝ, (∀ r, 0 ≤ u r) →
      (∫ ω, Real.exp (-∑ r, u r * Z ω r) ∂Pt) =
        Real.exp (-kappa p lam * ∫ s, laplaceInner
          (combinedTailCoefficients u f) (combinedTailThresholds τ) s
            ∂(ν : Measure β))) :
    TendstoInDistribution
      (fun (m : ℕ) (ξ : ℕ → Window (m + 1) (Fin (m + 1))) (r : α) =>
        ∫ z, markedTailTest (f r) τ z ∂disappearancePointMeasure ξ
          Finset.univ (pos m) lam (((m + 1 : ℕ) : ℝ)) (a m))
      atTop Z (fun m => selectedBerwPathMeasure hp.le hp1.le m (J m)) Pt := by
  let X : ∀ m, (ℕ → Window (m + 1) (Fin (m + 1))) → α → ℝ := fun m ξ r =>
    ∫ z, markedTailTest (f r) τ z ∂disappearancePointMeasure ξ Finset.univ (pos m)
      lam (((m + 1 : ℕ) : ℝ)) (a m)
  have hX : ∀ m, AEMeasurable (X m)
      (selectedBerwPathMeasure hp.le hp1.le m (J m)) := fun m =>
    (measurable_actualTailVector f τ (pos m) lam (a m)).aemeasurable
  have hX0 : ∀ m ξ r, 0 ≤ X m ξ r := fun m ξ r =>
    integral_nonneg (fun z => markedTailTest_nonneg (f r) τ (hf r) z)
  have htight : IsTightMeasureSet {ρ : Measure (NonnegativeRealVector α) | ∃ m,
      ρ = (selectedBerwPathMeasure hp.le hp1.le m (J m)).map
        (fun ξ => nonnegativeRealVectorOf (X m ξ) (hX0 m ξ))} := by
    simpa only [X, nonnegativeRealVectorOf] using
      isTightMeasureSet_actualTailVector_sequence hp hp1 hB hM lam hlam hlamroot
        a ha ha_le J hJ pos f τ C L hf hC hC0 hL hV
  have hjoint : ∀ u : α → ℝ, (∀ r, 0 ≤ u r) →
      Tendsto (fun m => ∫ ξ, Real.exp (-∑ r, u r * X m ξ r)
        ∂selectedBerwPathMeasure hp.le hp1.le m (J m)) atTop
        (𝓝 (∫ ω, Real.exp (-∑ r, u r * Z ω r) ∂Pt)) := by
    intro u hu
    rw [hZlap u hu]
    obtain ⟨lam', hlam', hroot', hlim⟩ := tendsto_joint_selectedThreshold_markedLaplace
      hp hp1 hB hM a ha ha_le J hJ pos ν u f τ L hu hτB hfc hf hL
    have heq : lam' = lam := lambda_unique_of_roots_sequence hp hp1 hlam' hroot'
      hlam hlamroot
    subst lam'
    exact hlim hV hprofile
  exact tendstoInDistribution_nonnegative_of_joint_laplace_of_tight
    (fun m => selectedBerwPathMeasure hp.le hp1.le m (J m)) Pt X Z
    hX hZ hX0 hZ0 htight hjoint

end Berw

#print axioms Berw.tendstoInDistribution_actualTailVector_sequence

namespace Berw

open scoped BigOperators BoundedContinuousFunction Topology NNReal ENNReal
open MeasureTheory ProbabilityTheory Set Filter Preorder

/-- On the nonnegative quadrant, `x ↦ exp (-x)` is `1`-Lipschitz. -/
lemma dist_exp_neg_le_dist_of_nonneg {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    dist (Real.exp (-x)) (Real.exp (-y)) ≤ dist x y := by
  wlog hxy : x ≤ y generalizing x y with H
  · have hyx : y ≤ x := le_of_not_ge hxy
    simpa only [dist_comm] using H hy hx hyx
  have hdiff : 0 ≤ y - x := sub_nonneg.mpr hxy
  have hexp : Real.exp (-y) ≤ Real.exp (-x) :=
    Real.exp_le_exp.mpr (neg_le_neg hxy)
  have hfactor0 : 0 ≤ 1 - Real.exp (-(y - x)) :=
    sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hdiff))
  have hfactor : 1 - Real.exp (-(y - x)) ≤ y - x := by
    have h := Real.add_one_le_exp (-(y - x))
    linarith
  have he : -x + -(y - x) = -y := by ring
  rw [Real.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hexp),
    abs_of_nonpos (sub_nonpos.mpr hxy)]
  calc
    Real.exp (-x) - Real.exp (-y) =
        Real.exp (-x) * (1 - Real.exp (-(y - x))) := by
      rw [mul_sub, mul_one, ← Real.exp_add, he]
    _ ≤ 1 * (y - x) := by
      apply mul_le_mul (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hx)) hfactor
        hfactor0 zero_le_one
    _ = -(x - y) := by ring

/-- The two bounded Laplace exponentials are integrable under any finite
measure when their arguments are measurable and nonnegative. -/
lemma integrable_exp_neg_of_measurable_nonneg
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {X : Ω → ℝ} (hX : Measurable X) (hX0 : ∀ ω, 0 ≤ X ω) :
    Integrable (fun ω => Real.exp (-X ω)) μ := by
  apply Integrable.of_bound (Real.measurable_exp.comp hX.neg).aestronglyMeasurable 1
  filter_upwards [] with ω
  change |Real.exp (-X ω)| ≤ 1
  rw [abs_of_pos (Real.exp_pos _)]
  exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hX0 ω))

/-- Quantitative Laplace error from a uniform test error times a count and a
count-tail exception.  This is the complement-error estimate needed when the
staircase changes with the approximation mesh. -/
lemma abs_integral_exp_neg_sub_le_count_tail
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {G S N : Ω → ℝ} (hG : Measurable G) (hS : Measurable S) (hN : Measurable N)
    (hG0 : ∀ ω, 0 ≤ G ω) (hS0 : ∀ ω, 0 ≤ S ω)
    {K ε : ℝ} (hK : 0 ≤ K) (hε : 0 ≤ ε)
    (herr : ∀ ω, |G ω - S ω| ≤ ε * N ω) :
    |(∫ ω, Real.exp (-G ω) ∂μ) - ∫ ω, Real.exp (-S ω) ∂μ| ≤
      ε * K + 2 * μ.real {ω | K < N ω} := by
  let A : Set Ω := {ω | K < N ω}
  have hA : MeasurableSet A := measurableSet_lt measurable_const hN
  have hiG := integrable_exp_neg_of_measurable_nonneg (μ := μ) hG hG0
  have hiS := integrable_exp_neg_of_measurable_nonneg (μ := μ) hS hS0
  have hiAbs : Integrable (fun ω => |Real.exp (-G ω) - Real.exp (-S ω)|) μ :=
    (hiG.sub hiS).abs
  have hiInd : Integrable (A.indicator (fun _ => (1 : ℝ))) μ :=
    (integrable_const 1).indicator hA
  have hiBound : Integrable
      (fun ω => ε * K + 2 * A.indicator (fun _ => (1 : ℝ)) ω) μ :=
    (integrable_const _).add (hiInd.const_mul 2)
  have hpoint : ∀ ω, |Real.exp (-G ω) - Real.exp (-S ω)| ≤
      ε * K + 2 * A.indicator (fun _ => (1 : ℝ)) ω := by
    intro ω
    by_cases hω : K < N ω
    · have hle : |Real.exp (-G ω) - Real.exp (-S ω)| ≤ 2 := by
        have hGexp := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hG0 ω))
        have hSexp := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hS0 ω))
        rw [abs_le]
        constructor <;> linarith [Real.exp_pos (-G ω), Real.exp_pos (-S ω)]
      simp [A, hω]
      linarith [mul_nonneg hε hK]
    · have hNle : N ω ≤ K := le_of_not_gt hω
      have hd : |Real.exp (-G ω) - Real.exp (-S ω)| ≤ |G ω - S ω| := by
        simpa only [Real.dist_eq] using
          dist_exp_neg_le_dist_of_nonneg (hG0 ω) (hS0 ω)
      have he := (herr ω).trans (mul_le_mul_of_nonneg_left hNle hε)
      simp [A, hω]
      exact hd.trans he
  rw [← integral_sub hiG hiS]
  calc
    |∫ ω, (Real.exp (-G ω) - Real.exp (-S ω)) ∂μ| ≤
        ∫ ω, |Real.exp (-G ω) - Real.exp (-S ω)| ∂μ :=
      abs_integral_le_integral_abs
    _ ≤ ∫ ω, (ε * K + 2 * A.indicator (fun _ => (1 : ℝ)) ω) ∂μ :=
      integral_mono_ae hiAbs hiBound (Filter.Eventually.of_forall hpoint)
    _ = ε * K + 2 * μ.real {ω | K < N ω} := by
      rw [integral_add (integrable_const _) (hiInd.const_mul 2),
        integral_const, integral_const_mul, integral_indicator_const (1 : ℝ) hA]
      simp [A, probReal_univ]

end Berw

#print axioms Berw.abs_integral_exp_neg_sub_le_count_tail
#print axioms Berw.integrable_exp_neg_of_measurable_nonneg
#print axioms Berw.dist_exp_neg_le_dist_of_nonneg

namespace Berw

open scoped BigOperators BoundedContinuousFunction Topology NNReal ENNReal
open MeasureTheory ProbabilityTheory Set Filter Preorder

/-- Diagonal Laplace limit from uniformly approximating nonnegative tests.
The error of approximation number `q` is `η q` times a single marked count.
No first-moment bound is used: the exceptional set is the count tail. -/
theorem tendsto_integral_exp_neg_of_count_tail_approx
    {Ωt : Type*} {Ω : ℕ → Type*} [MeasurableSpace Ωt]
    [∀ m, MeasurableSpace (Ω m)]
    (μ : ∀ m, Measure (Ω m)) [∀ m, IsProbabilityMeasure (μ m)]
    (Pt : Measure Ωt) [IsProbabilityMeasure Pt]
    (G : ∀ m, Ω m → ℝ) (Gt : Ωt → ℝ)
    (N : ∀ m, Ω m → ℝ) (Nt : Ωt → ℝ)
    (S : ℕ → ∀ m, Ω m → ℝ) (St : ℕ → Ωt → ℝ) (η : ℕ → ℝ)
    (hG : ∀ m, Measurable (G m)) (hGt : Measurable Gt)
    (hN : ∀ m, Measurable (N m)) (hNt : Measurable Nt)
    (hS : ∀ q m, Measurable (S q m)) (hSt : ∀ q, Measurable (St q))
    (hG0 : ∀ m ω, 0 ≤ G m ω) (hGt0 : ∀ ω, 0 ≤ Gt ω)
    (hS0 : ∀ q m ω, 0 ≤ S q m ω) (hSt0 : ∀ q ω, 0 ≤ St q ω)
    (hη0 : ∀ q, 0 ≤ η q) (hη : Tendsto η atTop (𝓝 0))
    (herr : ∀ q m ω, |G m ω - S q m ω| ≤ η q * N m ω)
    (herrt : ∀ q ω, |Gt ω - St q ω| ≤ η q * Nt ω)
    (hSlap : ∀ q, Tendsto (fun m => ∫ ω, Real.exp (-S q m ω) ∂μ m) atTop
      (𝓝 (∫ ω, Real.exp (-St q ω) ∂Pt)))
    (htail : ∀ δ : ℝ, 0 < δ → ∃ K : ℝ, ∀ m,
      (μ m).real {ω | K < N m ω} ≤ δ)
    (htailt : ∀ δ : ℝ, 0 < δ → ∃ K : ℝ,
      Pt.real {ω | K < Nt ω} ≤ δ) :
    Tendsto (fun m => ∫ ω, Real.exp (-G m ω) ∂μ m) atTop
      (𝓝 (∫ ω, Real.exp (-Gt ω) ∂Pt)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  let δ : ℝ := ε / 16
  have hδ : 0 < δ := by dsimp [δ]; linarith
  obtain ⟨K₀, hK₀⟩ := htail δ hδ
  obtain ⟨K₁, hK₁⟩ := htailt δ hδ
  let K : ℝ := max 0 (max K₀ K₁)
  have hK : 0 ≤ K := le_max_left _ _
  have hK₀K : K₀ ≤ K := (le_max_left _ _).trans (le_max_right _ _)
  have hK₁K : K₁ ≤ K := (le_max_right _ _).trans (le_max_right _ _)
  have htailK (m : ℕ) : (μ m).real {ω | K < N m ω} ≤ δ :=
    (measureReal_mono (fun _ h => lt_of_le_of_lt hK₀K h)).trans (hK₀ m)
  have htailKt : Pt.real {ω | K < Nt ω} ≤ δ :=
    (measureReal_mono (fun _ h => lt_of_le_of_lt hK₁K h)).trans hK₁
  let c : ℝ := (ε / 4) / (K + 1)
  have hK1 : 0 < K + 1 := by linarith
  have hc : 0 < c := by dsimp [c]; positivity
  have heta_ev : ∀ᶠ q in atTop, dist (η q) 0 < c :=
    Metric.tendsto_nhds.mp hη c hc
  obtain ⟨q, hq⟩ := heta_ev.exists
  have hqabs : η q < c := by
    have h := hq
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hη0 q)] at h
    exact h
  have hprod : η q * K < ε / 4 := by
    calc
      η q * K ≤ η q * (K + 1) :=
        mul_le_mul_of_nonneg_left (by linarith) (hη0 q)
      _ < c * (K + 1) := mul_lt_mul_of_pos_right hqabs hK1
      _ = ε / 4 := by dsimp [c]; field_simp
  have hmiddle : ∀ᶠ m in atTop,
      dist (∫ ω, Real.exp (-S q m ω) ∂μ m)
        (∫ ω, Real.exp (-St q ω) ∂Pt) < ε / 4 :=
    Metric.tendsto_nhds.mp (hSlap q) (ε / 4) (by linarith)
  filter_upwards [hmiddle] with m hm
  have hleft := abs_integral_exp_neg_sub_le_count_tail (μ m)
    (hG m) (hS q m) (hN m) (hG0 m) (hS0 q m) hK (hη0 q) (herr q m)
  have hright := abs_integral_exp_neg_sub_le_count_tail Pt
    hGt (hSt q) hNt hGt0 (hSt0 q) hK (hη0 q) (herrt q)
  have hleft' := hleft.trans (add_le_add (le_refl _)
    (mul_le_mul_of_nonneg_left (htailK m) (by norm_num : (0 : ℝ) ≤ 2)))
  have hright' := hright.trans (add_le_add (le_refl _)
    (mul_le_mul_of_nonneg_left htailKt (by norm_num : (0 : ℝ) ≤ 2)))
  rw [Real.dist_eq] at hm ⊢
  calc
    |(∫ ω, Real.exp (-G m ω) ∂μ m) - ∫ ω, Real.exp (-Gt ω) ∂Pt| ≤
        |(∫ ω, Real.exp (-G m ω) ∂μ m) - ∫ ω, Real.exp (-St q ω) ∂Pt| +
          |(∫ ω, Real.exp (-St q ω) ∂Pt) - ∫ ω, Real.exp (-Gt ω) ∂Pt| :=
      abs_sub_le _ _ _
    _ ≤ (|(∫ ω, Real.exp (-G m ω) ∂μ m) - ∫ ω, Real.exp (-S q m ω) ∂μ m| +
          |(∫ ω, Real.exp (-S q m ω) ∂μ m) - ∫ ω, Real.exp (-St q ω) ∂Pt|) +
            |(∫ ω, Real.exp (-St q ω) ∂Pt) - ∫ ω, Real.exp (-Gt ω) ∂Pt| :=
      add_le_add_left (abs_sub_le _ _ _) _
    _ = |(∫ ω, Real.exp (-G m ω) ∂μ m) - ∫ ω, Real.exp (-S q m ω) ∂μ m| +
          |(∫ ω, Real.exp (-S q m ω) ∂μ m) - ∫ ω, Real.exp (-St q ω) ∂Pt| +
            |(∫ ω, Real.exp (-Gt ω) ∂Pt) - ∫ ω, Real.exp (-St q ω) ∂Pt| := by
      rw [abs_sub_comm (∫ ω, Real.exp (-St q ω) ∂Pt)]
    _ < ε := by dsimp [δ] at hleft' hright'; linarith

end Berw

#print axioms Berw.tendsto_integral_exp_neg_of_count_tail_approx
