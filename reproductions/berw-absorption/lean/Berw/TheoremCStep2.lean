import Berw.TheoremCProcess

/-!
# Deterministic topology and count estimates for Theorem C, Step 2

The results here concern the actual marked disappearance configuration.  No
Poisson limit, stochastic convergence, or tightness is assumed.
-/

namespace Berw

open scoped BigOperators BoundedContinuousFunction Topology
open MeasureTheory ProbabilityTheory Set Filter Preorder

set_option autoImplicit false

section CompactMarkedSpace

variable {β : Type*} [TopologicalSpace β]

/-- In the one-point extension `WithTop ℝ`, every closed upper height region
is compact.  This is the compact-set geometry used in Theorem C. -/
lemma isCompact_withTop_Ici (L : ℝ) : IsCompact (Set.Ici (L : WithTop ℝ)) := by
  rw [← Set.Icc_top]
  exact isCompact_Icc

/-- A vertical rectangle above a finite real level is compact.  The position
factor may be any compact set, not just `[0,1]`. -/
lemma isCompact_prod_withTop_Ici {S : Set β} (hS : IsCompact S) (L : ℝ) :
    IsCompact (S ×ˢ Set.Ici (L : WithTop ℝ)) :=
  hS.prod (isCompact_withTop_Ici L)

/-- Compact support on a product with `WithTop ℝ` makes a function vanish
below a finite real height.  In particular this applies on
`[0,1] × WithTop ℝ`.  The proof projects the compact support to the height
axis and uses compactness to obtain a lower bound. -/
lemma exists_real_level_eq_zero_of_hasCompactSupport
    {g : β × WithTop ℝ → ℝ} (hg : HasCompactSupport g) :
    ∃ L : ℝ, ∀ z : β × WithTop ℝ, z.2 ≤ (L : WithTop ℝ) → g z = 0 := by
  classical
  obtain ⟨a, ha⟩ := (hg.isCompact.image continuous_snd).bddBelow
  induction a using WithTop.recTopCoe with
  | top =>
      refine ⟨0, fun z hz => ?_⟩
      apply image_eq_zero_of_notMem_tsupport
      intro hzsupp
      have htop : (⊤ : WithTop ℝ) ≤ z.2 := ha ⟨z, hzsupp, rfl⟩
      have hztop : z.2 = ⊤ := top_unique htop
      simp [hztop] at hz
  | coe a =>
      refine ⟨a - 1, fun z hz => ?_⟩
      apply image_eq_zero_of_notMem_tsupport
      intro hzsupp
      have haz : (a : WithTop ℝ) ≤ z.2 := ha ⟨z, hzsupp, rfl⟩
      have haa : a ≤ a - 1 := WithTop.coe_le_coe.mp (haz.trans hz)
      linarith

end CompactMarkedSpace

section ActualMarkedConfiguration

variable {m : ℕ} {ι β : Type*} [DecidableEq ι] [MeasurableSpace β]

/-- The labels whose actual rescaled death heights lie strictly above `L`. -/
noncomputable def marksAbove (ξ : ℕ → Window (m + 1) ι) (I : Finset ι) (pos : ι → β)
    (lam memory scale L : ℝ) : Finset ι :=
  I.filter fun i =>
    (L : WithTop ℝ) < rescaledDeathTime lam memory scale (familyDeath ξ i)

@[simp] lemma mem_marksAbove {ξ : ℕ → Window (m + 1) ι} {I : Finset ι}
    {pos : ι → β} {lam memory scale L : ℝ} {i : ι} :
    i ∈ marksAbove ξ I pos lam memory scale L ↔ i ∈ I ∧
      (L : WithTop ℝ) < rescaledDeathTime lam memory scale (familyDeath ξ i) := by
  simp [marksAbove]

/-- The integral formula for the actual marked configuration needs neither
continuity nor boundedness: every labelled Dirac mass is finite. -/
lemma integral_disappearancePointMeasure_any
    [MeasurableSingletonClass β]
    (ξ : ℕ → Window (m + 1) ι) (I : Finset ι) (pos : ι → β)
    (lam memory scale : ℝ) (g : β × WithTop ℝ → ℝ) :
    (∫ z, g z ∂disappearancePointMeasure ξ I pos lam memory scale) =
      ∑ i ∈ I, g (pos i, rescaledDeathTime lam memory scale (familyDeath ξ i)) := by
  classical
  unfold disappearancePointMeasure
  rw [integral_finsetSum_measure]
  · simp
  · intro i hi
    exact integrable_dirac (by simp)

/-- The actual marked configuration has total mass exactly the number of
selected labels (multiplicities are identified by the Dirac counting sum). -/
lemma disappearancePointMeasure_univ [MeasurableSingletonClass β]
    (ξ : ℕ → Window (m + 1) ι) (I : Finset ι) (pos : ι → β)
    (lam memory scale : ℝ) :
    disappearancePointMeasure ξ I pos lam memory scale Set.univ = I.card := by
  classical
  simp [disappearancePointMeasure, Measure.finsetSum_apply]

/-- Every actual marked disappearance configuration is a finite, generally
non-probability, measure. -/
instance isFiniteMeasure_disappearancePointMeasure [MeasurableSingletonClass β]
    (ξ : ℕ → Window (m + 1) ι) (I : Finset ι) (pos : ι → β)
    (lam memory scale : ℝ) :
    IsFiniteMeasure (disappearancePointMeasure ξ I pos lam memory scale) where
  measure_univ_lt_top := by
    rw [disappearancePointMeasure_univ]
    simp

/-- Real total mass of the actual marked configuration. -/
lemma disappearancePointMeasure_real_univ [MeasurableSingletonClass β]
    (ξ : ℕ → Window (m + 1) ι) (I : Finset ι) (pos : ι → β)
    (lam memory scale : ℝ) :
    (disappearancePointMeasure ξ I pos lam memory scale).real Set.univ = I.card := by
  rw [Measure.real_def, disappearancePointMeasure_univ, ENNReal.toReal_natCast]

/-- The actual measure of the whole position space above `L` is exactly the
number of selected labels whose death heights exceed `L`. -/
lemma disappearancePointMeasure_above [MeasurableSingletonClass β]
    (ξ : ℕ → Window (m + 1) ι) (I : Finset ι) (pos : ι → β)
    (lam memory scale L : ℝ) :
    disappearancePointMeasure ξ I pos lam memory scale
        (Set.univ ×ˢ Set.Ioi (L : WithTop ℝ)) =
      (marksAbove ξ I pos lam memory scale L).card := by
  classical
  simp [disappearancePointMeasure, marksAbove, Measure.finsetSum_apply,
    Measure.dirac_apply, Set.indicator, Finset.sum_boole]

/-- Compact rectangles above `K` are controlled by the single tight count
above every strictly smaller `L`. -/
lemma disappearancePointMeasure_rectangle_le_above [MeasurableSingletonClass β]
    (ξ : ℕ → Window (m + 1) ι) (I : Finset ι) (pos : ι → β)
    (lam memory scale L K : ℝ) (hLK : L < K) (S : Set β) :
    disappearancePointMeasure ξ I pos lam memory scale
        (S ×ˢ Set.Ici (K : WithTop ℝ)) ≤
      disappearancePointMeasure ξ I pos lam memory scale
        (Set.univ ×ˢ Set.Ioi (L : WithTop ℝ)) := by
  apply measure_mono
  rintro ⟨s, x⟩ ⟨hs, hx⟩
  refine ⟨Set.mem_univ s, ?_⟩
  exact (WithTop.coe_lt_coe.mpr hLK).trans_le hx

/-- **Step 2 approximation error, for the actual marked measure.**  If two
possibly discontinuous test functions vanish at and below `L`, and differ by
at most `ε` above `L`, then their configuration integrals differ by at most
`ε` times the actual number of points above `L`.  This permits precisely the
continuous-in-position tail-indicator approximants used in the manuscript. -/
lemma integral_disappearancePointMeasure_approx_le
    [MeasurableSingletonClass β]
    (ξ : ℕ → Window (m + 1) ι) (I : Finset ι) (pos : ι → β)
    (lam memory scale L ε : ℝ) (_hε : 0 ≤ ε) (g h : β × WithTop ℝ → ℝ)
    (hg : ∀ z, z.2 ≤ (L : WithTop ℝ) → g z = 0)
    (hh : ∀ z, z.2 ≤ (L : WithTop ℝ) → h z = 0)
    (happrox : ∀ z, (L : WithTop ℝ) < z.2 → |g z - h z| ≤ ε) :
    |(∫ z, g z ∂disappearancePointMeasure ξ I pos lam memory scale) -
        ∫ z, h z ∂disappearancePointMeasure ξ I pos lam memory scale| ≤
      ε * (marksAbove ξ I pos lam memory scale L).card := by
  classical
  rw [integral_disappearancePointMeasure_any,
    integral_disappearancePointMeasure_any, ← Finset.sum_sub_distrib]
  calc
    |∑ i ∈ I, (g (pos i, rescaledDeathTime lam memory scale (familyDeath ξ i)) -
        h (pos i, rescaledDeathTime lam memory scale (familyDeath ξ i)))| ≤
        ∑ i ∈ I, |g (pos i,
            rescaledDeathTime lam memory scale (familyDeath ξ i)) -
          h (pos i, rescaledDeathTime lam memory scale (familyDeath ξ i))| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ I, if (L : WithTop ℝ) <
        rescaledDeathTime lam memory scale (familyDeath ξ i) then ε else 0 := by
      apply Finset.sum_le_sum
      intro i hi
      by_cases hiL : (L : WithTop ℝ) <
          rescaledDeathTime lam memory scale (familyDeath ξ i)
      · rw [if_pos hiL]
        exact happrox _ hiL
      · rw [if_neg hiL]
        rw [hg _ (le_of_not_gt hiL), hh _ (le_of_not_gt hiL), sub_self, abs_zero]
    _ = ε * (marksAbove ξ I pos lam memory scale L).card := by
      simp [Finset.sum_ite, Finset.sum_const, nsmul_eq_mul, mul_comm, marksAbove]

/-- Real-valued rectangle masses are likewise bounded by the one integer
count which Step 1 controls. -/
lemma disappearancePointMeasure_real_rectangle_le_card [MeasurableSingletonClass β]
    (ξ : ℕ → Window (m + 1) ι) (I : Finset ι) (pos : ι → β)
    (lam memory scale L K : ℝ) (hLK : L < K) (S : Set β) :
    (disappearancePointMeasure ξ I pos lam memory scale).real
        (S ×ˢ Set.Ici (K : WithTop ℝ)) ≤
      (marksAbove ξ I pos lam memory scale L).card := by
  have hle := disappearancePointMeasure_rectangle_le_above ξ I pos
    lam memory scale L K hLK S
  have hfin : disappearancePointMeasure ξ I pos lam memory scale
      (Set.univ ×ˢ Set.Ioi (L : WithTop ℝ)) ≠ ⊤ := by
    rw [disappearancePointMeasure_above]
    simp
  rw [Measure.real_def]
  have hreal := ENNReal.toReal_mono hfin hle
  rwa [disappearancePointMeasure_above, ENNReal.toReal_natCast] at hreal

/-- The precise compact-exhaustion comparison in Step 2: the count on
`[0,1] × [-k,∞]` (with any position space) is controlled by the count above
`-k-1`. -/
lemma disappearancePointMeasure_exhaustion_le [MeasurableSingletonClass β]
    (ξ : ℕ → Window (m + 1) ι) (I : Finset ι) (pos : ι → β)
    (lam memory scale : ℝ) (k : ℕ) :
    disappearancePointMeasure ξ I pos lam memory scale
        (Set.univ ×ˢ Set.Ici ((-(k : ℝ) : ℝ) : WithTop ℝ)) ≤
      disappearancePointMeasure ξ I pos lam memory scale
        (Set.univ ×ˢ Set.Ioi (((-(k : ℝ) - 1 : ℝ)) : WithTop ℝ)) := by
  exact disappearancePointMeasure_rectangle_le_above ξ I pos lam memory scale
    (-(k : ℝ) - 1) (-(k : ℝ)) (by linarith) Set.univ

/-- On the complement of the exceptional large-count event, the Step 2
approximation error is uniformly at most `ε*N`. -/
lemma integral_disappearancePointMeasure_approx_le_of_card_le
    [MeasurableSingletonClass β]
    (ξ : ℕ → Window (m + 1) ι) (I : Finset ι) (pos : ι → β)
    (lam memory scale L ε : ℝ) (hε : 0 ≤ ε) (g h : β × WithTop ℝ → ℝ)
    (hg : ∀ z, z.2 ≤ (L : WithTop ℝ) → g z = 0)
    (hh : ∀ z, z.2 ≤ (L : WithTop ℝ) → h z = 0)
    (happrox : ∀ z, (L : WithTop ℝ) < z.2 → |g z - h z| ≤ ε)
    (N : ℕ) (hN : (marksAbove ξ I pos lam memory scale L).card ≤ N) :
    |(∫ z, g z ∂disappearancePointMeasure ξ I pos lam memory scale) -
        ∫ z, h z ∂disappearancePointMeasure ξ I pos lam memory scale| ≤
      ε * N := by
  refine (integral_disappearancePointMeasure_approx_le ξ I pos lam memory scale
    L ε hε g h hg hh happrox).trans ?_
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hN) hε

end ActualMarkedConfiguration

end Berw
