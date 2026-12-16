import Berw.TheoremCStep2

/-!
# Finite tail-staircase approximation for Theorem C, Step 2

The time coordinate is `t = exp (-x)`, with `t = 0` corresponding to
`x = ⊤`.  The approximation below is by constant sections on mesh cells in
this coordinate.  Telescoping writes the result using the strict tail
indicators from Step 1.  No stochastic statement is used or proved here.
-/

namespace Berw

open scoped BigOperators BoundedContinuousFunction Topology
open MeasureTheory ProbabilityTheory Set Filter Preorder

set_option autoImplicit false

/-- The inverse of `x ↦ exp (-x)` on nonnegative time coordinates, with zero
sent to the top height.  The formula at negative coordinates is immaterial. -/
noncomputable def heightOfExpCoordinate (t : ℝ) : WithTop ℝ :=
  if t = 0 then ⊤ else ((-Real.log t : ℝ) : WithTop ℝ)

@[simp] lemma heightOfExpCoordinate_zero :
    heightOfExpCoordinate 0 = ⊤ := by simp [heightOfExpCoordinate]

@[simp] lemma heightOfExpCoordinate_of_pos {t : ℝ} (ht : 0 < t) :
    heightOfExpCoordinate t = ((-Real.log t : ℝ) : WithTop ℝ) := by
  simp [heightOfExpCoordinate, ht.ne']

/-- The inverse time coordinate is continuous on every nonnegative compact
interval.  At zero this is exactly the topology at `⊤` in `WithTop ℝ`. -/
lemma continuousOn_heightOfExpCoordinate (T : ℝ) :
    ContinuousOn heightOfExpCoordinate (Set.Icc 0 T) := by
  intro t ht
  by_cases ht0 : t = 0
  · subst t
    rw [ContinuousWithinAt, heightOfExpCoordinate_zero,
      WithTop.tendsto_nhds_top_iff]
    intro i
    have hlog : Tendsto (fun u : ℝ => -Real.log u) (𝓝[>] 0) atTop :=
      tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero
    have hev : ∀ᶠ u : ℝ in 𝓝[>] 0, i + 1 ≤ -Real.log u :=
      (tendsto_atTop.1 hlog) (i + 1)
    rw [eventually_nhdsWithin_iff] at hev ⊢
    filter_upwards [hev] with u hu huI
    by_cases hu0 : u = 0
    · simp [hu0]
    · have hupos : 0 < u := lt_of_le_of_ne huI.1 (Ne.symm hu0)
      have hbound := hu (Set.mem_Ioi.mpr hupos)
      simp only [hu0, if_false, heightOfExpCoordinate, WithTop.coe_lt_coe]
      linarith
  · have hlog : ContinuousAt (fun u : ℝ => ((-Real.log u : ℝ) : WithTop ℝ)) t :=
      WithTop.continuous_coe.continuousAt.comp (Real.continuousAt_log ht0).neg
    have heq : heightOfExpCoordinate =ᶠ[𝓝 t]
        (fun u : ℝ => ((-Real.log u : ℝ) : WithTop ℝ)) := by
      filter_upwards [eventually_ne_nhds ht0] with u hu
      simp [heightOfExpCoordinate, hu]
    exact (hlog.congr_of_eventuallyEq heq).continuousWithinAt

@[simp] lemma heightOfExpCoordinate_exp_neg (x : ℝ) :
    heightOfExpCoordinate (Real.exp (-x)) = (x : WithTop ℝ) := by
  rw [heightOfExpCoordinate_of_pos (Real.exp_pos _), Real.log_exp, neg_neg]

end Berw

namespace Berw

/-- The compactifying time coordinate, including its value at the top height. -/
noncomputable def expCoordinate : WithTop ℝ → ℝ :=
  WithTop.recTopCoe 0 (fun x : ℝ => Real.exp (-x))

@[simp] lemma expCoordinate_top : expCoordinate ⊤ = 0 := rfl
@[simp] lemma expCoordinate_coe (x : ℝ) :
    expCoordinate (x : WithTop ℝ) = Real.exp (-x) := rfl

@[simp] lemma heightOfExpCoordinate_expCoordinate (x : WithTop ℝ) :
    heightOfExpCoordinate (expCoordinate x) = x := by
  induction x using WithTop.recTopCoe with
  | top => simp
  | coe x => simp

@[simp] lemma expCoordinate_heightOfExpCoordinate_of_pos {t : ℝ} (ht : 0 < t) :
    expCoordinate (heightOfExpCoordinate t) = t := by
  rw [heightOfExpCoordinate_of_pos ht]
  change Real.exp (-(-Real.log t)) = t
  rw [neg_neg, Real.exp_log ht]

/-- Strict comparison in the time coordinate is strict comparison in the
height coordinate, including the top height. -/
lemma expCoordinate_lt_iff_height_lt {x : WithTop ℝ} {t : ℝ} (ht : 0 < t) :
    expCoordinate x < t ↔ heightOfExpCoordinate t < x := by
  induction x using WithTop.recTopCoe with
  | top =>
      rw [heightOfExpCoordinate_of_pos ht]
      exact iff_of_true ht (WithTop.coe_lt_top _)
  | coe x =>
      rw [heightOfExpCoordinate_of_pos ht]
      simp only [expCoordinate_coe, WithTop.coe_lt_coe]
      constructor
      · intro h
        have hl := Real.log_lt_log (Real.exp_pos (-x)) h
        rw [Real.log_exp] at hl
        linarith
      · intro h
        have he : Real.exp (-x) < Real.exp (Real.log t) :=
          Real.exp_lt_exp.mpr (by linarith)
        simpa [Real.exp_log ht] using he

/-- The non-strict version of the same coordinate comparison. -/
lemma le_expCoordinate_iff_le_height {x : WithTop ℝ} {t : ℝ} (ht : 0 < t) :
    t ≤ expCoordinate x ↔ x ≤ heightOfExpCoordinate t := by
  induction x using WithTop.recTopCoe with
  | top =>
      rw [heightOfExpCoordinate_of_pos ht]
      constructor
      · intro h
        exact (not_le_of_gt ht h).elim
      · intro h
        exact ((not_le_of_gt (WithTop.coe_lt_top (-Real.log t))) h).elim
  | coe x =>
      rw [heightOfExpCoordinate_of_pos ht]
      simp only [expCoordinate_coe, WithTop.coe_le_coe]
      constructor
      · intro h
        have hl : Real.log t ≤ -x := (Real.log_le_iff_le_exp ht).2 h
        linarith
      · intro h
        have he : Real.exp (Real.log t) ≤ Real.exp (-x) :=
          Real.exp_le_exp.mpr (by linarith)
        simpa only [Real.exp_log ht] using he

end Berw

namespace Berw

/-- The scalar strict-tail test used in Step 1. -/
noncomputable def strictTailIndicator (τ : ℝ) (x : WithTop ℝ) : ℝ :=
  Set.indicator (Set.Ioi (τ : WithTop ℝ)) (fun _ => (1 : ℝ)) x

@[simp] lemma strictTailIndicator_of_lt {τ : ℝ} {x : WithTop ℝ}
    (h : (τ : WithTop ℝ) < x) : strictTailIndicator τ x = 1 := by
  simp [strictTailIndicator, h]

@[simp] lemma strictTailIndicator_of_not_lt {τ : ℝ} {x : WithTop ℝ}
    (h : ¬(τ : WithTop ℝ) < x) : strictTailIndicator τ x = 0 := by
  simp [strictTailIndicator, h]

/-- A finite signed tail staircase.  The `N+1` cell values are `v 0, …, v N`;
its `N+1` signed continuous-in-position coefficients are `v 0` and the
successive differences. -/
noncomputable def tailStaircase {P : Type*} (N : ℕ) (τ : ℕ → ℝ)
    (v : ℕ → P → ℝ) (s : P) (x : WithTop ℝ) : ℝ :=
  v 0 s * strictTailIndicator (τ 0) x +
    ∑ k ∈ Finset.range N,
      (v (k + 1) s - v k s) * strictTailIndicator (τ (k + 1)) x

lemma tailStaircase_eq_zero {P : Type*} {N : ℕ} {τ : ℕ → ℝ} {v : ℕ → P → ℝ}
    {s : P} {x : WithTop ℝ} (h : ∀ k ≤ N, ¬(τ k : WithTop ℝ) < x) :
    tailStaircase N τ v s x = 0 := by
  unfold tailStaircase
  rw [strictTailIndicator_of_not_lt (h 0 (Nat.zero_le N)), mul_zero, zero_add]
  apply Finset.sum_eq_zero
  intro k hk
  rw [strictTailIndicator_of_not_lt (h (k + 1) (by
    exact Nat.succ_le_of_lt (Finset.mem_range.mp hk))), mul_zero]

/-- Exact cell evaluation: all tail indicators through `j` are one and all
later indicators vanish, so the signed sum telescopes to `v j`. -/
lemma tailStaircase_eq_of_cell {P : Type*} {N j : ℕ} {τ : ℕ → ℝ} {v : ℕ → P → ℝ}
    {s : P} {x : WithTop ℝ} (hj : j ≤ N)
    (hlo : ∀ r ≤ j, (τ r : WithTop ℝ) < x)
    (hhi : ∀ r, j < r → r ≤ N → ¬(τ r : WithTop ℝ) < x) :
    tailStaircase N τ v s x = v j s := by
  classical
  unfold tailStaircase
  rw [strictTailIndicator_of_lt (hlo 0 (Nat.zero_le j)), mul_one]
  have hsub : (∑ k ∈ Finset.range j,
      (v (k + 1) s - v k s) * strictTailIndicator (τ (k + 1)) x) =
      ∑ k ∈ Finset.range N,
        (v (k + 1) s - v k s) * strictTailIndicator (τ (k + 1)) x := by
    apply Finset.sum_subset (Finset.range_subset_range.mpr hj)
    intro k hkN hkj
    have hjk : j < k + 1 := by
      have : j ≤ k := by simpa [Finset.mem_range] using hkj
      omega
    rw [strictTailIndicator_of_not_lt (hhi (k + 1) hjk
      (Nat.succ_le_of_lt (Finset.mem_range.mp hkN))), mul_zero]
  rw [← hsub]
  have hone : ∀ k ∈ Finset.range j,
      (v (k + 1) s - v k s) * strictTailIndicator (τ (k + 1)) x =
        v (k + 1) s - v k s := by
    intro k hk
    rw [strictTailIndicator_of_lt (hlo (k + 1) (by
      exact Nat.succ_le_of_lt (Finset.mem_range.mp hk))), mul_one]
  rw [Finset.sum_congr rfl hone]
  have htel : (∑ k ∈ Finset.range j, (v (k + 1) s - v k s)) =
      v j s - v 0 s := Finset.sum_range_sub (fun k => v k s) j
  rw [htel]
  ring

end Berw

namespace Berw

/-- Uniform time mesh from `T = exp (-L)` to zero.  Only nodes `k ≤ N+1`
are used. -/
noncomputable def step2TimeNode (L : ℝ) (N k : ℕ) : ℝ :=
  Real.exp (-L) * (((N : ℝ) + 1 - k) / ((N : ℝ) + 1))

/-- Finite thresholds corresponding to the time nodes before zero. -/
noncomputable def step2Threshold (L : ℝ) (N k : ℕ) : ℝ :=
  -Real.log (step2TimeNode L N k)

/-- Height of a time node, with the final node `N+1` equal to `⊤`. -/
noncomputable def step2Height (L : ℝ) (N k : ℕ) : WithTop ℝ :=
  heightOfExpCoordinate (step2TimeNode L N k)

lemma step2TimeNode_pos_of_le {L : ℝ} {N k : ℕ} (hk : k ≤ N) :
    0 < step2TimeNode L N k := by
  have hkR : (k : ℝ) ≤ (N : ℝ) := by exact_mod_cast hk
  have hnum : 0 < (N : ℝ) + 1 - k := by linarith
  exact mul_pos (Real.exp_pos _) (div_pos hnum (by positivity))

lemma step2TimeNode_succ_nonneg_of_le {L : ℝ} {N k : ℕ} (hk : k ≤ N) :
    0 ≤ step2TimeNode L N (k + 1) := by
  have hkR : (k : ℝ) ≤ (N : ℝ) := by exact_mod_cast hk
  have hnum : 0 ≤ (N : ℝ) + 1 - (k + 1 : ℕ) := by
    push_cast
    linarith
  exact mul_nonneg (Real.exp_pos _).le (div_nonneg hnum (by positivity))

lemma step2TimeNode_le_exp (L : ℝ) (N k : ℕ) :
    step2TimeNode L N k ≤ Real.exp (-L) := by
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  have hfactor : ((N : ℝ) + 1 - k) / ((N : ℝ) + 1) ≤ 1 := by
    apply (div_le_one (by positivity)).2
    linarith
  unfold step2TimeNode
  calc
    Real.exp (-L) * (((N : ℝ) + 1 - k) / ((N : ℝ) + 1)) ≤
        Real.exp (-L) * 1 :=
      mul_le_mul_of_nonneg_left hfactor (Real.exp_pos (-L)).le
    _ = Real.exp (-L) := mul_one _

@[simp] lemma step2TimeNode_zero (L : ℝ) (N : ℕ) :
    step2TimeNode L N 0 = Real.exp (-L) := by
  unfold step2TimeNode
  simp only [Nat.cast_zero, sub_zero]
  rw [div_self (by positivity), mul_one]

@[simp] lemma step2TimeNode_last (L : ℝ) (N : ℕ) :
    step2TimeNode L N (N + 1) = 0 := by
  unfold step2TimeNode
  have hn : ((N : ℝ) + 1 - (N + 1 : ℕ)) = 0 := by push_cast; ring
  rw [hn, zero_div, mul_zero]

lemma step2TimeNode_mesh (L : ℝ) (N k : ℕ) :
    step2TimeNode L N k - step2TimeNode L N (k + 1) =
      Real.exp (-L) / ((N : ℝ) + 1) := by
  unfold step2TimeNode
  push_cast
  field_simp
  ring

@[simp] lemma step2TimeNode_penultimate (L : ℝ) (N : ℕ) :
    step2TimeNode L N N = Real.exp (-L) / ((N : ℝ) + 1) := by
  unfold step2TimeNode
  field_simp
  ring

lemma step2TimeNode_anti {L : ℝ} {N k l : ℕ} (hkl : k ≤ l) :
    step2TimeNode L N l ≤ step2TimeNode L N k := by
  have hklR : (k : ℝ) ≤ (l : ℝ) := by exact_mod_cast hkl
  unfold step2TimeNode
  have hdiv : ((N : ℝ) + 1 - l) / ((N : ℝ) + 1) ≤
      ((N : ℝ) + 1 - k) / ((N : ℝ) + 1) := by
    apply div_le_div_of_nonneg_right _ (by positivity)
    linarith
  exact mul_le_mul_of_nonneg_left hdiv (Real.exp_pos _).le

lemma step2TimeNode_strictAnti {L : ℝ} {N k l : ℕ} (hkl : k < l) :
    step2TimeNode L N l < step2TimeNode L N k := by
  have hklR : (k : ℝ) < (l : ℝ) := by exact_mod_cast hkl
  unfold step2TimeNode
  apply mul_lt_mul_of_pos_left _ (Real.exp_pos _)
  apply (div_lt_div_iff_of_pos_right (show 0 < (N : ℝ) + 1 by positivity)).2
  linarith

@[simp] lemma step2Height_zero (L : ℝ) (N : ℕ) :
    step2Height L N 0 = (L : WithTop ℝ) := by
  simp [step2Height]

@[simp] lemma step2Height_last (L : ℝ) (N : ℕ) :
    step2Height L N (N + 1) = ⊤ := by
  simp [step2Height]

lemma step2Height_eq_coe_threshold {L : ℝ} {N k : ℕ} (hk : k ≤ N) :
    step2Height L N k = (step2Threshold L N k : WithTop ℝ) := by
  rw [step2Height, heightOfExpCoordinate_of_pos (step2TimeNode_pos_of_le hk),
    step2Threshold]

lemma step2Height_mono {L : ℝ} {N k l : ℕ} (hkl : k ≤ l) (hl : l ≤ N) :
    step2Height L N k ≤ step2Height L N l := by
  have hle : step2TimeNode L N l ≤
      expCoordinate (step2Height L N k) := by
    rw [step2Height, expCoordinate_heightOfExpCoordinate_of_pos
      (step2TimeNode_pos_of_le (hkl.trans hl))]
    exact step2TimeNode_anti hkl
  exact (le_expCoordinate_iff_le_height (step2TimeNode_pos_of_le hl)).mp hle

lemma step2Height_strictMono {L : ℝ} {N k l : ℕ} (hkl : k < l) (hl : l ≤ N) :
    step2Height L N k < step2Height L N l := by
  have hlt : expCoordinate (step2Height L N l) < step2TimeNode L N k := by
    rw [step2Height, expCoordinate_heightOfExpCoordinate_of_pos
      (step2TimeNode_pos_of_le hl)]
    exact step2TimeNode_strictAnti hkl
  exact (expCoordinate_lt_iff_height_lt
    (step2TimeNode_pos_of_le (Nat.le_of_lt hkl |>.trans hl))).mp hlt

end Berw

namespace Berw

lemma expCoordinate_nonneg (x : WithTop ℝ) : 0 ≤ expCoordinate x := by
  induction x using WithTop.recTopCoe with
  | top => simp
  | coe x => exact (Real.exp_pos _).le

/-- The right-endpoint section used as the `k`-th cell value. -/
noncomputable def step2Section {P : Type*} (g : P × WithTop ℝ → ℝ)
    (L : ℝ) (N k : ℕ) (s : P) : ℝ :=
  g (s, step2Height L N (k + 1))

/-- The explicit finite tail-staircase approximant. -/
noncomputable def step2Staircase {P : Type*} (g : P × WithTop ℝ → ℝ)
    (L : ℝ) (N : ℕ) (s : P) (x : WithTop ℝ) : ℝ :=
  tailStaircase N (step2Threshold L N) (step2Section g L N) s x

lemma continuous_step2Section {P : Type*} [TopologicalSpace P]
    {g : P × WithTop ℝ → ℝ} (hg : Continuous g) (L : ℝ) (N k : ℕ) :
    Continuous (step2Section g L N k) := by
  apply hg.comp
  fun_prop

/-- First-cell selection in the compactifying time coordinate.  In addition
to the two height inequalities, the selected right endpoint is less than one
mesh width away from the actual point. -/
lemma exists_step2_cell {L : ℝ} {N : ℕ} {x : WithTop ℝ}
    (hx : (L : WithTop ℝ) < x) :
    ∃ j ≤ N, step2Height L N j < x ∧ x ≤ step2Height L N (j + 1) ∧
      dist (expCoordinate x) (step2TimeNode L N (j + 1)) <
        Real.exp (-L) / ((N : ℝ) + 1) := by
  classical
  let p : ℕ → Prop := fun k => step2TimeNode L N (k + 1) ≤ expCoordinate x
  have hpN : p N := by
    dsimp [p]
    rw [step2TimeNode_last]
    exact expCoordinate_nonneg x
  have hp : ∃ k, p k := ⟨N, hpN⟩
  let j : ℕ := Nat.find hp
  have hjN : j ≤ N := Nat.find_le hpN
  have hjx : p j := Nat.find_spec hp
  have htT : expCoordinate x < Real.exp (-L) := by
    have h := (expCoordinate_lt_iff_height_lt (x := x)
      (t := Real.exp (-L)) (Real.exp_pos (-L))).2 ?_
    · exact h
    · simpa using hx
  have htj : expCoordinate x < step2TimeNode L N j := by
    by_cases hj0 : j = 0
    · simpa [hj0] using htT
    · have hnot := Nat.find_min hp (m := j - 1) (by dsimp [j]; omega)
      have hnle : ¬step2TimeNode L N j ≤ expCoordinate x := by
        dsimp [p] at hnot
        simpa [Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hj0)] using hnot
      exact lt_of_not_ge hnle
  have hleft : step2Height L N j < x :=
    (expCoordinate_lt_iff_height_lt (step2TimeNode_pos_of_le hjN)).mp htj
  have hright : x ≤ step2Height L N (j + 1) := by
    rcases Nat.eq_or_lt_of_le hjN with hjeq | hjlt
    · rw [hjeq, step2Height_last]
      exact le_top
    · apply (le_expCoordinate_iff_le_height
        (step2TimeNode_pos_of_le (Nat.succ_le_of_lt hjlt))).mp
      exact hjx
  have hdist : dist (expCoordinate x) (step2TimeNode L N (j + 1)) <
      Real.exp (-L) / ((N : ℝ) + 1) := by
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hjx)]
    have hsub := sub_lt_sub_right htj (step2TimeNode L N (j + 1))
    rwa [step2TimeNode_mesh] at hsub
  exact ⟨j, hjN, hleft, hright, hdist⟩

lemma step2Staircase_eq_section_of_cell {P : Type*} {g : P × WithTop ℝ → ℝ}
    {L : ℝ} {N j : ℕ} {s : P} {x : WithTop ℝ} (hj : j ≤ N)
    (hleft : step2Height L N j < x) (hright : x ≤ step2Height L N (j + 1)) :
    step2Staircase g L N s x = step2Section g L N j s := by
  apply tailStaircase_eq_of_cell hj
  · intro r hrj
    have hle : step2Height L N r ≤ step2Height L N j :=
      step2Height_mono hrj hj
    have hlt := hle.trans_lt hleft
    rw [← step2Height_eq_coe_threshold (hrj.trans hj)]
    exact hlt
  · intro r hjr hrN
    have hle : step2Height L N (j + 1) ≤ step2Height L N r :=
      step2Height_mono (Nat.succ_le_of_lt hjr) hrN
    have hxr : x ≤ step2Height L N r := hright.trans hle
    rw [step2Height_eq_coe_threshold hrN] at hxr
    exact not_lt_of_ge hxr

lemma step2Staircase_eq_zero_of_le {P : Type*} {g : P × WithTop ℝ → ℝ}
    {L : ℝ} {N : ℕ} {s : P} {x : WithTop ℝ} (hx : x ≤ (L : WithTop ℝ)) :
    step2Staircase g L N s x = 0 := by
  apply tailStaircase_eq_zero
  intro k hkN hlt
  have hLk : (L : WithTop ℝ) ≤ step2Height L N k := by
    rw [← step2Height_zero L N]
    exact step2Height_mono (Nat.zero_le k) hkN
  rw [step2Height_eq_coe_threshold hkN] at hLk
  exact (not_lt_of_ge (hx.trans hLk)) hlt

end Berw

namespace Berw

/-- **Theorem C, Step 2: finite tail-staircase approximation.**  A continuous
compactly supported test on a compact metric position space times
`WithTop ℝ` is approximated uniformly, above its common finite support level,
by the explicit strict-tail staircase constructed from a uniform mesh in
`exp (-x)`.  The approximant vanishes at and below that level. -/
theorem exists_step2Staircase_compactSupport_approx
    {P : Type*} [PseudoMetricSpace P] [CompactSpace P]
    {g : P × WithTop ℝ → ℝ} (hg : Continuous g)
    (hgsupp : HasCompactSupport g) {ε : ℝ} (hε : 0 < ε) :
    ∃ (L : ℝ) (N : ℕ),
      (∀ z : P × WithTop ℝ, z.2 ≤ (L : WithTop ℝ) → g z = 0) ∧
      (∀ (s : P) (x : WithTop ℝ), x ≤ (L : WithTop ℝ) →
        step2Staircase g L N s x = 0) ∧
      (∀ (s : P) (x : WithTop ℝ), (L : WithTop ℝ) < x →
        |g (s, x) - step2Staircase g L N s x| ≤ ε) := by
  obtain ⟨L, hL⟩ := exists_real_level_eq_zero_of_hasCompactSupport hgsupp
  let T : ℝ := Real.exp (-L)
  have hT : 0 < T := Real.exp_pos _
  let Q := ↥(Set.Icc (0 : ℝ) T)
  let G : P × Q → ℝ := fun z => g (z.1, heightOfExpCoordinate z.2.1)
  have hheight : Continuous (fun t : Q => heightOfExpCoordinate t.1) := by
    exact (continuousOn_heightOfExpCoordinate T).domRestrict
  have hG : Continuous G := by
    apply hg.comp
    exact continuous_fst.prodMk (hheight.comp continuous_snd)
  obtain ⟨δ, hδ, huniform⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous hG) ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt (T / δ)
  have hTN : T < (N : ℝ) * δ := (div_lt_iff₀ hδ).mp hN
  have hmeshδ : T / ((N : ℝ) + 1) < δ := by
    apply (div_lt_iff₀ (show 0 < (N : ℝ) + 1 by positivity)).2
    have hNnon : (0 : ℝ) ≤ N := Nat.cast_nonneg _
    nlinarith [mul_nonneg hNnon hδ.le]
  refine ⟨L, N, hL, ?_, ?_⟩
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
    have hdist : dist (s, tx) (s, tq) < δ := by
      rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg]
      exact hmesh.trans hmeshδ
    have hu := huniform hdist
    rw [step2Staircase_eq_section_of_cell hjN hleft hright]
    have habs : |g (s, x) - step2Section g L N j s| < ε := by
      simpa [Real.dist_eq, G, tx, tq, step2Section, step2Height] using hu
    exact habs.le

/-- The position coefficients in the staircase are precisely the continuous
right-endpoint sections and their successive differences. -/
lemma step2Staircase_coefficients_continuous
    {P : Type*} [TopologicalSpace P] {g : P × WithTop ℝ → ℝ}
    (hg : Continuous g) (L : ℝ) (N : ℕ) :
    Continuous (step2Section g L N 0) ∧
      ∀ k : ℕ, Continuous (fun s =>
        step2Section g L N (k + 1) s - step2Section g L N k s) := by
  refine ⟨continuous_step2Section hg L N 0, fun k => ?_⟩
  exact (continuous_step2Section hg L N (k + 1)).sub
    (continuous_step2Section hg L N k)

/-- A signed continuous coefficient is the difference of two nonnegative
continuous coefficients, as used in the final line of the Step 2 construction. -/
lemma exists_nonneg_continuous_coefficient_decomposition
    {P : Type*} [TopologicalSpace P] {f : P → ℝ} (hf : Continuous f) :
    ∃ fpos fneg : P → ℝ, Continuous fpos ∧ Continuous fneg ∧
      (∀ s, 0 ≤ fpos s) ∧ (∀ s, 0 ≤ fneg s) ∧ ∀ s, f s = fpos s - fneg s := by
  refine ⟨fun s => max (f s) 0, fun s => max (-f s) 0,
    hf.max continuous_const, hf.neg.max continuous_const, ?_, ?_, ?_⟩
  · intro s
    exact le_max_right _ _
  · intro s
    exact le_max_right _ _
  · intro s
    rcases le_total 0 (f s) with h | h
    · simp [max_eq_left h, max_eq_right (neg_nonpos.mpr h)]
    · have hneg : 0 ≤ -f s := neg_nonneg.mpr h
      simp [max_eq_right h, max_eq_left hneg]

end Berw

namespace Berw

open scoped BigOperators

/-- The manuscript's position space `[0,1]` as a compact metric subtype. -/
abbrev Step2Position := ↥(Set.Icc (0 : ℝ) 1)

/-- The compact-support approximation specialized to the exact position space
in Theorem C. -/
theorem exists_unitInterval_step2Staircase_approx
    {g : Step2Position × WithTop ℝ → ℝ} (hg : Continuous g)
    (hgsupp : HasCompactSupport g) {ε : ℝ} (hε : 0 < ε) :
    ∃ (L : ℝ) (N : ℕ),
      (∀ z : Step2Position × WithTop ℝ, z.2 ≤ (L : WithTop ℝ) → g z = 0) ∧
      (∀ (s : Step2Position) (x : WithTop ℝ), x ≤ (L : WithTop ℝ) →
        step2Staircase g L N s x = 0) ∧
      (∀ (s : Step2Position) (x : WithTop ℝ), (L : WithTop ℝ) < x →
        |g (s, x) - step2Staircase g L N s x| ≤ ε) :=
  exists_step2Staircase_compactSupport_approx hg hgsupp hε

/-- Actual marked-configuration form of Step 2.  The same finite staircase
and uniform error give an error of at most `ε` times the number of actual
labels above `L`.  This is deterministic: it does not assert a Poisson limit
or include tightness as a hypothesis. -/
theorem exists_unitInterval_step2_disappearance_integral_approx
    {m : ℕ} {ι : Type*} [DecidableEq ι]
    (ξ : ℕ → Window (m + 1) ι) (I : Finset ι)
    (pos : ι → Step2Position) (lam memory scale : ℝ)
    {g : Step2Position × WithTop ℝ → ℝ} (hg : Continuous g)
    (hgsupp : HasCompactSupport g) {ε : ℝ} (hε : 0 < ε) :
    ∃ (L : ℝ) (N : ℕ),
      (∀ z : Step2Position × WithTop ℝ, z.2 ≤ (L : WithTop ℝ) → g z = 0) ∧
      (∀ (s : Step2Position) (x : WithTop ℝ), x ≤ (L : WithTop ℝ) →
        step2Staircase g L N s x = 0) ∧
      (∀ (s : Step2Position) (x : WithTop ℝ), (L : WithTop ℝ) < x →
        |g (s, x) - step2Staircase g L N s x| ≤ ε) ∧
      |(∫ z, g z ∂disappearancePointMeasure ξ I pos lam memory scale) -
          ∫ z, step2Staircase g L N z.1 z.2
            ∂disappearancePointMeasure ξ I pos lam memory scale| ≤
        ε * (marksAbove ξ I pos lam memory scale L).card := by
  obtain ⟨L, N, hg0, hh0, hε_g⟩ :=
    exists_unitInterval_step2Staircase_approx hg hgsupp hε
  refine ⟨L, N, hg0, hh0, hε_g, ?_⟩
  apply integral_disappearancePointMeasure_approx_le ξ I pos lam memory scale
    L ε hε.le g (fun z => step2Staircase g L N z.1 z.2) hg0
  · rintro ⟨s, x⟩ hx
    exact hh0 s x hx
  · rintro ⟨s, x⟩ hx
    exact hε_g s x hx

end Berw
