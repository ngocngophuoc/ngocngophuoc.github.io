import Berw.TheoremCActualGlobalLimit
import Berw.TheoremCSequenceApprox
import Berw.TheoremCPeriodicTails

namespace Berw

open scoped BigOperators BoundedContinuousFunction Topology NNReal ENNReal
open MeasureTheory ProbabilityTheory Set Filter Preorder

set_option autoImplicit false
set_option maxHeartbeats 800000

def markedUpperRegion {β : Type*} (L : ℝ) : Set (β × WithTop ℝ) :=
  Set.univ ×ˢ Set.Ioi (L : WithTop ℝ)

lemma measurableSet_markedUpperRegion {β : Type*} [MeasurableSpace β] (L : ℝ) :
    MeasurableSet (markedUpperRegion (β := β) L) :=
  MeasurableSet.univ.prod measurableSet_Ioi

lemma strictTailIndicator_prod_eq_indicator {β : Type*} (L : ℝ) :
    (fun z : β × WithTop ℝ => strictTailIndicator L z.2) =
      (markedUpperRegion L).indicator (fun _ => (1 : ℝ)) := by
  funext z
  by_cases hz : (L : WithTop ℝ) < z.2
  · rw [strictTailIndicator_of_lt hz]
    simp [markedUpperRegion, hz]
  · rw [strictTailIndicator_of_not_lt hz]
    simp [markedUpperRegion, hz]

/-- Raw real integrals of nonnegative measurable tests are Giry measurable. -/
lemma measurable_measure_integral_of_nonneg {P : Type*} [MeasurableSpace P]
    {F : P → ℝ} (hF : Measurable F) (hF0 : ∀ z, 0 ≤ F z) :
    Measurable (fun ξ : Measure P => ∫ z, F z ∂ξ) := by
  have heq : (fun ξ : Measure P => ∫ z, F z ∂ξ) = markedTailLintegralPPP F := by
    funext ξ
    exact integral_eq_lintegral_of_nonneg_ae
      (Eventually.of_forall hF0) hF.aestronglyMeasurable
  rw [heq]
  exact measurable_markedTailLintegralPPP hF

lemma measure_integral_nonneg {P : Type*} [MeasurableSpace P]
    {F : P → ℝ} (hF0 : ∀ z, 0 ≤ F z) (ξ : Measure P) :
    0 ≤ ∫ z, F z ∂ξ := integral_nonneg hF0

lemma integrable_of_bound_of_forall_notMem_eq_zero {P : Type*} [MeasurableSpace P]
    {ξ : Measure P} {A : Set P} {F : P → ℝ} {C : ℝ}
    (hA : MeasurableSet A) (hfin : ξ A < ∞) (hFm : Measurable F)
    (hbound : ∀ z, ‖F z‖ ≤ C) (hzero : ∀ z, z ∉ A → F z = 0) :
    Integrable F ξ := by
  apply IntegrableOn.integrable_of_forall_notMem_eq_zero
    (IntegrableOn.of_bound hfin hFm.aestronglyMeasurable C
      (Eventually.of_forall hbound))
  exact hzero

lemma step2Staircase_le_of_forall_le {P : Type*} [TopologicalSpace P]
    {g : P × WithTop ℝ → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hgC : ∀ z, g z ≤ C) (L : ℝ) (N : ℕ) (s : P) (x : WithTop ℝ) :
    step2Staircase g L N s x ≤ C := by
  by_cases hx : x ≤ (L : WithTop ℝ)
  · rw [step2Staircase_eq_zero_of_le hx]
    exact hC
  · obtain ⟨j, hjN, hleft, hright, hdist⟩ :=
      exists_step2_cell (L := L) (N := N) (lt_of_not_ge hx)
    rw [step2Staircase_eq_section_of_cell hjN hleft hright]
    exact hgC _

lemma abs_step2Staircase_le {P : Type*} [TopologicalSpace P]
    {g : P × WithTop ℝ → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hg0 : ∀ z, 0 ≤ g z) (hgC : ∀ z, g z ≤ C)
    (L : ℝ) (N : ℕ) (z : P × WithTop ℝ) :
    ‖step2Staircase g L N z.1 z.2‖ ≤ C := by
  rw [Real.norm_eq_abs, abs_of_nonneg (step2Staircase_nonneg hg0 L N z.1 z.2)]
  exact step2Staircase_le_of_forall_le hC hgC L N z.1 z.2

/-- Fixed-support-level strengthening of Step 2. -/
theorem exists_step2Staircase_approx_at_level
    {P : Type*} [PseudoMetricSpace P] [CompactSpace P]
    {g : P × WithTop ℝ → ℝ} (hg : Continuous g) {L : ℝ}
    (hL : ∀ z : P × WithTop ℝ, z.2 ≤ (L : WithTop ℝ) → g z = 0)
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
  have hheight : Continuous (fun t : Q => heightOfExpCoordinate t.1) :=
    (continuousOn_heightOfExpCoordinate T).domRestrict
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
  refine ⟨N, fun s x hx => step2Staircase_eq_zero_of_le hx, ?_⟩
  intro s x hx
  obtain ⟨j, hjN, hleft, hright, hmesh⟩ := exists_step2_cell (L := L) (N := N) hx
  have htmem : expCoordinate x ∈ Set.Icc (0 : ℝ) T := by
    refine ⟨expCoordinate_nonneg x, ?_⟩
    have ht : expCoordinate x < Real.exp (-L) := by
      apply (expCoordinate_lt_iff_height_lt (Real.exp_pos (-L))).2
      simpa only [heightOfExpCoordinate_exp_neg] using hx
    exact ht.le
  have hqmem : step2TimeNode L N (j + 1) ∈ Set.Icc (0 : ℝ) T := by
    exact ⟨step2TimeNode_succ_nonneg_of_le hjN, step2TimeNode_le_exp L N (j + 1)⟩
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

lemma abs_integral_sub_le_of_approx {P : Type*} [MeasurableSpace P]
    {ξ : Measure P} {A : Set P} {F S : P → ℝ} {ε : ℝ}
    (hA : MeasurableSet A) (hfin : ξ A < ∞) (hε : 0 ≤ ε)
    (hFi : Integrable F ξ) (hSi : Integrable S ξ)
    (hzeroF : ∀ z, z ∉ A → F z = 0) (hzeroS : ∀ z, z ∉ A → S z = 0)
    (herr : ∀ z ∈ A, |F z - S z| ≤ ε) :
    |(∫ z, F z ∂ξ) - ∫ z, S z ∂ξ| ≤ ε * ξ.real A := by
  have hpoint : ∀ z, |F z - S z| ≤ ε * A.indicator (fun _ => (1 : ℝ)) z := by
    intro z
    by_cases hz : z ∈ A
    · simp [hz, herr z hz]
    · simp [hz, hzeroF z hz, hzeroS z hz, hε]
  have hsub : Integrable (fun z => F z - S z) ξ := hFi.sub hSi
  have hbound : Integrable (fun z => ε * A.indicator (fun _ => (1 : ℝ)) z) ξ :=
    ((integrableOn_const hfin.ne).integrable_indicator hA).const_mul ε
  rw [← integral_sub hFi hSi]
  calc
    |∫ z, (F z - S z) ∂ξ| ≤ ∫ z, |F z - S z| ∂ξ := abs_integral_le_integral_abs
    _ ≤ ∫ z, ε * A.indicator (fun _ => (1 : ℝ)) z ∂ξ :=
      integral_mono_ae hsub.abs hbound (Eventually.of_forall hpoint)
    _ = ε * ξ.real A := by
      rw [integral_const_mul]
      congr 1
      simpa using (integral_indicator_const (μ := ξ) (1 : ℝ) hA)

end Berw

namespace Berw

open scoped BigOperators BoundedContinuousFunction Topology NNReal ENNReal
open MeasureTheory ProbabilityTheory Set Filter Preorder

local instance compactSupportWindowMeasurableSpace (m : ℕ) (ι : Type*) :
    MeasurableSpace (Window m ι) := ⊤

/-- A real nonnegative random variable has arbitrarily small real tails. -/
lemma exists_real_tail_of_single {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (hμ : IsProbabilityMeasure μ) (N : Ω → ℝ)
    (hN : Measurable N) (hN0 : ∀ ω, 0 ≤ N ω) {δ : ℝ} (hδ : 0 < δ) :
    ∃ K : ℝ, μ.real {ω | K < N ω} ≤ δ := by
  letI : IsProbabilityMeasure μ := hμ
  let ρ : Measure ℝ := μ.map N
  letI hρ : IsProbabilityMeasure ρ := Measure.isProbabilityMeasure_map hN.aemeasurable
  have htight : IsTightMeasureSet {ρ} := isTightMeasureSet_singleton
  have htend := tendsto_measure_norm_gt_of_isTightMeasureSet htight
  have hevent : ∀ᶠ K : ℝ in atTop,
      (⨆ σ ∈ ({ρ} : Set (Measure ℝ)), σ {r : ℝ | K < ‖r‖}) < ENNReal.ofReal δ :=
    (tendsto_order.1 htend).2 _ (ENNReal.ofReal_pos.mpr hδ)
  obtain ⟨K, hK⟩ := eventually_atTop.1 hevent
  refine ⟨K, ?_⟩
  have hle : ρ {r : ℝ | K < ‖r‖} ≤
      ⨆ σ ∈ ({ρ} : Set (Measure ℝ)), σ {r : ℝ | K < ‖r‖} := by
    apply le_iSup_of_le ρ
    apply le_iSup_of_le (Set.mem_singleton ρ)
    exact le_rfl
  have hENN : ρ {r : ℝ | K < ‖r‖} ≤ ENNReal.ofReal δ :=
    hle.trans (hK K le_rfl).le
  have hreal : ρ.real {r : ℝ | K < ‖r‖} ≤ δ := by
    simpa [Measure.real, ENNReal.toReal_ofReal hδ.le] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top hENN
  have hset : N ⁻¹' {r : ℝ | K < ‖r‖} = {ω | K < N ω} := by
    ext ω
    simp [Real.norm_eq_abs, abs_of_nonneg (hN0 ω)]
  rw [← hset]
  exact (by
    rw [Measure.real, ← Measure.map_apply_of_aemeasurable hN.aemeasurable
      (measurableSet_lt measurable_const measurable_norm)]
    exact hreal)

/-- Every measurable test gives a measurable integral on the actual finite
path configuration, by its finite Dirac-sum formula. -/
lemma measurable_actual_disappearance_integral
    {m : ℕ} {β : Type*} [MeasurableSpace β] [MeasurableSingletonClass β]
    {F : β × WithTop ℝ → ℝ} (hF : Measurable F)
    (pos : Fin (m + 1) → β) (lam scale : ℝ) :
    Measurable (fun ξ : ℕ → Window (m + 1) (Fin (m + 1)) =>
      ∫ z, F z ∂disappearancePointMeasure ξ Finset.univ pos lam
        (((m + 1 : ℕ) : ℝ)) scale) := by
  have heq : (fun ξ : ℕ → Window (m + 1) (Fin (m + 1)) =>
      ∫ z, F z ∂disappearancePointMeasure ξ Finset.univ pos lam
        (((m + 1 : ℕ) : ℝ)) scale) =
      (fun ξ => ∑ i : Fin (m + 1), F (pos i,
        rescaledDeathTime lam (((m + 1 : ℕ) : ℝ)) scale (familyDeath ξ i))) := by
    funext ξ
    exact integral_disappearancePointMeasure_any ξ Finset.univ pos lam
      (((m + 1 : ℕ) : ℝ)) scale F
  rw [heq]
  apply Finset.measurable_sum
  intro i hi
  apply hF.comp
  exact measurable_const.prodMk ((measurable_rescaledDeathTime_compactLimit lam (((m + 1 : ℕ) : ℝ)) scale).comp
    (measurable_familyDeath_compactLimit i))

/-- Positive/negative continuous copies of a finite signed tail family. -/
noncomputable def tailPosNegCoeff {δ P : Type*} [DecidableEq δ]
    (c : δ → P → ℝ) : (δ × Bool) → δ → P → ℝ :=
  fun r k s => if k = r.1 then (if r.2 then max (c r.1 s) 0 else max (-c r.1 s) 0) else 0

noncomputable def tailPosNegSign {δ : Type*} : δ × Bool → ℝ :=
  fun r => if r.2 then 1 else -1

lemma tailPosNegCoeff_continuous {δ P : Type*} [DecidableEq δ]
    [TopologicalSpace P] {c : δ → P → ℝ} (hc : ∀ k, Continuous (c k))
    (r : δ × Bool) (k : δ) : Continuous (tailPosNegCoeff c r k) := by
  unfold tailPosNegCoeff
  split_ifs with hk hb
  · exact (hc r.1).max continuous_const
  · exact (hc r.1).neg.max continuous_const
  · exact continuous_const

lemma tailPosNegCoeff_nonneg {δ P : Type*} [DecidableEq δ]
    (c : δ → P → ℝ) (r : δ × Bool) (k : δ) (s : P) :
    0 ≤ tailPosNegCoeff c r k s := by
  by_cases hk : k = r.1
  · subst k
    by_cases hb : r.2 <;> simp [tailPosNegCoeff, hb]
  · simp [tailPosNegCoeff, hk]

lemma tailPosNegCoeff_le {δ P : Type*} [DecidableEq δ]
    {c : δ → P → ℝ} {C : ℝ} (hb : ∀ k s, -C ≤ c k s ∧ c k s ≤ C)
    (r : δ × Bool) (k : δ) (s : P) : tailPosNegCoeff c r k s ≤ C := by
  have hlo := (hb k s).1
  have hhi := (hb k s).2
  have hC : 0 ≤ C := by linarith
  by_cases hk : k = r.1
  · have hlo' : -C ≤ c r.1 s := hk ▸ hlo
    have hhi' : c r.1 s ≤ C := hk ▸ hhi
    by_cases hr : r.2
    · simp only [tailPosNegCoeff, hk, hr, if_pos]
      exact max_le hhi' hC
    · simp only [tailPosNegCoeff, hk, hr, Bool.false_eq_true, ↓reduceIte, if_pos]
      exact max_le (by linarith) hC
  · simp [tailPosNegCoeff, hk, hC]

lemma markedTailTest_tailPosNegCoeff {δ P : Type*} [Fintype δ] [DecidableEq δ]
    (c : δ → P → ℝ) (τ : δ → ℝ) (r : δ × Bool) (z : P × WithTop ℝ) :
    markedTailTest (tailPosNegCoeff c r) τ z =
      (if r.2 then max (c r.1 z.1) 0 else max (-c r.1 z.1) 0) *
        strictTailIndicator (τ r.1) z.2 := by
  rw [markedTailTest_eq_sum_strictTailIndicator]
  simp [tailPosNegCoeff]

lemma sum_tailPosNegSign_markedTailTest {δ P : Type*} [Fintype δ] [DecidableEq δ]
    (c : δ → P → ℝ) (τ : δ → ℝ) (z : P × WithTop ℝ) :
    (∑ r, tailPosNegSign r * markedTailTest (tailPosNegCoeff c r) τ z) =
      markedTailTest c τ z := by
  simp_rw [markedTailTest_tailPosNegCoeff]
  rw [Fintype.sum_prod_type]
  simp only [tailPosNegSign, Bool.forall_bool, Bool.cond_true, Bool.cond_false,
    Fintype.sum_bool, if_true, if_false, one_mul, neg_one_mul]
  rw [markedTailTest_eq_sum_strictTailIndicator]
  apply Finset.sum_congr rfl
  intro k hk
  cases hck : le_total 0 (c k z.1) with
  | inl h =>
      simp [max_eq_left h, max_eq_right (neg_nonpos.mpr h)]
  | inr h =>
      have hn : 0 ≤ -c k z.1 := neg_nonneg.mpr h
      simp [max_eq_right h, max_eq_left hn]

end Berw

namespace Berw

open scoped BigOperators BoundedContinuousFunction Topology NNReal ENNReal
open MeasureTheory ProbabilityTheory Set Filter Preorder

lemma step2Threshold_zero_eq (L : ℝ) (N : ℕ) : step2Threshold L N 0 = L := by
  rw [step2Threshold, step2TimeNode_zero, Real.log_exp, neg_neg]

lemma step2Threshold_le_self {L : ℝ} {N : ℕ} {k : ℕ} (hk : k ≤ N) :
    L ≤ step2Threshold L N k := by
  have hmono := step2Height_mono (L := L) (N := N) (k := 0) (l := k)
    (Nat.zero_le k) hk
  rw [step2Height_zero, step2Height_eq_coe_threshold hk] at hmono
  exact WithTop.coe_le_coe.mp hmono

lemma tailStaircaseCoefficient_step2Section_bounds {P : Type*}
    {g : P × WithTop ℝ → ℝ} {C : ℝ}
    (hg0 : ∀ z, 0 ≤ g z) (hgC : ∀ z, g z ≤ C) (L : ℝ) (N : ℕ) (k : Fin (N + 1))
    (s : P) : -C ≤ tailStaircaseCoefficient N (step2Section g L N) k s ∧
      tailStaircaseCoefficient N (step2Section g L N) k s ≤ C := by
  refine Fin.cases ?_ (fun j => ?_) k
  · change -C ≤ step2Section g L N 0 s ∧ step2Section g L N 0 s ≤ C
    have h0 : 0 ≤ step2Section g L N 0 s := hg0 _
    have hC0 : 0 ≤ C := h0.trans (hgC _)
    exact ⟨(neg_nonpos.mpr hC0).trans h0, hgC _⟩
  · change -C ≤ step2Section g L N (j + 1) s - step2Section g L N j s ∧
      step2Section g L N (j + 1) s - step2Section g L N j s ≤ C
    have h10 := hg0 (s, step2Height L N (j + 2))
    have h1C := hgC (s, step2Height L N (j + 2))
    have h00 := hg0 (s, step2Height L N (j + 1))
    have h0C := hgC (s, step2Height L N (j + 1))
    change -C ≤ g (s, step2Height L N (j + 2)) - g (s, step2Height L N (j + 1)) ∧
      g (s, step2Height L N (j + 2)) - g (s, step2Height L N (j + 1)) ≤ C
    constructor <;> linarith

/-- Integrability of a finite marked-tail test on a configuration with finite
mass in its common strict upper support region. -/
lemma integrable_markedTailTest_of_finite {δ P : Type*} [Fintype δ] [DecidableEq δ]
    [MeasurableSpace P] (f : δ → P → ℝ) (τ : δ → ℝ) (C : δ → ℝ) (L : ℝ)
    (hC : ∀ k s, f k s ≤ C k) (hC0 : ∀ k, 0 ≤ C k) (hL : ∀ k, L ≤ τ k)
    (hfm : ∀ k, Measurable (f k)) (hf0 : ∀ k s, 0 ≤ f k s)
    {ξ : Measure (P × WithTop ℝ)} (hξ : ξ (markedUpperRegion L) < ∞) :
    Integrable (markedTailTest f τ) ξ := by
  let D : ℝ := ∑ k, C k
  have hD : 0 ≤ D := Finset.sum_nonneg fun k _ => hC0 k
  have hbound : ∀ z, ‖markedTailTest f τ z‖ ≤ D := by
    intro z
    rw [Real.norm_eq_abs, abs_of_nonneg (markedTailTest_nonneg f τ hf0 z)]
    calc
      markedTailTest f τ z ≤ D * strictTailIndicator L z.2 := by
        exact markedTailTest_le_sum_coeff_indicator f τ C L hC hC0 hL z.1 z.2
      _ ≤ D := by
        by_cases hz : (L : WithTop ℝ) < z.2
        · rw [strictTailIndicator_of_lt hz, mul_one]
        · rw [strictTailIndicator_of_not_lt hz, mul_zero]
          exact hD
  apply integrable_of_bound_of_forall_notMem_eq_zero
    (measurableSet_markedUpperRegion L) hξ
    (measurable_markedTailTest_of_measurable f τ hfm) hbound
  intro z hz
  apply markedTailTest_eq_zero_of_le_for_ppp f τ L hL z
  apply le_of_not_gt
  intro h
  exact hz ⟨Set.mem_univ _, h⟩

lemma integral_sum_markedTailTest_of_finite {α δ P : Type*} [Fintype α] [DecidableEq α]
    [Fintype δ] [DecidableEq δ] [MeasurableSpace P]
    (f : α → δ → P → ℝ) (τ : δ → ℝ) (C : α → δ → ℝ) (L : ℝ)
    (hC : ∀ r k s, f r k s ≤ C r k) (hC0 : ∀ r k, 0 ≤ C r k)
    (hL : ∀ k, L ≤ τ k) (hfm : ∀ r k, Measurable (f r k))
    (hf0 : ∀ r k s, 0 ≤ f r k s) {ξ : Measure (P × WithTop ℝ)}
    (hξ : ξ (markedUpperRegion L) < ∞) (u : α → ℝ) :
    (∫ z, ∑ r, u r * markedTailTest (f r) τ z ∂ξ) =
      ∑ r, u r * ∫ z, markedTailTest (f r) τ z ∂ξ := by
  rw [integral_finsetSum Finset.univ]
  · apply Finset.sum_congr rfl
    intro r hr
    exact integral_const_mul _ _
  · intro r hr
    exact (integrable_markedTailTest_of_finite (f r) τ (C r) L
      (hC r) (hC0 r) hL (hfm r) (hf0 r) hξ).const_mul (u r)

lemma ae_integral_sum_markedTailTest_global {α δ β : Type*}
    [Fintype α] [DecidableEq α] [Fintype δ] [DecidableEq δ]
    [MeasurableSpace β] [MeasurableSingletonClass β] [Inhabited β]
    [TopologicalSpace β] [CompactSpace β]
    (κ : ℝ≥0) (ν : Measure β) [IsFiniteMeasure ν]
    (f : α → δ → β → ℝ) (τ : δ → ℝ) (C : α → δ → ℝ) (L : ℝ)
    (hC : ∀ r k s, f r k s ≤ C r k) (hC0 : ∀ r k, 0 ≤ C r k)
    (hL : ∀ k, L ≤ τ k) (hfm : ∀ r k, Measurable (f r k))
    (hf0 : ∀ r k s, 0 ≤ f r k s) (u : α → ℝ) :
    ∀ᵐ ξ ∂theoremCGlobalPointProcess κ ν,
      (∫ z, ∑ r, u r * markedTailTest (f r) τ z ∂ξ) =
        ∑ r, u r * ∫ z, markedTailTest (f r) τ z ∂ξ := by
  have hfin : ∀ᵐ ξ ∂theoremCGlobalPointProcess κ ν,
      ξ (markedUpperRegion L) < ∞ :=
    ae_theoremCGlobalPointProcess_ne_top_of_subset_Ioi κ ν
      (measurableSet_markedUpperRegion L) (fun z hz => hz)
  filter_upwards [hfin] with ξ hξ
  exact integral_sum_markedTailTest_of_finite f τ C L hC hC0 hL hfm hf0 hξ u

lemma integral_disappearance_signed_tailPosNeg
    {m : ℕ} {δ β : Type*} [Fintype δ] [DecidableEq δ]
    [MeasurableSpace β] [MeasurableSingletonClass β]
    (c : δ → β → ℝ) (τ : δ → ℝ) (ξ : ℕ → Window (m + 1) (Fin (m + 1)))
    (pos : Fin (m + 1) → β) (lam scale : ℝ) :
    (∑ r, tailPosNegSign r * ∫ z, markedTailTest (tailPosNegCoeff c r) τ z
      ∂disappearancePointMeasure ξ Finset.univ pos lam (((m + 1 : ℕ) : ℝ)) scale) =
      ∫ z, markedTailTest c τ z
        ∂disappearancePointMeasure ξ Finset.univ pos lam (((m + 1 : ℕ) : ℝ)) scale := by
  simp_rw [integral_disappearancePointMeasure_any]
  calc
    (∑ r, tailPosNegSign r * ∑ i : Fin (m + 1),
      markedTailTest (tailPosNegCoeff c r) τ (pos i,
        rescaledDeathTime lam (((m + 1 : ℕ) : ℝ)) scale (familyDeath ξ i))) =
        ∑ i : Fin (m + 1), ∑ r, tailPosNegSign r *
          markedTailTest (tailPosNegCoeff c r) τ (pos i,
            rescaledDeathTime lam (((m + 1 : ℕ) : ℝ)) scale (familyDeath ξ i)) := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i hi
      exact sum_tailPosNegSign_markedTailTest c τ _

end Berw

namespace Berw

open scoped BigOperators BoundedContinuousFunction Topology NNReal ENNReal
open MeasureTheory ProbabilityTheory Set Filter Preorder

local instance step2GlobalWindowMeasurableSpace (m : ℕ) (ι : Type*) :
    MeasurableSpace (Window m ι) := ⊤

/-- The exact Laplace limit of every nonnegative Step-2 staircase, to the
actual global marked PPP. Signed successive coefficients are handled through
joint convergence of their positive and negative parts. -/
theorem tendsto_step2Staircase_selectedThreshold_global
    {p B M : ℝ} {β : Type*} [MeasurableSpace β] [MeasurableSingletonClass β]
    [Inhabited β] [TopologicalSpace β] [OpensMeasurableSpace β] [BorelSpace β]
    [CompactSpace β] [FirstCountableTopology β]
    (hp : 0 < p) (hp1 : p < 1) (hB : 0 < B) (hM : 0 < M)
    (lam : ℝ) (hlam : 0 < lam) (hlamroot : p * (Real.exp lam - 1) = lam)
    (a : ℕ → ℝ) (ha : Tendsto a atTop atTop)
    (ha_le : ∀ m, a m ≤ (((m + 1 : ℕ) : ℝ)))
    (J : ℕ → Finset ℕ) (hJ : ∀ m, ∀ j ∈ J m, 1 ≤ j ∧ j ≤ m + 1)
    (pos : (m : ℕ) → Fin (m + 1) → β) (ν : FiniteMeasure β)
    {g : β × WithTop ℝ → ℝ} (hg : Continuous g) (hg0 : ∀ z, 0 ≤ g z)
    (L : ℝ) (N : ℕ) (C : ℝ) (hC0 : 0 ≤ C) (hgC : ∀ z, g z ≤ C)
    (hτB : ∀ k : Fin (N + 1), |step2Threshold L N k| ≤ B)
    (hV : ∀ m, ∑ j ∈ J m, weight p lam ((j : ℝ) / (((m + 1 : ℕ) : ℝ))) ≤ M * a m)
    (hprofile : Tendsto (fun m => initialProfileFiniteMeasure (a m)
      (initialPositionWeights p lam (J m)) (pos m)) atTop (𝓝 ν)) :
    Tendsto (fun m => ∫ ξ, Real.exp (-(∫ z, step2Staircase g L N z.1 z.2
      ∂disappearancePointMeasure ξ Finset.univ (pos m) lam (((m + 1 : ℕ) : ℝ)) (a m)))
      ∂selectedBerwPathMeasure hp.le hp1.le m (J m)) atTop
    (𝓝 (∫ ξ, finitePPPLaplaceIntegrand (fun z => step2Staircase g L N z.1 z.2) ξ
      ∂theoremCGlobalPointProcess
        ⟨kappa p lam, (R10.kappa_pos_of_root hp hp1 hlam).le⟩ (ν : Measure β))) := by
  classical
  let τ : Fin (N + 1) → ℝ := fun k => step2Threshold L N k
  let c : Fin (N + 1) → β → ℝ := tailStaircaseCoefficient N (step2Section g L N)
  let f : (Fin (N + 1) × Bool) → Fin (N + 1) → β → ℝ := tailPosNegCoeff c
  let Cb : (Fin (N + 1) × Bool) → Fin (N + 1) → ℝ := fun _ _ => C
  let κ : ℝ≥0 := ⟨kappa p lam, (R10.kappa_pos_of_root hp hp1 hlam).le⟩
  let μ : (m : ℕ) → Measure (ℕ → Window (m + 1) (Fin (m + 1))) := fun m =>
    selectedBerwPathMeasure hp.le hp1.le m (J m)
  let Pt : Measure (Measure (β × WithTop ℝ)) := theoremCGlobalPointProcess κ (ν : Measure β)
  let X : ∀ m, (ℕ → Window (m + 1) (Fin (m + 1))) → (Fin (N + 1) × Bool) → ℝ :=
    fun m ξ r => ∫ z, markedTailTest (f r) τ z ∂disappearancePointMeasure ξ
      Finset.univ (pos m) lam (((m + 1 : ℕ) : ℝ)) (a m)
  let Z : Measure (β × WithTop ℝ) → (Fin (N + 1) × Bool) → ℝ := fun ξ r =>
    ∫ z, markedTailTest (f r) τ z ∂ξ
  have hc : ∀ k, Continuous (c k) := by
    intro k
    refine Fin.cases ?_ (fun j => ?_) k
    · change Continuous (step2Section g L N 0)
      exact continuous_step2Section hg L N 0
    · change Continuous (fun s => step2Section g L N (j + 1) s - step2Section g L N j s)
      exact (continuous_step2Section hg L N (j + 1)).sub (continuous_step2Section hg L N j)
  have hcb : ∀ k s, -C ≤ c k s ∧ c k s ≤ C :=
    tailStaircaseCoefficient_step2Section_bounds hg0 hgC L N
  have hL : ∀ k, L ≤ τ k := fun k => step2Threshold_le_self (Nat.le_of_lt_succ k.isLt)
  have hfc : ∀ r k, Continuous (f r k) := fun r k => tailPosNegCoeff_continuous hc r k
  have hf0 : ∀ r k s, 0 ≤ f r k s := fun r k s => tailPosNegCoeff_nonneg c r k s
  have hfm : ∀ r k, Measurable (f r k) := fun r k => (hfc r k).measurable
  have hCf : ∀ r k s, f r k s ≤ Cb r k := by
    intro r k s
    exact tailPosNegCoeff_le hcb r k s
  have hCb0 : ∀ r k, 0 ≤ Cb r k := fun r k => hC0
  have hXm : ∀ m, Measurable (X m) := by
    intro m
    exact measurable_actualTailVector f τ (pos m) lam (a m)
  have hX0 : ∀ m ξ r, 0 ≤ X m ξ r := by
    intro m ξ r
    exact integral_nonneg (fun z => markedTailTest_nonneg (f r) τ (hf0 r) z)
  have hZm : AEMeasurable Z Pt := by
    apply Measurable.aemeasurable
    apply measurable_pi_lambda
    intro r
    exact measurable_measure_integral_of_nonneg
      (measurable_markedTailTest_of_measurable (f r) τ (hfm r))
      (markedTailTest_nonneg (f r) τ (hf0 r))
  have hZ0 : ∀ ξ r, 0 ≤ Z ξ r := by
    intro ξ r
    exact integral_nonneg (fun z => markedTailTest_nonneg (f r) τ (hf0 r) z)
  have htight : IsTightMeasureSet {ρ : Measure
      (NonnegativeRealVector (Fin (N + 1) × Bool)) | ∃ m,
      ρ = (μ m).map (fun ξ => nonnegativeRealVectorOf (X m ξ) (hX0 m ξ))} := by
    simpa only [μ, X, f, Cb, nonnegativeRealVectorOf] using
      (isTightMeasureSet_actualTailVector_sequence hp hp1 hB hM lam hlam hlamroot
        a ha ha_le J hJ pos f τ Cb L hf0 hCf hCb0 hL hV)
  have hjoint : ∀ u : (Fin (N + 1) × Bool) → ℝ, (∀ r, 0 ≤ u r) →
      Tendsto (fun m => ∫ ξ, Real.exp (-∑ r, u r * X m ξ r) ∂μ m) atTop
        (𝓝 (∫ ξ, Real.exp (-∑ r, u r * Z ξ r) ∂Pt)) := by
    intro u hu
    obtain ⟨lam', hlam', hroot', hlim⟩ :=
      exists_tendsto_joint_selectedThreshold_markedLaplace_global hp hp1 hB hM
        a ha ha_le J hJ pos ν u f τ L hu (by simpa only [τ] using hτB)
        hfc hf0 hL
    have heq : lam' = lam := lambda_unique_of_roots_sequence hp hp1 hlam' hroot' hlam hlamroot
    subst lam'
    have hmain := hlim hV hprofile
    have hsum := ae_integral_sum_markedTailTest_global κ (ν : Measure β)
      f τ Cb L hCf hCb0 hL hfm hf0 u
    have htarget : (∫ ξ, finitePPPLaplaceIntegrand
        (markedTailTest (combinedTailCoefficients u f) (combinedTailThresholds τ)) ξ ∂Pt) =
        ∫ ξ, Real.exp (-∑ r, u r * Z ξ r) ∂Pt := by
      apply integral_congr_ae
      filter_upwards [hsum] with ξ hξ
      simp only [finitePPPLaplaceIntegrand, markedTailTest_combined, Z]
      rw [hξ]
    rw [htarget] at hmain
    simpa only [μ, X, Pt, κ] using hmain
  have hdist : TendstoInDistribution X atTop Z μ Pt :=
    tendstoInDistribution_nonnegative_of_joint_laplace_of_tight μ Pt X Z
      (fun m => (hXm m).aemeasurable) hZm hX0 hZ0 htight hjoint
  let H : ((Fin (N + 1) × Bool) → ℝ) → ℝ := fun x => ∑ r, tailPosNegSign r * x r
  have hH : Continuous H := by
    apply continuous_finsetSum
    intro r hr
    exact continuous_const.mul (continuous_apply r)
  have hscalar : TendstoInDistribution (fun m ξ => H (X m ξ)) atTop (fun ξ => H (Z ξ)) μ Pt := by
    simpa only [Function.comp_def] using
      (TendstoInDistribution.continuous_comp (g := H) hH hdist)
  have hbounded := tendsto_integral_BCF_of_tendstoInDistribution_eqOn μ Pt hscalar expNegNonnegBCF
  have hsource : ∀ m ξ, H (X m ξ) = ∫ z, markedTailTest c τ z
      ∂disappearancePointMeasure ξ Finset.univ (pos m) lam (((m + 1 : ℕ) : ℝ)) (a m) := by
    intro m ξ
    exact integral_disappearance_signed_tailPosNeg c τ ξ (pos m) lam (a m)
  have htargetSum := ae_integral_sum_markedTailTest_global κ (ν : Measure β)
    f τ Cb L hCf hCb0 hL hfm hf0 tailPosNegSign
  have htarget : ∀ᵐ ξ ∂Pt, H (Z ξ) = ∫ z, markedTailTest c τ z ∂ξ := by
    filter_upwards [htargetSum] with ξ hξ
    change (∑ r, tailPosNegSign r * ∫ z, markedTailTest (f r) τ z ∂ξ) = _
    rw [← hξ]
    apply integral_congr_ae
    filter_upwards [] with z
    exact sum_tailPosNegSign_markedTailTest c τ z
  have hstair : ∀ z : β × WithTop ℝ, markedTailTest c τ z = step2Staircase g L N z.1 z.2 := by
    intro z
    exact (tailStaircase_eq_markedTailTest N (step2Threshold L N)
      (step2Section g L N) z.1 z.2).symm
  have hsourceFun : (fun m => ∫ ξ, expNegNonnegBCF (H (X m ξ)) ∂μ m) =
      (fun m => ∫ ξ, Real.exp (-(∫ z, step2Staircase g L N z.1 z.2
        ∂disappearancePointMeasure ξ Finset.univ (pos m) lam (((m + 1 : ℕ) : ℝ)) (a m)))
        ∂μ m) := by
    funext m
    apply integral_congr_ae
    filter_upwards [] with ξ
    rw [hsource]
    simp_rw [hstair]
    simp only [expNegNonnegBCF_apply]
    exact expNegNonneg_of_nonneg (integral_nonneg (fun z => step2Staircase_nonneg hg0 L N z.1 z.2))
  have htargetInt : (∫ ξ, expNegNonnegBCF (H (Z ξ)) ∂Pt) =
      ∫ ξ, finitePPPLaplaceIntegrand (fun z => step2Staircase g L N z.1 z.2) ξ ∂Pt := by
    apply integral_congr_ae
    filter_upwards [htarget] with ξ hξ
    rw [hξ]
    simp_rw [hstair]
    simp only [expNegNonnegBCF_apply]
    exact expNegNonneg_of_nonneg (integral_nonneg (fun z => step2Staircase_nonneg hg0 L N z.1 z.2))
  rw [hsourceFun, htargetInt] at hbounded
  simpa only [μ, Pt, κ] using hbounded

end Berw

namespace Berw

open scoped BigOperators BoundedContinuousFunction Topology NNReal ENNReal
open MeasureTheory ProbabilityTheory Set Filter Preorder

set_option autoImplicit false
set_option maxHeartbeats 800000

/-- Continuity on a compact position-times-metric-height space is uniform
along vertical fibres. No metric or Hausdorff structure is needed on the
position space. -/
lemma exists_vertical_uniform_of_compact
    {P Q : Type*} [TopologicalSpace P] [CompactSpace P] [Nonempty P]
    [PseudoMetricSpace Q] [CompactSpace Q] [Nonempty Q]
    (G : P × Q → ℝ) (hG : Continuous G) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (s : P) (t t' : Q), dist t t' < δ →
      dist (G (s, t)) (G (s, t')) < ε := by
  classical
  have hlocal : ∀ z : P × Q, ∃ (U : Set P) (r : ℝ),
      U ∈ 𝓝 z.1 ∧ 0 < r ∧ ∀ s' ∈ U, ∀ t' : Q, dist t' z.2 < r →
        dist (G (s', t')) (G z) < ε / 2 := by
    intro z
    have hb : Metric.ball (G z) (ε / 2) ∈ 𝓝 (G z) :=
      Metric.ball_mem_nhds _ (by linarith)
    have hp : G ⁻¹' Metric.ball (G z) (ε / 2) ∈ 𝓝 z :=
      hG.continuousAt.preimage_mem_nhds hb
    obtain ⟨U, hU, V, hV, hUV⟩ := mem_nhds_prod_iff.mp hp
    obtain ⟨r, hr, hrV⟩ := Metric.mem_nhds_iff.mp hV
    refine ⟨U, r, hU, hr, ?_⟩
    intro s' hs' t' ht'
    have hmem : (s', t') ∈ U ×ˢ V := ⟨hs', hrV ht'⟩
    exact hUV hmem
  choose U r hU hr hprop using hlocal
  let W : P × Q → Set (P × Q) := fun z => U z ×ˢ Metric.ball z.2 (r z / 2)
  have hW : ∀ z, W z ∈ 𝓝 z := by
    intro z
    exact prod_mem_nhds (hU z) (Metric.ball_mem_nhds _ (by linarith [hr z]))
  obtain ⟨F, hF⟩ := CompactSpace.elim_nhds_subcover W hW
  let z₀ : P × Q := (Classical.choice inferInstance, Classical.choice inferInstance)
  let F₀ : Finset (P × Q) := insert z₀ F
  have hF₀ : F₀.Nonempty := Finset.insert_nonempty _ _
  let δ : ℝ := F₀.inf' hF₀ (fun z => r z / 2)
  have hδ : 0 < δ := by
    apply (Finset.lt_inf'_iff hF₀).2
    intro z hz
    exact half_pos (hr z)
  refine ⟨δ, hδ, ?_⟩
  intro s t t' htt'
  have hmem : (s, t) ∈ ⋃ z ∈ F, W z := by
    rw [hF]
    exact Set.mem_univ _
  obtain ⟨i, hiF, hiW⟩ : ∃ i ∈ F, (s, t) ∈ W i := by
    simpa only [Set.mem_iUnion, exists_prop] using hmem
  have hiF₀ : i ∈ F₀ := Finset.mem_insert_of_mem hiF
  have hδi : δ ≤ r i / 2 := Finset.inf'_le (fun z => r z / 2) hiF₀
  have hit : dist t i.2 < r i / 2 := hiW.2
  have hit' : dist t' i.2 < r i := by
    calc
      dist t' i.2 ≤ dist t' t + dist t i.2 := dist_triangle _ _ _
      _ < δ + r i / 2 := add_lt_add (by simpa only [dist_comm] using htt') hit
      _ ≤ r i / 2 + r i / 2 := add_le_add hδi le_rfl
      _ = r i := by ring
  have hit0 : dist t i.2 < r i := hit.trans_le (by linarith [hr i] : r i / 2 ≤ r i)
  have h₁ := hprop i s hiW.1 t hit0
  have h₂ := hprop i s hiW.1 t' hit'
  calc
    dist (G (s, t)) (G (s, t')) ≤ dist (G (s, t)) (G i) + dist (G i) (G (s, t')) :=
      dist_triangle _ _ _
    _ < ε / 2 + ε / 2 := add_lt_add h₁ (by simpa only [dist_comm] using h₂)
    _ = ε := by ring

end Berw

namespace Berw

open scoped BigOperators BoundedContinuousFunction Topology NNReal ENNReal
open MeasureTheory ProbabilityTheory Set Filter Preorder

/-- Fixed-level Step 2 on the exact compact topological position space used
by the actual global-limit interface. Only the height coordinate is metric. -/
theorem exists_step2Staircase_approx_at_level_topological_of_eq_zero
    {P : Type*} [TopologicalSpace P] [CompactSpace P] [Nonempty P]
    {g : P × WithTop ℝ → ℝ} (hg : Continuous g) {L : ℝ}
    (hL : ∀ z : P × WithTop ℝ, z.2 ≤ (L : WithTop ℝ) → g z = 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ,
      (∀ (s : P) (x : WithTop ℝ), x ≤ (L : WithTop ℝ) →
        step2Staircase g L N s x = 0) ∧
      (∀ (s : P) (x : WithTop ℝ), (L : WithTop ℝ) < x →
        |g (s, x) - step2Staircase g L N s x| ≤ ε) := by
  let T : ℝ := Real.exp (-L)
  have hT : 0 < T := Real.exp_pos _
  let Q := ↥(Set.Icc (0 : ℝ) T)
  letI : Nonempty Q := ⟨⟨0, le_rfl, hT.le⟩⟩
  let G : P × Q → ℝ := fun z => g (z.1, heightOfExpCoordinate z.2.1)
  have hheight : Continuous (fun t : Q => heightOfExpCoordinate t.1) :=
    (continuousOn_heightOfExpCoordinate T).domRestrict
  have hG : Continuous G := by
    apply hg.comp
    exact continuous_fst.prodMk (hheight.comp continuous_snd)
  obtain ⟨δ, hδ, huniform⟩ := exists_vertical_uniform_of_compact G hG hε
  obtain ⟨N, hN⟩ := exists_nat_gt (T / δ)
  have hTN : T < (N : ℝ) * δ := (div_lt_iff₀ hδ).mp hN
  have hmeshδ : T / ((N : ℝ) + 1) < δ := by
    apply (div_lt_iff₀ (show 0 < (N : ℝ) + 1 by positivity)).2
    have hNnon : (0 : ℝ) ≤ N := Nat.cast_nonneg _
    nlinarith [mul_nonneg hNnon hδ.le]
  refine ⟨N, fun s x hx => step2Staircase_eq_zero_of_le hx, ?_⟩
  intro s x hx
  obtain ⟨j, hjN, hleft, hright, hmesh⟩ := exists_step2_cell (L := L) (N := N) hx
  have htmem : expCoordinate x ∈ Set.Icc (0 : ℝ) T := by
    refine ⟨expCoordinate_nonneg x, ?_⟩
    have ht : expCoordinate x < Real.exp (-L) := by
      apply (expCoordinate_lt_iff_height_lt (Real.exp_pos (-L))).2
      simpa only [heightOfExpCoordinate_exp_neg] using hx
    exact ht.le
  have hqmem : step2TimeNode L N (j + 1) ∈ Set.Icc (0 : ℝ) T := by
    exact ⟨step2TimeNode_succ_nonneg_of_le hjN, step2TimeNode_le_exp L N (j + 1)⟩
  let tx : Q := ⟨expCoordinate x, htmem⟩
  let tq : Q := ⟨step2TimeNode L N (j + 1), hqmem⟩
  have hdist : dist tx tq < δ := by
    exact hmesh.trans hmeshδ
  have hu := huniform s tx tq hdist
  rw [step2Staircase_eq_section_of_cell hjN hleft hright]
  have habs : |g (s, x) - step2Section g L N j s| < ε := by
    simpa [Real.dist_eq, G, tx, tq, step2Section, step2Height] using hu
  exact habs.le

end Berw

namespace Berw

open scoped BigOperators BoundedContinuousFunction Topology NNReal ENNReal
open MeasureTheory ProbabilityTheory Set Filter Preorder

local instance compactLimitWindowMeasurableSpaceFinal (m : ℕ) (ι : Type*) :
    MeasurableSpace (Window m ι) := ⊤

/-- Arbitrary nonnegative continuous compact-support Laplace limit at a fixed
positive root. Target functions are modified only off the global PPP's
full-measure bounded-height local-finiteness event. -/
theorem tendsto_compactSupport_selectedThreshold_global_of_root
    {p B M : ℝ} {β : Type*} [MeasurableSpace β] [MeasurableSingletonClass β]
    [Inhabited β] [TopologicalSpace β] [OpensMeasurableSpace β] [BorelSpace β]
    [CompactSpace β] [FirstCountableTopology β]
    (hp : 0 < p) (hp1 : p < 1) (hB : 0 < B) (hM : 0 < M)
    (lam : ℝ) (hlam : 0 < lam) (hlamroot : p * (Real.exp lam - 1) = lam)
    (a : ℕ → ℝ) (ha : Tendsto a atTop atTop)
    (ha_le : ∀ m, a m ≤ (((m + 1 : ℕ) : ℝ)))
    (J : ℕ → Finset ℕ) (hJ : ∀ m, ∀ j ∈ J m, 1 ≤ j ∧ j ≤ m + 1)
    (pos : (m : ℕ) → Fin (m + 1) → β) (ν : FiniteMeasure β)
    {g : β × WithTop ℝ → ℝ} (hg : Continuous g) (hgsupp : HasCompactSupport g)
    (hg0 : ∀ z, 0 ≤ g z)
    (hV : ∀ m, ∑ j ∈ J m, weight p lam ((j : ℝ) / (((m + 1 : ℕ) : ℝ))) ≤ M * a m)
    (hprofile : Tendsto (fun m => initialProfileFiniteMeasure (a m)
      (initialPositionWeights p lam (J m)) (pos m)) atTop (𝓝 ν)) :
    Tendsto (fun m => ∫ ξ, Real.exp (-(∫ z, g z
      ∂disappearancePointMeasure ξ Finset.univ (pos m) lam (((m + 1 : ℕ) : ℝ)) (a m)))
      ∂selectedBerwPathMeasure hp.le hp1.le m (J m)) atTop
    (𝓝 (∫ ξ, finitePPPLaplaceIntegrand g ξ ∂theoremCGlobalPointProcess
      ⟨kappa p lam, (R10.kappa_pos_of_root hp hp1 hlam).le⟩ (ν : Measure β))) := by
  classical
  obtain ⟨L, hLzero⟩ := exists_real_level_eq_zero_of_hasCompactSupport hgsupp
  obtain ⟨C, hCnorm⟩ := hg.bounded_above_of_compact_support hgsupp
  have hgC : ∀ z, g z ≤ C := by
    intro z
    exact (le_abs_self (g z)).trans (by simpa only [Real.norm_eq_abs] using hCnorm z)
  have hC0 : 0 ≤ C := by
    have h := hCnorm (default, (L : WithTop ℝ))
    exact (norm_nonneg _).trans h
  let A : Set (β × WithTop ℝ) := markedUpperRegion L
  let E : Set (Measure (β × WithTop ℝ)) := {ξ | ξ A < ∞}
  let κ : ℝ≥0 := ⟨kappa p lam, (R10.kappa_pos_of_root hp hp1 hlam).le⟩
  let Pt : Measure (Measure (β × WithTop ℝ)) := theoremCGlobalPointProcess κ (ν : Measure β)
  let μ : (m : ℕ) → Measure (ℕ → Window (m + 1) (Fin (m + 1))) := fun m =>
    selectedBerwPathMeasure hp.le hp1.le m (J m)
  let η : ℕ → ℝ := fun q => 1 / ((q : ℝ) + 1)
  have hη0 : ∀ q, 0 ≤ η q := by intro q; dsimp [η]; positivity
  have hηpos : ∀ q, 0 < η q := by intro q; dsimp [η]; positivity
  have hη : Tendsto η atTop (𝓝 0) := by
    simpa only [η] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have happ : ∀ q, ∃ N : ℕ,
      (∀ (s : β) (x : WithTop ℝ), x ≤ (L : WithTop ℝ) →
        step2Staircase g L N s x = 0) ∧
      (∀ (s : β) (x : WithTop ℝ), (L : WithTop ℝ) < x →
        |g (s, x) - step2Staircase g L N s x| ≤ η q) := by
    intro q
    exact exists_step2Staircase_approx_at_level_topological_of_eq_zero hg hLzero (hηpos q)
  choose N hNzero hNerr using happ
  let Q : ℕ → β × WithTop ℝ → ℝ := fun q z => step2Staircase g L (N q) z.1 z.2
  let G : ∀ m, (ℕ → Window (m + 1) (Fin (m + 1))) → ℝ := fun m ξ =>
    ∫ z, g z ∂disappearancePointMeasure ξ Finset.univ (pos m) lam
      (((m + 1 : ℕ) : ℝ)) (a m)
  let S : ℕ → ∀ m, (ℕ → Window (m + 1) (Fin (m + 1))) → ℝ := fun q m ξ =>
    ∫ z, Q q z ∂disappearancePointMeasure ξ Finset.univ (pos m) lam
      (((m + 1 : ℕ) : ℝ)) (a m)
  let Gt : Measure (β × WithTop ℝ) → ℝ := fun ξ => E.indicator (fun ρ => ∫ z, g z ∂ρ) ξ
  let St : ℕ → Measure (β × WithTop ℝ) → ℝ := fun q ξ =>
    E.indicator (fun ρ => ∫ z, Q q z ∂ρ) ξ
  let tailTest : β × WithTop ℝ → ℝ := fun z => strictTailIndicator L z.2
  let Ns : ∀ m, (ℕ → Window (m + 1) (Fin (m + 1))) → ℝ := fun m ξ =>
    ∫ z, tailTest z ∂disappearancePointMeasure ξ Finset.univ (pos m) lam
      (((m + 1 : ℕ) : ℝ)) (a m)
  let Nt : Measure (β × WithTop ℝ) → ℝ := fun ξ => ∫ z, tailTest z ∂ξ
  have hA : MeasurableSet A := measurableSet_markedUpperRegion L
  have hE : MeasurableSet E := measurableSet_lt (Measure.measurable_coe hA) measurable_const
  have hEae : ∀ᵐ ξ ∂Pt, ξ ∈ E := by
    exact ae_theoremCGlobalPointProcess_ne_top_of_subset_Ioi κ (ν : Measure β) hA
      (fun z hz => hz)
  have htailm : Measurable tailTest :=
    (measurable_strictTailIndicator L).comp measurable_snd
  have htail0 : ∀ z, 0 ≤ tailTest z := by
    intro z
    by_cases hz : (L : WithTop ℝ) < z.2 <;> simp [tailTest, hz]
  have hG : ∀ m, Measurable (G m) := fun m =>
    measurable_actual_disappearance_integral hg.measurable (pos m) lam (a m)
  have hS : ∀ q m, Measurable (S q m) := by
    intro q m
    exact measurable_actual_disappearance_integral (measurable_step2Staircase hg L (N q))
      (pos m) lam (a m)
  have hNs : ∀ m, Measurable (Ns m) := fun m =>
    measurable_actual_disappearance_integral htailm (pos m) lam (a m)
  have hGt : Measurable Gt := by
    exact (measurable_measure_integral_of_nonneg hg.measurable hg0).indicator hE
  have hSt : ∀ q, Measurable (St q) := by
    intro q
    exact (measurable_measure_integral_of_nonneg (measurable_step2Staircase hg L (N q))
      (fun z => step2Staircase_nonneg hg0 L (N q) z.1 z.2)).indicator hE
  have hNt : Measurable Nt := measurable_measure_integral_of_nonneg htailm htail0
  have hG0 : ∀ m ξ, 0 ≤ G m ξ := fun m ξ => integral_nonneg hg0
  have hS0 : ∀ q m ξ, 0 ≤ S q m ξ := by
    intro q m ξ
    exact integral_nonneg (fun z => step2Staircase_nonneg hg0 L (N q) z.1 z.2)
  have hNt0 : ∀ ξ, 0 ≤ Nt ξ := fun ξ => integral_nonneg htail0
  have hGt0 : ∀ ξ, 0 ≤ Gt ξ := by
    intro ξ
    by_cases hξ : ξ ∈ E
    · simp only [Gt, hξ, Set.indicator_of_mem]
      exact integral_nonneg hg0
    · simp [Gt, hξ]
  have hSt0 : ∀ q ξ, 0 ≤ St q ξ := by
    intro q ξ
    by_cases hξ : ξ ∈ E
    · simp only [St, hξ, Set.indicator_of_mem]
      exact integral_nonneg (fun z => step2Staircase_nonneg hg0 L (N q) z.1 z.2)
    · simp [St, hξ]
  have hzero_g : ∀ z, z ∉ A → g z = 0 := by
    intro z hz
    apply hLzero z
    apply le_of_not_gt
    intro h
    exact hz ⟨Set.mem_univ _, h⟩
  have hzero_Q : ∀ q z, z ∉ A → Q q z = 0 := by
    intro q z hz
    apply hNzero q z.1 z.2
    apply le_of_not_gt
    intro h
    exact hz ⟨Set.mem_univ _, h⟩
  have herr : ∀ q m ξ, |G m ξ - S q m ξ| ≤ η q * Ns m ξ := by
    intro q m ξ
    have h := integral_disappearancePointMeasure_approx_le ξ Finset.univ (pos m)
      lam (((m + 1 : ℕ) : ℝ)) (a m) L (η q) (hη0 q) g (Q q)
      hLzero (fun z hz => hNzero q z.1 z.2 hz) (fun z hz => hNerr q z.1 z.2 hz)
    have hcount : Ns m ξ = (marksAbove ξ Finset.univ (pos m) lam
      (((m + 1 : ℕ) : ℝ)) (a m) L).card := by
      exact integral_disappearancePointMeasure_strictTailIndicator ξ Finset.univ
        (pos m) lam (((m + 1 : ℕ) : ℝ)) (a m) L
    rw [hcount]
    exact h
  have hNt_eq : ∀ ξ, Nt ξ = ξ.real A := by
    intro ξ
    change (∫ z, tailTest z ∂ξ) = ξ.real A
    rw [show tailTest = A.indicator (fun _ => (1 : ℝ)) from
      strictTailIndicator_prod_eq_indicator L]
    simpa using (integral_indicator_const (μ := ξ) (1 : ℝ) hA)
  have herrt : ∀ q ξ, |Gt ξ - St q ξ| ≤ η q * Nt ξ := by
    intro q ξ
    by_cases hξ : ξ ∈ E
    · have hgi : Integrable g ξ := integrable_of_bound_of_forall_notMem_eq_zero
        hA hξ hg.measurable hCnorm hzero_g
      have hqi : Integrable (Q q) ξ := integrable_of_bound_of_forall_notMem_eq_zero
        hA hξ (measurable_step2Staircase hg L (N q))
        (abs_step2Staircase_le hC0 hg0 hgC L (N q)) (hzero_Q q)
      have happrox := abs_integral_sub_le_of_approx hA hξ (hη0 q) hgi hqi
        hzero_g (hzero_Q q) (fun z hz => hNerr q z.1 z.2 hz.2)
      simp only [Gt, St, hξ, Set.indicator_of_mem]
      rw [hNt_eq]
      exact happrox
    · simp [Gt, St, hξ, mul_nonneg (hη0 q) (hNt0 ξ)]
  have hSlap : ∀ q, Tendsto (fun m => ∫ ξ, Real.exp (-S q m ξ) ∂μ m) atTop
      (𝓝 (∫ ξ, Real.exp (-St q ξ) ∂Pt)) := by
    intro q
    let Bq : ℝ := B + ∑ k : Fin (N q + 1), |step2Threshold L (N q) k|
    have hBq : 0 < Bq := by
      have hs : 0 ≤ ∑ k : Fin (N q + 1), |step2Threshold L (N q) k| :=
        Finset.sum_nonneg fun k _ => abs_nonneg _
      dsimp [Bq]
      linarith
    have hτBq : ∀ k : Fin (N q + 1), |step2Threshold L (N q) k| ≤ Bq := by
      intro k
      have hs : |step2Threshold L (N q) k| ≤
          ∑ j : Fin (N q + 1), |step2Threshold L (N q) j| :=
        Finset.single_le_sum (s := Finset.univ)
          (f := fun j : Fin (N q + 1) => |step2Threshold L (N q) j|)
          (fun j _ => abs_nonneg _) (Finset.mem_univ k)
      dsimp [Bq]
      linarith
    have hlim := tendsto_step2Staircase_selectedThreshold_global hp hp1 hBq hM
      lam hlam hlamroot a ha ha_le J hJ pos ν hg hg0 L (N q) C hC0 hgC hτBq hV hprofile
    have htarget : (∫ ξ, finitePPPLaplaceIntegrand (Q q) ξ ∂Pt) =
        ∫ ξ, Real.exp (-St q ξ) ∂Pt := by
      apply integral_congr_ae
      filter_upwards [hEae] with ξ hξ
      simp [St, hξ, finitePPPLaplaceIntegrand]
    rw [← htarget]
    simpa only [S, μ, Q, Pt, κ] using hlim
  have htail : ∀ δ : ℝ, 0 < δ → ∃ K : ℝ, ∀ m, (μ m).real {ξ | K < Ns m ξ} ≤ δ := by
    intro δ hδ
    let R : ℝ := max B |L|
    have hR : 0 < R := lt_of_lt_of_le hB (le_max_left _ _)
    obtain ⟨lam', hlam', hroot', ht⟩ := exists_uniform_marksAbove_tail_of_theoremB
      hp hp1 hR hM a ha ha_le J hJ pos L (le_max_right _ |L|) hδ
    have heq : lam' = lam := lambda_unique_of_roots_sequence hp hp1 hlam' hroot' hlam hlamroot
    subst lam'
    obtain ⟨K, hK⟩ := ht hV
    refine ⟨(K : ℝ), fun m => ?_⟩
    have hset : {ξ | (K : ℝ) < Ns m ξ} =
        {ξ | K < (marksAbove ξ Finset.univ (pos m) lam (((m + 1 : ℕ) : ℝ)) (a m) L).card} := by
      ext ξ
      change (K : ℝ) < (∫ z, tailTest z ∂disappearancePointMeasure ξ Finset.univ
        (pos m) lam (((m + 1 : ℕ) : ℝ)) (a m)) ↔ _
      rw [integral_disappearancePointMeasure_strictTailIndicator]
      exact_mod_cast Iff.rfl
    rw [hset]
    exact hK m
  have htailt : ∀ δ : ℝ, 0 < δ → ∃ K : ℝ, Pt.real {ξ | K < Nt ξ} ≤ δ := by
    intro δ hδ
    exact exists_real_tail_of_single Pt inferInstance Nt hNt hNt0 hδ
  have hdiag := tendsto_integral_exp_neg_of_count_tail_approx μ Pt G Gt Ns Nt S St η
    hG hGt hNs hNt hS hSt hG0 hGt0 hS0 hSt0 hη0 hη herr herrt hSlap htail htailt
  have htarget : (∫ ξ, Real.exp (-Gt ξ) ∂Pt) = ∫ ξ, finitePPPLaplaceIntegrand g ξ ∂Pt := by
    apply integral_congr_ae
    filter_upwards [hEae] with ξ hξ
    simp [Gt, hξ, finitePPPLaplaceIntegrand]
  rw [htarget] at hdiag
  simpa only [G, μ, Pt, κ] using hdiag

end Berw


namespace Berw

open scoped BigOperators BoundedContinuousFunction Topology NNReal ENNReal
open MeasureTheory ProbabilityTheory Set Filter Preorder

/-- **Actual arbitrary nonnegative compact-support Laplace limit.**  The
source is the disappearance measure of the selected BERW path and the target
is the genuine global marked PPP. This is a Laplace-functional statement for
one compactly supported test, not a claim of vague convergence or all of
Theorem C. -/
theorem exists_tendsto_compactSupport_selectedThreshold_global
    {p B M : ℝ} {β : Type*} [MeasurableSpace β] [MeasurableSingletonClass β]
    [Inhabited β] [TopologicalSpace β] [OpensMeasurableSpace β] [BorelSpace β]
    [CompactSpace β] [FirstCountableTopology β]
    (hp : 0 < p) (hp1 : p < 1) (hB : 0 < B) (hM : 0 < M)
    (a : ℕ → ℝ) (ha : Tendsto a atTop atTop)
    (ha_le : ∀ m, a m ≤ (((m + 1 : ℕ) : ℝ)))
    (J : ℕ → Finset ℕ) (hJ : ∀ m, ∀ j ∈ J m, 1 ≤ j ∧ j ≤ m + 1)
    (pos : (m : ℕ) → Fin (m + 1) → β) (ν : FiniteMeasure β)
    {g : β × WithTop ℝ → ℝ} (hg : Continuous g) (hgsupp : HasCompactSupport g)
    (hg0 : ∀ z, 0 ≤ g z) :
    ∃ lam : ℝ, ∃ hlam : 0 < lam, p * (Real.exp lam - 1) = lam ∧
      ((∀ m, ∑ j ∈ J m, weight p lam ((j : ℝ) / (((m + 1 : ℕ) : ℝ))) ≤
          M * a m) →
        Tendsto (fun m => initialProfileFiniteMeasure (a m)
          (initialPositionWeights p lam (J m)) (pos m)) atTop (𝓝 ν) →
        Tendsto (fun m => ∫ ξ, Real.exp (-(∫ z, g z
          ∂disappearancePointMeasure ξ Finset.univ (pos m) lam
            (((m + 1 : ℕ) : ℝ)) (a m)))
          ∂selectedBerwPathMeasure hp.le hp1.le m (J m)) atTop
          (𝓝 (∫ ξ, finitePPPLaplaceIntegrand g ξ ∂theoremCGlobalPointProcess
            ⟨kappa p lam, (R10.kappa_pos_of_root hp hp1 hlam).le⟩ (ν : Measure β)))) := by
  obtain ⟨lam, hlam, hroot⟩ := (exists_unique_lambda hp hp1).exists
  refine ⟨lam, hlam, hroot, ?_⟩
  intro hV hprofile
  exact tendsto_compactSupport_selectedThreshold_global_of_root hp hp1 hB hM
    lam hlam hroot a ha ha_le J hJ pos ν hg hgsupp hg0 hV hprofile

end Berw

#print axioms Berw.exists_vertical_uniform_of_compact
#print axioms Berw.exists_step2Staircase_approx_at_level_topological_of_eq_zero
#print axioms Berw.tendsto_step2Staircase_selectedThreshold_global
#print axioms Berw.tendsto_compactSupport_selectedThreshold_global_of_root
#print axioms Berw.exists_tendsto_compactSupport_selectedThreshold_global
