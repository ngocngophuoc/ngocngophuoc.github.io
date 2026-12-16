import Berw.TheoremB
import Berw.TheoremCStep1
import Berw.TheoremCStep2

/-!
# Stochastic tight counts for the actual Theorem C configuration

The scalar PGF estimate of Theorem B gives a direct uniform tail bound for the
number of surviving labels. No limiting point-process law or topology is
assumed.
-/

namespace Berw

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal Topology unitInterval

set_option autoImplicit false
set_option maxHeartbeats 800000

section PGFTail

variable {Ω : Type*} [MeasurableSpace Ω]

/-- A PGF approximation gives a quantitative large-count tail bound. The
factor on the left is later made uniformly bounded below by choosing `K`. -/
theorem mul_measureReal_card_gt_le_of_pgf_approx
    (μ : Measure Ω) [IsProbabilityMeasure μ] (N : Ω → ℕ)
    (y q err : ℝ) (K : ℕ) (hN : Measurable N) (hy0 : 0 ≤ y) (hy1 : y ≤ 1)
    (happrox : |(∫ ω, y ^ (N ω) ∂μ) - Real.exp (-(q * (1 - y)))| ≤ err) :
    (1 - y ^ K) * μ.real {ω | K < N ω} ≤ q * (1 - y) + err := by
  have hpow0 (ω : Ω) : 0 ≤ y ^ (N ω) := pow_nonneg hy0 _
  have hpow1 (ω : Ω) : y ^ (N ω) ≤ 1 := pow_le_one₀ hy0 hy1
  have hmeas : Measurable (fun ω => y ^ (N ω)) := measurable_const.pow hN
  have hintpow : Integrable (fun ω => y ^ (N ω)) μ := by
    apply MemLp.integrable (q := 1) le_rfl
    apply MemLp.of_bound hmeas.aestronglyMeasurable 1
    filter_upwards [] with ω
    rw [Real.norm_of_nonneg (hpow0 ω)]
    exact hpow1 ω
  have hint : Integrable (fun ω => 1 - y ^ (N ω)) μ :=
    (integrable_const (1 : ℝ)).sub hintpow
  have hnonneg : 0 ≤ᵐ[μ] (fun ω => 1 - y ^ (N ω)) :=
    Filter.Eventually.of_forall (fun ω => sub_nonneg.mpr (hpow1 ω))
  have hmarkov := mul_meas_ge_le_integral_of_nonneg hnonneg hint (1 - y ^ K)
  have hsubset : {ω | K < N ω} ⊆ {ω | 1 - y ^ K ≤ 1 - y ^ (N ω)} := by
    intro ω hω
    change 1 - y ^ K ≤ 1 - y ^ (N ω)
    have hpow : y ^ (N ω) ≤ y ^ K :=
      pow_le_pow_of_le_one hy0 hy1 (Nat.le_of_lt hω)
    linarith
  have hleft : (1 - y ^ K) * μ.real {ω | K < N ω} ≤
      (1 - y ^ K) * μ.real {ω | 1 - y ^ K ≤ 1 - y ^ (N ω)} := by
    have hcoef : 0 ≤ 1 - y ^ K := sub_nonneg.mpr (pow_le_one₀ hy0 hy1)
    exact mul_le_mul_of_nonneg_left (measureReal_mono hsubset) hcoef
  have hint_eq : (∫ ω, (1 - y ^ (N ω)) ∂μ) = 1 - ∫ ω, y ^ (N ω) ∂μ := by
    rw [integral_sub (integrable_const (1 : ℝ)) hintpow]
    simp
  rw [hint_eq] at hmarkov
  have hlower : -(err) ≤ (∫ ω, y ^ (N ω) ∂μ) -
      Real.exp (-(q * (1 - y))) := (abs_le.mp happrox).1
  have hexp := Real.one_sub_le_exp_neg (q * (1 - y))
  linarith

/-- Convenient tail form after choosing `K` so that `y ^ K ≤ 1/2`. -/
theorem measureReal_card_gt_le_two_mul_of_pgf_approx
    (μ : Measure Ω) [IsProbabilityMeasure μ] (N : Ω → ℕ)
    (y q err : ℝ) (K : ℕ) (hN : Measurable N) (hy0 : 0 ≤ y) (hy1 : y ≤ 1)
    (happrox : |(∫ ω, y ^ (N ω) ∂μ) - Real.exp (-(q * (1 - y)))| ≤ err)
    (hyK : y ^ K ≤ (1 : ℝ) / 2) :
    μ.real {ω | K < N ω} ≤ 2 * (q * (1 - y) + err) := by
  have hmain := mul_measureReal_card_gt_le_of_pgf_approx μ N y q err K hN hy0 hy1 happrox
  have hprob : 0 ≤ μ.real {ω | K < N ω} := measureReal_nonneg
  have hmul : y ^ K * μ.real {ω | K < N ω} ≤
      (1 : ℝ) / 2 * μ.real {ω | K < N ω} :=
    mul_le_mul_of_nonneg_right hyK hprob
  nlinarith

end PGFTail

section ActualMarkedCount

local instance tightOptionFinMeasurableSpace (m : ℕ) :
    MeasurableSpace (Option (Fin m)) := ⊤

local instance tightWindowMeasurableSpace (m : ℕ) :
    MeasurableSpace (Window m (Fin m)) := ⊤

/-- Canonical selected-window path law, with the same parameters as Theorem B.
This is an abbreviation, not a new probability model. -/
noncomputable def selectedBerwPathMeasure {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (m : ℕ) (J : Finset ℕ) :
    Measure (ℕ → Window (m + 1) (Fin (m + 1))) :=
  let pn : NNReal := ⟨p, hp0⟩
  let b : NNReal := pn / ((m + 1 : ℕ) : NNReal)
  let hb : ((m + 1 : ℕ) : NNReal) * b ≤ 1 := birthParam_mul_le pn hp1
  berwPathMeasure (R10.selectedInitialWindow (m := m + 1) J) b hb

instance selectedBerwPathMeasure_isProbability {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (m : ℕ) (J : Finset ℕ) :
    IsProbabilityMeasure (selectedBerwPathMeasure hp0 hp1 m J) := by
  unfold selectedBerwPathMeasure
  infer_instance

/-- On actual BERW paths, surviving labels at the source observation time
are exactly the marked points strictly above the corresponding height. -/
theorem marksAbove_card_ae_eq_nonemptyLabels
    {m : ℕ} (J : Finset ℕ) (b : NNReal)
    (hb : ((m + 1 : ℕ) : NNReal) * b ≤ 1)
    {β : Type*} (pos : Fin (m + 1) → β) (lam a x : ℝ)
    (hlam : 0 < lam) (hm : 0 < (((m + 1 : ℕ) : ℝ)))
    (hx : 0 ≤ (((m + 1 : ℕ) : ℝ)) / lam * (Real.log a + x)) :
    ∀ᵐ ξ ∂berwPathMeasure
      (R10.selectedInitialWindow (m := m + 1) J : Window (m + 1) (Fin (m + 1))) b hb,
      (marksAbove ξ Finset.univ pos lam (((m + 1 : ℕ) : ℝ)) a x).card =
        (nonemptyLabels (familyCount
          (ξ (R10.observationTime lam (m + 1) a x)))).card := by
  classical
  filter_upwards [ae_isBERWPath_berwPathMeasure
    (R10.selectedInitialWindow (m := m + 1) J : Window (m + 1) (Fin (m + 1)))
    b hb] with ξ hξ
  apply congrArg Finset.card
  ext i
  simp only [marksAbove, Finset.mem_univ, true_and, nonemptyLabels,
    Finset.mem_filter]
  rw [← not_le]
  have htime : observationDeadline lam (((m + 1 : ℕ) : ℝ)) a x =
      R10.observationTime lam (m + 1) a x := rfl
  rw [rescaledDeathTime_le_coe_iff_count lam (((m + 1 : ℕ) : ℝ)) a x
    hlam hm hx hξ i, htime]

/-- The same timeline identification, packaged for the abbreviated actual
path law used in the stochastic tightness statement below. -/
theorem selected_marksAbove_card_ae_eq_nonemptyLabels
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {m : ℕ} (J : Finset ℕ)
    {β : Type*} (pos : Fin (m + 1) → β) (lam a x : ℝ)
    (hlam : 0 < lam) (hm : 0 < (((m + 1 : ℕ) : ℝ)))
    (hx : 0 ≤ (((m + 1 : ℕ) : ℝ)) / lam * (Real.log a + x)) :
    ∀ᵐ ξ ∂selectedBerwPathMeasure hp0 hp1 m J,
      (marksAbove ξ Finset.univ pos lam (((m + 1 : ℕ) : ℝ)) a x).card =
        (nonemptyLabels (familyCount
          (ξ (R10.observationTime lam (m + 1) a x)))).card := by
  unfold selectedBerwPathMeasure
  exact marksAbove_card_ae_eq_nonemptyLabels J _ _ pos lam a x hlam hm hx

/-- The exact error scale in deterministic Theorem B tends to zero along any
source-admissible sequence of window scales. -/
theorem tendsto_theoremB_error_components
    (a : ℕ → ℝ) (ha : Tendsto a atTop atTop)
    (ha_le : ∀ m, a m ≤ (((m + 1 : ℕ) : ℝ))) (C₁ C₂ c : ℝ) (hc : 0 < c) :
    Tendsto (fun m => C₁ * (a m) ^ (-c) +
      C₂ * (Real.log (a m) / (((m + 1 : ℕ) : ℝ)))) atTop (𝓝 0) := by
  have hterm₁ : Tendsto (fun m => C₁ * (a m) ^ (-c)) atTop (𝓝 0) := by
    have h := ((tendsto_rpow_neg_atTop hc).comp ha).const_mul C₁
    simpa using h
  have hnat : Tendsto (fun m : ℕ => m + 1) atTop atTop := tendsto_add_atTop_nat 1
  have hD : Tendsto (fun m : ℕ => (((m + 1 : ℕ) : ℝ))) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hnat
  have hlogdiv : Tendsto (fun x : ℝ => Real.log x / x) atTop (𝓝 0) := by
    simpa using Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
  have hg : Tendsto (fun m : ℕ =>
      Real.log (((m + 1 : ℕ) : ℝ)) / (((m + 1 : ℕ) : ℝ))) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Nat.cast_add, Nat.cast_one] using hlogdiv.comp hD
  have hratio : Tendsto (fun m =>
      Real.log (a m) / (((m + 1 : ℕ) : ℝ))) atTop (𝓝 0) := by
    apply squeeze_zero' _ _ hg
    · filter_upwards [ha.eventually (eventually_ge_atTop 1)] with m hm
      exact div_nonneg (Real.log_nonneg hm) (by positivity)
    · filter_upwards [ha.eventually (eventually_ge_atTop 1)] with m hm
      have hlog := Real.log_le_log (zero_lt_one.trans_le hm) (ha_le m)
      exact div_le_div_of_nonneg_right hlog (by positivity)
  have hterm₂ : Tendsto (fun m => C₂ *
      (Real.log (a m) / (((m + 1 : ℕ) : ℝ)))) atTop (𝓝 0) := by
    simpa using hratio.const_mul C₂
  simpa using hterm₁.add hterm₂

/-- **Actual Theorem C tight-count block.** For every fixed height, the
numbers of marked points above that height are uniformly tight along any
source-admissible sequence of deterministic selected initial windows. The
only profile input is the mass bound already required by Theorem B. No weak
convergence of profiles is needed for this quantitative conclusion. -/
theorem exists_uniform_marksAbove_tail_of_theoremB
    {p R M : ℝ} (hp : 0 < p) (hp1 : p < 1) (hR : 0 < R) (hM : 0 < M)
    (a : ℕ → ℝ) (ha : Tendsto a atTop atTop)
    (ha_le : ∀ m, a m ≤ (((m + 1 : ℕ) : ℝ)))
    (J : ℕ → Finset ℕ)
    (hJ : ∀ m, ∀ j ∈ J m, 1 ≤ j ∧ j ≤ m + 1)
    {β : Type*} (pos : (m : ℕ) → Fin (m + 1) → β)
    (L : ℝ) (hL : |L| ≤ R) {ε : ℝ} (hε : 0 < ε) :
    ∃ lam : ℝ, 0 < lam ∧ p * (Real.exp lam - 1) = lam ∧
      ((∀ m, ∑ j ∈ J m, weight p lam ((j : ℝ) / (((m + 1 : ℕ) : ℝ))) ≤
          M * a m) →
        ∃ K : ℕ, ∀ m : ℕ,
          (selectedBerwPathMeasure hp.le hp1.le m (J m)).real
            {ξ | K < (marksAbove ξ Finset.univ (pos m) lam
              (((m + 1 : ℕ) : ℝ)) (a m) L).card} ≤ ε) := by
  classical
  obtain ⟨lam, a0, hlam, hroot, ha0, hc, _hc1, hB⟩ :=
    exists_deterministic_TheoremB hp hp1 hR hM
  refine ⟨lam, hlam, hroot, ?_⟩
  intro hV
  let Q : ℝ := kappa p lam * Real.exp R * M
  have hκ : 0 < kappa p lam := R10.kappa_pos_of_root hp hp1 hlam
  have hQ : 0 ≤ Q := by
    dsimp [Q]
    positivity
  let δ : ℝ := min (1 / 2 : ℝ) (ε / (4 * (Q + 1)))
  let y : ℝ := 1 - δ
  have hden : 0 < 4 * (Q + 1) := by nlinarith
  have hδ0 : 0 < δ := by
    dsimp [δ]
    exact lt_min (by norm_num) (div_pos hε hden)
  have hδhalf : δ ≤ (1 : ℝ) / 2 := by
    exact min_le_left _ _
  have hδeps : δ ≤ ε / (4 * (Q + 1)) := by
    exact min_le_right _ _
  have hy0 : 0 ≤ y := by
    dsimp [y]
    linarith
  have hy1 : y < 1 := by
    dsimp [y]
    linarith
  have h1y : 1 - y = δ := by
    dsimp [y]
    ring
  have hfrac : Q * (ε / (4 * (Q + 1))) ≤ ε / 4 := by
    calc
      Q * (ε / (4 * (Q + 1))) = (Q * ε) / (4 * (Q + 1)) := by ring
      _ ≤ ε / 4 := by
        apply (div_le_iff₀ hden).2
        nlinarith [mul_nonneg hQ hε.le]
  have hQδ : Q * δ ≤ ε / 4 :=
    (mul_le_mul_of_nonneg_left hδeps hQ).trans hfrac
  have hQy : 2 * Q * (1 - y) ≤ ε / 2 := by
    rw [h1y]
    nlinarith
  obtain ⟨K, hK⟩ := exists_pow_lt_of_lt_one (show (0 : ℝ) < 1 / 2 by norm_num) hy1
  have hyK : y ^ K ≤ (1 : ℝ) / 2 := hK.le
  let E : ℕ → ℝ := fun m =>
    theoremBTotalDecayCoeff p lam R M *
        (a m) ^ (-R10.observationDecayRate p lam) +
      R10.jointProductLogCoeff p lam R M *
        (Real.log (a m) / (((m + 1 : ℕ) : ℝ)))
  have hE : Tendsto E atTop (𝓝 0) := by
    exact tendsto_theoremB_error_components a ha ha_le _ _ _ hc
  have hEsmall : ∀ᶠ m in atTop, E m < ε / 4 :=
    (tendsto_order.1 hE).2 _ (by linarith)
  have hpre : ∀ᶠ m in atTop,
      1 ≤ m ∧ a0 ≤ a m ∧ 0 ≤ Real.log (a m) + L ∧ E m < ε / 4 := by
    filter_upwards [eventually_ge_atTop 1,
      ha.eventually (eventually_ge_atTop (max a0 (max 1 (Real.exp (-L))))),
      hEsmall] with m hm hma hme
    have ha0m : a0 ≤ a m := (le_max_left _ _).trans hma
    have h1max : 1 ≤ max a0 (max 1 (Real.exp (-L))) :=
      (le_max_left 1 (Real.exp (-L))).trans (le_max_right a0 _)
    have ha1m : 1 ≤ a m := h1max.trans hma
    have hexpmax : Real.exp (-L) ≤ max a0 (max 1 (Real.exp (-L))) :=
      (le_max_right 1 (Real.exp (-L))).trans (le_max_right a0 _)
    have hexpL : Real.exp (-L) ≤ a m := hexpmax.trans hma
    have hlog : 0 ≤ Real.log (a m) + L := by
      have hh := Real.log_le_log (Real.exp_pos (-L)) hexpL
      rw [Real.log_exp] at hh
      linarith
    exact ⟨hm, ha0m, hlog, hme⟩
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 hpre
  have hevent : ∀ m, N₀ ≤ m →
      (selectedBerwPathMeasure hp.le hp1.le m (J m)).real
        {ξ | K < (marksAbove ξ Finset.univ (pos m) lam
          (((m + 1 : ℕ) : ℝ)) (a m) L).card} ≤ ε := by
    intro m hm
    obtain ⟨hm1, ha0m, hlog, hme⟩ := hN₀ m hm
    have ha1 : 1 ≤ a m := by linarith [ha0.trans_le ha0m]
    have ha : 0 < a m := zero_lt_one.trans_le ha1
    let μ := selectedBerwPathMeasure hp.le hp1.le m (J m)
    let N : (ℕ → Window (m + 1) (Fin (m + 1))) → ℕ := fun ξ =>
      (nonemptyLabels (familyCount
        (ξ (R10.observationTime lam (m + 1) (a m) L)))).card
    let V : ℝ := ∑ j ∈ J m,
      weight p lam ((j : ℝ) / (((m + 1 : ℕ) : ℝ)))
    let q : ℝ := kappa p lam * Real.exp (-L) * (V / a m)
    have hg1 : geometricPGF p 1 = 1 := by
      unfold geometricPGF
      have hpne : 1 - p ≠ 0 := sub_ne_zero.mpr hp1.ne'
      field_simp
    have hB' := hB m (a m) hm1 ha0m (ha_le m) (J m) L 1
      (⟨y, hy0, hy1.le⟩ : I) (hJ m) hL zero_le_one le_rfl (hV m)
    have happrox : |(∫ ξ, y ^ (N ξ) ∂μ) -
        Real.exp (-(q * (1 - y)))| ≤ E m := by
      dsimp only at hB'
      simp only [one_pow, mul_one, hg1] at hB'
      have hexponent : -(q * (1 - y)) =
          -(kappa p lam * Real.exp (-L)) * (V / a m) * (1 - y) := by
        dsimp [q]
        ring
      rw [hexponent]
      simpa only [μ, N, V, E, selectedBerwPathMeasure] using hB'
    have hcard : ∀ᵐ ξ ∂μ,
        (marksAbove ξ Finset.univ (pos m) lam (((m + 1 : ℕ) : ℝ))
          (a m) L).card = N ξ := by
      exact selected_marksAbove_card_ae_eq_nonemptyLabels hp.le hp1.le (m := m) (J m)
        (pos m) lam (a m) L hlam (by positivity)
        (mul_nonneg (div_nonneg (by positivity) hlam.le) hlog)
    have hsets : {ξ | K < N ξ} =ᵐ[μ]
        {ξ | K < (marksAbove ξ Finset.univ (pos m) lam
          (((m + 1 : ℕ) : ℝ)) (a m) L).card} := by
      filter_upwards [hcard] with ξ hξ
      apply propext
      change (K < N ξ) ↔ K < (marksAbove ξ Finset.univ (pos m) lam
        (((m + 1 : ℕ) : ℝ)) (a m) L).card
      rw [hξ]
    have hNmeas : Measurable N := by
      have hN_eq : N = fun ξ => ∑ i : Fin (m + 1),
          if familyCount (ξ (R10.observationTime lam (m + 1) (a m) L)) i ≠ 0
          then 1 else 0 := by
        funext ξ
        simp [N, nonemptyLabels, Finset.card_filter]
      rw [hN_eq]
      apply Finset.measurable_sum
      intro i hi
      apply Measurable.ite _ measurable_const measurable_const
      have hcount : Measurable (fun ξ : ℕ → Window (m + 1) (Fin (m + 1)) =>
          familyCount (ξ (R10.observationTime lam (m + 1) (a m) L)) i) := by
        have hw : Measurable (fun ξ : ℕ → Window (m + 1) (Fin (m + 1)) =>
            ξ (R10.observationTime lam (m + 1) (a m) L)) :=
          measurable_pi_apply _
        exact (measurable_of_countable (fun w : Window (m + 1) (Fin (m + 1)) =>
          familyCount w i)).comp hw
      exact (hcount (measurableSet_singleton 0)).compl
    have htail := measureReal_card_gt_le_two_mul_of_pgf_approx
      μ N y q (E m) K hNmeas hy0 hy1.le happrox hyK
    have hreal : μ.real {ξ | K < N ξ} =
        μ.real {ξ | K < (marksAbove ξ Finset.univ (pos m) lam
          (((m + 1 : ℕ) : ℝ)) (a m) L).card} := measureReal_congr hsets
    rw [hreal] at htail
    have hV0 : 0 ≤ V := by
      dsimp [V]
      apply Finset.sum_nonneg
      intro j hj
      exact (mul_nonneg hp.le (by positivity)).trans
        (mul_pos_le_weight hp.le hlam.le (by positivity))
    have hVa : V / a m ≤ M := by
      apply (div_le_iff₀ ha).2
      exact hV m
    have hexp : Real.exp (-L) ≤ Real.exp R := by
      apply Real.exp_le_exp.mpr
      linarith [(abs_le.mp hL).1]
    have hVQ0 : 0 ≤ V / a m := div_nonneg hV0 ha.le
    have hqQ : q ≤ Q := by
      dsimp [q, Q]
      apply mul_le_mul
      · exact mul_le_mul_of_nonneg_left hexp hκ.le
      · exact hVa
      · exact hVQ0
      · positivity
    have hyδ0 : 0 ≤ 1 - y := by rw [h1y]; exact hδ0.le
    have hqδ : q * (1 - y) ≤ Q * (1 - y) :=
      mul_le_mul_of_nonneg_right hqQ hyδ0
    change μ.real {ξ | K < (marksAbove ξ Finset.univ (pos m) lam
      (((m + 1 : ℕ) : ℝ)) (a m) L).card} ≤ ε
    nlinarith
  refine ⟨max K N₀, fun m => ?_⟩
  by_cases hm : N₀ ≤ m
  · apply (measureReal_mono ?_).trans (hevent m hm)
    intro ξ hξ
    change max K N₀ < (marksAbove ξ Finset.univ (pos m) lam
      (((m + 1 : ℕ) : ℝ)) (a m) L).card at hξ
    change K < (marksAbove ξ Finset.univ (pos m) lam
      (((m + 1 : ℕ) : ℝ)) (a m) L).card
    omega
  · have hmN : m < N₀ := Nat.lt_of_not_ge hm
    have hempty : {ξ : ℕ → Window (m + 1) (Fin (m + 1)) |
        max K N₀ < (marksAbove ξ Finset.univ (pos m) lam
        (((m + 1 : ℕ) : ℝ)) (a m) L).card} = ∅ := by
      ext ξ
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      intro hξ
      have hcardle : (marksAbove ξ Finset.univ (pos m) lam
          (((m + 1 : ℕ) : ℝ)) (a m) L).card ≤ N₀ := by
        calc
          _ ≤ Fintype.card (Fin (m + 1)) := Finset.card_le_univ _
          _ = m + 1 := Fintype.card_fin _
          _ ≤ N₀ := by omega
      omega
    rw [hempty]
    simpa using hε.le

/-- Compact-exhaustion form of the tight-count theorem. The region includes
`+∞` and is exactly the upper rectangle used in Step 2 of Theorem C. -/
theorem exists_uniform_disappearancePointMeasure_upperRectangle_tail
    {p R M : ℝ} (hp : 0 < p) (hp1 : p < 1) (hR : 0 < R) (hM : 0 < M)
    (a : ℕ → ℝ) (ha : Tendsto a atTop atTop)
    (ha_le : ∀ m, a m ≤ (((m + 1 : ℕ) : ℝ)))
    (J : ℕ → Finset ℕ)
    (hJ : ∀ m, ∀ j ∈ J m, 1 ≤ j ∧ j ≤ m + 1)
    {β : Type*} [MeasurableSpace β] [MeasurableSingletonClass β]
    (pos : (m : ℕ) → Fin (m + 1) → β)
    (H : ℝ) (hH : |H - 1| ≤ R) {ε : ℝ} (hε : 0 < ε) :
    ∃ lam : ℝ, 0 < lam ∧ p * (Real.exp lam - 1) = lam ∧
      ((∀ m, ∑ j ∈ J m, weight p lam ((j : ℝ) / (((m + 1 : ℕ) : ℝ))) ≤
          M * a m) →
        ∃ K : ℕ, ∀ m : ℕ,
          (selectedBerwPathMeasure hp.le hp1.le m (J m)).real
            {ξ | (K : ℝ) < (disappearancePointMeasure ξ Finset.univ (pos m) lam
              (((m + 1 : ℕ) : ℝ)) (a m)).real
                (Set.univ ×ˢ Set.Ici (H : WithTop ℝ))} ≤ ε) := by
  obtain ⟨lam, hlam, hroot, htail⟩ := exists_uniform_marksAbove_tail_of_theoremB
    hp hp1 hR hM a ha ha_le J hJ pos (H - 1) hH hε
  refine ⟨lam, hlam, hroot, ?_⟩
  intro hV
  obtain ⟨K, hK⟩ := htail hV
  refine ⟨K, fun m => (measureReal_mono ?_).trans (hK m)⟩
  intro ξ hξ
  change (K : ℝ) < (disappearancePointMeasure ξ Finset.univ (pos m) lam
    (((m + 1 : ℕ) : ℝ)) (a m)).real
      (Set.univ ×ˢ Set.Ici (H : WithTop ℝ)) at hξ
  have hle := disappearancePointMeasure_real_rectangle_le_card ξ Finset.univ
    (pos m) lam (((m + 1 : ℕ) : ℝ)) (a m) (H - 1) H (by linarith) Set.univ
  have hKcard : (K : ℝ) < ((marksAbove ξ Finset.univ (pos m) lam
      (((m + 1 : ℕ) : ℝ)) (a m) (H - 1)).card : ℝ) := hξ.trans_le hle
  exact_mod_cast hKcard

end ActualMarkedCount

end Berw

#print axioms Berw.mul_measureReal_card_gt_le_of_pgf_approx
#print axioms Berw.measureReal_card_gt_le_two_mul_of_pgf_approx
#print axioms Berw.marksAbove_card_ae_eq_nonemptyLabels
#print axioms Berw.selected_marksAbove_card_ae_eq_nonemptyLabels
#print axioms Berw.tendsto_theoremB_error_components
#print axioms Berw.exists_uniform_marksAbove_tail_of_theoremB
#print axioms Berw.exists_uniform_disappearancePointMeasure_upperRectangle_tail
