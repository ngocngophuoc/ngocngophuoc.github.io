import Berw.TheoremCStep2
import Mathlib.Probability.Distributions.Exponential

/-!
# Theorem C, Step 3: finite highest marks and their limiting law

The finite results concern actual labelled BERW paths. The probability part
constructs the limiting highest-point law directly from an exponential first
arrival and a normalized finite position measure. It does not assume or
assert convergence of the marked BERW point processes.
-/

namespace Berw

open scoped BigOperators Topology ENNReal NNReal
open MeasureTheory ProbabilityTheory Set Filter Preorder

set_option autoImplicit false

section FiniteHighestMark

variable {m : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Positive rate and memory make the height rescaling injective on extended
natural extinction times. -/
lemma rescaledDeathTime_injective {lam memory scale : ℝ}
    (hlam : 0 < lam) (hmemory : 0 < memory) :
    Function.Injective (rescaledDeathTime lam memory scale) := by
  intro T U hTU
  induction T using WithTop.recTopCoe with
  | top =>
      induction U using WithTop.recTopCoe with
      | top => rfl
      | coe n =>
          change (⊤ : WithTop ℝ) =
            rescaledDeathTime lam memory scale (n : WithTop ℕ) at hTU
          rw [rescaledDeathTime_nat] at hTU
          exact (WithTop.top_ne_coe hTU).elim
  | coe n =>
      induction U using WithTop.recTopCoe with
      | top =>
          change rescaledDeathTime lam memory scale (n : WithTop ℕ) =
            (⊤ : WithTop ℝ) at hTU
          rw [rescaledDeathTime_nat] at hTU
          exact (WithTop.coe_ne_top hTU).elim
      | coe k =>
          change rescaledDeathTime lam memory scale (n : WithTop ℕ) =
            rescaledDeathTime lam memory scale (k : WithTop ℕ) at hTU
          simp only [rescaledDeathTime_nat, WithTop.coe_eq_coe] at hTU
          have hnk : (n : ℝ) = (k : ℝ) := by
            have hmem : memory ≠ 0 := ne_of_gt hmemory
            field_simp [hmem] at hTU
            nlinarith
          exact congrArg (fun j : ℕ => (j : WithTop ℕ)) (Nat.cast_injective hnk)

/-- Positive rate and memory also make the height rescaling monotone. -/
lemma rescaledDeathTime_monotone {lam memory scale : ℝ}
    (hlam : 0 < lam) (hmemory : 0 < memory) :
    Monotone (rescaledDeathTime lam memory scale) := by
  intro T U hTU
  induction T using WithTop.recTopCoe with
  | top =>
      induction U using WithTop.recTopCoe with
      | top => exact le_rfl
      | coe k =>
          change (⊤ : WithTop ℕ) ≤ (k : WithTop ℕ) at hTU
          simp at hTU
  | coe n =>
      induction U using WithTop.recTopCoe with
      | top => exact le_top
      | coe k =>
          change (n : WithTop ℕ) ≤ (k : WithTop ℕ) at hTU
          change rescaledDeathTime lam memory scale (n : WithTop ℕ) ≤
            rescaledDeathTime lam memory scale (k : WithTop ℕ)
          rw [rescaledDeathTime_nat, rescaledDeathTime_nat, WithTop.coe_le_coe]
          have hnk : n ≤ k := WithTop.coe_le_coe.mp hTU
          have hnkr : (n : ℝ) ≤ (k : ℝ) := by exact_mod_cast hnk
          have hdiv : lam * (n : ℝ) / memory ≤ lam * (k : ℝ) / memory := by
            exact div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_left hnkr hlam.le) hmemory.le
          linarith

/-- On a path with positive finite absorption, exactly one labelled mark has
the greatest rescaled disappearance height, namely the last family. -/
theorem existsUnique_rescaledDeath_eq_absorption
    {ξ : ℕ → Window (m + 1) ι} (hξ : IsBERWPath ξ) (N : ℕ)
    (hT : absorptionTime ξ = ((N + 1 : ℕ) : WithTop ℕ))
    {lam memory scale : ℝ} (hlam : 0 < lam) (hmemory : 0 < memory) :
    ∃! i, rescaledDeathTime lam memory scale (familyDeath ξ i) =
      rescaledDeathTime lam memory scale (absorptionTime ξ) := by
  obtain ⟨i, hi, hu⟩ := existsUnique_familyDeath_eq_absorptionTime hξ N hT
  refine ⟨i, congrArg (rescaledDeathTime lam memory scale) hi, ?_⟩
  intro j hj
  apply hu j
  exact rescaledDeathTime_injective hlam hmemory hj

/-- A fully explicit highest-mark package: the unique maximizer among all
labelled rescaled deaths is also the mark at total absorption. -/
theorem existsUnique_highestRescaledDeath
    {ξ : ℕ → Window (m + 1) ι} (hξ : IsBERWPath ξ) (N : ℕ)
    (hT : absorptionTime ξ = ((N + 1 : ℕ) : WithTop ℕ))
    {lam memory scale : ℝ} (hlam : 0 < lam) (hmemory : 0 < memory) :
    ∃! i, (∀ j, rescaledDeathTime lam memory scale (familyDeath ξ j) ≤
        rescaledDeathTime lam memory scale (familyDeath ξ i)) ∧
      rescaledDeathTime lam memory scale (familyDeath ξ i) =
        rescaledDeathTime lam memory scale (absorptionTime ξ) := by
  obtain ⟨i, hi, hu⟩ := existsUnique_familyDeath_eq_absorptionTime hξ N hT
  refine ⟨i, ⟨?_, congrArg (rescaledDeathTime lam memory scale) hi⟩, ?_⟩
  · intro j
    apply rescaledDeathTime_monotone hlam hmemory
    rw [hi, absorptionTime_eq_maxFamilyDeath hξ]
    exact Finset.le_sup (f := fun k => familyDeath ξ k) (Finset.mem_univ j)
  · intro j hj
    apply hu j
    exact rescaledDeathTime_injective hlam hmemory hj.2

/-- The highest actual mark has height `lam * (N+1) / memory - log scale`
when absorption occurs at step `N+1`. -/
theorem highest_rescaledDeathValue {ξ : ℕ → Window (m + 1) ι}
    (hξ : IsBERWPath ξ) (N : ℕ)
    (hT : absorptionTime ξ = ((N + 1 : ℕ) : WithTop ℕ))
    (lam memory scale : ℝ) :
    rescaledDeathTime lam memory scale (absorptionTime ξ) =
      ((lam * ((N + 1 : ℕ) : ℝ) / memory - Real.log scale : ℝ) : WithTop ℝ) := by
  rw [hT, rescaledDeathTime_nat]

end FiniteHighestMark

section GumbelFirstArrival

/-- The negative logarithm of an exponential first-arrival time of rate `r`.
This is the Gumbel height law obtained from the Poisson vacancy probability. -/
noncomputable def gumbelHeightMeasure (r : ℝ) : Measure ℝ :=
  (ProbabilityTheory.expMeasure r).map (fun t => -Real.log t)

lemma isProbabilityMeasure_gumbelHeightMeasure {r : ℝ} (hr : 0 < r) :
    IsProbabilityMeasure (gumbelHeightMeasure r) := by
  letI : IsProbabilityMeasure (ProbabilityTheory.expMeasure r) :=
    ProbabilityTheory.isProbabilityMeasure_expMeasure hr
  exact Measure.isProbabilityMeasure_map (by fun_prop)

lemma expMeasure_Iic_zero {r : ℝ} (hr : 0 < r) :
    ProbabilityTheory.expMeasure r (Set.Iic 0) = 0 := by
  letI : IsProbabilityMeasure (ProbabilityTheory.expMeasure r) :=
    ProbabilityTheory.isProbabilityMeasure_expMeasure hr
  rw [← ProbabilityTheory.ofReal_cdf, ProbabilityTheory.cdf_expMeasure_eq hr]
  simp

lemma ae_pos_expMeasure {r : ℝ} (hr : 0 < r) :
    ∀ᵐ t ∂ProbabilityTheory.expMeasure r, 0 < t := by
  rw [ae_iff]
  have hset : {t : ℝ | ¬0 < t} = Set.Iic 0 := by ext t; simp
  rw [hset, expMeasure_Iic_zero hr]

lemma expMeasure_real_Ici_exp_neg {r x : ℝ} (hr : 0 < r) :
    (ProbabilityTheory.expMeasure r).real (Set.Ici (Real.exp (-x))) =
      Real.exp (-(r * Real.exp (-x))) := by
  letI : IsProbabilityMeasure (ProbabilityTheory.expMeasure r) :=
    ProbabilityTheory.isProbabilityMeasure_expMeasure hr
  letI : NullSingletonClass (ProbabilityTheory.expMeasure r) := by
    unfold ProbabilityTheory.expMeasure ProbabilityTheory.gammaMeasure
    infer_instance
  rw [measureReal_congr (Ioi_ae_eq_Ici (a := Real.exp (-x))).symm]
  have hcompl := measureReal_compl
    (μ := ProbabilityTheory.expMeasure r) (s := Set.Iic (Real.exp (-x)))
    measurableSet_Iic
  rw [Set.compl_Iic, probReal_univ, ← ProbabilityTheory.cdf_eq_real,
    ProbabilityTheory.cdf_expMeasure_eq hr,
    if_pos (Real.exp_pos (-x)).le] at hcompl
  linarith

/-- The exact Gumbel CDF is the Poisson vacancy probability above a height. -/
theorem cdf_gumbelHeightMeasure {r : ℝ} (hr : 0 < r) (x : ℝ) :
    ProbabilityTheory.cdf (gumbelHeightMeasure r) x =
      Real.exp (-(r * Real.exp (-x))) := by
  letI : IsProbabilityMeasure (ProbabilityTheory.expMeasure r) :=
    ProbabilityTheory.isProbabilityMeasure_expMeasure hr
  letI : IsProbabilityMeasure (gumbelHeightMeasure r) :=
    isProbabilityMeasure_gumbelHeightMeasure hr
  have hpre : (fun t : ℝ => -Real.log t) ⁻¹' Set.Iic x =ᵐ[ProbabilityTheory.expMeasure r]
      Set.Ici (Real.exp (-x)) := by
    filter_upwards [ae_pos_expMeasure hr] with t ht
    apply propext
    change (-Real.log t ≤ x ↔ Real.exp (-x) ≤ t)
    constructor
    · intro h
      apply (Real.le_log_iff_exp_le ht).mp
      linarith
    · intro h
      have hlog : -x ≤ Real.log t := (Real.le_log_iff_exp_le ht).mpr h
      linarith
  rw [ProbabilityTheory.cdf_eq_real, gumbelHeightMeasure,
    map_measureReal_apply (by fun_prop) measurableSet_Iic,
    measureReal_congr hpre, expMeasure_real_Ici_exp_neg hr]

lemma gumbelHeightMeasure_real_Iic {r : ℝ} (hr : 0 < r) (x : ℝ) :
    (gumbelHeightMeasure r).real (Set.Iic x) =
      Real.exp (-(r * Real.exp (-x))) := by
  letI : IsProbabilityMeasure (gumbelHeightMeasure r) :=
    isProbabilityMeasure_gumbelHeightMeasure hr
  rw [← ProbabilityTheory.cdf_eq_real, cdf_gumbelHeightMeasure hr]

/-- The rate-`r` height law is the standard Gumbel law shifted by `log r`. -/
theorem gumbelHeightMeasure_eq_standard_shift {r : ℝ} (hr : 0 < r) :
    gumbelHeightMeasure r =
      (gumbelHeightMeasure 1).map (fun x => x + Real.log r) := by
  letI : IsProbabilityMeasure (gumbelHeightMeasure r) :=
    isProbabilityMeasure_gumbelHeightMeasure hr
  letI : IsProbabilityMeasure (gumbelHeightMeasure 1) :=
    isProbabilityMeasure_gumbelHeightMeasure zero_lt_one
  letI : IsProbabilityMeasure ((gumbelHeightMeasure 1).map
      (fun x => x + Real.log r)) := Measure.isProbabilityMeasure_map (by fun_prop)
  apply Measure.eq_of_cdf
  apply StieltjesFunction.ext
  intro x
  have hpre : (fun y : ℝ => y + Real.log r) ⁻¹' Set.Iic x =
      Set.Iic (x - Real.log r) := by
    ext y
    simp only [Set.mem_preimage, Set.mem_Iic]
    constructor <;> intro h <;> linarith
  rw [cdf_gumbelHeightMeasure hr, ProbabilityTheory.cdf_eq_real,
    map_measureReal_apply (by fun_prop) measurableSet_Iic, hpre,
    ← ProbabilityTheory.cdf_eq_real, cdf_gumbelHeightMeasure zero_lt_one]
  have hx : -(x - Real.log r) = -x + Real.log r := by ring
  have harg : 1 * Real.exp (-(x - Real.log r)) = r * Real.exp (-x) := by
    rw [hx, Real.exp_add, Real.exp_log hr]
    ring
  rw [harg]

end GumbelFirstArrival

end Berw


namespace Berw

open scoped BigOperators Topology ENNReal NNReal
open MeasureTheory ProbabilityTheory Set Filter Preorder

section LimitingHighestPoint

variable {β : Type*} [MeasurableSpace β] [Nonempty β]

/-- The exact joint law of the limiting highest disappearance mark: its
position is `ν / ν([0,1])`, independently of a Gumbel height whose rate is
`κ * ν.mass`. The definition is a product of actual probability measures. -/
noncomputable def highestPointLaw (κ : ℝ) (ν : FiniteMeasure β) : Measure (β × ℝ) :=
  (ν.normalize : Measure β).prod (gumbelHeightMeasure (κ * (ν.mass : ℝ)))

/-- In the manuscript's notation, this is exactly the law of
`(U, G + log (κ v))`, with `U` distributed as `ν/v`, independently of `G`. -/
theorem highestPointLaw_eq_standard_shift (ν : FiniteMeasure β) {κ : ℝ}
    (hκ : 0 < κ) (hν : ν.mass ≠ 0) :
    highestPointLaw κ ν = (ν.normalize : Measure β).prod
      ((gumbelHeightMeasure 1).map
        (fun x => x + Real.log (κ * (ν.mass : ℝ)))) := by
  have hv : 0 < (ν.mass : ℝ) := by exact_mod_cast (pos_iff_ne_zero.mpr hν)
  rw [highestPointLaw, gumbelHeightMeasure_eq_standard_shift (mul_pos hκ hv)]

lemma isProbabilityMeasure_highestPointLaw
 {κ : ℝ} (ν : FiniteMeasure β)
    (hκ : 0 < κ) (hν : ν.mass ≠ 0) :
    IsProbabilityMeasure (highestPointLaw κ ν) := by
  have hv : 0 < (ν.mass : ℝ) := by exact_mod_cast (pos_iff_ne_zero.mpr hν)
  letI : IsProbabilityMeasure (gumbelHeightMeasure (κ * (ν.mass : ℝ))) :=
    isProbabilityMeasure_gumbelHeightMeasure (mul_pos hκ hv)
  letI : IsProbabilityMeasure (ν.normalize : Measure β) := ν.normalize.property
  unfold highestPointLaw
  infer_instance

/-- Normalizing a nonzero finite position measure gives exactly `ν(B)/v`. -/
lemma normalize_measureReal_apply (ν : FiniteMeasure β) (hν : ν.mass ≠ 0)
    (B : Set β) :
    (ν.normalize : Measure β).real B = (ν B : ℝ) / (ν.mass : ℝ) := by
  rw [ν.toMeasure_normalize_eq_of_nonzero (ν.mass_nonzero_iff.mp hν)]
  rw [measureReal_nnreal_smul_apply, FiniteMeasure.measureReal_eq_coe_coeFn,
    NNReal.coe_inv]
  ring

/-- **Limiting Step 3 joint formula.** For every position set `B` and finite
height `x`, the exact joint probability is the normalized position mass times
the vacancy probability `exp (-κ v exp (-x))`. No measurability assumption on
`B` is needed for the product-measure rectangle formula. -/
theorem highestPointLaw_real_rectangle (ν : FiniteMeasure β) {κ : ℝ}
    (hκ : 0 < κ) (hν : ν.mass ≠ 0) (B : Set β) (x : ℝ) :
    (highestPointLaw κ ν).real (B ×ˢ Set.Iic x) =
      ((ν B : ℝ) / (ν.mass : ℝ)) *
        Real.exp (-(κ * (ν.mass : ℝ) * Real.exp (-x))) := by
  have hv : 0 < (ν.mass : ℝ) := by exact_mod_cast (pos_iff_ne_zero.mpr hν)
  letI : IsProbabilityMeasure (gumbelHeightMeasure (κ * (ν.mass : ℝ))) :=
    isProbabilityMeasure_gumbelHeightMeasure (mul_pos hκ hv)
  rw [highestPointLaw, measureReal_prod_prod, normalize_measureReal_apply ν hν,
    ← ProbabilityTheory.cdf_eq_real, cdf_gumbelHeightMeasure (mul_pos hκ hv)]

/-- The height marginal is exactly the Gumbel/vacancy law. -/
theorem highestPointLaw_height_marginal (ν : FiniteMeasure β) {κ : ℝ}
    (hκ : 0 < κ) (hν : ν.mass ≠ 0) :
    (highestPointLaw κ ν).snd = gumbelHeightMeasure (κ * (ν.mass : ℝ)) := by
  have hv : 0 < (ν.mass : ℝ) := by exact_mod_cast (pos_iff_ne_zero.mpr hν)
  letI : IsProbabilityMeasure (ν.normalize : Measure β) := ν.normalize.property
  letI : IsProbabilityMeasure (gumbelHeightMeasure (κ * (ν.mass : ℝ))) :=
    isProbabilityMeasure_gumbelHeightMeasure (mul_pos hκ hv)
  exact Measure.snd_prod

/-- Taking all positions gives the exact no-point-above-`x` probability. -/
theorem highestPointLaw_height_cdf (ν : FiniteMeasure β) {κ : ℝ}
    (hκ : 0 < κ) (hν : ν.mass ≠ 0) (x : ℝ) :
    (highestPointLaw κ ν).real (Set.univ ×ˢ Set.Iic x) =
      Real.exp (-(κ * (ν.mass : ℝ) * Real.exp (-x))) := by
  have hv : 0 < (ν.mass : ℝ) := by exact_mod_cast (pos_iff_ne_zero.mpr hν)
  rw [highestPointLaw_real_rectangle ν hκ hν Set.univ x]
  change ((ν.mass : ℝ) / (ν.mass : ℝ)) *
    Real.exp (-(κ * (ν.mass : ℝ) * Real.exp (-x))) = _
  rw [div_self (ne_of_gt hv), one_mul]

end LimitingHighestPoint

end Berw
