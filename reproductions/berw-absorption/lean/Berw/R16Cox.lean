import Berw.FullMGF
import Berw.FullEmpirical
import Berw.RandomWindowMixing
import Berw.Weights

/-!
# R16: explicit Cox mixing and normalized positional profile

This file proves two components of the full-history Cox corollary directly
from the actual R23 limit.  The first evaluates the unconditional void
probability of the limiting random total intensity as the Mittag--Leffler
series.  The second transports the actual empirical measures through the
continuous positional weight and normalizes the result, removing the random
factor `fullLimit p`.

No convergence of the post-switch disappearance process is assumed here.
-/

namespace Berw

open scoped BigOperators ENNReal NNReal Topology unitInterval
open Filter MeasureTheory ProbabilityTheory Set
open BoundedContinuousFunction

set_option autoImplicit false

/-- The unconditional void probability associated with a random total Cox
intensity `q * Z_p`, at the finite height `x`.  Writing the exponential with
`q * Z * exp (-x)` also makes the formula meaningful for every real `q`; in
the source application `q` and `Z` are nonnegative. -/
noncomputable def coxVoidProbability (p : I) (q x : ℝ) : ℝ :=
  ∫ ω, Real.exp (-(q * fullLimit p ω * Real.exp (-x))) ∂fullMeasure p

/-- R16's random-intensity mixture agrees with the clamped mixed Gumbel CDF
almost surely, since the actual R23 random factor is nonnegative. -/
lemma coxVoidProbability_eq_integral_mixedGumbelCDF {p : I}
    (hp₀ : 0 < (p : ℝ)) (hp₁ : (p : ℝ) < 1) (q x : ℝ) :
    coxVoidProbability p q x =
      ∫ ω, mixedGumbelCDF q x (fullLimit p ω) ∂fullMeasure p := by
  apply integral_congr_ae
  filter_upwards [fullLimit_nonneg_ae hp₀ hp₁] with ω hω
  exact (mixedGumbelCDF_of_nonneg hω).symm

/-- Exact R16 Cox void probability, evaluated by the proved all-real MGF of
the actual full-history limit.  In the source's last-height application
`q = C_p`; the result is the series `MLD(-q * exp (-x))`. -/
theorem coxVoidProbability_eq_mittagLeffler {p : I}
    (hp₀ : 0 < (p : ℝ)) (hp₁ : (p : ℝ) < 1) (q x : ℝ) :
    coxVoidProbability p q x =
      ∑' k : ℕ, (-q * Real.exp (-x)) ^ k /
        Real.Gamma (1 + (p : ℝ) * (k : ℝ)) := by
  have h := integral_exp_fullLimit hp₀ hp₁ (-q * Real.exp (-x))
  rw [← h]
  unfold coxVoidProbability
  apply integral_congr_ae
  filter_upwards with ω
  congr 1
  ring

/-- Convergent-series form of the same exact Cox formula. -/
theorem hasSum_coxVoidProbability {p : I}
    (hp₀ : 0 < (p : ℝ)) (hp₁ : (p : ℝ) < 1) (q x : ℝ) :
    HasSum (fun k : ℕ => (-q * Real.exp (-x)) ^ k /
      Real.Gamma (1 + (p : ℝ) * (k : ℝ))) (coxVoidProbability p q x) := by
  rw [coxVoidProbability_eq_mittagLeffler hp₀ hp₁]
  exact (summable_pow_div_gamma hp₀ _).hasSum

/-- The continuous positional weight on the source's position space.  Mathlib's
`ENNReal.ofReal` density has precisely this zero-clamping.  It is inert under
the source's positive-rate hypotheses, as proved below. -/
noncomputable def unitWeight (p lambda : ℝ) (s : I) : ℝ :=
  max (weight p lambda (s : ℝ)) 0

lemma unitWeight_nonneg (p lambda : ℝ) (s : I) : 0 ≤ unitWeight p lambda s :=
  le_max_right _ _

lemma continuous_weight_source (p lambda : ℝ) : Continuous (weight p lambda) := by
  unfold weight
  fun_prop

lemma continuous_unitWeight (p lambda : ℝ) : Continuous (unitWeight p lambda) := by
  exact ((continuous_weight_source p lambda).comp continuous_subtype_val).max continuous_const

/-- The weight as a bounded continuous test on the compact unit interval. -/
noncomputable def unitWeightBCF (p lambda : ℝ) : I →ᵇ ℝ :=
  BoundedContinuousFunction.mkOfCompact ⟨unitWeight p lambda, continuous_unitWeight p lambda⟩

@[simp] lemma unitWeightBCF_apply (p lambda : ℝ) (s : I) :
    unitWeightBCF p lambda s = unitWeight p lambda s := rfl

/-- Tilt a finite positional measure by the continuous BERW weight.  At an
actual full-history empirical measure this is the finite version of R16's
`ν_m`, with the harmless `ofReal` zero clamp made explicit. -/
noncomputable def weightedProfile (μ : FiniteMeasure I) (p lambda : ℝ) :
    FiniteMeasure I :=
  ⟨(μ : Measure I).withDensity (fun s => ENNReal.ofReal (unitWeight p lambda s)),
    isFiniteMeasure_withDensity_ofReal (by
      exact (((unitWeightBCF p lambda).integrable (μ : Measure I)).congr
        (Filter.Eventually.of_forall (fun s => rfl))).2)⟩

/-- Exact bounded-continuous test integrals of the weighted profile. -/
lemma integral_weightedProfile (μ : FiniteMeasure I) (p lambda : ℝ)
    (f : I →ᵇ ℝ) :
    (∫ s, f s ∂(weightedProfile μ p lambda : Measure I)) =
      ∫ s, unitWeight p lambda s * f s ∂(μ : Measure I) := by
  change (∫ s, f s ∂(μ : Measure I).withDensity
    (fun s => ENNReal.ofReal (unitWeight p lambda s))) = _
  rw [integral_withDensity_eq_integral_toReal_smul
    (continuous_unitWeight p lambda).measurable.ennreal_ofReal (by simp) f]
  apply integral_congr_ae
  filter_upwards with s
  rw [ENNReal.toReal_ofReal (unitWeight_nonneg p lambda s)]
  rfl

/-- Weak convergence is preserved by this common continuous density.  This is
an actual measure identity on test integrals, not an additional profile limit
assumption. -/
lemma tendsto_weightedProfile {μs : ℕ → FiniteMeasure I} {μ : FiniteMeasure I}
    (p lambda : ℝ) (hμ : Tendsto μs atTop (𝓝 μ)) :
    Tendsto (fun n => weightedProfile (μs n) p lambda) atTop
      (𝓝 (weightedProfile μ p lambda)) := by
  apply FiniteMeasure.tendsto_iff_forall_integral_tendsto.2
  intro f
  let wf : I →ᵇ ℝ := BoundedContinuousFunction.mkOfCompact
    ⟨fun s => unitWeight p lambda s * f s, (continuous_unitWeight p lambda).mul f.continuous⟩
  simp only [integral_weightedProfile]
  change Tendsto (fun n => ∫ s, unitWeight p lambda s * f s ∂(μs n : Measure I)) atTop
    (𝓝 (∫ s, unitWeight p lambda s * f s ∂(μ : Measure I)))
  exact FiniteMeasure.tendsto_iff_forall_integral_tendsto.1 hμ wf

/-- The actual R23 full-history profile transported through the positional
weight, along any path on which its unweighted profile converges. -/
lemma tendsto_weightedEmpiricalMeasure_of_tendsto {p : I} (hp : 0 < (p : ℝ))
    (lambda : ℝ) {ω : FullPath}
    (hμ : Tendsto (fun m => empiricalMeasure p m ω) atTop
      (𝓝 (profileLimitMeasure hp (fullLimit p ω)))) :
    Tendsto (fun m => weightedProfile (empiricalMeasure p m ω) (p : ℝ) lambda) atTop
      (𝓝 (weightedProfile (profileLimitMeasure hp (fullLimit p ω)) (p : ℝ) lambda)) :=
  tendsto_weightedProfile (p : ℝ) lambda hμ

/-- Tilting commutes with scalar multiplication of the base measure. -/
lemma weightedProfile_smul (μ : FiniteMeasure I) (p lambda : ℝ) (c : ℝ≥0) :
    weightedProfile (c • μ) p lambda = c • weightedProfile μ p lambda := by
  apply FiniteMeasure.toMeasure_injective
  change ((c : ℝ≥0) • (μ : Measure I)).withDensity
    (fun s => ENNReal.ofReal (unitWeight p lambda s)) =
      (c : ℝ≥0) • (μ : Measure I).withDensity
        (fun s => ENNReal.ofReal (unitWeight p lambda s))
  rw [← Measure.coe_nnreal_smul]
  exact withDensity_smul_measure _ _

/-- Normalizing a nonzero scalar multiple of a finite measure removes that
scalar.  This is the algebraic cancellation used for the R16 position law. -/
lemma normalize_nnreal_smul {μ : FiniteMeasure I} {c : ℝ≥0} (hc : c ≠ 0) :
    (c • μ).normalize = μ.normalize := by
  by_cases hμ : μ = 0
  · subst μ
    rw [smul_zero]
  have hmass (d : ℝ≥0) (ν : FiniteMeasure I) : (d • ν).mass = d * ν.mass := by
    change (d • ν) Set.univ = d * (ν Set.univ)
    rw [FiniteMeasure.smul_apply]
    rfl
  have hcμ : c • μ ≠ 0 := by
    intro hzero
    have hm : c * μ.mass = 0 := by
      rw [← hmass, hzero]
      rfl
    exact (mul_ne_zero hc ((FiniteMeasure.mass_nonzero_iff μ).2 hμ)) hm
  apply ProbabilityMeasure.toMeasure_injective
  rw [FiniteMeasure.toMeasure_normalize_eq_of_nonzero _ hcμ,
    FiniteMeasure.toMeasure_normalize_eq_of_nonzero _ hμ, hmass,
    FiniteMeasure.toMeasure_smul, smul_smul]
  congr 1
  field_simp

/-- In the positive source regime, the density clamp does not change `w`. -/
lemma unitWeight_eq_weight {p lambda : ℝ} (hp : 0 < p) (hlambda : 0 < lambda)
    (s : I) : unitWeight p lambda s = weight p lambda (s : ℝ) := by
  have hs : 0 ≤ (s : ℝ) := s.2.1
  have hw : 0 ≤ weight p lambda (s : ℝ) := by
    rw [weight_eq_closed_form hlambda.ne']
    have hexp : 0 ≤ Real.exp (lambda * (s : ℝ)) - 1 :=
      sub_nonneg.mpr (Real.one_le_exp (mul_nonneg hlambda.le hs))
    exact div_nonneg (mul_nonneg hp.le hexp) hlambda.le
  exact max_eq_left hw

end Berw


namespace Berw

open scoped BigOperators ENNReal NNReal Topology unitInterval
open Filter MeasureTheory ProbabilityTheory Set
open BoundedContinuousFunction

set_option autoImplicit false

/-- Strict positivity of the positional weight away from the left endpoint. -/
lemma weight_pos_of_source {p lambda s : ℝ} (hp : 0 < p) (hlambda : 0 < lambda)
    (hs : 0 < s) : 0 < weight p lambda s := by
  rw [weight_eq_closed_form hlambda.ne']
  have hexp : 0 < Real.exp (lambda * s) - 1 :=
    sub_pos.mpr (Real.one_lt_exp_iff.mpr (mul_pos hlambda hs))
  exact div_pos (mul_pos hp hexp) hlambda

/-- The R23 base profile has total mass one. -/
lemma profileBaseMeasure_mass_real {p : I} (hp : 0 < (p : ℝ)) :
    ((profileBaseMeasure hp).mass : ℝ) = 1 := by
  simpa [profileLimitMeasure] using
    (profileLimitMeasure_mass hp (Z := 1) zero_le_one)

/-- The base profile has full mass on the strictly positive positions. -/
lemma profileBaseMeasure_real_Ioi_zero {p : I} (hp : 0 < (p : ℝ)) :
    (profileBaseMeasure hp : Measure I).real (Ioi 0) = 1 := by
  have hmass : (profileBaseMeasure hp : Measure I).real Set.univ = 1 :=
    profileBaseMeasure_mass_real hp
  rw [← compl_Iic, measureReal_compl measurableSet_Iic, hmass,
    profileBaseMeasure_real_Iic]
  simp [Real.zero_rpow (ne_of_gt hp)]

/-- Total mass of the `w`-tilted R23 base profile.  In the source notation this
is `β_p`; its representation as an integral over the already defined density
`p * s^(p-1)` keeps the normalization explicit. -/
noncomputable def profileBeta (p : I) (hp : 0 < (p : ℝ)) (lambda : ℝ) : ℝ :=
  ∫ s, unitWeight (p : ℝ) lambda s ∂(profileBaseMeasure hp : Measure I)

lemma weightedProfile_mass_real (μ : FiniteMeasure I) (p lambda : ℝ) :
    ((weightedProfile μ p lambda).mass : ℝ) =
      ∫ s, unitWeight p lambda s ∂(μ : Measure I) := by
  have h := integral_weightedProfile μ p lambda 1
  simpa using h

lemma weightedProfile_base_mass_real {p : I} (hp : 0 < (p : ℝ)) (lambda : ℝ) :
    ((weightedProfile (profileBaseMeasure hp) (p : ℝ) lambda).mass : ℝ) =
      profileBeta p hp lambda := by
  exact weightedProfile_mass_real _ _ _

/-- The source normalizer is strictly positive: every positive position has
strictly positive `w`, and the base profile assigns mass one to those
positions. -/
theorem profileBeta_pos {p : I} (hp : 0 < (p : ℝ)) {lambda : ℝ}
    (hlambda : 0 < lambda) : 0 < profileBeta p hp lambda := by
  let μ : Measure I := profileBaseMeasure hp
  have hnonneg : 0 ≤ unitWeight (p : ℝ) lambda := unitWeight_nonneg _ _
  have hint : Integrable (unitWeight (p : ℝ) lambda) μ :=
    ((unitWeightBCF (p : ℝ) lambda).integrable μ).congr
      (Filter.Eventually.of_forall (fun s => rfl))
  rw [profileBeta]
  apply (integral_pos_iff_support_of_nonneg hnonneg hint).2
  have hsub : Ioi (0 : I) ⊆ Function.support (unitWeight (p : ℝ) lambda) := by
    intro s hs
    change unitWeight (p : ℝ) lambda s ≠ 0
    rw [unitWeight_eq_weight hp hlambda]
    exact (weight_pos_of_source hp hlambda hs).ne'
  have hreal : 0 < μ.real (Function.support (unitWeight (p : ℝ) lambda)) := by
    calc
      0 < μ.real (Ioi 0) := by rw [profileBaseMeasure_real_Ioi_zero hp]; norm_num
      _ ≤ μ.real (Function.support (unitWeight (p : ℝ) lambda)) :=
        measureReal_mono hsub
  exact (ENNReal.toReal_pos_iff.mp hreal).1

lemma weightedProfile_base_ne_zero {p : I} (hp : 0 < (p : ℝ)) {lambda : ℝ}
    (hlambda : 0 < lambda) :
    weightedProfile (profileBaseMeasure hp) (p : ℝ) lambda ≠ 0 := by
  intro hzero
  have hm := weightedProfile_base_mass_real hp lambda
  rw [hzero] at hm
  simp only [FiniteMeasure.zero_mass, NNReal.coe_zero] at hm
  linarith [profileBeta_pos hp hlambda]

/-- The fixed, `fullLimit`-independent positional measure whose normalization
is the last-label law in R16. -/
noncomputable def coxPositionProfile (p : I) (hp : 0 < (p : ℝ)) (lambda : ℝ) :
    FiniteMeasure I := weightedProfile (profileBaseMeasure hp) (p : ℝ) lambda

/-- The source's normalized position law `w(s) p s^(p-1) / β_p ds`. -/
noncomputable def coxPositionLaw (p : I) (hp : 0 < (p : ℝ)) (lambda : ℝ) :
    ProbabilityMeasure I := (coxPositionProfile p hp lambda).normalize

lemma weightedProfile_fullLimit_eq_smul {p : I} (hp : 0 < (p : ℝ))
    (lambda Z : ℝ) :
    weightedProfile (profileLimitMeasure hp Z) (p : ℝ) lambda =
      Real.toNNReal Z • coxPositionProfile p hp lambda := by
  exact weightedProfile_smul (profileBaseMeasure hp) (p : ℝ) lambda (Real.toNNReal Z)

/-- The random total mass cancels exactly when the weighted position profile
is normalized. -/
theorem weightedProfile_fullLimit_normalize {p : I} (hp : 0 < (p : ℝ))
    (lambda Z : ℝ) (hZ : 0 < Z) :
    (weightedProfile (profileLimitMeasure hp Z) (p : ℝ) lambda).normalize =
      coxPositionLaw p hp lambda := by
  rw [weightedProfile_fullLimit_eq_smul, coxPositionLaw]
  exact normalize_nnreal_smul (Real.toNNReal_pos.mpr hZ).ne'

/-- Pathwise normalized positional convergence, before inserting the actual
almost-sure R23 theorem. -/
lemma tendsto_normalizedWeightedEmpiricalMeasure_of_tendsto {p : I}
    (hp : 0 < (p : ℝ)) {lambda : ℝ} (hlambda : 0 < lambda) {ω : FullPath}
    (hμ : Tendsto (fun m => empiricalMeasure p m ω) atTop
      (𝓝 (profileLimitMeasure hp (fullLimit p ω))))
    (hZ : 0 < fullLimit p ω) :
    Tendsto (fun m =>
      (weightedProfile (empiricalMeasure p m ω) (p : ℝ) lambda).normalize) atTop
      (𝓝 (coxPositionLaw p hp lambda)) := by
  have hweighted := tendsto_weightedEmpiricalMeasure_of_tendsto hp lambda hμ
  have hne : weightedProfile (profileLimitMeasure hp (fullLimit p ω))
      (p : ℝ) lambda ≠ 0 := by
    rw [weightedProfile_fullLimit_eq_smul]
    exact smul_ne_zero (Real.toNNReal_pos.mpr hZ).ne'
      (weightedProfile_base_ne_zero hp hlambda)
  have hnorm := FiniteMeasure.tendsto_normalize_of_tendsto hweighted hne
  rwa [weightedProfile_fullLimit_normalize hp lambda _ hZ] at hnorm

/-- **R16 normalized positional law, actual full-history model.**  Almost
surely the normalized `w`-weighted empirical measures converge weakly to the
fixed law with unnormalized density `w(s) p s^(p-1)`.  In particular the
random factor `Z_p` and its total mass disappear, while R10/R11 and the actual
post-switch disappearance process are not used or assumed. -/
theorem ae_tendsto_normalizedWeightedEmpiricalMeasure {p : I}
    (hp₀ : 0 < (p : ℝ)) (hp₁ : (p : ℝ) < 1) {lambda : ℝ}
    (hlambda : 0 < lambda) :
    ∀ᵐ ω ∂fullMeasure p, Tendsto (fun m =>
      (weightedProfile (empiricalMeasure p m ω) (p : ℝ) lambda).normalize) atTop
      (𝓝 (coxPositionLaw p hp₀ lambda)) := by
  filter_upwards [ae_tendsto_empiricalMeasure hp₀ hp₁,
    ae_fullLimit_pos hp₀ hp₁] with ω hμ hZ
  exact tendsto_normalizedWeightedEmpiricalMeasure_of_tendsto hp₀ hlambda hμ hZ

/-- In the positive source regime the Lean density is exactly `w`, with no
zero-clamping discrepancy. -/
lemma coxPositionProfile_density_eq_weight {p : I} (hp : 0 < (p : ℝ))
    {lambda : ℝ} (hlambda : 0 < lambda) :
    (coxPositionProfile p hp lambda : Measure I) =
      (profileBaseMeasure hp : Measure I).withDensity
        (fun s => ENNReal.ofReal (weight (p : ℝ) lambda (s : ℝ))) := by
  apply withDensity_congr_ae
  filter_upwards with s
  rw [unitWeight_eq_weight hp hlambda]

end Berw


namespace Berw

open scoped BigOperators ENNReal NNReal Topology unitInterval
open Filter MeasureTheory ProbabilityTheory Set
open BoundedContinuousFunction

set_option autoImplicit false

/-- Exponential test of `Z_p` times the conditional Cox void probability.
This is the exact joint integrand appearing when the limiting highest point is
`G + log (q * Z_p)` with independent standard Gumbel `G`. -/
noncomputable def coxJointCdfLaplace (p : I) (t q x : ℝ) : ℝ :=
  ∫ ω, Real.exp (t * fullLimit p ω) *
    Real.exp (-(q * fullLimit p ω * Real.exp (-x))) ∂fullMeasure p

/-- The joint integrand is an exponential test of `Z_p` times the clamped
mixed Gumbel CDF, almost surely for the actual R23 random factor. -/
lemma coxJointCdfLaplace_eq_integral_mixedGumbelCDF {p : I}
    (hp₀ : 0 < (p : ℝ)) (hp₁ : (p : ℝ) < 1) (t q x : ℝ) :
    coxJointCdfLaplace p t q x =
      ∫ ω, Real.exp (t * fullLimit p ω) *
        mixedGumbelCDF q x (fullLimit p ω) ∂fullMeasure p := by
  apply integral_congr_ae
  filter_upwards [fullLimit_nonneg_ae hp₀ hp₁] with ω hω
  rw [mixedGumbelCDF_of_nonneg hω]

/-- **R16 joint Cox/Gumbel transform.**  For every real `t`, `q`, and `x`,
the exponential-test/conditional-CDF mixture is exactly
`MLD (t - q * exp (-x))`.  The negative and unrestricted real arguments are
covered by the proved actual full-history MGF, not by formal series
manipulation. -/
theorem coxJointCdfLaplace_eq_mittagLeffler {p : I}
    (hp₀ : 0 < (p : ℝ)) (hp₁ : (p : ℝ) < 1) (t q x : ℝ) :
    coxJointCdfLaplace p t q x =
      ∑' k : ℕ, (t - q * Real.exp (-x)) ^ k /
        Real.Gamma (1 + (p : ℝ) * (k : ℝ)) := by
  have h := integral_exp_fullLimit hp₀ hp₁ (t - q * Real.exp (-x))
  rw [← h]
  unfold coxJointCdfLaplace
  apply integral_congr_ae
  filter_upwards with ω
  rw [← Real.exp_add]
  congr 1
  ring

/-- The convergent-series version of the exact joint Cox/Gumbel transform. -/
theorem hasSum_coxJointCdfLaplace {p : I}
    (hp₀ : 0 < (p : ℝ)) (hp₁ : (p : ℝ) < 1) (t q x : ℝ) :
    HasSum (fun k : ℕ => (t - q * Real.exp (-x)) ^ k /
      Real.Gamma (1 + (p : ℝ) * (k : ℝ))) (coxJointCdfLaplace p t q x) := by
  rw [coxJointCdfLaplace_eq_mittagLeffler hp₀ hp₁]
  exact (summable_pow_div_gamma hp₀ _).hasSum

/-- At the zero exponential-test parameter this joint formula reduces exactly
to the unconditional Cox void probability. -/
lemma coxJointCdfLaplace_zero {p : I} (q x : ℝ) :
    coxJointCdfLaplace p 0 q x = coxVoidProbability p q x := by
  unfold coxJointCdfLaplace coxVoidProbability
  apply integral_congr_ae
  filter_upwards with ω
  rw [zero_mul, Real.exp_zero, one_mul]

#print axioms Berw.coxVoidProbability_eq_integral_mixedGumbelCDF
#print axioms Berw.coxVoidProbability_eq_mittagLeffler
#print axioms Berw.hasSum_coxVoidProbability
#print axioms Berw.integral_weightedProfile
#print axioms Berw.tendsto_weightedProfile
#print axioms Berw.weightedProfile_smul
#print axioms Berw.normalize_nnreal_smul
#print axioms Berw.profileBeta_pos
#print axioms Berw.weightedProfile_fullLimit_normalize
#print axioms Berw.ae_tendsto_normalizedWeightedEmpiricalMeasure
#print axioms Berw.coxJointCdfLaplace_eq_integral_mixedGumbelCDF
#print axioms Berw.coxJointCdfLaplace_eq_mittagLeffler
#print axioms Berw.hasSum_coxJointCdfLaplace

end Berw
