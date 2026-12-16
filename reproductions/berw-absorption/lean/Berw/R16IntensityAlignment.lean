import Berw.R16ActualCoxTransport

/-!
# Alignment of the Theorem C and normalized R16 Cox intensities

The global Cox construction stores a scalar total rate and a normalized
position law.  Theorem C stores `kappa` times the unnormalized weighted
profile.  These are proved to be the same intensity with `q = kappa * beta_p`.
-/

namespace Berw

open scoped BigOperators ENNReal NNReal Topology unitInterval
open Filter MeasureTheory ProbabilityTheory Set
open BoundedContinuousFunction

set_option autoImplicit false

/-- An unnormalized positional profile is its total mass times its normalized
law, as measures. -/
lemma coxPositionProfile_toMeasure_eq_mass_smul {p : I} (hp : 0 < (p : ℝ))
    {lambda : ℝ} (hlambda : 0 < lambda) :
    (coxPositionProfile p hp lambda : Measure I) =
      (coxPositionProfile p hp lambda).mass •
        (coxPositionLaw p hp lambda : Measure I) := by
  have hne := weightedProfile_base_ne_zero hp hlambda
  have hmass : (weightedProfile (profileBaseMeasure hp) (p : ℝ) lambda).mass ≠ 0 :=
    (FiniteMeasure.mass_nonzero_iff _).2 hne
  change (weightedProfile (profileBaseMeasure hp) (p : ℝ) lambda : Measure I) =
    (weightedProfile (profileBaseMeasure hp) (p : ℝ) lambda).mass •
      ((weightedProfile (profileBaseMeasure hp) (p : ℝ) lambda).normalize : Measure I)
  rw [FiniteMeasure.toMeasure_normalize_eq_of_nonzero _ hne, smul_smul,
    mul_inv_cancel₀ hmass, one_smul]

/-- On nonnegative full-history limits, the scalar/normalized intensity used
by `r16GlobalCoxKernel` with `q = kappa * beta_p` is exactly Theorem C's
unnormalized weighted intensity. -/
lemma ae_coxCountRate_smul_coxPositionLaw_eq_weighted {p : I}
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    {lambda : ℝ} (hlambda : 0 < lambda) (κ : ℝ≥0) :
    ∀ᵐ ω ∂fullMeasure p,
      (coxCountRate p ((κ : ℝ) * profileBeta p hp0 lambda) 0 ω) •
        (coxPositionLaw p hp0 lambda : Measure I) =
      κ • (weightedProfile (profileLimitMeasure hp0 (fullLimit p ω))
        (p : ℝ) lambda : Measure I) := by
  filter_upwards [fullLimit_nonneg_ae hp0 hp1] with ω hZ
  have hβ : 0 < profileBeta p hp0 lambda := profileBeta_pos hp0 hlambda
  have hrate : coxCountRate p ((κ : ℝ) * profileBeta p hp0 lambda) 0 ω =
      κ * (Real.toNNReal (fullLimit p ω) * (coxPositionProfile p hp0 lambda).mass) := by
    apply NNReal.eq
    simp only [coxCountRate, neg_zero, Real.exp_zero, mul_one]
    calc
      ((Real.toNNReal (((κ : ℝ) * profileBeta p hp0 lambda) * fullLimit p ω) : ℝ≥0) : ℝ) =
          ((κ : ℝ) * profileBeta p hp0 lambda) * fullLimit p ω :=
        Real.coe_toNNReal _ (mul_nonneg (mul_nonneg κ.2 hβ.le) hZ)
      _ = (κ : ℝ) * (fullLimit p ω * profileBeta p hp0 lambda) := by ring
      _ = ((κ * (Real.toNNReal (fullLimit p ω) *
          (coxPositionProfile p hp0 lambda).mass) : ℝ≥0) : ℝ) := by
        simp only [NNReal.coe_mul, Real.coe_toNNReal _ hZ]
        rw [coxPositionProfile, weightedProfile_base_mass_real hp0 lambda]
  rw [hrate, weightedProfile_fullLimit_eq_smul, FiniteMeasure.toMeasure_smul,
    coxPositionProfile_toMeasure_eq_mass_smul hp0 hlambda]
  simp only [smul_smul, mul_assoc]

/-- Full spatial form: with `q = kappa * beta_p`, the actual driving
intensity of the global R16 Cox law is the source Theorem C intensity. -/
theorem ae_coxCountRate_smul_r16BaseIntensity_eq_theoremCIntensity {p : I}
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    {lambda : ℝ} (hlambda : 0 < lambda) (κ : ℝ≥0) :
    ∀ᵐ ω ∂fullMeasure p,
      (coxCountRate p ((κ : ℝ) * profileBeta p hp0 lambda) 0 ω) •
        r16BaseIntensity hp0 lambda =
      theoremCIntensity κ (weightedProfile
        (profileLimitMeasure hp0 (fullLimit p ω)) (p : ℝ) lambda : Measure I) := by
  filter_upwards [ae_coxCountRate_smul_coxPositionLaw_eq_weighted hp0 hp1 hlambda κ]
    with ω hω
  unfold r16BaseIntensity theoremCIntensity
  rw [← Measure.prod_smul_left, ← Measure.prod_smul_left, hω]
  rfl

end Berw

#print axioms Berw.coxPositionProfile_toMeasure_eq_mass_smul
#print axioms Berw.ae_coxCountRate_smul_coxPositionLaw_eq_weighted
#print axioms Berw.ae_coxCountRate_smul_r16BaseIntensity_eq_theoremCIntensity
