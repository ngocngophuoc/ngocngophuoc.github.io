import Berw.FullUI

open scoped BigOperators ENNReal NNReal Topology unitInterval
open Filter MeasureTheory ProbabilityTheory Preorder

namespace Berw

/-- The manuscript's `S_N`, including the convention `S_0 = 0`. -/
def fullCountAt (N : ℕ) (ω : FullPath) : ℕ :=
  if N = 0 then 0 else prefixCount (N - 1) ω

lemma fullCountAt_succ (n : ℕ) (ω : FullPath) : fullCountAt (n + 1) ω = prefixCount n ω := by
  simp [fullCountAt]

/-- Mass of the empirical initial profile at positions at most `s`, scaled by
`m^p`. -/
noncomputable def profileMass (p : I) (s : ℝ) (m : ℕ) (ω : FullPath) : ℝ :=
  (fullCountAt (Nat.floor (s * (m : ℝ))) ω : ℝ) / (m : ℝ) ^ (p : ℝ)

set_option maxHeartbeats 600000 in
lemma tendsto_profileMass_of_tendsto {p : I} (hp₀ : 0 < (p : ℝ))
    {s : ℝ} (hs : 0 < s) (ω : FullPath)
    (hU : Tendsto (fun n => (prefixCount n ω : ℝ) / ((n + 1 : ℕ) : ℝ) ^ (p : ℝ))
      atTop (𝓝 (fullLimit p ω))) :
    Tendsto (fun m => profileMass p s m ω) atTop (𝓝 (fullLimit p ω * s ^ (p : ℝ))) := by
  let k : ℕ → ℕ := fun m => Nat.floor (s * (m : ℝ))
  have hk : Tendsto k atTop atTop := by
    simpa only [k] using tendsto_nat_floor_mul_atTop s hs
  have hkpred : Tendsto (fun m => k m - 1) atTop atTop :=
    (tendsto_sub_atTop_nat 1).comp hk
  have hprefix := hU.comp hkpred
  have hkn : Tendsto (fun m => (k m : ℝ) / (m : ℝ)) atTop (𝓝 s) := by
    simpa only [k, mul_comm, Function.comp_def] using
      (tendsto_nat_floor_mul_div_atTop hs.le).comp tendsto_natCast_atTop_atTop
  have hknpow := hkn.rpow_const (p := (p : ℝ)) (Or.inr hp₀.le)
  have hprod := hprefix.mul hknpow
  apply hprod.congr'
  filter_upwards [hk.eventually_ge_atTop 1, eventually_ge_atTop 1] with m hk1 hm1
  have hk0 : k m ≠ 0 := by omega
  have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
  have hkR : (0 : ℝ) < k m := by exact_mod_cast (by omega : 0 < k m)
  have hn : k m - 1 + 1 = k m := Nat.sub_add_cancel hk1
  have hcast : (1 : ℝ) + ((k m - 1 : ℕ) : ℝ) = (k m : ℝ) := by
    rw [Nat.cast_sub hk1]
    ring
  simp only [profileMass, k, fullCountAt, if_neg hk0, Function.comp_apply, hn,
    Nat.cast_add, Nat.cast_one]
  rw [Real.div_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _) (p : ℝ)]
  field_simp [hm0, ne_of_gt hkR]
  rw [add_comm ((k m - 1 : ℕ) : ℝ) 1, hcast]

lemma ae_tendsto_profileMass {p : I} (hp₀ : 0 < (p : ℝ)) (hp₁ : (p : ℝ) < 1)
    {s : ℝ} (hs : 0 < s) :
    ∀ᵐ ω ∂fullMeasure p, Tendsto (fun m => profileMass p s m ω) atTop
      (𝓝 (fullLimit p ω * s ^ (p : ℝ))) := by
  filter_upwards [ae_tendsto_prefixCount_div_rpow hp₀ hp₁] with ω hU
  exact tendsto_profileMass_of_tendsto hp₀ hs ω hU

lemma ae_tendsto_profileMass_zero {p : I} (hp₀ : 0 < (p : ℝ)) (hp₁ : (p : ℝ) < 1) :
    ∀ᵐ ω ∂fullMeasure p, Tendsto (fun m => profileMass p 0 m ω) atTop
      (𝓝 (fullLimit p ω * (0 : ℝ) ^ (p : ℝ))) := by
  filter_upwards with ω
  have hp : (0 : ℝ) < p := hp₀
  simp [profileMass, fullCountAt, Real.zero_rpow (ne_of_gt hp)]

end Berw
